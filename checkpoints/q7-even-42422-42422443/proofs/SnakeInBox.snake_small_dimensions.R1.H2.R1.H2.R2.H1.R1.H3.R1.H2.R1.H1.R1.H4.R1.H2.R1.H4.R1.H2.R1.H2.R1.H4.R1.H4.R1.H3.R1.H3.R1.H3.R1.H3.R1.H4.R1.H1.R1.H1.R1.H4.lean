import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s34801 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 1022431477910601798) (lf 90117)) (node (lf 56628540153895) (lf 963870381587218437) (lf 990893084231794726) (lf 56628540153895)) (node (lf 13893198019) (lf 918829986595848236) (lf 13893198019) (lf 13893198019)) (node (lf 131407143297191) (lf 9371909873022863589454) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7379454317793767374980) (lf 3490139) (lf 999876089398935564) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 1144026463994478597) (lf 8191291225207982391364) (lf 26941189316623)) (node (lf 12396576851988690042896) (lf 1035951066443415596) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7449927759) (lf 9298194966416557129828) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570224147) (lf 119855827861509) (lf 990882087907393556) (lf 5570224147)) (node (lf 1107986675685277862) (lf 1026940570734198874) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122609976533143) (lf 7527109351664846848054) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 138003474448404) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477275) (lf 117653515894789) (lf 8191246166121964421146) (lf 33537319477275)) (node (lf 8338874188302428700867) (lf 918834384642424860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321431) (lf 981886979388637242) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 124805710331942) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3440955) (lf 1130525566756962392) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1144014369970962486) (lf 120958090723376) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 1035927976698888236) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257865) (lf 1026938369496236116) (lf 15638257865) (lf 15638257865))) (node (node (lf 42333143932939) (lf 3408231) (lf 7674566188674247294990) (lf 42333143932939)) (node (lf 26941189365777) (lf 1135020364117164037) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206729) (lf 8412535048407959912494) (lf 15101206729) (lf 15101206729)) (node (lf 16040927409) (lf 124803965501452) (lf 16040927409) (lf 16040927409))) (node (node (lf 10000416900) (lf 112159112134684) (lf 882786895388983316) (lf 10000416900)) (node (lf 34638710399027) (lf 1135030260326170720) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272265) (lf 9371864823832450269238) (lf 15101272265) (lf 15101272265)) (node (lf 16577650871) (lf 1022435872735952918) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966595735) (lf 126450682658823) (lf 990895282852429856) (lf 14966595735)) (node (lf 56630687948871) (lf 1026922976333217820) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510338137) (lf 8412724206189379584058) (lf 6510338137) (lf 6510338137)) (node (lf 3260687) (lf 1022424879364341808) (lf 3260687) (lf 3260687)))) (node (node (node (lf 122887) (lf 3375437) (lf 990873291277369356) (lf 122887)) (node (lf 12416524453) (lf 1008908577555300357) (lf 882808885621538876) (lf 12416524453)) (node (lf 52232238784583) (lf 981896874993221676) (lf 52232238784583) (lf 52232238784583)) (node (lf 614443) (lf 1144040757645852756) (lf 614443) (lf 614443))) (node (node (lf 13892722831) (lf 3359091) (lf 990900779202691086) (lf 13892722831)) (node (lf 3959873587) (lf 126450682986501) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 9298077843139431333934) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 1130494775464869902) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 123154362794012) (lf 999920073488187412) (lf 2214797335)) (node (lf 4094124061) (lf 1144040757645852677) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 9371909859828724056118) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007707) (lf 1130504672277626912) (lf 1007707) (lf 1007707))) (node (node (lf 1297089471455625232) (lf 927837189810274350) (lf 8191327234213792120864) (lf 1297089471455625232)) (node (lf 4899528773) (lf 1135020364117164060) (lf 4899528773) (lf 4899528773)) (node (lf 123709890961617) (lf 1008918473160163404) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440925) (lf 1044959920468590648) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760605869320014184452) (lf 3490133) (lf 990882087370522636) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 112155823800325) (lf 120959432949822) (lf 12550758563)) (node (lf 131405666967695) (lf 125351037141036) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023323630321834) (lf 9372081014206750490710) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 82209907429036952849072140) (lf 3359103) (lf 6493974571253223391252) (lf 82209907429036952849072140)) (node (lf 11363716799950563344404) (lf 1026938371710943318) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 47834326425623) (lf 9371909855430677545006) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056403) (lf 1044959917650018318) (lf 2056403) (lf 2056403))) (node (node (lf 12416458905) (lf 100064484048940) (lf 972859988790198294) (lf 12416458905)) (node (lf 12685090993) (lf 126450682658844) (lf 12685090993) (lf 12685090993)) (node (lf 53332690034767) (lf 7600977394952135344186) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523735103) (lf 124805576114212) (lf 8523735103) (lf 8523735103))) (node (node (lf 12013887651) (lf 1135002771930857477) (lf 7305757420083579682852) (lf 12013887651)) (node (lf 15638012101) (lf 1026940568519524380) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304280644) (lf 8486529206778466173004) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375405) (lf 138001997414462) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286731) (lf 3359031) (lf 1022439174492110918) (lf 286731)) (node (lf 88858040197222780681601030) (lf 1008906381015384118) (lf 891803990382592038) (lf 88858040197222780681601030)) (node (lf 14698504331) (lf 1026916379263352876) (lf 14698504331) (lf 14698504331)) (node (lf 9076843046387410583718) (lf 9298140911126400680014) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5033271307) (lf 3318163) (lf 990900779068473356) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 113258623828046) (lf 8191327255104513048646) (lf 91277957943850287122169870)) (node (lf 123709085573325) (lf 1135032458745249836) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449731119) (lf 124807858315334) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 139647037456389) (lf 7231871355800711905300) (lf 14161191059)) (node (lf 1107986125593821334) (lf 1135026961187028997) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076770979996205891734) (lf 8043618185729653817398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 1022408384944848918) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 119855693643820) (lf 990882088712699936) (lf 18143888187405)) (node (lf 55531042086981) (lf 981884780365135900) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699612375) (lf 1135009369000935482) (lf 140202699612375) (lf 140202699612375)) (node (lf 3514795) (lf 1130512369261789222) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3309887) (lf 1130531064717836382) (lf 1597587)) (node (lf 3825541159) (lf 927843783054671877) (lf 846777889176649784) (lf 3825541159)) (node (lf 121510062301325) (lf 927843783054671916) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241449) (lf 1026940568519524436) (lf 15638241449) (lf 15638241449))) (node (node (lf 80999653353768227677749252) (lf 3539303) (lf 747675607630135310) (lf 80999653353768227677749252)) (node (lf 1369121227708629008) (lf 1144027563976278094) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 5839167571) (lf 7527109347266800336942) (lf 5839167571) (lf 5839167571)) (node (lf 15906513073) (lf 1022435872064864268) (lf 15906513073) (lf 15906513073))) (node (node (lf 10256777027746147745798) (lf 113258757996572) (lf 120956211675156) (lf 10256777027746147745798)) (node (lf 94905178115550791936065562) (lf 1035953265466703877) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844703002698) (lf 8265069186607118663734) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16443580633) (lf 1130525562327777302) (lf 16443580633) (lf 16443580633))) (node (node (lf 14966546575) (lf 138547525812268) (lf 936836688792502304) (lf 14966546575)) (node (lf 118210990497987) (lf 963882476215304220) (lf 118210990497987) (lf 118210990497987)) (node (lf 6510338081) (lf 8486529196882861523002) (lf 6510338081) (lf 6510338081)) (node (lf 3277077) (lf 138003474677808) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3490125) (lf 5903651734897633214476) (lf 1171591)) (node (lf 15637881001) (lf 1026922978548154426) (lf 120958896029756) (lf 15637881001)) (node (lf 43435743043599) (lf 1135019264605519916) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056429) (lf 8486484176279750525014) (lf 2056429) (lf 2056429))) (node (node (lf 7600842263877932630150) (lf 3506547) (lf 999920073085534222) (lf 7600842263877932630150)) (node (lf 12282388627) (lf 138547525812308) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623764) (lf 8043708253324154880046) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 679987) (lf 1130506870092955662) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 126450682527749) (lf 7969714098252183502870) (lf 3825410069)) (node (lf 68723570860061) (lf 1144052852743716988) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890977997) (lf 9298140897932261146678) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056411) (lf 1022424878290599968) (lf 2056411) (lf 2056411))) (node (node (lf 1319057) (lf 963865986829303854) (lf 6936723459416915230756) (lf 1319057)) (node (lf 5436416069) (lf 123151745450012) (lf 5436416069) (lf 5436416069)) (node (lf 1013431976714698912) (lf 8043744298613848326220) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178785) (lf 1130512370738184252) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384583) (lf 3424599) (lf 990883186882166796) (lf 1384583)) (node (lf 24741897609229) (lf 981896874993221637) (lf 120959567183934) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 981902372551442476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693613) (lf 8486529214475047567450) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 3473791) (lf 7231844334202947633172) (lf 14026940559)) (node (lf 34638441930791) (lf 1135024762163740677) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511405016791359471638) (lf 9298140893534214635566) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1728691) (lf 1022407285298987028) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 102263641554988) (lf 990906277297782806) (lf 1269787)) (node (lf 103366442483872) (lf 837765192095219740) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825498701903) (lf 8412634134196832010298) (lf 69825498701903) (lf 69825498701903)) (node (lf 140204511772910) (lf 1022425978070679588) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 6778298403) (lf 1144009971790233646) (lf 882795691482005540) (lf 6778298403)) (node (lf 8560262142083443769540) (lf 1026943867054456860) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 107598678076771388835266596) (lf 9372081008709192351820) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522861) (lf 138003205521470) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 138003474939984) (lf 1138821)) (node (lf 127005338443943) (lf 1026920779659116598) (lf 1044926379994890278) (lf 127005338443943)) (node (lf 12249124497688531386436) (lf 837769590141796396) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13282128667113555558440) (lf 8486529207877977800782) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476770955) (lf 3514795) (lf 1044956069225103372) (lf 11476770955)) (node (lf 97318524477583) (lf 981897974504865797) (lf 8191327260602071187536) (lf 97318524477583)) (node (lf 15101206735) (lf 1144052852273938476) (lf 15101206735) (lf 15101206735)) (node (lf 1958063) (lf 1022399588180606988) (lf 1958063) (lf 1958063))) (node (node (lf 12013756563) (lf 95666437472284) (lf 990888684977258516) (lf 12013756563)) (node (lf 1405154423445192728) (lf 1144034161180262490) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332287348821) (lf 9297996782744185028662) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023655) (lf 1130504671606538262) (lf 2023655) (lf 2023655))) (node (node (lf 10478020867438799962132) (lf 123151745122311) (lf 990883188224344096) (lf 10478020867438799962132)) (node (lf 125907840311491) (lf 1135007169977434140) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587355) (lf 8486466146488078221370) (lf 17114587355) (lf 17114587355)) (node (lf 3227913) (lf 1130522264866586662) (lf 3227913) (lf 3227913)))) (node (node (node (lf 106501) (lf 3195205) (lf 990869992742436876) (lf 106501)) (node (lf 3825606697) (lf 102263507550266) (lf 120958627594296) (lf 3825606697)) (node (lf 130306960629901) (lf 1008908577555300396) (lf 130306960629901) (lf 130306960629901)) (node (lf 893027) (lf 1026943867054456916) (lf 893027) (lf 893027))) (node (node (lf 112159649513604) (lf 3359083) (lf 846754799432466446) (lf 112159649513604)) (node (lf 1450159) (lf 119852807913477) (lf 1450159) (lf 1450159)) (node (lf 6107619411) (lf 8043618181331607306286) (lf 6107619411) (lf 6107619411)) (node (lf 1071986469257216176) (lf 1022439170599796748) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12282175639) (lf 117656670355484) (lf 990899680093700116) (lf 12282175639)) (node (lf 103916399583387) (lf 1135032459349426276) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825607806998102042) (lf 981884780365381686) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 135256306680024) (lf 1022420479841370138) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 122056529363094) (lf 139647037456428) (lf 1044923081460006944) (lf 122056529363094)) (node (lf 127007486173379) (lf 1135019264605519900) (lf 127007486173379) (lf 127007486173379)) (node (lf 6510223393) (lf 9371981919621785370682) (lf 6510223393) (lf 6510223393)) (node (lf 3277079) (lf 124806918291512) (lf 3277079) (lf 3277079)))) (node (node (node (lf 139271) (lf 3457359) (lf 6936696424625011425292) (lf 139271)) (node (lf 3959791659) (lf 1035930177937129530) (lf 990900782289698876) (lf 3959791659)) (node (lf 100949364644900102929432590) (lf 981897974504865836) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056431) (lf 8486511197877514797142) (lf 2056431) (lf 2056431))) (node (node (lf 3288473615) (lf 3219847) (lf 675621312126959636) (lf 3288473615)) (node (lf 4094107685) (lf 139647037456468) (lf 4094107685) (lf 4094107685)) (node (lf 1761367) (lf 963865983540953134) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 1022425976594284558) (lf 2007267) (lf 2007267))) (node (node (lf 5973155865) (lf 138547391594524) (lf 6936723451720333836310) (lf 5973155865)) (node (lf 68723570745373) (lf 102258474057756) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232520908) (lf 9298167919530025418806) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139104127525053) (lf 138003474546720) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15100813457) (lf 981880385338818606) (lf 7969741127546529169444) (lf 15100813457)) (node (lf 7047094345) (lf 139646433132572) (lf 7047094345) (lf 7047094345)) (node (lf 843875) (lf 8265123241897275113548) (lf 843875) (lf 843875)) (node (lf 3326241) (lf 1130522266342981692) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384581) (lf 3211609) (lf 846753699920838668) (lf 1384581)) (node (lf 90671650296583557193433100) (lf 1008918475777507404) (lf 999913472794427454) (lf 90671650296583557193433100)) (node (lf 8781650092566125265038) (lf 1135024762163740716) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941733) (lf 9371981937213971415130) (lf 1941733) (lf 1941733))) (node (node (lf 11879587985) (lf 3211649) (lf 8191075026037589147668) (lf 11879587985)) (node (lf 34638307680279) (lf 1144031961552699397) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441748119) (lf 9298167915131978907694) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 1022420479438716948) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627475) (lf 112159246352428) (lf 6125057707475405668378) (lf 12550627475)) (node (lf 12349472928) (lf 963865983540641820) (lf 12349472928) (lf 12349472928)) (node (lf 69825364418639) (lf 927843783457488954) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523849825) (lf 124809335046180) (lf 8523849825) (lf 8523849825))) (node (node (lf 88255274378863047984037892) (lf 837769595309211702) (lf 1044925280483262500) (lf 88255274378863047984037892)) (node (lf 6107553867) (lf 1035953265466703900) (lf 6107553867) (lf 6107553867)) (node (lf 9003074083391570215076) (lf 1026933971449708622) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506479) (lf 1022425980218163268) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 120960775381080) (lf 1138823)) (node (lf 6715398561535624495238) (lf 1135007170581987382) (lf 999920074696146982) (lf 6715398561535624495238)) (node (lf 12249124496039062568972) (lf 963870381587218476) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15638257893) (lf 9371981930616901648462) (lf 15638257893) (lf 15638257893))) (node (node (lf 13624270987) (lf 3457381) (lf 8191020979543525720078) (lf 13624270987)) (node (lf 1071953480082866318) (lf 1008919575289135182) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14027432137) (lf 819750795330633774) (lf 14027432137) (lf 14027432137)) (node (lf 17114718415) (lf 1022408384273760268) (lf 17114718415) (lf 17114718415))) (node (node (lf 5704491029) (lf 102258473926661) (lf 846758097967349780) (lf 5704491029)) (node (lf 12416639129) (lf 1035951066443415557) (lf 12416639129) (lf 12416639129)) (node (lf 15101272279) (lf 7896125297933001785398) (lf 15101272279) (lf 15101272279)) (node (lf 17114783959) (lf 137998776123414) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805797015) (lf 125351036813319) (lf 990893083829141536) (lf 10805797015)) (node (lf 1026930679425286276) (lf 102260219002908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114587343) (lf 8412697184591615311930) (lf 17114587343) (lf 17114587343)) (node (lf 3260685) (lf 1044959919260631078) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3260743) (lf 6936642381429482881036) (lf 1155205)) (node (lf 11879653543) (lf 963872583899070522) (lf 8191237175415384080440) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 1144016568389681196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909387) (lf 1035953265466703956) (lf 909387) (lf 909387))) (node (node (lf 9961448974183116652550) (lf 3506539) (lf 1044913185855356942) (lf 9961448974183116652550)) (node (lf 1466419) (lf 123154228576340) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 9297996778346138517550) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 1022399588314824718) (lf 958563) (lf 958563))) (node (node (lf 14429905047) (lf 119855827861532) (lf 990906277163565076) (lf 14429905047)) (node (lf 9224218816401005428890) (lf 1144039658738401380) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733439131) (lf 8043744286519220420662) (lf 121510733439131) (lf 121510733439131)) (node (lf 134155989614776) (lf 1130525562596212762) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1318945) (lf 837765197128482862) (lf 7969930276531855818784) (lf 1318945)) (node (lf 8486466154191170060422) (lf 981897974504865820) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025212065) (lf 8043708269816829296716) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244315) (lf 1130517868027969592) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598021) (lf 3375445) (lf 8191075021639542636556) (lf 598021)) (node (lf 3959775243) (lf 1144016568860000314) (lf 999920076172542012) (lf 3959775243)) (node (lf 114912858300559) (lf 1144027563506122796) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859755) (lf 9298185951520720978006) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 3441021) (lf 6051225691885624573972) (lf 5435957261)) (node (lf 11363464596172407341076) (lf 1008923970718318597) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 52232775720983) (lf 1144009971320127534) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 1130522263255973902) (lf 2023651) (lf 2023651))) (node (node (lf 14563877015) (lf 139647037456412) (lf 6936804516513626652694) (lf 14563877015)) (node (lf 69823216705591) (lf 117653515894812) (lf 69823216705591) (lf 69823216705591)) (node (lf 138553297944780) (lf 9371972910223507357750) (lf 138553297944780) (lf 138553297944780)) (node (lf 1139548160517701820) (lf 747687706351681572) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11476967587) (lf 1026916381478387758) (lf 828752495550857252) (lf 11476967587)) (node (lf 14564270279) (lf 1035945568885194780) (lf 14564270279) (lf 14564270279)) (node (lf 1859779) (lf 8412724216084984234060) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 138003474776124) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646737) (lf 3359067) (lf 882782497342472204) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 1035940073407561804) (lf 127558113624126) (lf 90673421238057828838834188)) (node (lf 53331750412365) (lf 1035947767908483116) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 9371972933313251541088) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 9060057093) (lf 738671706910261268) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1008926169741606917) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 9371972905825460846638) (lf 119311441649815) (lf 119311441649815)) (node (lf 958549) (lf 1022424877485293588) (lf 958549) (lf 958549))) (node (node (lf 14698373275) (lf 5637505029) (lf 990893083426488346) (lf 14698373275)) (node (lf 13356277955) (lf 1035923578652311580) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862875) (lf 8486430117691059191866) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162371) (lf 1130500274633703462) (lf 3162371) (lf 3162371))) (node (node (lf 125355399856260) (lf 927841587856785462) (lf 792724798043455526) (lf 125355399856260)) (node (lf 13893214411) (lf 1144040757645852700) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118798886) (lf 8265105228598277226574) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260721) (lf 138003474841668) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 1022435875957178438) (lf 155653)) (node (lf 30239724199971) (lf 963870384875814966) (lf 846767993571999782) (lf 30239724199971)) (node (lf 14698537163) (lf 95663149137964) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266394310) (lf 8265123242996786741326) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 3539291) (lf 1044912086343729164) (lf 1138699)) (node (lf 34637904994319) (lf 1144026464464650316) (lf 8191327254005001420868) (lf 34637904994319)) (node (lf 12396644407632502292496) (lf 1135030259721961516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7449927727) (lf 9371981942711529554020) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 125353386082309) (lf 8191093040436098662420) (lf 10134659219)) (node (lf 1107986675685277846) (lf 1026940570868416602) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9076798002144061571270) (lf 7600896327959819272246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 1022439171136667668) (lf 8523800679) (lf 8523800679))) (node (node (lf 15944730714125) (lf 117656670355500) (lf 999920073890840602) (lf 15944730714125)) (node (lf 1613893) (lf 927841584031383580) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 1008908577555513402) (lf 15101321423) (lf 15101321423)) (node (lf 3416479) (lf 137999849865254) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3473723) (lf 124809469722718) (lf 1335435)) (node (lf 1384489) (lf 918836583665713157) (lf 999895880608235568) (lf 1384489)) (node (lf 121509793849485) (lf 1135007169977434156) (lf 121509793849485) (lf 121509793849485)) (node (lf 1908965) (lf 1135024762163740756) (lf 1908965) (lf 1908965))) (node (node (lf 24740957921293) (lf 3424615) (lf 990879888481452046) (lf 24740957921293)) (node (lf 11215841098488869093392) (lf 1135020364721520718) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206673) (lf 8486322024702932336686) (lf 15101206673) (lf 15101206673)) (node (lf 16040730801) (lf 1022424876948422668) (lf 16040730801) (lf 16040730801))) (node (node (lf 10201768068) (lf 112159246352412) (lf 891794094777942036) (lf 10201768068)) (node (lf 94905178124558541550665770) (lf 1135030260460388448) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272217) (lf 927841584434233398) (lf 15101272217) (lf 15101272217)) (node (lf 16577798361) (lf 124809334931478) (lf 16577798361) (lf 16577798361))) (node (node (lf 14966595727) (lf 126452897726508) (lf 8191201133424225517600) (lf 14966595727)) (node (lf 98530627489893313900199942) (lf 1035930175722176540) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690018337) (lf 8486511182484352008250) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293455) (lf 1130512369932877872) (lf 3293455) (lf 3293455)))) (node (node (node (lf 188423) (lf 3391821) (lf 8191020978444014092300) (lf 188423)) (node (lf 15637749925) (lf 1008908580038639674) (lf 891816085010497596) (lf 15637749925)) (node (lf 44535523106831) (lf 1008918473160097836) (lf 44535523106831) (lf 44535523106831)) (node (lf 109412288176133264657432618) (lf 1144052852273938516) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11745222795) (lf 3391859) (lf 8191246159524894654478) (lf 11745222795)) (node (lf 3959840787) (lf 126452763508820) (lf 3959840787) (lf 3959840787)) (node (lf 48933972254741) (lf 9371864819434403758126) (lf 48933972254741) (lf 48933972254741)) (node (lf 974899) (lf 1022413881966198798) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 125351036682245) (lf 1044956069761974292) (lf 3825410071)) (node (lf 8389107771) (lf 1144040758115811430) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 8265123229802647207990) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007675) (lf 1022420480244023328) (lf 1007675) (lf 1007675))) (node (node (lf 10625756950164750401552) (lf 95663149137925) (lf 999920074293493792) (lf 10625756950164750401552)) (node (lf 5436416071) (lf 1144027563506122780) (lf 5436416071) (lf 5436416071)) (node (lf 123709890961569) (lf 1026932871938080844) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473693) (lf 138001326260284) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1106053) (lf 3539285) (lf 8191093036038052151308) (lf 1106053)) (node (lf 12550758539) (lf 112159112200268) (lf 999906875724562494) (lf 12550758539)) (node (lf 122609439695047) (lf 126450682986540) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941613) (lf 8412724223781565628506) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 3383707) (lf 6789122476433113088020) (lf 9731956877)) (node (lf 11363716799950965997588) (lf 1026938371845161046) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 52232641372183) (lf 8265123225404600696878) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 1130531059349127182) (lf 2056371) (lf 2056371))) (node (node (lf 14563942553) (lf 100064618266668) (lf 120956345892886) (lf 14563942553)) (node (lf 12685090977) (lf 138546786959388) (lf 12685090977) (lf 12685090977)) (node (lf 69825498701915) (lf 918836584202731578) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523604031) (lf 137999715647524) (lf 8523604031) (lf 8523604031))) (node (node (lf 8338730055520019054755) (lf 1135002772535476270) (lf 990895283120865316) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 1035947767908483100) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076773038304280612) (lf 9298185946023162839116) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440941) (lf 124808529051710) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 1130525565549002822) (lf 286739)) (node (lf 88859811120682653817520134) (lf 1008906381149601846) (lf 972868784883220518) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 1035923578652311596) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 9371927887421373104206) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812062219) (lf 3375457) (lf 8191291194421656813580) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 963883575726948357) (lf 999920076843630662) (lf 91277957943849737030778894)) (node (lf 14027448525) (lf 1144039658134208556) (lf 14027448525) (lf 14027448525)) (node (lf 1958119) (lf 1022395190134030348) (lf 1958119) (lf 1958119))) (node (node (lf 10403111059) (lf 2953019397) (lf 990883187419037716) (lf 10403111059)) (node (lf 1515577) (lf 1135026961791287386) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 8264979114614571089974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 1130494776001740822) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537319477269) (lf 119855827861548) (lf 8191093047033168429088) (lf 33537319477269)) (node (lf 97926090784102505085681668) (lf 1008906378532012060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070935) (lf 1144016568389894202) (lf 14967070935) (lf 14967070935)) (node (lf 3383707) (lf 1022431475763118118) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3350935) (lf 5903597691702104670220) (lf 1597603)) (node (lf 3288670245) (lf 927843786745823290) (lf 990895284463042616) (lf 3288670245)) (node (lf 130306155323533) (lf 102260219002924) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908937) (lf 1035947767908483156) (lf 1908937) (lf 1908937))) (node (node (lf 81000833945388945089052676) (lf 3228009) (lf 990883187016384526) (lf 81000833945388945089052676)) (node (lf 11879702697) (lf 1144027564110495822) (lf 11879702697) (lf 11879702697)) (node (lf 6107603027) (lf 7600896323561772761134) (lf 6107603027) (lf 6107603027)) (node (lf 15638077617) (lf 120955675107340) (lf 15638077617) (lf 15638077617))) (node (node (lf 84023517546404981246148614) (lf 5637373957) (lf 999880487445446676) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 1035953267547095140) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696389844703002650) (lf 8412643139197063512118) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16443580601) (lf 1044959918186889238) (lf 16443580601) (lf 16443580601))) (node (node (lf 14966513807) (lf 139646432804869) (lf 972865486348337184) (lf 14966513807)) (node (lf 118211393167559) (lf 1008918473160097820) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510288977) (lf 9298185936127558189114) (lf 6510288977) (lf 6510288977)) (node (lf 3162391) (lf 1130525564072607792) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3359055) (lf 6936669403027247153164) (lf 1237127)) (node (lf 8560118009301034123428) (lf 1026922976333217799) (lf 999902477678002236) (lf 8560118009301034123428)) (node (lf 52232104501263) (lf 1144026463994478636) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941707) (lf 9298140915524447191126) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 3252619) (lf 5903633724897170210836) (lf 1187857)) (node (lf 12550824099) (lf 139646433132549) (lf 12550824099) (lf 12550824099)) (node (lf 102762974708232082422267924) (lf 8265069182209072152622) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 111830139851395718072385586) (lf 124804099719182) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 126452763508764) (lf 990879889018322966) (lf 5972893717)) (node (lf 4094009373) (lf 1144052852877934716) (lf 4094009373) (lf 4094009373)) (node (lf 139103322218715) (lf 9371927874227233570870) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056379) (lf 1022431475360464928) (lf 2056379) (lf 2056379))) (node (node (lf 15100813457) (lf 981880382318559237) (lf 747687702258040868) (lf 15100813457)) (node (lf 5973286981) (lf 125351037141020) (lf 5973286981) (lf 5973286981)) (node (lf 1013431976446263456) (lf 8265105227498765598796) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211553) (lf 1022431477239513148) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646727) (lf 3473751) (lf 990888684440387596) (lf 1646727)) (node (lf 26941055082509) (lf 981896877879017548) (lf 999907975236206654) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 1008923970718318636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501005) (lf 9298185953719744233562) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715085) (lf 3506559) (lf 7674566191972782178324) (lf 10805715085)) (node (lf 34638441930775) (lf 1135024762768031830) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 9371927869829187059758) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9224480056518695862450) (lf 1022408384810631188) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738724379) (lf 112155286667269) (lf 999920073622405142) (lf 50031738724379)) (node (lf 12617973936) (lf 918829986595848220) (lf 12617973936) (lf 12617973936)) (node (lf 52232909938767) (lf 8486421110491804434490) (lf 52232909938767) (lf 52232909938767)) (node (lf 140204511772894) (lf 1130512369127571492) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 55528357437477) (lf 1144009971924451374) (lf 936838887815757860) (lf 55528357437477)) (node (lf 1663051) (lf 1035951066443415580) (lf 1663051) (lf 1663051)) (node (lf 9003074085041039229124) (lf 963883575726997582) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359023) (lf 16846127166) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1022439175163199568) (lf 1204357)) (node (lf 100617059360931) (lf 1035927976698888197) (lf 8191237165519779430438) (lf 100617059360931)) (node (lf 12248998395249496195084) (lf 918834384642424876) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1621353597059530792) (lf 9298185947122674466894) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 13624254603) (lf 3375461) (lf 6051198666989325418510) (lf 13624254603)) (node (lf 792729753094504590) (lf 981897977390645326) (lf 999920077514719312) (lf 792729753094504590)) (node (lf 123709085573265) (lf 6863008546213539004462) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718439) (lf 1022401787203895308) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 95666571690012) (lf 828743699457835028) (lf 14161240211)) (node (lf 12416639129) (lf 1026943867054456837) (lf 12416639129) (lf 12416639129)) (node (lf 12691792317210438467608) (lf 9371783759039157452854) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023639) (lf 1022420479572934678) (lf 2023639) (lf 2023639))) (node (node (lf 10478020867438799962124) (lf 123154362794028) (lf 7674638256163890004000) (lf 10478020867438799962124)) (node (lf 125907840344261) (lf 1144014369366392860) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202699579599) (lf 9298122885732774887482) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260681) (lf 124809335062566) (lf 3260681) (lf 3260681)))) (node (node (node (lf 172037) (lf 3342661) (lf 5682263784414951669772) (lf 172037)) (node (lf 7046832169) (lf 102263641767994) (lf 999900278654746680) (lf 7046832169)) (node (lf 8707854109071898132676) (lf 1026922976333217836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 1035951066443415636) (lf 893003) (lf 893003))) (node (node (lf 112159850864772) (lf 3391851) (lf 990895281644470286) (lf 112159850864772)) (node (lf 11879702673) (lf 119855693643860) (lf 11879702673) (lf 11879702673)) (node (lf 6107586579) (lf 8264979110216524578862) (lf 6107586579) (lf 6107586579)) (node (lf 130857723101360) (lf 1130525561656688652) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14429659287) (lf 117656804573212) (lf 8560172037099036901396) (lf 14429659287)) (node (lf 1126003273486450858) (lf 1135032459483644004) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 122610379350227) (lf 1008906378532257846) (lf 122610379350227) (lf 122610379350227)) (node (lf 135256306679992) (lf 137999044558874) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 122056529363086) (lf 819750793317302277) (lf 990899680899006496) (lf 122056529363086)) (node (lf 127008023109831) (lf 1144026463994478620) (lf 127008023109831) (lf 127008023109831)) (node (lf 12986944728738332016672) (lf 9372080998813587701818) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293463) (lf 138001057824824) (lf 3293463) (lf 3293463)))) (node (node (node (lf 139269) (lf 3490127) (lf 720652910354235404) (lf 139269)) (node (lf 3154468899) (lf 1135009369000722437) (lf 7969930291925018607676) (lf 3154468899)) (node (lf 100949364644899552838074382) (lf 1008919572671741996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958091) (lf 9298167937122211463254) (lf 1958091) (lf 1958091))) (node (node (lf 5435957263) (lf 3375485) (lf 7969669061156398088212) (lf 5435957263)) (node (lf 4094107669) (lf 981902372551442437) (lf 4094107669) (lf 4094107669)) (node (lf 52232775721043) (lf 981880382318870574) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007251) (lf 1130512367651176462) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 138547525812252) (lf 7231871356900223533078) (lf 10268893333)) (node (lf 16980091067) (lf 112155286667292) (lf 16980091067) (lf 16980091067)) (node (lf 123160135155916) (lf 9371954895824997842998) (lf 123160135155916) (lf 123160135155916)) (node (lf 1139548161054703836) (lf 1022439171941974048) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2617548835) (lf 1008901982968873006) (lf 8191102056431446442020) (lf 2617548835)) (node (lf 7047159881) (lf 981902372551442460) (lf 7047159881) (lf 7047159881)) (node (lf 811043) (lf 8412697194487219961932) (lf 811043) (lf 811043)) (node (lf 3522851) (lf 120958896332860) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1646725) (lf 3227993) (lf 7969840193544191967244) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 1026932871938015237) (lf 120960775290942) (lf 90673421238059478307651620)) (node (lf 8781650092016033906830) (lf 1144031961552699436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072813) (lf 9372081016405773746266) (lf 2072813) (lf 2072813))) (node (node (lf 14027071633) (lf 3244417) (lf 6125057704176870785044) (lf 14027071633)) (node (lf 30239992635415) (lf 1144031962022789206) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 9371954891426951331886) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024117) (lf 1130506870495608852) (lf 1024117) (lf 1024117))) (node (node (lf 14698111123) (lf 113254932512773) (lf 738675005445144602) (lf 14698111123)) (node (lf 103366442483872) (lf 981880382318559260) (lf 103366442483872) (lf 103366442483872)) (node (lf 12913153249393756520526) (lf 7896134307331279798330) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 211114689265760) (lf 138003474579492) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 92370051022980) (lf 918834388467810358) (lf 990899681167441956) (lf 92370051022980)) (node (lf 6107521091) (lf 1135032458745249820) (lf 6107521091) (lf 6107521091)) (node (lf 1892455) (lf 1135020364117213262) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 1022431477776384068) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3309881) (lf 124809335472216) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1135007170716205110) (lf 846773491130138672) (lf 8486285992611741450374)) (node (lf 12249124497688531337228) (lf 981884780365135916) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1908967) (lf 9372081009808703979598) (lf 1908967) (lf 1908967))) (node (node (lf 11476885643) (lf 3506533) (lf 990874390923231246) (lf 11476885643)) (node (lf 1071953480082833550) (lf 1026933971449659397) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15101206733) (lf 7896026214343152943150) (lf 15101206733) (lf 15101206733)) (node (lf 17114718383) (lf 1022413881831981068) (lf 17114718383) (lf 17114718383))) (node (node (lf 83418980732527781374738436) (lf 102263507337244) (lf 7969840197942238478356) (lf 83418980732527781374738436)) (node (lf 1515689) (lf 1035951068523839584) (lf 1515689) (lf 1515689)) (node (lf 123709622509721) (lf 8043699250522946633782) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783927) (lf 1022424877619511318) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805797007) (lf 125353386082348) (lf 846764695037116448) (lf 10805797007)) (node (lf 1026932878448541828) (lf 963872580610506780) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9371954918371161194702) (lf 8486484160886587736122) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326221) (lf 1130506872374657072) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1220741) (lf 3293511) (lf 666609714825691148) (lf 1220741)) (node (lf 12416524455) (lf 981886979388424197) (lf 8191327247407931654200) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 927853678659469356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909355) (lf 1135032458745249876) (lf 909355) (lf 909355))) (node (node (lf 9961593089371192508422) (lf 3539307) (lf 7305793436785970806798) (lf 9961593089371192508422)) (node (lf 450611) (lf 123154362794068) (lf 450611) (lf 450611)) (node (lf 14698569923) (lf 9371783754641110941742) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 1130485979371716622) (lf 958547) (lf 958547))) (node (node (lf 7896026202252887867526) (lf 123151744991237) (lf 8191291198819703324692) (lf 7896026202252887867526)) (node (lf 1126002723126591642) (lf 1135033558256893957) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245066907) (lf 8265105215404137693238) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056315) (lf 1022407286104293408) (lf 2056315) (lf 2056315))) (node (node (lf 53328528777233) (lf 837765197262700590) (lf 990906277968871456) (lf 53328528777233)) (node (lf 8486466157489772093574) (lf 1008919572671741980) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123710025179345) (lf 8412643151291691417676) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277083) (lf 124809335210040) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335889) (lf 3391829) (lf 6125057699778824273932) (lf 335889)) (node (lf 11745452195) (lf 1144016568994218042) (lf 1044956072446328892) (lf 11745452195)) (node (lf 122609573945543) (lf 117653516222508) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056395) (lf 9371972927815693402198) (lf 2056395) (lf 2056395))) (node (node (lf 3288604689) (lf 3473789) (lf 6936669407425293664276) (lf 3288604689)) (node (lf 11363716799950966112292) (lf 1008923973201428566) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 48934106488855) (lf 8043744282121173909550) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 138003474399246) (lf 2023635) (lf 2023635))) (node (node (lf 10805780629) (lf 95666437472300) (lf 990893083158052886) (lf 10805780629)) (node (lf 69823216705583) (lf 119852807585820) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553499295948) (lf 9298194941127789690934) (lf 138553499295948) (lf 138553499295948)) (node (lf 9335178535360133824700) (lf 1022418281489170468) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013838499) (lf 1026916381612605486) (lf 990893084097576996) (lf 12013838499)) (node (lf 15638012103) (lf 1135024762163740700) (lf 15638012103) (lf 15638012103)) (node (lf 1859747) (lf 8486511192379956658252) (lf 1859747) (lf 1859747)) (node (lf 3227943) (lf 1130525564877914172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384601) (lf 3391835) (lf 891789696731430924) (lf 1384601)) (node (lf 90673421238059478307602444) (lf 1135019264605519877) (lf 1044957166320730174) (lf 90673421238059478307602444)) (node (lf 44535523155985) (lf 1135026961187029036) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980484301) (lf 9298194964217533874272) (lf 16980484301) (lf 16980484301))) (node (node (lf 1543675923) (lf 8925839367) (lf 7231862348601457147924) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 1008926172224684122) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 9298194936729743179822) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072821) (lf 1130511268542185492) (lf 2072821) (lf 2072821))) (node (node (lf 981886983751221386) (lf 8926167084) (lf 990895282449776666) (lf 981886983751221386)) (node (lf 14161584323) (lf 1135002771930857500) (lf 14161584323) (lf 14161584323)) (node (lf 15101321435) (lf 9298086856935755857978) (lf 15101321435) (lf 15101321435)) (node (lf 3227907) (lf 1022418281623388198) (lf 3227907) (lf 3227907))) (node (node (lf 125355601207428) (lf 100061195714565) (lf 990888686185218086) (lf 125355601207428)) (node (lf 13758980291) (lf 1144052852273938460) (lf 13758980291) (lf 13758980291)) (node (lf 108202919607636519910162470) (lf 8412679181188222074958) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3309873) (lf 1022439174357893188) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3506485) (lf 124809335324742) (lf 548869)) (node (lf 56628003266595) (lf 981884780365135877) (lf 990895283255083046) (lf 56628003266595)) (node (lf 13893197963) (lf 981880382318559276) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266394278) (lf 8412697195586731589710) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 3162463) (lf 7305793435686459179020) (lf 1006739467)) (node (lf 34637770711055) (lf 1144026464598868044) (lf 999920076709412932) (lf 34637770711055)) (node (lf 12396644407632502259728) (lf 1144037459110920236) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523735119) (lf 9372081021903331885156) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403094675) (lf 126452897726469) (lf 8560027921910960783380) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 1035947767908483077) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 837769591886659638) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 1044959918052671508) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537051025429) (lf 117656804573228) (lf 6125057710773940551712) (lf 33537051025429)) (node (lf 55530505183301) (lf 100061195714588) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114603743) (lf 1026922976333430842) (lf 17114603743) (lf 17114603743)) (node (lf 3449251) (lf 1022424878693253158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3506491) (lf 138003609256030) (lf 1597579)) (node (lf 2751782949) (lf 918836587491065914) (lf 1044931877553029168) (lf 2751782949)) (node (lf 121510062301381) (lf 1144014369366392876) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 1144031961552699476) (lf 15638241481) (lf 15638241481))) (node (node (lf 42333143965709) (lf 3457383) (lf 6125057700878335901710) (lf 42333143965709)) (node (lf 11215841098488869093392) (lf 1135020364855738446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8265082710607389065360) (lf 9297978763947629002798) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 15906709713) (lf 1022425976460066828) (lf 15906709713) (lf 15906709713))) (node (node (lf 1237015) (lf 113254932381701) (lf 936830091722735636) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1144037459580928096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008925627905540248) (lf 7896134305132256542774) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577798329) (lf 138003474464790) (lf 16577798329) (lf 16577798329))) (node (node (lf 10403111055) (lf 138546786959365) (lf 882793492458749984) (lf 10403111055)) (node (lf 98531217785703672605851654) (lf 1135009369000722460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338129) (lf 9298167921729048674362) (lf 6510338129) (lf 6510338129)) (node (lf 3522833) (lf 1022435874480783408) (lf 3522833) (lf 3522833)))) (node (node (node (lf 319495) (lf 3440973) (lf 6051207673089068548108) (lf 319495)) (node (lf 12416589993) (lf 1008908580172857402) (lf 936852081955291196) (lf 12416589993)) (node (lf 52232238784527) (lf 1026932871938015276) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958125) (lf 8265123247394833252438) (lf 1958125) (lf 1958125))) (node (node (lf 13892706443) (lf 3424627) (lf 990906276760911886) (lf 13892706443)) (node (lf 12550856883) (lf 138546787287045) (lf 12550856883) (lf 12550856883)) (node (lf 12544308436063486623812) (lf 927837186387722286) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 811091) (lf 1022418280012775438) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 125353251864604) (lf 990876590483390486) (lf 5972893719)) (node (lf 33539064438813) (lf 1144040758250029158) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224362949183415074970) (lf 8412697182392592056374) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072827) (lf 124805307678752) (lf 2072827) (lf 2072827))) (node (node (lf 1319065) (lf 95666437783598) (lf 1044956070567280672) (lf 1319065)) (node (lf 5973286983) (lf 117653516222492) (lf 5973286983) (lf 5973286983)) (node (lf 123709622460577) (lf 1135019264605585484) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490077) (lf 1022424880169648188) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1187975) (lf 3359063) (lf 747674508118507532) (lf 1187975)) (node (lf 837765199679471754) (lf 963882476215304197) (lf 1044942872669356094) (lf 837765199679471754)) (node (lf 113813078204559) (lf 138546787287084) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501029) (lf 9298167939321234718810) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 3408255) (lf 6936696429023057936404) (lf 10805715087)) (node (lf 1499191) (lf 1035945568885194757) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 8412697177994545545262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 1022401787740766228) (lf 1859795) (lf 1859795))) (node (node (lf 14564139161) (lf 102258474057733) (lf 999881586957074454) (lf 14564139161)) (node (lf 12685025441) (lf 139646432804892) (lf 12685025441) (lf 12685025441)) (node (lf 53332690001999) (lf 8043699252721969889338) (lf 53332690001999) (lf 53332690001999)) (node (lf 115457101795695841518534718) (lf 1022424878559035428) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 1135002772669693998) (lf 8191201135623248773156) (lf 1351717)) (node (lf 15638077641) (lf 1135026961187029020) (lf 15638077641) (lf 15638077641)) (node (lf 107598382910851810972958756) (lf 9371972922318135263308) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3457325) (lf 138002668585022) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 1022435876628267088) (lf 548883)) (node (lf 88859811120685952419553286) (lf 1026920777309929477) (lf 120957419634726) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 1135002771930857516) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 9298167932724164952142) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3473761) (lf 990910674673270796) (lf 9597722763)) (node (lf 97318524510375) (lf 963883578881130574) (lf 8560289158177139441734) (lf 97318524510375)) (node (lf 123709085573321) (lf 1135033558256893996) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089199) (lf 666609717308719116) (lf 2089199) (lf 2089199))) (node (node (lf 12013723795) (lf 8925839388) (lf 8560036929110215540756) (lf 12013723795)) (node (lf 3825655849) (lf 1135026961925505114) (lf 3825655849) (lf 3825655849)) (node (lf 9076798001593970114710) (lf 8412553067204515938358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 1130500273559961622) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477261) (lf 123151745122309) (lf 747685503234785312) (lf 33537319477261)) (node (lf 97926681115941660810297348) (lf 1026920777309929500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699612367) (lf 8043744288718243676218) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178761) (lf 1130517866820010022) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 6493893502061884063756) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 927843786880041018) (lf 882806686598283320) (lf 3825541157)) (node (lf 121509793800333) (lf 963872580610506796) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908905) (lf 1135026961187029076) (lf 1908905) (lf 1908905))) (node (node (lf 79174300680324) (lf 3309929) (lf 7674638246268285353998) (lf 79174300680324)) (node (lf 11879702697) (lf 117653516222469) (lf 11879702697) (lf 11879702697)) (node (lf 5704933443) (lf 837765193840148526) (lf 5704933443) (lf 5704933443)) (node (lf 130857723298000) (lf 124809334849548) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10256777044238889312262) (lf 8926167068) (lf 1044916484390240276) (lf 10256777044238889312262)) (node (lf 103916399648939) (lf 1035953267681312868) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696389844702937114) (lf 9298086854736732602422) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16443449529) (lf 1022405086678351898) (lf 16443449529) (lf 16443449529))) (node (node (lf 87971266216078) (lf 139646903238700) (lf 120957016981536) (lf 87971266216078)) (node (lf 127008023060679) (lf 1026932871938015260) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332287299617) (lf 9371972912422530613306) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211543) (lf 1022420481854636088) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3408207) (lf 990876589812301836) (lf 1368199)) (node (lf 1400875) (lf 1026922978682372154) (lf 1044938474622795836) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 113255335444524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941675) (lf 9371927891819419615318) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 3449251) (lf 6051207677487115059220) (lf 1140973581)) (node (lf 12550824083) (lf 139646903238740) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 9298086850338686091310) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023669) (lf 137998239252494) (lf 2023669) (lf 2023669))) (node (node (lf 3825475609) (lf 126452897726492) (lf 6125057705276382412822) (lf 3825475609)) (node (lf 8389107757) (lf 95660598984732) (lf 8389107757) (lf 8389107757)) (node (lf 139103053766861) (lf 8412724203990356328502) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072701) (lf 1022435873407041568) (lf 2072701) (lf 2072701))) (node (node (lf 1843361) (lf 981880385204600878) (lf 7231871364596804927524) (lf 1843361)) (node (lf 7047028805) (lf 126450682986524) (lf 7047028805) (lf 7047028805)) (node (lf 1013430876934635680) (lf 9298122895628379537484) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244321) (lf 1130517868296405052) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187973) (lf 3490135) (lf 828739301411323916) (lf 1187973)) (node (lf 33538124849165) (lf 1008918473160097797) (lf 972891874627551294) (lf 33538124849165)) (node (lf 8781587041621250719886) (lf 1026938369496236076) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389500973) (lf 9371972930014716657754) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456909) (lf 3539327) (lf 7969714097152671875092) (lf 11879456909)) (node (lf 31339772698647) (lf 1135024762163740679) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110882003) (lf 8412724199592309817390) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007157) (lf 1022418280415428628) (lf 2007157) (lf 2007157))) (node (node (lf 50031738707987) (lf 112159112134700) (lf 6936696432321592819738) (lf 50031738707987)) (node (lf 12617973920) (lf 927837185984806940) (lf 12617973920) (lf 12617973920)) (node (lf 69825364451415) (lf 9298077849736501100602) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204511707358) (lf 1022431475628900388) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 6778331173) (lf 837769590141796357) (lf 120957285416996) (lf 6778331173)) (node (lf 5302231115) (lf 1135030259721961500) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041039229092) (lf 981897974504915022) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408175) (lf 138003608223806) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 1130525566220091472) (lf 1335429)) (node (lf 127005875298467) (lf 1035927978913873974) (lf 8560181054193896308774) (lf 127005875298467)) (node (lf 100344827885064449117683724) (lf 927841584031383596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621353596925313064) (lf 9371972923417646891086) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10403045515) (lf 3391845) (lf 666610814337318926) (lf 10403045515)) (node (lf 1071953480082866342) (lf 981897977524863054) (lf 999920078051590232) (lf 1071953480082866342)) (node (lf 14027448465) (lf 7527091332868290822190) (lf 14027448465) (lf 14027448465)) (node (lf 16040911055) (lf 1022405085738827788) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 100064484048924) (lf 990893083023835156) (lf 7748434236364146507923)) (node (lf 1515703) (lf 1026943869269082208) (lf 1515703) (lf 1515703)) (node (lf 12691792317210304249880) (lf 7600977392753112088630) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2023607) (lf 1130506870629826582) (lf 2023607) (lf 2023607))) (node (node (lf 10478020865789331144716) (lf 125351036813317) (lf 990888685782564896) (lf 10478020865789331144716)) (node (lf 918844288368394372) (lf 918836583665713180) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14967038159) (lf 9371909862027747311674) (lf 14967038159) (lf 14967038159)) (node (lf 3293449) (lf 138003474595878) (lf 3293449) (lf 3293449)))) (node (node (node (lf 303109) (lf 3162439) (lf 5903624713299868942348) (lf 303109)) (node (lf 7046897705) (lf 963872580610506757) (lf 1044936275599540280) (lf 7046897705)) (node (lf 8117504253868195217548) (lf 1035930175722176556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 1135030259721961556) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 3441003) (lf 120955809021966) (lf 1171471)) (node (lf 1450153) (lf 119852807913479) (lf 1450153) (lf 1450153)) (node (lf 14698602707) (lf 8412553062806469427246) (lf 14698602707) (lf 14698602707)) (node (lf 130857454665904) (lf 1044959917515800588) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 12282159251) (lf 119852807454725) (lf 990900779605344276) (lf 12282159251)) (node (lf 1126003273486450842) (lf 1144039658134208517) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122610379350219) (lf 1135007169977679926) (lf 122610379350219) (lf 122610379350219)) (node (lf 135256306548920) (lf 1022424877887946778) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 122056529330318) (lf 819750798618968110) (lf 990900780410650656) (lf 122056529330318)) (node (lf 7896134315035445444742) (lf 113255335444508) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025212121) (lf 927853679062138956) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326231) (lf 1022424879901212728) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204805) (lf 3244369) (lf 7674566187574735667212) (lf 204805)) (node (lf 3959808043) (lf 1135009369605242938) (lf 8191291220809935880252) (lf 3959808043)) (node (lf 114912858300615) (lf 1026933971449659436) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958059) (lf 9371954913417183887446) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 3391869) (lf 990874391325884436) (lf 2214731789)) (node (lf 3825508373) (lf 981902375437156438) (lf 3825508373) (lf 3825508373)) (node (lf 48934106587159) (lf 1008901980485746734) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007219) (lf 1022431474152505358) (lf 2007219) (lf 2007219))) (node (node (lf 10805780631) (lf 139646903238684) (lf 990883187553255446) (lf 10805780631)) (node (lf 16912982202) (lf 113254932512796) (lf 16912982202) (lf 16912982202)) (node (lf 138553499295962) (lf 8486529194683838267446) (lf 138553499295962) (lf 138553499295962)) (node (lf 1139548161054703804) (lf 1130525562998865952) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 87650737709102135901454371) (lf 1008901980485435399) (lf 792723698531827748) (lf 87650737709102135901454371)) (node (lf 13490512069) (lf 1008923970718318620) (lf 13490512069) (lf 13490512069)) (node (lf 1876195) (lf 9298140910026889052236) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 124809335242812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253521) (lf 3277145) (lf 990895281510252556) (lf 1253521)) (node (lf 90673421184014633310388236) (lf 1026932874152804428) (lf 999917870841004094) (lf 90673421184014633310388236)) (node (lf 1712209) (lf 1008926169741606956) (lf 1712209) (lf 1712209)) (node (lf 1941709) (lf 8486529217773582450784) (lf 1941709) (lf 1941709))) (node (node (lf 14027202705) (lf 3277185) (lf 6789140490831622602772) (lf 14027202705)) (node (lf 34638307581975) (lf 1144031961552699399) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653084887) (lf 8486529190285791756334) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564565) (lf 81370504740884) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627467) (lf 113258623778860) (lf 990883187821690906) (lf 12550627467)) (node (lf 4765294659) (lf 1008901980485435420) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195735) (lf 8043708259921224646714) (lf 123710025195735) (lf 123710025195735)) (node (lf 25770836092) (lf 1130525563267301412) (lf 25770836092) (lf 25770836092))) (node (node (lf 1026913085091496068) (lf 927841584031383557) (lf 990906278237306916) (lf 1026913085091496068)) (node (lf 6107521035) (lf 1144039658134208540) (lf 6107521035) (lf 6107521035)) (node (lf 57731273252903) (lf 1144027563506171982) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 1022435875822960708) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 138003475005528) (lf 1335431)) (node (lf 8486322021408760414342) (lf 1144014369836744758) (lf 990895283926171696) (lf 8486322021408760414342)) (node (lf 121510062301387) (lf 1008906378532012076) (lf 121510062301387) (lf 121510062301387)) (node (lf 15638257865) (lf 981902372551442516) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 3539301) (lf 990876589946519566) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 1026933973664432206) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085556881) (lf 8043600166933097791534) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040714415) (lf 1022418279878557708) (lf 16040714415) (lf 16040714415))) (node (node (lf 83572884127876) (lf 102263641554972) (lf 990895282047123476) (lf 83572884127876)) (node (lf 1515673) (lf 1035951068658057312) (lf 1515673) (lf 1515673)) (node (lf 14564384969) (lf 8265060179407863906358) (lf 14564384969) (lf 14564384969)) (node (lf 16577781975) (lf 1022425977131155478) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966595739) (lf 126450682658821) (lf 7674692299359418548256) (lf 14966595739)) (node (lf 1026932878649892996) (lf 981886979388424220) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1843297) (lf 9298140900131284402234) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 124806381420592) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1351813) (lf 3342663) (lf 7231790286609372577804) (lf 1351813)) (node (lf 15637749927) (lf 981886982274367546) (lf 999920075904106552) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 112155823800364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811083) (lf 1144039658134208596) (lf 811083) (lf 811083))) (node (node (lf 9961593105863934074886) (lf 3285391) (lf 7674728318260832927758) (lf 9961593105863934074886)) (node (lf 483379) (lf 125351037140997) (lf 483379) (lf 483379)) (node (lf 14698569875) (lf 8043699246124900122670) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 1022407284896333838) (lf 958515) (lf 958515))) (node (node (lf 1253401) (lf 123154228576284) (lf 990910675210141716) (lf 1253401)) (node (lf 1548349) (lf 1135033558861054054) (lf 1548349) (lf 1548349)) (node (lf 122610245001371) (lf 8486466144289054965814) (lf 122610245001371) (lf 122610245001371)) (node (lf 1024123) (lf 1022408385615937568) (lf 1024123) (lf 1024123))) (node (node (lf 1297054836503805968) (lf 918829990421299246) (lf 8191291205416773091360) (lf 1297054836503805968)) (node (lf 8486466157489704943750) (lf 1026933971449659420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025179297) (lf 9298086866831360507980) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375389) (lf 138003474743352) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598033) (lf 3424597) (lf 6936714439023520940044) (lf 598033)) (node (lf 12550791339) (lf 927853678659469317) (lf 891820483057057854) (lf 12550791339)) (node (lf 114912858267791) (lf 119852807913516) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056363) (lf 9298194958719975735382) (lf 2056363) (lf 2056363))) (node (node (lf 5436088337) (lf 3506557) (lf 990876590349172756) (lf 5436088337)) (node (lf 11363716799950966112276) (lf 1008923973335646294) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 52232641470535) (lf 8265105211006091182126) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023603) (lf 1022439170734014478) (lf 2023603) (lf 2023603))) (node (node (lf 12416393365) (lf 95666571690028) (lf 846759197478977558) (lf 12416393365)) (node (lf 69823216672815) (lf 123151745122332) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 9371981917422762115126) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 1022420480512458788) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 1035923578652311557) (lf 846766894060372004) (lf 11476983971)) (node (lf 14027399365) (lf 1144031961552699420) (lf 14027399365) (lf 14027399365)) (node (lf 1876069) (lf 9298167931624653324364) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 1130531062436134972) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646745) (lf 3440987) (lf 972854491232059404) (lf 1646745)) (node (lf 1433647) (lf 1135019265209892940) (lf 7674737355146901635140) (lf 1433647)) (node (lf 53331750412305) (lf 1144034160575987756) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 9371981940512506298464) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 113258757996549) (lf 7305649324896429572116) (lf 1812111379)) (node (lf 101717107859607) (lf 1008926172358901850) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631495) (lf 9371981913024715604014) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007269) (lf 1130512368053829652) (lf 2007269) (lf 2007269))) (node (node (lf 18143888236565) (lf 5637505031) (lf 120956614328346) (lf 18143888236565)) (node (lf 13624729795) (lf 1144009971319816220) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162959) (lf 9371873833230728282170) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260675) (lf 1022420480646676518) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 100064484294710) (lf 6936804525309719674918) (lf 1368103)) (node (lf 14698520779) (lf 819750793317302316) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563297027211302) (lf 8486466157483194499150) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375413) (lf 1130525565414785092) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155659) (lf 3522869) (lf 138003474858054) (lf 155659)) (node (lf 56628540203047) (lf 981884783385329718) (lf 882796790993633318) (lf 56628540203047)) (node (lf 14698504387) (lf 1008901980485435436) (lf 14698504387) (lf 14698504387)) (node (lf 8781695141208057757862) (lf 8486484171881704013902) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812045835) (lf 3277151) (lf 990899679556829196) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 113255335444485) (lf 990906280519008326) (lf 91277957943850287122169894)) (node (lf 12396644407632368042000) (lf 1035953265466703916) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523735087) (lf 9372081023002843512934) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 138547525812229) (lf 747678906165018644) (lf 12013707411)) (node (lf 1107986675685179542) (lf 1035947770123173978) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076798002144061571222) (lf 7896044233139708969014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 1130491477466808342) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537051025421) (lf 119852807585797) (lf 738678303980027936) (lf 33537051025421)) (node (lf 55531042054213) (lf 963870381587218460) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245099727) (lf 1035930175722389562) (lf 122610245099727) (lf 122610245099727)) (node (lf 3482023) (lf 1022425978204897318) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3522875) (lf 127558584336488) (lf 1335443)) (node (lf 3288670247) (lf 918836587625283642) (lf 999920075367235632) (lf 3288670247)) (node (lf 114912724033677) (lf 918836583665713196) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 1008926169741606996) (lf 15638241481) (lf 15638241481))) (node (node (lf 42334217805837) (lf 3506535) (lf 738668408375377934) (lf 42334217805837)) (node (lf 1369121227842846736) (lf 1144027563506122757) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1728595) (lf 9371765740242601426990) (lf 1728595) (lf 1728595)) (node (lf 15906709681) (lf 1022431474018287628) (lf 15906709681) (lf 15906709681))) (node (node (lf 10256632912558071889926) (lf 113258623778844) (lf 972858889278570516) (lf 10256632912558071889926)) (node (lf 94905178124558541550600218) (lf 1144037459715145824) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 8043708257722201391158) (lf 1794139) (lf 1794139)) (node (lf 16577667257) (lf 1022439171270885398) (lf 16577667257) (lf 16577667257))) (node (node (lf 14966546583) (lf 138547391594540) (lf 891800691847708704) (lf 14966546583)) (node (lf 98531217821732469624815622) (lf 1144016568389681180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332689952801) (lf 9371954898024021098554) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 124809335144496) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3457357) (lf 990874390789013516) (lf 581639)) (node (lf 15637815465) (lf 1026922976333217797) (lf 972880879511126076) (lf 15637815465)) (node (lf 52232104534087) (lf 1035940071326973996) (lf 52232104534087) (lf 52232104534087)) (node (lf 1941731) (lf 8412697199984778100822) (lf 1941731) (lf 1941731))) (node (node (lf 13892968591) (lf 3473779) (lf 8191327224318187470862) (lf 13892968591)) (node (lf 12282388643) (lf 138547391594580) (lf 12282388643) (lf 12282388643)) (node (lf 12544182333624451366932) (lf 7896134300734210031662) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 811059) (lf 1130504671069667342) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 125353386082332) (lf 6789122477532624715798) (lf 2214797333)) (node (lf 68723570860077) (lf 1144052852273938437) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956382669815962) (lf 8486484158687564480566) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089211) (lf 137999447212064) (lf 2089211) (lf 2089211))) (node (node (lf 15100813465) (lf 963865983540641797) (lf 6789149506826970382372) (lf 15100813465)) (node (lf 7047028807) (lf 119852807913500) (lf 7047028807) (lf 7047028807)) (node (lf 1013431976714764448) (lf 1144026463994544204) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522845) (lf 1130511271226540092) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1253511) (lf 3408215) (lf 7231871351402665394188) (lf 1253511)) (node (lf 26941055131661) (lf 963882479369502796) (lf 972886377069330494) (lf 26941055131661)) (node (lf 122609439662223) (lf 139646433132588) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693645) (lf 9371954915616207143002) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 3441023) (lf 720657308400746516) (lf 11879456911)) (node (lf 31339772796967) (lf 1035945570965700694) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 8486484154289517969454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 1022405086275698708) (lf 1859763) (lf 1859763))) (node (node (lf 7969822190145161576596) (lf 102263507337260) (lf 990900779739562006) (lf 7969822190145161576596)) (node (lf 12416589985) (lf 819750793317302300) (lf 12416589985) (lf 12416589985)) (node (lf 69825498701911) (lf 8265060181606887161914) (lf 69825498701911) (lf 69825498701911)) (node (lf 1148555360443678942) (lf 1130511269615927332) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3020202019) (lf 1144009971319816197) (lf 8560136017098110894116) (lf 3020202019)) (node (lf 15638143177) (lf 1144034160575987740) (lf 15638143177) (lf 15638143177)) (node (lf 107598678058756990325784612) (lf 9298194953222417596492) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506477) (lf 124809065988158) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 124809335406672) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 1026920779524898870) (lf 999890383050096678) (lf 100617059377319)) (node (lf 44535388872717) (lf 1144009971319816236) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273498697) (lf 9371954909019137376334) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403029131) (lf 3490145) (lf 999920072951316492) (lf 10403029131)) (node (lf 97318524510351) (lf 963883579015348302) (lf 990910679236673616) (lf 97318524510351)) (node (lf 14027448521) (lf 1144040757645852716) (lf 14027448521) (lf 14027448521)) (node (lf 1958095) (lf 1022398488668962828) (lf 1958095) (lf 1958095))) (node (node (lf 14161207443) (lf 9060057116) (lf 6936768486617095995412) (lf 14161207443)) (node (lf 3825655833) (lf 1144034161046044762) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 8486340043499488362550) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 1022418280549646358) (lf 2089207) (lf 2089207))) (node (node (lf 33537050976269) (lf 123154228576300) (lf 7305658338692754096160) (lf 33537050976269)) (node (lf 112713432342723) (lf 1035927976698888220) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967070927) (lf 8265105217603160948794) (lf 14967070927) (lf 14967070927)) (node (lf 3211529) (lf 1022435873809694758) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3178821) (lf 7674485122781442850828) (lf 1089541)) (node (lf 7046766629) (lf 102260219002885) (lf 936849882932035640) (lf 7046766629)) (node (lf 130305886822541) (lf 981886979388424236) (lf 130305886822541) (lf 130305886822541)) (node (lf 909421) (lf 1144034160575987796) (lf 909421) (lf 909421))) (node (node (lf 918813498284261508) (lf 3342697) (lf 990888684574605326) (lf 918813498284261508)) (node (lf 11879702673) (lf 117656670355540) (lf 11879702673) (lf 11879702673)) (node (lf 5704933395) (lf 7896044228741662457902) (lf 5704933395) (lf 5704933395)) (node (lf 130857723297968) (lf 138003474382860) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 118207768879251) (lf 9060384796) (lf 7305793440084505690132) (lf 118207768879251)) (node (lf 103916399648923) (lf 1135032458745249797) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388194831515674) (lf 9371873831031705026614) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 15638143161) (lf 1022407285701640218) (lf 15638143161) (lf 15638143161))) (node (node (lf 999887088542466190) (lf 139646432804871) (lf 999887084515213344) (lf 999887088542466190)) (node (lf 118211393151171) (lf 1035940071326973980) (lf 118211393151171) (lf 118211393151171)) (node (lf 6510288929) (lf 9298194943326812946490) (lf 6510288929) (lf 6510288929)) (node (lf 3227927) (lf 1130506872911527992) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3440975) (lf 6493974566855176880140) (lf 1630343)) (node (lf 3154485291) (lf 1035930177802911802) (lf 990899682778054716) (lf 3154485291)) (node (lf 100949364644900102929465358) (lf 963883575726948396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958115) (lf 8412724221582542372950) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 3187075) (lf 6789077440436839301140) (lf 2214731791)) (node (lf 837769598262853778) (lf 139646433132551) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12544308436063486509076) (lf 9371873826633658515502) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056437) (lf 1022424877082640398) (lf 2056437) (lf 2056437))) (node (node (lf 5972959257) (lf 138546786828293) (lf 738672806421889046) (lf 5972959257)) (node (lf 8389107741) (lf 100059182366748) (lf 8389107741) (lf 8389107741)) (node (lf 139103322218701) (lf 8486511180285328752694) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 124809335013408) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15100813465) (lf 981880382318559239) (lf 7305658340891777351716) (lf 15100813465)) (node (lf 5973352521) (lf 138546787287068) (lf 5973352521) (lf 5973352521)) (node (lf 827491) (lf 9371909871923351961676) (lf 827491) (lf 827491)) (node (lf 3277089) (lf 1022435875286089788) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253509) (lf 3178841) (lf 990893082486964236) (lf 1253509)) (node (lf 59926403915789) (lf 1008918475643289676) (lf 120960238354494) (lf 59926403915789)) (node (lf 8781650092566125297806) (lf 1035945568885194796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315497005) (lf 9298194960918998990938) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 3178881) (lf 990879888884105236) (lf 14026940557)) (node (lf 34638307680295) (lf 1135024762902249558) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 8486511175887282241582) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 846758100450377748) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404368996933625331722) (lf 112155286667271) (lf 990879889286758426) (lf 10404368996933625331722)) (node (lf 12617908384) (lf 95663149137948) (lf 12617908384) (lf 12617908384)) (node (lf 69825364451407) (lf 9371864826031473524794) (lf 69825364451407) (lf 69825364451407)) (node (lf 1148555360443678942) (lf 1022435873675477028) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6778363941) (lf 837769595174993974) (lf 999889283538468900) (lf 6778363941)) (node (lf 6107537483) (lf 1144037459110920220) (lf 6107537483) (lf 6107537483)) (node (lf 9003056068993060733092) (lf 1008919572671791182) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457327) (lf 138004279394366) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3227961) (lf 1044959922079203408) (lf 1597573)) (node (lf 127005875364007) (lf 1135007169977434117) (lf 990906278371524646) (lf 127005875364007)) (node (lf 12249124497688531386380) (lf 100061195714604) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15638257893) (lf 9298194954321929224270) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476787339) (lf 3424613) (lf 990873291411587086) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 1008919575154917454) (lf 1044957174105440350) (lf 8781442908838841073806)) (node (lf 123709085556937) (lf 7600878309163263246382) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911023) (lf 1022407284762116108) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946361877) (lf 100064618266652) (lf 8191183112428646236180) (lf 1946361877)) (node (lf 12416639145) (lf 1026943869403299936) (lf 12416639145) (lf 12416639145)) (node (lf 123709622509769) (lf 918834385179476022) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783975) (lf 124804636590102) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478020867438799912972) (lf 125353251864620) (lf 828750296527601696) (lf 10478020867438799912972)) (node (lf 8412634141899923931268) (lf 927843783054671900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 8265123232001670463546) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 1130525563401519142) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3211591) (lf 6051198665889813790732) (lf 565253)) (node (lf 11342766245) (lf 963872583764852794) (lf 990899682509619256) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 1135009369000722476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909411) (lf 1144037459110920276) (lf 909411) (lf 909411))) (node (node (lf 43433863553039) (lf 3457387) (lf 999877188910563342) (lf 43433863553039)) (node (lf 1450129) (lf 123151745449989) (lf 1450129) (lf 1450129)) (node (lf 14430134467) (lf 8486340039101441851438) (lf 14430134467) (lf 14430134467)) (node (lf 129757943038128) (lf 1022398488803180558) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 14429642899) (lf 119855693643804) (lf 8191246162823429537812) (lf 14429642899)) (node (lf 1126003273486385306) (lf 1144039658604183652) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 122610379350171) (lf 1144014369366638646) (lf 122610379350171) (lf 122610379350171)) (node (lf 135255501242552) (lf 138003474497562) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 122056126677134) (lf 819750798753185838) (lf 8191246169420499304480) (lf 122056126677134)) (node (lf 8486430125394151096454) (lf 963883575726948380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025212113) (lf 7896134317226884448332) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162395) (lf 1130512370469748792) (lf 3162395) (lf 3162395)))) (node (node (node (lf 335877) (lf 3260753) (lf 990879888347234316) (lf 335877)) (node (lf 3959775267) (lf 1135009369739460666) (lf 990910677894496316) (lf 3959775267)) (node (lf 122609573945547) (lf 1135020364117164076) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859787) (lf 8486529212276024311894) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 3416479) (lf 5903651739295679725588) (lf 3288473613)) (node (lf 4093943829) (lf 981902375571374166) (lf 4093943829) (lf 4093943829)) (node (lf 52232775721031) (lf 1135002771931168814) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056439) (lf 1022435872199081998) (lf 2056439) (lf 2056439))) (node (node (lf 12416393367) (lf 139646432673799) (lf 8191147084731138834454) (lf 12416393367)) (node (lf 34638576148527) (lf 5637505052) (lf 34638576148527) (lf 34638576148527)) (node (lf 1135030266232520908) (lf 9298185933928534933558) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1139548161054572732) (lf 1022408385884373028) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11208532131) (lf 1008901983103090734) (lf 990888686051000356) (lf 11208532131)) (node (lf 14027399367) (lf 1026938369496236060) (lf 14027399367) (lf 14027399367)) (node (lf 1892579) (lf 9371927886321861476428) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 120958896529468) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384593) (lf 3342681) (lf 8191201122429109239820) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 1035940071326973957) (lf 122060555403326) (lf 90673421238059478307651596)) (node (lf 44535523156041) (lf 1026940568519524396) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484325) (lf 9298185957018279116896) (lf 16980484325) (lf 16980484325))) (node (node (lf 7674638256168252850316) (lf 3342721) (lf 6936714443421567451156) (lf 7674638256168252850316)) (node (lf 93696104730989123407855654) (lf 1144031962157006934) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881943) (lf 9298185929530488422446) (lf 122610110881943) (lf 122610110881943)) (node (lf 958565) (lf 124804502372372) (lf 958565) (lf 958565))) (node (node (lf 14698111115) (lf 113254932512775) (lf 990888685379911706) (lf 14698111115)) (node (lf 5570650179) (lf 1026916379263352860) (lf 5570650179) (lf 5570650179)) (node (lf 123710025195727) (lf 8412643141396086767674) (lf 123710025195727) (lf 123710025195727)) (node (lf 25770819680) (lf 1044959919126413348) (lf 25770819680) (lf 25770819680))) (node (node (lf 1026913085091496068) (lf 927841587722567734) (lf 999920074561929252) (lf 1026913085091496068)) (node (lf 99739700883462732043010058) (lf 1135033558256893980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108203214782563847118798918) (lf 8043744299713359953998) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 124809335308356) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1022439175700070488) (lf 1597575)) (node (lf 8486322024707362447494) (lf 1144014369366392839) (lf 882802288551772208) (lf 8486322024707362447494)) (node (lf 114912724082829) (lf 1026920777309929516) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257833) (lf 1008923970718318676) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957888523) (lf 3359079) (lf 6493974567954688507918) (lf 24740957888523)) (node (lf 1450033) (lf 1035941170838618117) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 8264961095818015064110) (lf 14027432081) (lf 14027432081)) (node (lf 16040927441) (lf 1022420478901846028) (lf 16040927441) (lf 16040927441))) (node (node (lf 83572884127876) (lf 112155286536197) (lf 8191201126827155750932) (lf 83572884127876)) (node (lf 1531963) (lf 1135030259721961477) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 9298077847537477845046) (lf 14564384921) (lf 14564384921)) (node (lf 16577781943) (lf 1130512368188047382) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805764239) (lf 126452763508780) (lf 7969840204539308245024) (lf 10805764239)) (node (lf 1630279) (lf 1008908577555300380) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 9371927876426256826426) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244303) (lf 138000520953904) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1613957) (lf 3244363) (lf 7674512144379207122956) (lf 1613957)) (node (lf 11879653541) (lf 981886982408585274) (lf 1044956072177893432) (lf 11879653541)) (node (lf 1695823) (lf 963882476215304236) (lf 1695823) (lf 1695823)) (node (lf 811051) (lf 1135033558256894036) (lf 811051) (lf 811051))) (node (node (lf 11745239183) (lf 3482023) (lf 8191237152325639897102) (lf 11745239183)) (node (lf 417827) (lf 125353251864660) (lf 417827) (lf 417827)) (node (lf 48933972369477) (lf 8265060175009817395246) (lf 48933972369477) (lf 48933972369477)) (node (lf 974947) (lf 1022408384407977998) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 123151744991239) (lf 8191327227616722354196) (lf 1677910037)) (node (lf 4094124077) (lf 1135033558995271782) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 9298122883533751631926) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1040507) (lf 1022413883174158368) (lf 1040507) (lf 1040507))) (node (node (lf 10625756950164750401552) (lf 927837185984806917) (lf 990910676015448096) (lf 10625756950164750401552)) (node (lf 1646665) (lf 1035941170838618140) (lf 1646665) (lf 1646665)) (node (lf 123710025113761) (lf 963882476215369804) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391773) (lf 1130525564609478712) (lf 3391773) (lf 3391773)))) (node (node (node (lf 598057) (lf 3473749) (lf 738667308863750156) (lf 598057)) (node (lf 11745452171) (lf 927853682350473292) (lf 972885277557686334) (lf 11745452171)) (node (lf 122609573945487) (lf 123151745450028) (lf 122609573945487) (lf 122609573945487)) (node (lf 1663147) (lf 9371981935014948159574) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 3539325) (lf 6051252713483388846100) (lf 5436219409)) (node (lf 11363716797751540088852) (lf 1026938369496236037) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 52232641470487) (lf 9298122879135705120814) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056419) (lf 1130525561790906382) (lf 2056419) (lf 2056419))) (node (node (lf 14563877013) (lf 100059182366725) (lf 990895282181341206) (lf 14563877013)) (node (lf 1432213954964701238) (lf 125351036813340) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 53332690034775) (lf 9372080996614564446262) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523800687) (lf 1130506871569350692) (lf 8523800687) (lf 8523800687))) (node (node (lf 12013854883) (lf 1035923580867362862) (lf 7231970443788607258660) (lf 12013854883)) (node (lf 14564270277) (lf 1008926169741606940) (lf 14564270277) (lf 14564270277)) (node (lf 57731139018789) (lf 9371954907919625748556) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 124807723647038) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646761) (lf 3473755) (lf 120955674804236) (lf 1646761)) (node (lf 34637904994343) (lf 1135019264605519879) (lf 8191246189211708604484) (lf 34637904994343)) (node (lf 12396644407632502292552) (lf 1026943867054456876) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8523735143) (lf 9372081019704308629600) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812127763) (lf 9060384773) (lf 7969732111551181389844) (lf 1812127763)) (node (lf 828762948696850582) (lf 1026940568519524357) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122609976631447) (lf 9372080992216517935150) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549861) (lf 1022435872601735188) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888236557) (lf 9060384812) (lf 990899680496353306) (lf 18143888236557)) (node (lf 14161600707) (lf 837769590141796380) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862871) (lf 963872580610719802) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293443) (lf 1130506871703568422) (lf 3293443) (lf 3293443))) (node (node (lf 30239724216359) (lf 100064618512438) (lf 828753595062485030) (lf 30239724216359)) (node (lf 13758980235) (lf 837765192095219756) (lf 13758980235) (lf 13758980235)) (node (lf 128108608413863) (lf 9298122896727891165262) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391797) (lf 1044959921273897028) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p34801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac418181a106e13cce79b87491cd61d2c6d58bf302d61d1c74286e31e660d646ab831526bd2206382856d096214ac4408891104a23ac193863b0ec93cde95292fd1e6e1d2473587471d0a196c3288fed0ac615bc73b93951c253cde79b86d70ca21b3c9e485b70b6a1acc1b08734a7931d242aa52fd8e9239ac3a38e850dc21b5c0d481a51fda158c2b68e771cb2146428352a58e9636ac3a38e850dc61b5c32e865106b20d6c6ab8cf7062a0ac414c81a506053cde3a48e6b0e9636ac5f9816b0e8e3a1432e8651254a39dc2b190251e6e3fac1ad8cf703524f22952cb3316624bf495253e38ade37fa952c7491cd61d2c6d58bf302d6378c79b8b311912029c9528eaea5fb1b5c32d86510d9e126c35986ad0872091c31580ed0102148c0e792fca7c30adc15a8080a7bf09441a38326a7bb1a4414c53db864e1c5c29853d9896a0dfc1da534988064d229ebc2cd05964dca984c74726111c5e413882d11051a4e3a387170d261da2434c8cd10d1214e4488852a7ab059412293d381ea0202983c74302d64c1a9e8c82d104d4f3e40793cd917e22929e5c58525654d56321935510454f261588298a78f0ac40e693c586aa0dba9a8c74306b24d429e1c3b30c054f0697288d2a77f12c42af85289097238c42553598ba24d629dec3a10bed4b7633780a725b94dbe3a5936ea6a70b149a953bb891611b29c4c3e101014dde43d88b327114a8e3a592a106724a8c16582cd26ed1ede46787b6a7731f3c3c9c79300c14a863a5865f04c2098c95053b79166235c426481b9112206a9dac4b109cd1e2e3c587e0a76719d435653b18e961db29d7c6910d654eb645b86428ecf1a343b353758a961d5c369853e91ab1d2c37482cb059a4dd42a347838f0623529d5c0a7211d4ea6162935e866f1d2c12e8336a74f097433053a5818e11ba43cc8e310f14e8e1d9929e911f1a3c35647898f12223a3b6c68d0ed94e863398754a73f1444273539d8e960b1419a539b86a6155219dc74b06754e663a5817926d54e5e390813906114e56248846e8a17124423845058a161b6c28253938d1e1982200c405080200b29c8c5d10bf94e3e38c8766a71b08f411b85eca717175c2ed821a8627073c189836c916321e445893898a521b143215387882e4d1c42086c5270b1e2c4588642a70716042e553818e9e190c46988e311614dfe3a58336a6fb0ac41b7537b8f1222029bcc8d710f54dde2049375880e00b29b9c3ff07f600b2970d2e110f54dc69ae88e6a6df0b1419d536d8bb2176c016536b896a162c2a3536991b6211e45f8846a6cf175437f86770bd94d96063936384ba0a629afc72102720c0a40fc5d10c8622cc3c187ed1142239414585fd08961d923c3c5d1103e208c3c187870fda228445b828b26be17f29b0c6e90a194d7e2248642a6bb2334451535b84aa0a1a95ad2b50c854d661d085fc90d7229445f886aa6771d9499d8286a6af190c43f9355917e22da9a9c6550ca20cca96bd2d70ec94d461608322a69f0954160832aa69b12a4272534b896a1c842c581390a194d2625a853ea68f14a420b934590f2238c42053438b8606d29a0c879267f238c469533d917e1fba99dc7ef117e23a299cc2190d2e087299bc04d04321a5c98d48198622018440c8793917a1e4a99ac379076d07d601e823703e94cce25a8540a663042408386ea824700ec091529f8e3e4a7a997c6dd0dd2140a27ac4ed09ea1baa996c03b02ba0202300c5d70c021982995c1d703e507d60eb81f4a653013c1be83f90769118e231837d07694a7694e932907760ee422d837908654ca61ea83d708654a76231929ca64f00e421580aea64b013411d8080823b04140ae811ca6470ff43305321809e0f6c040531f820a0472056c03901594c7646b88a0a62f013498b531b846e4c6a90dc36706c6486a98dc04d03ae087298cc04d04764c5e10e801501014c560268239043d20d64678834a6271d1c3879308a623125c040530f8f164c36469874ea6171cf440e88250f161e2446988810a5614b435d86330e9d4c2634d8768a60f0ca4364852ea60b07bc1a58784a6071d1433b86ff0ea94c0618d831d01014bfe18a836ca5fb173439a873101de0c6c18e92fb87ca020297cc6f10e7e1c1425492f7a5ee1d3c469878b103a2304191863f0d954bde31886350d960c8c97ac8c5119a2082979c10302411e161c486f5014e173c2f488970f0a4bc63f1884525df4af43208418a5db01d4292508b814e422a975c4a90a221392974c69d08e54b9e0b9817700594b96471881ca5c7071409881b4a5c31e0c47252df827206da96ec47907da105a96dc7130e6912f625e8546a5b30ebc01652bd8cde4af296bd2c1064d4ae62e786f70cd24ae296ac11909914b4e09c8506a5a3173c3338389099e0b542f452cf8baa17aa966c7210dd54b2e3a483fd0a894b261a581ef023243da963c3df0e614b163a484b50b0e100c29f52c38e9212d42c384030a8d4b0647292bf91ae207a95ec0a704f14aee15e8322a57307bc2f452b78c86239495ac8d711654ace3a3876ca5630b0419452af858a0b2c10e52ad8e824aae2558528a5530de41ea86fd07314a9e47188e0a54b023c05852a38a8a1ba419c52a18a8a12f625d84bd00594a7e2eb8697042e182a94ec37d07794a6e38d876ea53315941f683a10899) (ReplayFast.packedGroup 6 0x2bbc9f04fdd8aba3f742b6856f15de37fc04080e708dd3f762ae8b0d1c9602042b880e708de382243dc7490e9621ec7328d9d161a3f7243dcee30e5e186c76c887b1cf63f9428f81591ca615b4381867f0e96369414f873b0dc61b5c1588c8319e209441ad933b03fa081c1828d509fcb2c8c9f0487b9dc61cbc355861b1db21cec37186d70cb619443a5887b27c23b8c30d874b0ca2196c36b86e30e761aac397887b1fba3b643168fdb02b21d2c1588cb91de61b8c36b874b06ba0c0c6884fdd9dc63b64397861b0dc61b5c7ee93e102b20c0c15893149fbb18b47ed872f0d563d7c7794fdb82c63e4607880809ebf1b8c36b835906b60c041588ca49e8f0d6c6524ef39fca16c47a3487b8ac6012c024804d009e295c59f830508da19fc3818a1b154a0d641f8876511ca235c43d92ab15913b8e4ed8ed90dbe1b5c328874b0d9e1abc35687331f22091407a8ee31ebe0204992804f14ae181459f83611de60cfc4d44f5f8d9e1b5c399874b14aa0d847af8fc7867e269a771c6cf0dae1ccc3a58ee3007a0d8418a82b11ebe0d0c7ed89671ec707bc7b14f5f807a00fc7ee8f5f0bbe3f1a7edc74b1fb60d0c4dc835d13dd3f6e3a3874b135a0d1c52c4ee381ea1b3c36b8733048a3e4439887470dbe19443a58081264a0074027860506c20c541588f9b1fb23bcc7ed8ee31442296c1ab89ea9dc71d2c3b887631dc63e542e08a45068e264a771c04f00923b8c2fa90071da617047f54ee3809240a477185bb1fd70a144eb4fdb9fde3e0c2fa8fe09fb329445a28a15134607bc1a1835923b93cce1038f8293b73b6436f86d70ca21b3c79989db0c461abc35685eb0e6617b412280f5007e020400e8f9b848a07ca779cfdd1efe17d47e449db9db219447ec89db048a18b43574ed98dae1944367862b0d5a2cce1f1873093b73f647998ed913b63f6c3a3874b16663fac15b8fed27ce0d6c7e14b33856e3bca4edcfd91e663b64328874b0d661abc30d872f16664f944ed4ef39de64c041a18a489de70d0c52649db8cba194418a8f9b262e3dfc7798049165a284414b820713b53bce7e89301265a00fc7798fc709862afa7cdc0f306dd2cce23a87490e8e1cec3a58e851cd636ac5988b331d02020433f84a3092a127c73b8e131bc632240fd856307e219bc128833f1ebe4e1c1358f9aa63303cc0404fd9a7fa3b6479986cf0dae1ccc316862b0e6a4fcc7ec8fdb96622ccc9f04fd98e921d1c15b931927ce1dc49f785191fb216d47ed856d15c62b8404053f39db23ccc36786d70e6618b431586510d664fe49f981b906e54fe65988b3327f202029feced91e661b3c36b87330c5a18ac9fe834106862fca9fec6510e9629345248feb01021acc9fcc0f306e53cce7c886231e653e4636b86cf0e6205943994f339db23e4418e86d70d9e1cd40af806f00f61d2c0fd8f3327cb0d0c1a68c329f233b64037807b0dae1d2c3678dab063a1cd40af8c8903f60cfc799cf5f1f5e0b547794f078d560dca76cc6d70d9e4f947998ed90e664fe4a038f070d561b5c36787351e83058c1b84f078dae1b3c39a816302b23c1c7a087330c3618ac31687470dc619443598f911d06500c17593fca80f4fe436786d71db21ccc30d862b0c5a1cd49f28f330e8e19449f986b3056e4f9c7c8c7711f214fce36786d70e6618ac31687350d564fcc9ffc0f306e14fce3a4874727ce2c0c3b893ef0a3217142dd8f5509224fca9fdc5631c8d4fe60dc86cf0dae3b64399862b0c5a1cd49f28f330e8e4fe49fd8e790b624ffca02c6ab06e1500e3a587471b5a0cf439d851f1cb638f425487090de2500615e92f6a7ff1d2c3a38dad16722cdc37186d70ca21acc15893e11fca33e40ac835727fb0c0c6ac53fb8e8e2ce459b86510a464f9c9f084a30d654fe60dc86cf0dae1ccc30d862b0c5a1cd43b88f9106e12c0e5818b0101014fce2b6856f1bf53e4619e873b0dc61b5c3a582b11f22148c28f81591b4239d46768e4f060638c4381835b0952353437882c125ed3e4615b8f9127df2c5458b80809f231d2498c874b1fd63fb41ad85191f2215b45718ae127c14c665818b0127c13fb615889db13b24f827f5ca4d14924f827c8cfed0b6a3faa76cd3e51e664fbc124862b0c361cbc18e93fd0e921cec32e86510e960d8418a86b31db21dc47c8931927e60a545808a4916562c5450789d906b2095410393f89f231974328874b00ca128c07493fb05323e7c766821f19da0a047c14ed98e8e19743288b3927ce128c0748e79053216bc10f8cf91db23fa41428f90a7fb0c749f7862b04924f9479987470cba19443a5836306c20c547a386b327fa36b49f38d5901d20d5c14c8cf8a7fb3d1c18a874b0ee21d8c7aa93fb0b6e3d429fdcda106b235327bccec11ef20a0c7c153f98e0619fc24d849114ea2a7433583ef103d4fce328865d052a02049f9804913b64fde7cf8f8305023b329fad2bf10154fce3a3831d27ce1d2c98093eb149a0d6c4ed53f18f22232c42a53ef8ca24fb61b086aea7d71974328932501024fa6024829ca7cf2cdc59c8080a7cb1b5c32886cf0c461abc9e4c3610e654e560748080a5fb0de41dc52a591d24f349de4f3982ca020279bc2b106e13cce3a58dab0e9239ac3a38e85067a1cec37186d717e605ac79b8f331cb215b44408f3906b20d6c6ab8cf7062a)) (q (ReplayFast.packedGroup 6 0x3ee42218ec69383013c0268fb705da3e224dbc50f1442281c50a89f90cfe15bc7808519140612c41d0886a8fef196c0248651009e11b4026804b0dc61b5c3fb8305136e3f347d78ec91efe3f2478a82ed088627e24dbc74b13811fde30d872f0dc2012c02786d70a1200743a3874b062a0ac47cd8fd913921fdc1a18fd11f92136c78a47f78e8e1d2c52d896913e226ec1ae834d1f8512fe4ed82b31dc6186c76c86d70d9e1aac3fb8735097e376c18a89b693830d0c1a68968936f1944026865d00920a5c3a589b714a2277c50a835727ed26de370804b0dae013c2848651009a197402482970e8e1d2c4e48ebb13d626ec9f189b706b2270275dc651009a197402482970dc2012c36b804f0a1227243a3874b1ef2081c51089f11e020d6c4e0c4911fd227047f049c9809a1d1c3a58af71472280c79989c89bb71b5c36793010e6921c60df87a79fba1eba28ac515023621c446887a693831944024865d052e012c26d83a11e1a3aec78582811381359e365874f267e230225fc6d70d9e3b644ed8ee305661fdc39a86ef0c3617743a487470e761d2c06580f30946127c1ce8551203a3fe47a885af1da612fc1c48ddb1bbe359c38183151a3a0af41a1835925ed3b4e0a7851510e721cc46587cd03813ace2cd8f6320153abe1a18c30951f0d0c61c45158796145240bc7cd03851fde355861b0c5a17743a4872f0fee019406580ef01e6128c0748495093e3acc1ce85511da640947d48fbd1db63d447578231008205342d48085151e070413e8ef30f9a087c46582e5102e0c42769c4f71da613cc8034ed3808e3fe47928fa91f7a3b6c75780370782050c118808510322a3c17293eb04fa087a759c0cb00ca1d243a3859b07763d8c7598fbf1f56402c7aa8edf006202141188047029a2a3c13e82811da63e5a3d1c7fb11121e8a769c047043e086c172802b10320e5c1e08ffc951f0a9c3fd88890f4602e23fbc72f0d56186c316860d0cba19443fb85230b76124428c8f412642012c024804d052e3dcc5478f0d1e523aec78f828108962702547c0491f2a3b4c5478ede9f2b3dcc02586d70dc6013418286510cba012414b8f95151e3efc9f28faa951f138c5474f9580961b5c371804d060a194432e8049052e3e8c9f28fb6951f1d243a38a8f15ee15bc56b4f73809a01240258ec11e163e247cb84e308962a3a780ca0b0ee22882779cfa91db60a047ca47f78cca173c3a48ef3094a15442ee839d263a020409e851f02c605640af87470dc61b5c7b987711ff23c947d48fbd1ea23c0401b80430462036c3fb830527d634dc1c388189ee73fe47928fa91f7a3d4478080db27e6010c3fbc23127f209f415387f71196205c18882e505aa4c6c7b953f9806e087c10d82e5005620641dc83c1200d4fce37186d7060a4fac68e83891a654fae7ca8f2505da3ef298ec65b0ca20124027806708e616542924ef38e921d1c39d86e30dc21b5c32e86510e96122c779804b009201340278067060a0a5c292850d0aba4c7457e877116214f961768281136d4c769f1931d164e2c7454c8a4514160d6c343870307e20954103881ea63b1dc45a28a2114b62aac34182070e1609541f885f9263a4dda9f1c9eb0ee2275a7cfc0fb02513d8e3a38f631eeb3dd42af85610ac638027bacf751c1e15ac72a4f758ada15bc6fc4f638e921d1c7b18e671c07380c2b88e449ec71d243a382f9167f39342b28e0a85f3159c2b48df685673b8c3168ed90ca20acc35982f9167d3d1e73f8e650ada394a7a0c5231d9b128c0404b3f8dae1b3c39a8b3f0cba19447cf837102c603cc0408049009a0a647668f830502279259fcb3f27fe3bce7a0808085f3194415986b31db20be418a8b3f0cba1944779829901d24c02779c7470e963bcc7a38db306ba32e27a3c35906ae33fa779c7470e9634447a38d5e967f1d1c37186d70e96012c0268b4b14ae0c241ac8a1a85f33b8c397865105661acc30d862d0c1a276c76c831d062a17740fd8b3f010203cc17c4b3f9ec626a217cc5dd03f6173c3a3873b0dc21b5c04080ef0946125477983bb1eea0be40928f63191a2cfc6484f758e921d1c7b18c7b192215bc62b4ef38dc21b5c7ba812505f215742818ef285f30c2c3a3873b0e963d8c17c52a58e061c2c6af42f9986e32346118c910e0e0b0433f876505f2239c810c8cd10193dd63a487470dc21b5c95285090b363dd47d590211eaa3acc13585af19054a9637086d70aba141c77950298dee3fbe46688c50d951ffe46b87fe9fdb232c4394feb8f921e76467879c9fcb21cc7eec8cb0f993bce3a4874710f639cc70d856b1cc121ee43d93e31c9521ee2b685711c110ace7718ed90dae1b3c43d8735063a0aca59fc7030cfe1424283855d073e1d949b885f6856718b436b86cf0e6a2cfc15993ea967f186c36b86cf0e6a3bcc3a5831527c24c5452b8b3f13ca286c799c35b1e653d7e9e688229de71d1c5a5831d27c121ee771862d0d5621ec76c874716963f6c7af8e7f0e9636cc39786e30dae0adc0408159056233fc779830306ae357a435c70909ca21ac2fb4f5f9db21d1c43d8b4b0a464f8243dcee30e5e1aac30d862d0c1a276c2e78ed90e92196c328887b0a4614647ee8fe527c21c1439d865b0ca21d2c024804d009e295c59f8f5f08da19fc3b292a515491e5e46887969fcb) (ReplayFast.packedGroup 6 0x295415e833f1df51cee32d861b167a183401f82b31662173c01d8063002a00f403889e304361a0c39d8efd14321c2c1038f59239a43cc2fc88a111ae230c30d8b3d14321c2c01f82b31662173c37b82bb0d9613045634f0b859e1baa77ec3150e2a278c03880630cb6186c00a821b0e76183401f82b31662173c37b830105720b1452a874304aa269c334833f0bc6224c44b889911c6233445f881d0fc6200c77dc32904f20b840c189509de71d0c12a835706453b8e87c91870312417a76fc2db1db7226445f88029db309cc590c897119a1f8a575c6550d652a8e99e882294f3448416a922c909f4bd436547eb91c61faa32dc8a3007a196c39d86d10bae2cf4031801500e2278c10d8f57040e213a39dc03f056629e459846e38d1e1244356465b8e761b8c59e8ac7007e0acc598803b00c6005c01e807312a2046453c90fb0cb60e241db8a7d0d1e122c3564a7983de269a4edc03b007e442489785f522651fbe18a83008ecf0c541b8473b8dc6018c00a80711146086a371c73b158e1b3401f82b3166201bc03982890d16180c35686e308b6122c24883b30ece29f45908aeb0a4a2d241c485670a224a0a371c6e314321cec366868b0c061b54031801700e60ed418a873709f20c0a371c73b0d9a018c00a807105ca1fbc59086e3167a1a2c76986af05620862371c6cd05121b8c5a485850ecd1b8e01f82b3166201b4038806f05ca01cc2f993170022018c00b803d1146278c4ed86ad09221b8a4edc9e300da01c403782e500e617cc98b801100c6005c01e868f0dc72a8c1db80c9134e093c33486e28fdf0b9439d86cd007e0acc5988063002a01c414488a304323b4c59e87ef11662d223f7c8a313c6081c0318071002a0b9410c82bb0e0e1a1c1ae8ed905ee203c40988bf105a1fbc4768a7913b61abc2b4868f15453b6601d803d007e3b648e682d522113b6601d803d2396177c16a910c9da71a2c302473b85121cec5a48b0b8e1e22ce34687688e771cec551868f0d5e1ab42488b2111661c0438887130e2a2cf45758a190cfe159c4ed88e9117e1fbc53cc67f053e228c4f189a706ba081c127828693b71cfc3b2835d1146278a459c03f05662cc439d8aa30d1e1ab4245849100de01cc14487310a4a22cc53e803f158e0e242ca855b250922ce590855d0ac6159c5858aeb0ab64d22458c7130a321cc239dc73b11471a4415886ae8e7700fc1598b3100c6005403889a70e762cf4388868b0c0a1ccc18a8218909f197450c473b80e2018c00a85f3043601cc00b843f076e19a44f1824f002201b4064803d0cba2864371c1ef0e061a1439f835d040e42948e78449103d197618a87150e65196e01d803d220a43f42fa90f28567175415946519146233442744bf862a0b1418042b38dfa188c2f5428985663b8c30d860d13b61d243a3873b0cba19443a5828908ea1aac25f849b0916196c3a387ed0cca22c232dc5cf16162d2452a8b3d134e2c8455182510e0619fc334856307e24ddc46b884d1142239422785f90eca02d414281fd052e278a25fc61b0b9e1d243a3873b0e96196c33384bf16162d2452a8b3d134e0fbc128867f0c8622dc45f887f0dc612445518ac70ade4aaa371c3ef1642158c9558ac6897f199c30685cf0e921d1c39d874b0dde12fc37148b18dde173c39d834d10ab07bc3a78ec90bc51b3e45f88988cb72a0c53c8a2514fa25b4535867f04a2199437783470ee229bc2488a5f0ade0fc498788b085130acc01c803f1dc6186c30689db0b9e1d243a3873b0cb619443a586b3086e0a2433286ef05621b3c37147ed935a1dc44c746e3946225ec5318acd15862acc1a382510cfe0fbc9c046cf8dde1d243a3873b0e9612fc5418a79144a25b453589bd0e060d1c255835b280112fe3778665007600f401f85cf0e760e242f08efb1ece225c46688d905ae1d3a144c29f0b9e2c2c5a48a55167a29f4381867f0562199c1f789a713c609441ad8643116a22dc45988cd117e235c45188e90fda280c3b28289073e15bc05a846d15450ace771862d13b63b643a486d70ca21b3c15984bf0d661b8c6ed8855056e4f8498087350a4615547a84a038cfe17da3c8c8cb0f2201824e4c48513234fc403048559392276c77182b3097e1b8c32886b30c3618b476c86d70d9e0adc9f09301027a1cd428f852302be264442a87490aaa3ef24c8c5dd03f521563a48a030b62037442a8991090a215c45e87cf038126461e183c91ed64bf47b348558bba21541e183c905aa3bec77e8379073121561168035090a2154465879100c207bc4c84ec9912e233446c4ec782ae02024e4c43f13b63b8c15984bf0dc61944359861b0bba3b643a487470dae196c36782b1056e4f8498087350a3e148c1dd859b1ec6272480a84431dbe0324012808d073210dc2a890249d83053c2d783cb1d7707047f285129d670c640404ddb9fb61fdc39a4a1590de1eae46787aa9407155480849df8a4602024e4c7490e8e3aca3fbc1611f211b8e32886b30c3618342e787f706c21b8a4e0c6810e164ef445082f3136f235c46186ca8dc7196c0248651009e11b4026804b0e921d1c37186d70d9e1cd418289b713823c4478582e91e31270632d80490ca2013c23687470e9627045558a2d06b227241768fb2939301347c149c19382013402489c905da3e342218ec09393))) (q (q (ReplayFast.packedGroup 6 0x47e01d811e8bdb17542f645ef8baa17ba304c5d70c11181e2eb86068c0b175c30246038bae180a0f9c03d03e507ee01e81fa83ef00f40fb41f9807a07e21cbc03f072d0e5601f8394873700fc1cd4399807e0e621cec03f07390cce3a58332866b1d2c19a43398e960ce22f8c5d50be11d6e3a2875a8eb31d143ac47558e8a1d523a9c7450ea53f3639e8fcc967b00f459e42b38ce20aca80ac04d2715404601f92a8a0174edc32147798ef2003a4e4c3c31391026604c866086ff0ee42ec837f0dd5401e32c826304c21bac7fec4b7097200b27fccff9233a16ac8cf4ff98b6216bc9294fe98cb23fa228ac14b006e14527f4c657013a4db27f2c67f0bf1115622a837d86fa0eda7f0c6d10db21cc27eec049009a0a5a769c5d7042e3b4a7ecc6fd0c461cc27e8c66903de09ca7e6c7410e7e39ca7e4c7130d1e175c30d93c29f533ea47e1c04f0a093efe34187030ec93ef62e785d11d013ee61f68479089d3ede38187051cb90c662c092d2862f0c6418b4fb39f6615a42b38dfe9f6738342b88e529f5f4a5c8fb85df250917ae37e92c70bd51ce67d187389f571c4c28386d30e693ea638985050a0e0dfc1db4fa38ad2158c70447399c1a15bc73247378e6e1b3439c4f9793be17327cad07f225206248d64f9187b20f7c1c049df8a42277a7c4c17d031241327c1c15902ae1cd27bfc5230b953dce34783f908dd0c5e18b80809ed745040c4908e9e5b1c5431683170e652cf6034801d03ed2c6e29085cd0a6e172a4dad095224a110c89148e1a27642642219136918b42dc938844324d522de1c4913122fe060c84348a58d1e122c35948558d1e1254359465b8e2a17f618c81310605111e347862b091e1ab2031c07300e2018c036806f0cb617f4451861b136a2cf4223481d8e7a2072223c07300e2018c036806f0bfa0ac434886b31146186c4da860d2626196c39e803f0566231433688e110aa29245078b2b166e09441ac870b26a2174433f8823104e22fc4168771114a22dc4768b151406190c3b28491088e2a7242ac8a30c1a1bbc2e7866d0e7a2152470c07300e2018c036806f0bfa0ac4451861b136a2c6a462c07300e2018c036806f0bfa0ac4451861b136a1834989865b0e7a267c4b389ad0de6174415e87030cfe2c6c4b083591e5a236c46c88d3117e233447188a5118a238450186cb0eca0e7c26e84a70aba1fb44c185190e26140a796c03f05663d544cb4b1b862a3e324dac2b10d22097414a9317255e1c5418a936f060606641b8480d8ba21a0c3858f2c8fdf1c543f745fd85122c2c32d85fd167a1cf401f82b3101a26d44ec8a49166e0d6c58d49b58cb60a242fe8b3d101a2c2c031801500e207bc4da82e504323dac4dc89e906b23dca7bcc30b05b53dae7b5824f1e6607bc33686f30e7a00f48e582071686293c9a8881da61e20724dac2890cb617f459e880d03de19b43798b0b0e7a3dfc4da89b913d20c5412887711ef2274a7bfc1ef0cb619b41448b0b167a093c7c18f8906b6287418a8f7f04e60a7c7c6c35506d53dfe3798f7e9f13093c0f7866d0de61cf44f78a59062a1dc45218f79839a0dc414f8f7904e53e0e0f7865b167a3dce01e835523b93dae1ab835d14b120364ad8b0b0bfa20344b3835b13593d8e0e683709e5b081c2fc4b3d86860d344b348198292206258dcf11103a238c4698f628f171e2c40e480d8bfa1cf401f82b312b6259c4cb8f11103a238c406474f8da613c439a45fd80c601c400a8073002e01bc79682191e6600fc1598b0b1ed617f41a6803b007a256c4d6899f06ba081c8e582d7220d17f60318071002a08642fe874f00c601c400a8219007600e401e8b1b13b22cac1ae82072396480c832910704d60b548fc836123fd2c6e33681ef05761bcc0318071002a08640378013007a2c6c1ae8b3d05b60ba4175914d0ec61dc409d91d30b02274a59ec73d1ee6201a58dc03d23961dc458d820713a62cf44884b1b96362cf44a5474f807600e401e89e9166e2d0c0f7820723964724879905b12aa060c0c49171230a06641b1914d05d6471a2fec73d007a256c4d68997133e1a1c1ae87070de6199410391cb0bfa1d3a7b5ca0f143a26d44b0866503de093c1a68f8304e626d40318071002a08640368011007a3dac13f8283214a1d8c3b880c923a6160c5044f83869a1bbc3328f7f8e7a3de63f48f73905a237c3a74f6b8ee2282448a8b3d839a2cf27b3c34f12193d8e3368f598de63d424edc5cf11261ff42f182db0c1a0c2c399480d8dde199439e930c8bfb0aec2e788db11b222fc46688a5101a17f42fc82f7073e18342ef82d513b53d5637786651ea31cf43a74f338bae3b4a796c715062a0b143f783032716086c30d868b0d5a1cdc30184f90a4a12441da4f29853e1aba792c8030fcb22fc3f24f1f87e24ab278cc1831e59142e347850a9e2b1a0c38582070f0d3c4612a92ba9da7186c3888ed29e1b3bec0fe829f050d3bf634784910d653bee30d8ee38d161aba59ec03b007200f477149e3896215b429548c391864932428c8bf10a1230e2ef924091331cec828818322d91cee0be81892095145626185148cb7196c30d8b3d0c1a00fc1598b310e761a444d382b126262d240f7867f0e061cfc33485cf0dee178c44988971132238c46688bf103a227c3f188030bf207f414a824d04ba) (ReplayFast.packedGroup 6 0x143c9db4f418d0e3d02a11c1ef0dee178aa10c343117d507e18a86fb0e695076163821aa83707bc16d5419895614aaa0bc3890bd150561f8868908a5504e2008660a8230d7446043b38d2a0eca87ec6fd21f9503e31e8528a8071bcc3369402a81b1324433c85b10cd443637e910ca8170d641a4888182d622029c0c6f3270150263359332a80f23049b8880ca79f1c2c103880d279e0bdaa01c34d1ea150062e8870b1fdd45fe344917ea7ff098c9bf53fd8f4a234a9dcd3b903794e7e254939ea7f30b0419253f7a6160c929f9c0eb086d4fc611d821ea7d719e41cc53e584a20c9a4c8c4a9098912064c88480a7bf024405653db82c20202954c3fd25514f6624485490b9143f638890fca7871f140c943b3876611a29dfc6eb06f60e529dec6f91fdd4ede3068730a1fb186487e538ba6f614aa87ec6030c12191434b90fd271608629d6c1db03e54e8608c834f099a3d449c7c86111b94e360748298a21b1c4430c87310e66143c18d84e5073e180c3048645221a4e2e0eb85eca70f0de41da53178cce144437a84a907121314208884710bd153e2a793168c4314843108730a7030d3c7a846278cee1bfc3a945eb8c4e17aa1c9c67907264b3a9bbd37b0d954c7633b931ca6eb0e24938536b8df64a641f38734a53b0fb494e53658926172a9a7c029076d4d2614c829b04b608729a3c4e510d221f299fc15d023d4cee12e8332a6734ccc296533780c21fec15351cd8cce4732938d2711f7d4cd647293791f7d4cce9a08f50a65719b47a85327846a08a4463531f8f561e0298ec6ff259d4c5e33d8752a61f170c39b42af855e0aac040530d8c1a4c262878736a60f0fbc45753058c1a0e7c45d52fd8bc24bde262886111354bd633d854d0ea54bce23c88c8a5af1c6498452d386a64c0a968c85110fd4aee33d8754a5631a6489952af89624aae1f78528a553152429f529d8e7a09541a49380a53708fc0fd52998df61cca941c3f10a5149c6262925390ba21f2916c0610ff60aa28e9c60d0bc1473e25a853ea39b0e242f051c984aa0caa8e3c70f230b1a643b7517f849e225a235c65308d545c61bc83b8a2db21f42954fe58ef21e027dfc3ef2559276e37b89da903f1a2440f49c18ba227023c3c6890f0d3e7e3a093869393011c4e44f9b8e864f6a7a0c73f26753c463a0934694071cf497b49e38dee4b42435c5d110d523de2508f4091c70fbc98348818e86220225ec7490979235e01e932a8bd717542f548d1807a3e6a467c709277923363a493749197013c94e47858cde1e12464c6812531231e2e88fe491831cfc7df43198e420c623a7c6db0e9d1cee0c5873a917f1d0c78848bd80863e7a45dc5d114051fde12287f691731cfc4f148b58e864f7a457c741277d22ae1ab934e8bf717442fd43278e860c9a2f0c5cf0bc117de2e885f683e300d40f8438b806e0e2a1c6c037071902a601880a8815700c4055412b808604aa094c043025104b6021812c824f010c09340b9808202e205dc041017502f602080bc841701141054209808a0822106c0450419046e019811a913f1d0c95843a5808e0e921d3c047074d0e8e02383a28bf317442fc47bf91ae1efa421c8d71085216e46b885a912b235c44a47a591c61e92448c8e3113d219647188649013238c404477d917a1df23eec8bd0fb91e6645e87988ff322f43fc47a1917a1e8242bc8bd10ad20e645e88388ef7232c3bd482d919622aa3edc8cb0fb51ebe46587ae83ab20b40ea40e1905a0382409c82d1025201e41688068fd320b43f447c7905a1f1a436c89110d9218644888609093224442447c591221f1244bc8bf27592006466880090bb233442e4833919a225a415c82b106522b641588ae90ef20ac43b4889905623da41ec82b1079221644488ac9053222441447fb91121fea3efc8890fbd1f5644487d4906323444184779919e1de241fc8cf11091f5e46787d68d97232436547d3918e1b2a3d2c8c10d95190e45d86428f2b22e4321478f916a190a1fbc83f07ed07563e981d481c31e9407040618f2a01823c6c78f00c11e063c68060801f1e04007477d8efa003a3bfc77f001d1dee3bd800ea29b0d6c343873f02d6095496b4827904e20b4476876486471d0c191432b8e860caa192c74306490ca63a183288ecb1cfc3b2452d8e8214b2298c7410a6114a63a085288a571d04295452f8e8214ba2f1c5cf0bc5179e2e785e68bcb173c2f245e98b9e17a27c8c66f26090df6027837c88ab013c22a4b0b8bb23e423a3c747161522ce3a388b29ee7122c7b948a58cea2292144c745051144ee02793d88edb1d1c3b651378e8a4e82899c747271d44be11b9336a21b013499c510581da02b287ec5d5271942de0279334a14b1a749b250998e924daa84ac7492665118e0278462823b00ec08e508780764c7a82dc0ef264d414604780ac8433013410c421b809a086a10ec04d0439088602682208773013c1dc43bd809e0ef21dbc04f076d0ed602783b48777013c1dd476b8e8e1daa3b4c7470ed11dbe3a3876ea0971d1c94d421f809a087a812c04d255d150e3a485428a831d242a045478e92151a29fc7490a7d15163a485448eaf1d143ab40b1807202c20f1c5db03c50e062ec8380824300ec09040c980920322305c5d70c15407601d92f28277012c09d40af807202ba059c0390165)) (q (ReplayFast.packedGroup 6 0x16b480d54f7a9ee53eaa87c3292a1b1904297550b8baa176c12181f6aa13494c26452fd8cce0e2497e5507a9fe3d22a82cf4909863d32a81c16b2a03157c258852aa9ff16c47f954fd8baa17641cc54fb9e9616ac7a654f98bae176427983b8a9ef16bc2d8900c922324444898080a9eb0f741cb54f38db21b9c1814f059eee3c1416a8fc0a9e3057409154ef81de1292804c62b0d592cce36c86d107ca2cca3ebc7d70f013c9e0bb817326d9380e37b85df05b50afe3ae8f751c05094e804901f09b63c9a102c253040a07a415f81d4a9db220c9e88324a9d70fc429654e98ada158c6c74d979b1a159c6cb54e78c8a193414c54e586f20e62a71c40308dd538611d821ca9bf0b2c1308332a9bb17c412192cea9b74e6409d54d982be421aa6bc70f0ed1535607980f506dd534e07680f5086d4fce07993f2871f19d424c838f086d534635486a30cc153260258049036d52fe0bc94bb91aa4ec2a5bc3fd0a92150a9d8c17927620cea46ac6e911a94ec632f826104c612f25b5d4bf27622df4a5b8b7516d62dc4a5f8911122652ec290852327c2532435a862d0e5e02040e88370a99352fc5b58b712976148448989110a464f8425185c526020dc2a5dd4bb238e2deca4289111226533c25184a109224c04a658b6d0e6e073c306861b0d560dcc5bc833d0d02233ca56d4ad1ea12daea5f891112261c645be94b716ea1464a67849b09222dac5b683ed2991533e2e581cf03a2532c31594cd8d6a0d9c39b54cba60202043168736a9931c4c28c8fd916ee52eca428911122611d425184a126021cdc5b7860d071217821d9c3f909160ecaa63c3fd0a7d530612081faa97f53045be94bf16e252dc2c08b74a98b1a2c30d86aca98352fc5b887198e3222caa5fd4bf0e8e2df2a5fd4c1297d530e38a8302a98315748e385830af62dec5b68b7307e212c4a6094c302d214c49bd88dd28062d32a61d1c716f6530c1a68b4ca987471c5bd948528122dac24d86751222244c0e6937f06da0dbc32a831d0d5a18ac9f054c1a38e2deca42833d16de3c7c9bd88dd29763d42a04d409255d52fea5b8b74a97b52f439b85210a461ade9f086b58d6e191435a54bd894616ec25093010e6d52ee8e38b7b0cda2d32a5cc67509361ab2467c5d1119d52de3b88b7b296b0d4ca59c6fb226d52c637485330a764a8419d54af8df64bd2a56c89111a523562a3840911a952ae25a8502902f1e4440b54a987da1132a53d39902f2197c19d54a582f20cd2a51c61b0cb9509e3a59426a9430ff484c549f880611a2a4ec5752551526e8e38b7aa933165409c8504a91b19cc3ac51c78df6471aa06c6170d161ab29e5cb7d24e31a349e5451b838e146c2e551d38d1a44ca8e3c54f16d62dbc8e3838307120acc5bb51c78a9e2dac8e3866f1699471e339948d0a962dcc5b7854f16d6244448991d30aba471c5b887130a321dac39a873116fa18ac2b78b6d09223bf43fb85caa3a70fbc2558741290a14a4938887f10fa143c36791d30e221c545bc940d16cd474ea428fd90e62474c5bb541f8e2a507aa4bc583292d4d960e59364a38f15742b6856b16fa471c5b65497839a172a2f0c5e10822523e424889aa58f0e741f092c6a91b153c3a986630cee2dbc5b58b770712173c5a6948503de17a4449889b10c2523ca46850f0a3226445b854958af21dbaa49c24303f55236398948d29230f841ce548fa90a1c0438787130e2a2df45b88b670e7e12a415d87a4a91b1cc439a824903f647caa45c85108995226185850f0e69521e1288322a90b1be45b7548384a22d32a40c1d7043151fe09283029153057c2924813901a081c454881305f551f63168063010151ee39487230dd504be0138021025e5122a3cc285041150e61dc83b5265250e2a3bc13b021f043c08686ea887b1a5c14a44358c8a194c21b4431887a192c21a44238862108c330547582b6047aa39c64d0cbe10e2a38c0fd02fa046a8abc4d109b604ec8ab546f8b821aca415c83d0f6911c62618375071511ae2358470854b01843fd82a48f370e2c415879a8017049c0058208a6c31914329843888571c8409c9361272d107e38f8697042e1812183c41f0856198217fc3070dba0bfaa36c14b01f6136c095546b951215bc55954698222023c197817a8fa74f343e95467853e0dc2a32c1110dd5221e3d088868a03116c28083b4a8c7023c057420b85da074c105546183e617b2a2fc72f06e1517607f816f02521ebc3dc43058dce1b64182545b8806163c2a352d9826e4b62a2cc23f03ed515e12081f6a71300fc9c45455896a141aa29c4b1095238b2a28c5670ada398a8c9c0d1019e464aa27c08b0175120e06e80d3213d11fe23f805d0905513603088850c29512e25884a91c5d51267fe8506a7431bcc9d0517187aa45c29fdce5b27f6393aa23d2cf072645c2a22c6650cda31b2966c74b058a4b32a21c15f0245210e426884325b95106053819683cf0afc0f382e0a87f09749b7543d8a22046425484c8a87703ac05954398d2a1982a1bc5f103ca4af2a1ac0e3016550ce3438764a863200416e542f82320b72a06c2bb2801232623c92dd1192212c420539f8a2212a49cf86f902325032a16c35126571bc499554178cce505a3ccc7990f5150ae1f78418a85304642664309842e0c22a13c2c50dd550962d58410a76f) (q (ReplayFast.packedGroup 6 0x41baaf3c0ef20a110f610b843c86131c7c18455e5895614baaf1c04b009206d2af0c6e9065e1512a30d4dd00fe0f84a3055df8e8212ac4db54bb82f215eca5d486d8e1a17441d094e90d960bd443684eaa9bb17c4a6e81f2abbb19d434783f91ee611a423094e5086d4e9634e93a4abb7097419d55d987f219d47b984610871190e1f78643112e4f4443f88e2abaf023c058480f84aa0b0410382f7050e4cf4407513b818211aa231d13b08c61512aeac60d2ba70a7c35a53118cca1bbc2f144bb8976101c29f449d893a4c42ae8c68f0aee11baa95c2550d061d0ca95549d8cce173c0f7824f06964e143f092bc8633146425a83189e1b3c3479943b5a53e107c1ed83b4a67312d4a4e48cd87de4ce23acc7590c962332aa3c33f2a8d4176053834b20b9554e3f488deaaa31cdc2e286b49d9b12847665549839a0dbaa43c2bd067e521aaa3c2bd04a20c8c41188210fca200437b81ef1fa20b6c14f830b06d5207e39f881ea9d31744aa8547d8c5651f28abc4d722ad3e7e1f78f9e800b011c00250078e96401a1bfc04f06fd3c461f78f1093231bc44c8487181fe21c26cbd4e91b2d04be037812e90271c2c40954478cf2511a9bac6f526e918961608624a633012c98c52b181a64ac29ecc0d32a8d0e961e683a484f7051413d42058b9e0812238c3c508e1146e2c0851aa6cb160c9b246218e2218822e9c57727b107562e981d489f7056427d45ff87b617faaa0c5bb2a9154ee2e29552aa43100caa0438f87f60e3aa40c17f2a75233e34088cea81b19c4a06450187ae14028c9c0d32325120e06f8482a64f1c0c99348c78e06231a45ec13f117922ee38188ba897f1c5425f48ab8e8622aa3f9c0d1054e54843f94b6996d62da2230c08d08c108de11b9480a9f3056c843409781ce025aa72c3d529c9038e07194f8a70f0f7ca7e464987aa4e1a22ac3d708a90a263248288a25f075c89750b787aa42daae7c69d018e0a72312c25106b20c8a1c9c62507254c162b7852c876718cc33186352b9e38c462f866d0cde38d46e086ff226e4bd419e83531c4e360c5e482bd02d60ca44118825279a4dec296852f0aba1b042588e1f23a638dc2b78def0d1e122c1fc83b30d5a11a49828e32ab9f19a462f55cd8e2e0ca2ae5d2e10ec9572631186fd0cb9571e38f860a9e73091479c55c5847e07ca27dc4fb0275570e4db880b05ed56161ca95850731570607780b2ab7f010c0a28790ab7b1bf42f6409981ce032404b8098ab77165428245ff8bfe0edaadcc68f0d6256de325846eab6b03b482855b38caa197c23955b181de10a4a3155af8e5e0dcaad6c01f073156060af9581023d1fe63fc87ceab571c4c28652fb848e4beaad4c2811699569e22f95a581d21292ad1c68f07f219d4330531982aa4c629fac2c105f64fd419155a187da1042acfc6fb0a9d56769c082bb27f9566e36986db0e691d3e28287130e9e140aaccc5d90bae1b9436c85032b2f0f5c1db429b8f3a1eac05d8007024d0a4e14d86550525565630c841eab27186c39b53eba7d610e2ac6c2c52b194cee162933aab230ac49ee410982b6047c84381090a89563e1a08324a7631ba4a5893b0ab1b0c5418152899f6639fa863d0c72522110c944558b8db61b4c39855898b16473aac3c79310ea144aaa6c07f00f61492a32c3b52a9a0ee2089c11328c9561633c85ecab07074c10455818036004c0af83e3010155fe1ec8080a563022c958555582fe00c406e81412aa94cc6393872d266102be07780aeaafb20ac1d3557b8a6e1552abcc7a7038155de1f08398aaeb0f6c1dc557381d602b2ab8c37907aa0e52213c427094955be1ef85248157036420780aaaadb021c0554871828221c4094556b84920202ab4c143046a049cab3c3111037206c3d955658c9611caab1c0852ac3033405d555f8c46557633886aeaab716c40df55598026006c040555780220064040555580864ee2aa9c3e301e61292aa8c9b711424e42aa7c7130e220ee2249c49313bd553634a8604aa9708b401a814d01ba2722a38c14728e1024604880930cc155261f1815909ee1492aa3c4450175235e11b88d6a563110c05d411b8066046a1d2c3750bea0e92230c0e30159116622c84610cc1164e2c992b0aa8b0dec1cd55438ce21b8aaa0c58f0a7d09ee26d812884e309c431a827aaa7f057c08f52ed80f24bb241cc249048217b2002c8390f2600141d1428f8cea10ea04bc097051e032297dc0f525f554f601b83cb0f2540ce04580b88e771cec8198181207154ce04a936c860b012c02683049ddb54cc7ad8fad05ae3bb276ac0cf1da954c6773814b1e99405e09f80fb024d3bfea988fff0792405a3d4c14f028e3bfa08dc7930f52046aa9dc0d52a73021c05455378baa176ca2c553587be0e62a99d5331de20b44774553385a60b547ae40af885202baa98c3d1079a3fca753c0d501ba3a9aa7cc08d0191404e1ec94f89ea7404c7a68f530b3e3d2a809d531201a168c80955318b5a169c80f552f9e9205f479a552d82fa03f428a552b912e208c1944f0389863c0aa94cef709863f7aa93c15b024554963e28824aa47041409055218f3a02e2a8fc5d50bb6515aa8ed2e50ff9546e1e79516aa330504094551781b648b2a8ac04700863c72a89c6d90dca175c2ec85090a0e116c1db5511818211baa7dcf4f201e) (ReplayFast.packedGroup 6 0x4ab6255940f1ea218c43198fef10fa4ab2a41c25529050fee24d843908624d841fd957729715c862bd971f87fa19ec2a696c6ae3b126c359571b86ae5892b8cc48b08d15c5e0ac9660ac930a7c13b46778cee5922b87c3892e1d5c563c592bcae2701d42525711818e4ba2b87c4792b415c262e786671fde2114b84570d90420ca2805c3ed20155c2e43c9646ae1313141c4850f23a7104423a85ca9de70b04779457f8afe474a1cbc25506450de61bc8396ae0f1a3c23657058ab6150ab81c6852bed52a623c94a8a8271a3ca095701808a010c17d558f82d6563ab14c66b2c515bfe2e786672df15bf620185770a8d5bee329843aadf31d0c3438255112d1dfe24885830b9107c63bf81f0a66b4cd43b252e1adda15bc97056f7809604cc76647598af6152c3ac42978d3a0a5ab7ac2b11ec55b8e24d96e2ade702fc2524297818e0a5ab78c6731df94ece34793b2addf19cc45156ed8d0a15bc3b256eb839a1722b74c6850ae21d92b73c31f06a95b8634396e0adbf1524b6f56e58c96194c35753c3a7862092b71c675275d5b863428ccc8e3b126c35a46078d16181a28dc5d10fa6203228bc5810a36172c28b93e0875b187438e868b075a180ab6fc49b0b915b761589548898b173c1c484c4adb705e49cc865f26fd5b660a9813aad270fe4b4956d784aa2072b6ac66510395b1eb638752ada704641a082dc903b207419146178d16185ab68c80105b55a2eb45966cacc7173cb3156cf82324502b66c3af07015b2e0258049035950c6a1888d8ad930464b4a56c78da614fab62c6cd11655b0e103882120420bdab60c60d11455afe08c951cad7b239c3b254a78ade529ab51c1190f4a5a8ab5dc67305621a4435796b98d665ad4b5483e52d6f031c25256b580ee02fc9a4540f91b2234c7f78879281d5ace33888a2ad6312a4436c68110d95ab60f28278a767122c9d95095896a151cb569094ad5f16443b656ad87fa156ab55c3492c495aa6149823d2691185e3388616ad4f0f942525601895605ac7f796011042543419556a5aa4604841668334ad471ff416e56a18e860944afb569f87fa1534ac455f787da57daa53c6850eca23949bc966c91ab05e42c588d5294d1a6634c8599256509a6134826f112d5a7643084c8ad3719a43ca55dd8562229238fc48b2bb91a5638f8694ad330af4170569782320af4b4ac1ef28463b6e76d82e0ad271a3c245966729ca10caa8ec2bd04a207bc194951d05c1574e23a95d2ad2307bc1a590f6a75f0ac49d75525aa4a0652b47d3a50cbe0a62b46d2e51125185e30b86ae8d131a241f69384916b0d1c45a932aad1721fcb13c3f12c4d5a267a886332bc91dee06381b487ef1dec1fb560b8ba2582ab43c67f27215a16b1c88d8a8c35184b248080aa571744a9556838e4212d409c858b0a0d0b2616382c88d6352441ce83dd0d615a06ae095ed0d6559fe0bc93c08a87100c2a1567d97560e245f445438b1e150a9e0c58b212922d69e088b4acf71b24266567982d24b0ab3bc383285559d60638292ace752441ce83dd0d5959c60bc95daacdf081c9c8566d8ade3c7ab35d379281d59563a192bf2ca959a60638f72accf122cb1f95fcacbf1a1cb2f5665853e2292970d2e12505598eaef88e4acc306d40d880950191597e3428ccaa74f1a449d3565d87b61412b2dc6d30a1958662838505096e0eda8c2c5d107e2582a25cc5070a0a1b8437284b9096e013cb0c458d8b1a46127cdc16b1f35596645f8cf08e371c6c45956578aba5062aecc48b2bb15956b1b89b6ac33586433055fd8cea122cafe5653891659461fc8436ac9f19ac6ec564d8d92132298fd31f025141260c79048ac970f7c1ce5649807e00f42f856478ac23c7a9bac4ab26e95916032802cac87174434083f1112d590624893a4ac7f1184236563d814e41fab1dc6570dd5589616086f12c4952de0bc94b68d2b1a5430156398de21cf425487d4ac6f18fc3638322ac6b100c2a1562589525892a2ac5190e265152b19c6d30a8958c60c19056ac5f05e49b75529aa523f9ab16c7110c0558ae2b58f1eac530fb444b529d8cd61a2494e56278d12225ab12c70d1405588e0b595f2ac134b9443c84ab02d658223eec04d009e182a104c2090fba1ec2b10c3ef082d587e12782769fd705a40c841bf9fd606fab0ec033006e13323eac5d10fa93c2e014802b1e15586e4308804ac33097c12d802cac2f100c9d25615a91e50aa262c4c52c27218436556118ba21a0444b560f82d657bc38b8326ac1b12d437554ab8aea52aab05c681270952de2bd94b6872300ac1c894dc85930b2401656098a5e190419355ef82d657baa87c87925ca543ab03d28f081e4232414d21d2bda41d23d9c8290f65581691594f12239580e255816b2c0257ba3eac7091fdd1dfe3ea877eac031d0c43e88831fde4f4431f832aabff0f7c1ca55f389560fc4297504b87f257ca34dc69b209557f61fc8438a64719d499155c38ba2570a13bc0a70cde09daafdc3ed083157e688e907503124682afbc66f112d57d60c791a08a630fc429855f3891211ba217d11122ee060c8354421884210bc33055f18ba21c2cae1c2072b8557be25583ef0a5d57b607680b2abd7191432984328c0b186438886048123024488255e98dfa186487e85ed0bde0f541bc8679072945e688a91790306))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c2888d86875719bc0538f1085cf19cc12d429781ca36442588741149e29441738d6b1b0e1d1c6d88705052e216443088790df222bcb9d863d1af21b2c22388a505720aec9f0865b1a1d0b9e0728d91260e21e4445887d10d221fc42883ef0abe149c2ce82e70cfa1a343478db11af2166c3828479089e4ed42d980b5024a06e40da42e781ca3644983887f108e0fbc17383ab1b520acc1c184110cde30d21d5c0e51b22157c25886671e222e8c0538c3485cf03946c8930710fe1f9412d86fb0eaa0cf423a86b3053e0ac45d18c352c3e32da14bcba30df24b5212dcdaf04b6368c3a3829684b7096c163d2711b61096e5278a511b0e096c6cd82c71ad6126c33a83ab1af20b9c5d143ab839a160c2238efd1efe4f82173c0e51b2258ac9bd88dd285a30d2163c0e51b22096c6cd856d1b0e1c140e686f128120cf4b6e8cb70d0e4cd41ae836d062a343a12dcd870de203946c884a90e0a1cf45278a510af60734b6f8d6b0cd6096c16385cb092212842518d792602532c2b883ed0e6e01ec35286230d5636a41ce876707125c24b968d0f043e48e41739212858f293c528850f0b82148429186b70c1a188c97e8da884b715ecb6f8d6b1b0e03946c884bb0b8e1dfc2908d79072a15c41599285071236a2107c57b25510396389820f01ca368c2c08a4f14a2073428c87310e6a172c316831d1d99083e0728da30b02293c52886d30a32140c2838133299e0f5c25194ca81cb03945278a510b3a083c6d786730e261bec3a98c351746096c2c58d9b058e36a437b8d872c8e0ab443f850f0d9e1cc43069422858f1c4c1d5425b841e36bc38c8db10df619cc3a99137174630d438980e50ad2096c1638d9b2d3e35ac6c392dd1f221be408c88451b5221741598383099d0b1e5d187130b3a293c5288527058e36a41d5c62305663f642f5851f0aa6109435b42c78dee361c156d647023212aca84425b986a143c2d787310e6a3f64a4983631b5207bc8c5420f8ee21c646d841738922533a072c25b1b3635e425a820f149e29449618f2702e6100c3a480e50e261bec34786730dd619840f082ce841f35e46d7820f1b46164c14bc7711b61083e6bc8595041d097e0e684910b95096e6c38d790b2a096c107c1cd0922083a12dc0e51a1e35e42c98db10e0e12ac2ca825b1b46158c3b88daf04be14a49bd88eb0eca0d7465b96692d75097e6bc85931b62039468787070ac612ac3a0825b149e294431e82bb0df2084c36588e526f61d94a0c835d02d21a3c96c8cb684270aec37c89b681cb03946bc420f8a32172a072c13901ca0c5417f40e581ca08ec11e935f0daa1972072ca51149e026c09c8595202a086c0118027058e083c9a585050426147407242138272009c011859502f606c2107c72102720c0c5288a4f0b2a0eac07281b501823aca072c72102720c0c2ca8161010203940db817b0e9212d4b41872d0dd5026e09c87210b2a1a7406392df036a0a5c12f8213041e0ab4a2494990a0e026c1d586e905321fdc18142ad82c602041ec83e308d5097e2ca842b272e573c1d7825f05910a5e063869d01e603c4b47425b8cfa096c65b86871b62165c899425b8cfa293c52892d71b621a146bc80c72e920a5c2028d9b0e92100cb0b8f2725d20ab412d94d126911016ba48527080a1156011802702f5101614b974925ae36c43428d79018e16547b98d6b080a087422a84750922368c9a295ce88ab0a5c202821d25ae36c43428d79018e165433e846f0cbe573a202c29725ae36c43428d79018e165433e8a4f14a21c8409c81b52b760eac156846f0cbe101414c8fdb28910ab696b8db10d0a35e45288a4f018e0a5c09c8595036a56ec1d587212e923dcc6b5867d08ea124424a84551b4602049a2816305321aa425c4297ae924b5c6d886851af2031c2ca8f731ad619f4156829708ea12446d1934505314ba6063859508064b9c1d792e8a68b05a496b8db10d0a35e406385950c7218bc5278a5104b656cc61a83af25ce366c5d18563014e14b49a29620852f0ab4063846f2b72197c11e8296ab771654add846b07c6058c24a8080ae934b5c6d886851af219f45278a5125b3165406382b105320a4c0db81dd04be4b64ad947db84720774146821880171ebc3ed800aae8f021405c57458dd6044c29c817aa4d749aca729262ae8719ccba0c6fb0ea54bc6053866f25e15cfe2558d9ead3b5a74402573da81a3a1a8e9c50f0986474a9ebc6752bb61b9c9eb93a6ada3500c1a681ef2da22362b9dc4b10ad64a0a8c2d18511a55ce60b583ef2c4214b42d38192a9d705ac2b094eaae6f15aca04571d8cea5c72b9ac3ef112d46163a09184a74f1d2c9d355f5831257d21c8c67907214c8e3a49322aba31244ae8412f80ce04bab74c7052dd1505e37a9416ad0f1c0cb4354558aea5152b29c6752ca5473637a91ccac2f163cb0b54238cd2508ab99c1db28ad5cc69908081009211aaacec6f32b393b7e334942303de3b7ab97c6750d5d359e33284a91acd5cb61c493af114611d430695a1291e4732b95ccdf19f60e846665729acc2039c0da56c797f60d146484f6b9ed6470ab61c2c12d863bcaa4ac5790a965ca43a996c70d9a194ca4a57298af2191432594950db614fa9aac25526aa3bcab93c5850ed55c9609d802101915c8e010810b019206caa5cc3e30949) (ReplayFast.packedGroup 6 0x1cb427a51818c8a56da845c31527512936037806d007600f4039895527ce4b245664a3f8b020734b304a3986962542516d23910fd289e9e688c692d303240d648d1a8623d42305c62b0c5a0202244c48911a22914305804f003e0124035850f0a32567c4b48a331472289c1ca8a2d211645a451f8fbf26ea21fc52693cd263a183430c88cf01c945a62a59742a11715c42b58a5b292a28fa4b4c6fb08d617043a986452ac912264688a450a321222304d2932192110c94544898092013c30588d1148a25a42448a2d0c1228fc51c973b10fa2174258856b14ae01342878a330de2132484583a11e660392845c8d1148a182c027801b00324a2c2e191b7123a05ec0be91808c1328e48458049009e182c4688a4512d2122451685491466182407283a1251643042229286a11725a4468849b14891226244846a92d3289c4688a450c16013c026801f009201ac2858a2d24e2296c28c8f3314660e5451c80e5056615c41d08a4d071249fa468c60b0eda296c468877114ad234630588d1211619cc37d89690ea5422e0248f7292d30124305804f11a2167434784730806154a468c59d0c16019400c806b0a1e28b48b488d114b61dc452b8969123a02b49dd8a27094a11e484553bbae3e28cc51f92178df20ab28b4c56911a2296a8b3c4b5298d2346305876c8d1b01ac03385248c171a3452688d1145a426c51388d1145a182c2ae806700d6143c2928a330b0e4dd451f509b8d1e013c02483f92775234684d868d8c1629143468a57003a01a431191668d1b00743b88a5b0dfa1c3c34686230ce2557c2f688d10e65459e0f99366a13729343058a4500ce01ac28785251466162c37a8a3f2c8e12ac43e885d0992046448e460b8c16160c516460b8b6a16ec2ae804f009a143c30585850b0215ec52d8a39147e1c14258928325c221f443484e50742039484d8443242e0bd414289f1253e26ea84dc04f009a012485582f513e21a2cae3460b809e0124025916722d2110c84d46099472013c026801f0a1e12a438886090c16183430c8645149a55dc9ea86f525fa289a22bc68f0c96115c356446987b20f8c234562d8c3658b2babc8a126f25cea7f2c23b043107a6025804f0a1906460fe84be814b12d4389963a81430464ab588dd0f8a065405080a50322236442e88db0d9e1bc433583891a1e505c9d084cf045e0f4c0f484ad095e053c7f257558ec644a2ba9c38922614b461c492d0aea3190413c574f8b2a06c2abfc04f2afd5d36924907f031e44a29e1c345014e4f0c9f2574b8dea1312ac7c2bd2b1d4f961a293e4a49f493c88e84c324ad206647292bf11ce200447487e50d9e19a412882bd067e1bdc0f7942326a209cc16d92d905c217a41e6823310312a8e3418aa2ad471d0425586f92d455d2633683511ea15c6612792bcae1f0d64b1252d1823244c2229c3f12e764b442295709831241c2b79c63b0ec9420641186bd072d14c62588530a0fb41f42d09080aa4b549419456df87ae0ee2b61c2bd0de62072b5dc25110395a7eb798298ad371c249ac568fa5ca3bcab1dc7492c76151a9dec7030ec9280e38596c28d8f521c96096e88d7312ac9de441b8d8a1ae435f86c71405104e20d8633082558863359620acef236cb34c6cf284558ae1a38624ac3f129ca2d5615868e19b4128882511ba05ac7a886bd065158362e7874304a25a6aae8c1c506e136c63368db0ab9f0fc43ca4aa386ae3bcc1038aa3050d0b2e36a833484c30b2c130833aab97156c7ca55bb840e41929acc68126b156e615890a4a60b0fc498255b38df20464170556b8cd64e02a90c7492c19542641193cd2d0d209e36486c106b6209c8e45499836202540da4b3f9eea2cfaa47c3f92e31402e2e7866720163ee21edc3db076d48e62e79238a267199c89991cca86f076413254258cea126c9eac3fd0a9210ca9dac41d0d594e9e35686af01ea12929cbc65f08654d2642b88f4a68b192c32986aca5d305e496552d984f2035c13952d787fa4b9c84c52d58cea1554b4952398cd245fa909c6850d0e32aa8e9c4032ba1462e66f841f1a7d44cea47970e9d67151c2dc85449b630d1c7a84daf89864462232c65f08ca0a726d4c2552c4d368e9998f1e9b370fc42b784ab10fe14a26c8c4ab07121332461c8c323b9361e24896169af3156ca904d6b87125854a0b484f8e7e0b0442793509a1f47347648f50996f15748e94c358d224c8a5d1c3fd0a8d294602380452d0d293e0198037099d0ebe1d7850c915f19d49d3488b8ada572c45c45eb8dfa17aa3fbd2a72dd11a9631186b48cfb11e41f693168bd71a3438782c68b273efc43f884707de0e24333942526e912e6234840587b20ee2173c78911350b1e33886232abe3f642f586ad27aa1cca14bc3e52ad5096e201971081cb0a5c6d182c701ca36441738d9b0ada096c14b8da31746361c1738d9b2b3e35ac61a866f014e3e447df8da910fe0acc423967685cf0a5c6d1825b2e4215ec2a594951ad612ec3138db11b52361c1cd8389250a1d8c930429797460a5c1738d6a852f0a5c6cd94af04b50b9e0728d9105ce096c6c38511095212e42028c3489731be408c84c910c61f1c3aa833d186a029c25c85b1032d12e6053866f1f221be408c8da90992217c42387e50836105c1c18641286d101637f8f911b510a5e17380e51b22)) (q (ReplayFast.packedGroup 6 0x32ec9f4864f13d6196414c8f0906d23eb40cf82eb1e253c2651096e6997727ac1828f3b2b7e3e624f5cf090bb617540fc8a1d1aba1dcc1748f5b1f96175c18289eb143a357432c86e71976081c19d8b4316713c262eb85db060a08842ea81f9143a35743b98f7b1eae0bac784901d05aa3baa782c3051aba3cac50e87732b7e3c12795c64f0cb2175c98d9537052928866ae8a1d1f3a28841ab8773060a17542eb85db03f23cac1108fcb1eb60ba47ab4f2b8bb617540fc8a1d1aba1dcc18295bf1e763c167e08f0505d640747954f3b8c9e196479d4f9d8da2191c1a98754944328746ae8773060a17542eb85db1b5a30e47bb82e903f207bc5108f572b7e08827bbcc390baa36b43b985db03f23e7276ccfc105d23e62510cf5b1eee0ba4a708f56943b0c142ea8d591442309433494ad143a0a7c32386d10eaa0cf41a997771a26508c1288ed8994f1b6436887330e6a057c3054a21860a5d9c6538a1d1abe30941279763067a0a7c2ea8d590ee61b6436881ef1fa21f8c4198a2126215d9e1588a1ca95b1dcc36c86d1144318343994a1d8ee6193c32383710d661dcc36c86d10e6a058c3998305143a2884079860a9e2f10dc2ad4d5d860a175478b8d590ee61b6436897670e661834bc48d5d06a63094bc38d129abb3c5cbb39789067a1dcc36c86d10e6a1ccc18285d71aba17546ac864f0c8e357c33286ef0d665e1469094ad2f155e1618286d90da21dcc39985d51ab2357c37786650c1a5e12bc5c60d1442122c24f8d2f28fa233c28f8d40af131b6436887730e661cd41828a210c8e1d541b981632eeb193c32397750d655dde18285d52eee3562bc2cd0f1a6d5dde0f78c24aecf3c5cbb183651e8a0c1450e8a210ee61b6436887330e6a1aac12382b71fc6277c2d88d52aec70c1450e8a210ee61b642ea85db0da21ccc39a82470c560adc04081f702be3bb29f4c5d70bb608e410e4b45968a0134327865927d22d12b63c08b0fe52d163738b44ad8300ec2ed85d9012a041401656bb8c8e018aadfc6472d81541616096ba9fcf182cbb24f8182be5564a9f4f178ee63c5c7d84f3ba9c23cea78bc5db0baa07e43b983050bae3bdc80e8f1705da3e041108fe729c3175c2ed823d04393f9e32388a2837b1f240de4fa5951e5b1c6d94f9d83de3d6a65dc35701ca081c65d47738ee6193c3238f9d0d5d203e385868306ae203a7cec2451f3a05943738fa50cb20ccc14f86d10c8e1d543b9830b0c9e175435682b700c60f8c9f093e7169626c41a697849f4b1dccbbd4f9d8da21b643b987309efb0f341e98ff49ed3175c2ed94e09e7b175c2ec83b90b0e0eda765cff10bbe3da25a2cb392bb527ae5108b45040e27aa744d5051dcd2ce60b8817526d9270637a97768ee73b2c2ce872f0bae0c142ed8249043a183432386d11e7a1aac3b9831d056e5df47be4773860a1b6432786570dca17542eb804b0092013c4848a2116722d14236850915562bdc1d08e8920023e1c76890031e3a0f3c10080d309aa56fc4e088f30dde1dca7b6ce411e7f081c69b4f3d8c563b2c39785d7060a176c124821d0c9e191c3598efd07b63cf479f83050bae012c5108b4513d6544c1038af71f1e3c2426d8f869e7f3cf43158ecb0c9e191c35984a30bae0c142ed8249043a4cb49808a1d168627a456682072aca3baa79ec64f0bae0c142ed8249043a196414a4ecb9d96175c18285db0492087432786591e770ac414a4ecb8e5e175c18285db0492087432386d1063a542c7d28f6d07ca1aac79e8f3b1e7e3f9c7ce85af05023d14bb18eca9e77175467c89e913d65d9c04080f31e753cfe355831d0e5e191c368828504fe3cfc761976386c603cc0248f7d8eaa51f279ec5d50bae542c39783050bb6092410e86590dce191c3688f3d1eae0d8c3aa83332ec63df27d2c3050baa175c73e8e7919e6354c1038f5703de321279fcf3f0b5e3e927e5d76719f1376e12486d90da2376cbb74f3d9f1e16bc79e4f6daa161cbc32c86e70baa191c36894f706c61d541998fcb2ec63db42d58f6e9f973f3c2d58fca9e773dbc2d78f3aaecf07bc6074305862a0c1436891372f121b64373976706e20c04ae3975aaf13193c32386af2ef65d9abc3d4232d1a521abc2d71f14b55e0e0769781aaae02b278ccf191dcb06240bf8ee4aeff191c32786ac860b0c54182577d8c9e191c1b086b2aef7193c32393ecaec75d8c547c34d151d5de674f8fc5081e3f2abbbc6651a1d59162ed85d900da591278ccf191dcd5dce11c9014860b5d9cbb983050db21b9c18181550c9e191c35986af2eeb03cca3e57718bae176cbb857738bae1b6437385db06020dc4bb8c2b50562086a77bcf611f620b5477b576f8c9e191c359576d8db21b4439a576b8bae176427c83b8aed33d5c2ef8f84aecf1b6437382b50562405418057658c9e191c35757639d0a07bc6485761806a08b440b575f818a11babaec2bd06860b6abadc23d20290f6e2eb85d907b55d662af8e6cab8f193c32c95c729e55c7e15e86f704a207bc7e88f2505b554ce0859532ab8f067c14c55b785a60b548f1556582322552a63d4c70b6216bc94754c7a37e16ac8dd549597f6046472154318c9a1954357435f86be04b29eace7707de52729ddc3e30d691ece131817526dd0d7e3d9835ea72b0f8c9ca53a9a31246541359056a6eb) (q (ReplayFast.packedGroup 6 0x53c02182a71fee14dc79a81090a4e162c4388f3d1fe2136c5ea945d0b5a020c0438ff3015e3a8a438cb33077e07dc7fa8043054e3fdc29b8f350bae17647f985ad10e20fa62c783bd07d107de02182a701523be40af858b0a4a0f8c3278647201104267fb80a91df21b6436881092a7e4cfc39a410980860a9c29b8f35021202a477c803b003600840578ea302fe061c7a48fc501e60d8c653410981523be44438f4903ee010c15381090a6e3cd40548ef9110e3d2475181871f8a510c1b1976c821302a477c88871e920a9c32b8108910f3fdc7f982a7008602a477c85371e6a53fc44394431fe9221e0548ef90a1e0f3c7f0850110e3053c07f87f50a262854a8c47f58bae176426884db2aea3fc2214c2830fe50a9e15384288f5b040c9b644299fee154c3d68ff7008602a477c86d90c9e195c37286470da221c43fa83db0c5a18ac21486b329a63e04284873500964cb2214c429093e56023fac7f50aa921c62ca80428f5b3fdc021864f0cae175c2ec859b0aa64eccb29848b2aea58fa214c03b0bae176424c848b0852166c1db87ad2a26012c08181a71fd11fd636c94f125311ec6054901d1df11eb636c86e50b3606ac284478d885257020fbc0eb015a0084a3a40439fee010c7fd80a91df2549c2d48f4880873fec0fb878d1fea1ec40548ef90db21b9437386d10086149cb1d95b11d461f643d68ece8fb30124b6047b189a2135c1068ff08f5b3fec2eb85d90f5a56646fc83bd08963fc23d6cffb087e3b0c4438572841b175c2ec96de83d731ac0538dca80871e347fa81f71ff602a477c86d90dca17542ed901d0f5a3c6c3e585071d46010c20281450a262b645ea8e4f18d621d40518793044607ac106478d83ee02a477c86d90dca1b9c36894d92c761e34a938f488f1b02a477c87ad1d46057c1f1852509a2536479a878d01aa21c428047ad8852154a3c6c17f0aa610a475141f783ee3fcc7fd80a91df21b6437286e70da2169c2cf8f491fea53643c641f781523be40fb8f490f5a53e479a47ad81523be436c86e50dce1b440b4878dac761e323cbc0ff080a04a23c6c6570c8e51d42a98021086e4fcc05641f781523be40fb86df8282140680e8f1a83ef3fec7f980dd01523be40e087c90f9a1eac7f681f71fea54fc07cc0a91df203e40818f1b080a54620fbcff31ff602a477c83cf0a2610140fb81031e3507de7fd80a91df200ec32786570bae1764268840509ae3c6c7f8804b077a5d7c9b6412b84720a4480a40a981523ed416a8f650baa176c0fc40a982561e5c3d681f71f421e347a487b101b602a428086470da21f6412483e50dbe0c743aa83530ea6555caac817b0a6e28823ecc1f72ec91b7e32786590bae0f94b5d831526020da47ee894d122e3e141038912815303bc0748ea31d9e1b7c04280a88f6314043d681891d4656c47fb45018f623d2409587971e6a140475181830fb20d9c7d047d981ae1b7ca9c47b19e6a1404751812b0f2e520450e86df0fea3f12280cf3519761eb43c6951f1eca14043ec822b045e3e843558ffe8a031eb42eb85d9077e01746ae872f1ffe3c141e385011fe21ec41db87a1087e1174a278ece9abb03bc01c8ff51efa1f2c1e28fff02ae3fc41249320997701147898f691f091e363c68a1d85ae547c7b247d9aa3e3d9416b8fc50fb21fd61b08fa08fb300cc7a4814701b654bc9dc47ad83ee5dba3c6c3631f891b7e2ea85db04d63dea1bfc5b9144107de0fb8f6505ae0d847e241f7848a17542ed81f6841b07dc7b2412b8f5a04ac79d8f6882571eb40198f85008a083478d813f1eb614043c6812b06fe3fca095c20d1e3603ec09587ad07c60f5c7fa827b1fe10dfe06f80dd1e1e3e82095cf85041a3c6c3d686d90dce1b7c2eb86d102563fd4a89837f1fe21f64a36412b9f0a083478d87ad02ca04ac26884051ff616ec292412b81f604fc09587d985ea3f7a280cf1b0bae17641df85010f961cbc7ff83c71fe20ee426888bc8f970efc36c86e70dbe175c3688ff5078a544c6ae45018a023fca106c20d1fbd14061e78eff0e5e3fd2106ccbb041a287476782a7060a1d8c0d58ffa854f1b643278768841b3e141068fa1044e193c3fa86d90ed20c143b18ffb03563b3c06882a6841b1b64327820d0ed20c12106cf850fb21f2c32c86e70bae17643b18ffb06ce0d847a48fc50666051c0c58f5b1e121aac280820d1ffd3c267f980dd1e1108367f885f5041a0d640724cbb9f0a1b643278f2b1fbe3ddc65d4a219ff63f7c36c864f14413dde7ef82e50fb217542ed8f5b1eee074c7bdd4571ec93ddea3c81ab1d9d3d6e11282271eca54dc7d04f2b85ca1eb4795440589a2175c2ec84d909c63fd42028ff09e770bf41728f2ba02e3c6a789c04500863e1417e8f1a9e1f0d9c7a44f098372541c0e14f05877e3df41e3976b1fe13b6604691049d8702142eb85d927b255847f9843f0896565c7f84d5d86fe3fc265dcffb14431dbc3b18304943b175c2ed827d050a08847c249eb819e036c76147738c9e191cbb887732eb61aba3b9c2b10db21b441b4873329c2571c1b84369862a3da2182c30513d60da465d94e11e090da61b489eb143a35743b9864f0cb21b9c0fe82f505d20a747bb8f0f034a0cea1b4c9eb143a35743b9830506d207f479d95bf1db10da6510831f0ee6357450e8fa5060a) (ReplayFast.packedGroup 6 0x1bec3b88ba482131c2c28d40fd8d9a03f4b938ba681fb1bf45d086fb174a19945cc86ed021203f45cb812b173a368c1a68b5082572d4408480fd172e1bb437d8ba517321bf45d08153173607bc1a683550256057430d862b292603941dd83a123c105760ae86b4825704ac2dd85c124b1057615a81fb0af6479207ec6ed0df62e945cc86fd1742054c5cd891d12361b4c2488b5102ba2e742bb80fc82bb0d34a048b9528064ecc46d860d2cd1054e48e891b0a32054c5cb857d02e5054e28c891d123604ac2c094ce8257199448e891b08ea126c25084a3172a4c0409541098dfa2e8437d8ba50cca2e6448e891b0dda1b4c366855d02122e6c28c8503299e0f5c23a849b0922128c9808b95172e04ae39b838903ed04262ae891d12361b4c2b8856d172e2e7424880fdadfa07342e58b1b1efe1ca435b40c38ab62e8c2aa405d80ba4a04221927e80bb112c222927c80b71b64327876f060a000c1c195290ec63c0c80f405182c621c2007c05d0006035406782fd00b63a9c74586ab02563ad474c87b11d4a0dd42fa800f1d2203f474980ff00a2030c1d3882b2a31030e3d88ea509a2138c26d8eb11d5216ec1f188a880a3016c06a800f1d22017475380cf1d160bf40958e990d563ad43d88ea50bea014400183750092032c74780c309b63aa41f18f392a6e3a7416a8e9681fb000c3d88ea506ea1f640d48e8f1d62138c061d57d1179003e06a805b05fa3a9c3558eb5019e3a2c0958e990f623a942fa8051009254cc0074051800617542eb803d1656177c74b400f801e00ec202805b01aa0bf40678e8b02563a6475386ab1d6a1ec475285f5000654dc74b85df0db2193c32c86e70baa175c750833b01ca06ac061876f021233d2007c0d500b63a4c17e80cf1d1604ac74c8ea70d563ad43d88ea50bea012400186d90c9e196437385d50bae54dc74b85df001e2cac9b68ea1067603940d581350ede0a9c6aa400f80b6035417e80cf1d1604ac74c8e9703a6000c75386ab1d6a3a3c07e817d0f623a942fa837500a2017401b8083001e1df441e87bb03560e941d3816f0ad63ac202dc05b05fa3b6415f405b80b60bf43558fe080b7033c3cb820d1da2000c17e86ab1dc2176c2ea94591d7a177c01c80cb0bae0f8c02d8eb90f6a3afc2fa8b2d1e7253cc76282ed1aa9016e1f181530006033c3cb820d1da20dd417e86ab1dc2176c2ea94591d7a177c01c805d01961b642eb804b02b2020411c8ebf0bea384402d95410ed620ec76e83050ae20e9a02dc05d00b622143084153819e1e5c10682fd0bb61754a2c8ebd0072193c32b847302ba550401c87970bb60bf42ea9459019e3af4106815d009610fc76886ab1dc201740658ed7091e082c75f823904a60204762815305aa3ada105c00306ea177c1d2883710621f2c1c6415d887e033c768800305fa1aac77085df0db21b942ea8eb902ba0f8c2468ed70a12136c72781bb17ad05760678eb900060dd417e86ab1dc2177c02e80cb0baa175c1058ed72a26136c1d18e5715c620dc2fa88311d7e0e349f48239098653cc040815d1d6d082e0678eb90006177c17e805b019617542eb87b51d7e0e942fa883b165a1f7c79c820b1d891ed602693e91e7253ca106c00305fa1aac06787971dc2176c2ea94591d7a177c065804f041a0f5c3d0845b1dba1ee42d487b48f73033c17e879700061aac77085db0baa516475e85df07ae1e8422d8edd2ed63b5c2d18ed700061ee43e5c4c3203a3ada3dcc5d5092238c23dac03903721b6432786e50baa3ae42838f3929e63b149f48ebf05da35340d7904b28c51ec622e87a08f5b000c1c18ecb0bea5da23d0c5d70bb2565a3ccc37507451e5e76c82fc8413082409342fd85fa11844f546df81aa51c43cc86de8f270f1c3c946df82fe55b2280c2f904a6545208dc0fd0235136632786590bae176c11d821b264a03d49c6440580961eb21dec6f72d290dfe3fc82a285fb036c06a8e9a85f3011c0228f86837f06fc81942bf81ba3b52153c359060909ee04287f284a70bf47b441ff895213320adc2eb2ad104261ad830481f30be415f40a984a6010e02184d709b23c72021d00309c63c82001c00300860f74a7e4043800653f41f0977e80073fdc021800306fe3d22001c0a91df203e479a94d91fea000c1e78ff3203a1f2a001c0a91df203e479a94d90fb23b3c08481b90086000c7f985b72b623fec7518ec30f3e3fb480e815a800702a477c80f91e6a5364084847501523be43ec8ecf019e3fd432786470f623c6c15380a91df21f6476783bd10de07fc3d58003025107fe02085d70bb621bc43a879d0f561e4c096812904460b94003821d017207fc7c240f98212010c07c85b70b6a3fcc06e827b077b3fd47f983cf008616740548ef90c9e191c289901d1e360a9e3fa86ac84f7010c2ce887281f302a477c901d1ff603e408481b91e361e5c3da887702b73fec78d84051fea010c2ce85cb0f96144a07cc109008616740548ef90b8254fc7f980f901ba55e2084c0a90dbe3be2057c6d90dca012c02785088087010c0548ef90bae1764153852702123fdc29b8f35015e3d240ad85010b1e068c0d083bd1d9e3c6c7f8808b01fe05bc3dc87bb0f5e1e8413d92b11fea3fcc438c3e30a491406021858b054d02be0548ef9015e14020fbc3ed0c1a1782057c1f71fea)))) (q (q (ReplayFast.packedGroup 6 0x143c1b881b926be04e415c82ff03fa13044638b2b129616ce37c86692d91130645088a7112a1e242d9942316290e3637d82a700de01b4038807312c2005c32e941f062a528c34882b10d3619cc306850f28de14941b8899f0d66263c0dc8475027216cc17f888d03fa289a052c0a5071a52cc4d3438d85ce0e3437a85cf054e1c1c01d803d04a252cc19f81ef109e1b8426090f6871b52cc2fa40a5854e0d64160870705ca0b9c39f806f00da004c00a807100e60cf437f82510c4a208441293d10f8a23b41c685f504a61bec167876f128a159437c8119165619fca008765095212ac2ae85a915c22c0c7f580a4871b0cf4153835905ce0e34031867514fa0e24370438d871a5bba37fc2a706b21c1c17282e70072004c00a803f134e1d4c37d96ef0aca0b3c306899f0cfe1bfc44991cd12da594c2858975294e26223b7c33d05ce01bc036807100e6094c58a89452b3e29d4b078b030a9611923a9c9a704a6265a37fc2e70dea173c16082a706b21c1c39f92a725ca1e943b2862527f212a4255855d02d2260c05289888dc3269c312968d257117c601e803f0cf217c234dd743134d16de1ac83472a090ee6a018ec925710de61a9833685cf0b9c4fe8379157e25ec2db8ac700c6192c33a8a63125a07bc15d86ef00de00e4009803d014e41741dc83552da21564a6d905f05d641122dbc6fb0ce61d544bd8379157e0b9c4fe82a72dde0d4c3068a3106b25e1a173c69b158e1bec1bc8abf00e201bc0368073002e19cc4bd85b71572507c18a865d05624ebc287860d06e211d4a1181b905ce16ca2dbc379157e25ec0f7869b158e19ccba0807100de01b40398017007200f4acf8a63125a029c83185b7275d1a6e1bc8abf054e1dc455c82b1062a5b8c4bd837114c65544496860d0cef59a446d956a8c230cf499d8fc714a917d601f82b3166116ee01f82b3132d161e54e82b12c5a186c14c845d0d6915f6388861b0e61159630d96ee8a573ccc4cf451b8e0e213a285c67b007200fc1fe854d0875119601d803d007e11941c491f3226207bc08c890c88cb00ec01c8997128a10f60538119208110ae1c481ef23e5107e2b69408880b380c95c43b9807200f40539060874f173c81443a58cd62332153d313054d0e36306978686ff53b42954309a1de58c48b742a7854e0bf64d68acd2aca25541298b370df200ec01e807103de29347c88a832202153458782bf06a6296215fc34b02d65472153c955135a2b3401f82b300c62cdc33a8f9115050a3681c90e502fe436a0fbca4904a62952095ca0f04a6286200bc55d0d3607dc040812b159a0a3409581f701020afc00b8ab30ada2aba12dcae10ada2c0210bc5cf270a1f847e84017818e005c2ae961704b60ee420f8217054d0afe14680c7025607dc040855d2aae556409c908b27464b7c0b4838d26960e7c5188ac3125a25ec15e83150682094417f832903fa5422146c12b03ee0204146946b0aba07dc0408017057e04e417e934b06fe0eda15fc28d025607dc0408a890ae22aba146c12b03ee02042ae869b159904ae0fb8081002e157434d95572ab20afc09c812b05fa0a341bf83b726960c245548b250ac22c3a184c30915f615a4549428d8aba04e484581cd03620a340bd43a38dea4bf21c6d08b02f50a36845801726960edc14695890a964f1a146c65f056210f2095c2bf21161574aab9559018e4b7c146812b02f50a3615f855d018e4b7c14681f70102422caab9559071a5c441cf83a32b1205ea1d1c55d0d36031c96f8139036a00fc15983a302d24e8c34e908b0aa6156c3a49683096a19cc37d82b12dde0c543aa82990526571ca3d833d049a07f415c83a7080a0e940538a2514ea1be4b5f43a592ce0e944cf4405807600e408c83b58ec640ea1d3c94b12360e96b438f5f06510e8e5418b37135a3e444aa438d880605ea146c1f7010200e401f96530aba07dc040828d057d0dfe20f82170e5e0bfa184c5630ade2a5a146c2fd0e4204e400b86910cea3b4c1db850d08561b4c37086e90dca4d7c397972f00c61ab41468753083a534217ec7210272141cb0c86e906110afe0fb8081007200fc2ae869b057e0dfc1c6965305fa0e8c5548b0f0aca509459243a3807200fcb2985670ae22a4ca128a96871b2a0c2b3856d0ae229bc5358d8714bd0dfe2ae869b14ce2bcc01c803f2ca60bf45468ad50ad2509456d42bf83ee020415f8379807e0aca17ec2fd0ada15ac55442fd871a2bca15fc1f70102005c2ae869b057e0ee417e837f06f2031c1d185670ada142c57d43a38aba2b542b1850b15b50de61bf855d0d3607dc04082bf05fa0de456a838d8ade2a321bfc55d0d3607dc04082bf05fa1cfc00b83b904b60de45468ae115ce0fb41c4866713060dfcb05889325710dfe12682512c5e28da1bcc55d0d3607dc04082bf05fa15c454e838912ea00f401f81ef0ec647a217ec017077200e401f855d15e62d0c59b838905fa2c3c12d8aa9074242144d680a712a90bf62ae856b0abe2aa459280c70a150afe00b855d083e1a5c94f8217076a119406393a5054f1aac14942538dfe19da106c519283d082e02680490cbe194c14e41f7809a0124025855d05260bfc1b381b483a70dfc0e0417387aa0de20aec171059a576a0a9c3d1266d04ae962858702725a0c063934281fb03f45cf96c5174e) (ReplayFast.packedGroup 6 0x2514490892d0b9e19a42859653126e5a2c493452b88ca093c34382530e8a1cfc00b8011002a19bc2958945125a19cc2e7838900064ae444993850d120fac493868f0cc252d4132452b8cde1194127868704a61d1439f8017007600e40088015014e14ac18f835b04ca16ec55f8673290e04644118e8f1d1a5c0c44b8a9d07d64e4a2ddc34503de5c54a43452b814e004c2628039007a07bc7c8905d06a628c2262c253007600e455f81f702320d4c1a5903888cb005c037806d00e201cc4ad94b306a624444dc89c504a6005c4ec86f702323e4415f89bd0a162732206c2d520d90b9e37d8754854f4ed49d3402f869a19ac2e782a6802700bc33580130e7e005c01f89c50d0e0acc55f85cf12f6093c1a682a783de0b9c95c940311b61f94153889685cf20cc46c9402854f103413c425b8d1658b2017c0130e9a018c33a8a628027004c3a680630c9a00fc1598017054e119412d82e71602265c4ec940311a64b94017962f14910b9e01f82b3054e11943ae82e707120c543a680630cc6193437880170aca256c4c48f671ea2343c46c88d30c1a217497287370a1e14644c8962f005e28da232ca0f0aca258212dc52700260a9c3a680630cc600fc159801708ca265c4ec824f069a1a6c3b1825b2d86422c524446580260a9c1c484ab0e9a018c331856527422432173c5650fd90a9e3b8874d00c619d4331864d007e0acc378801713e629d415389bd14de093c1a681ef05ce297c248932b11b61b3c3f285e32baa09ca173c1ef069a00ec01e80a514d60ed4173876321f10b9e3a6803b007a0ed4095910122060d5429b936e814b1bc42b78da2805f0d6ca104013814a1dc4173835d002600bc16082550de21d34031866306862072017c071002e00541728219007200fc52182b31e66509452480e5144a0e24103896720ce029c48d40138ee202940388017002a0b9410c874d00de004c01f82b300c6192ca6d8465132e00bc58a945505762b84b42940288cb1d3403186750ee2029438386f10e7e173c23282a714de0d34a2a82bb1ace299a232c0a50ee20b9c34387070eba1cfc1c4846507721fb2232c38900e2005c00a82e504321bc401f945505760ee44c1852b0952081ca7484c509b6454a173c017007e274c159942513b226f41c483b912b50a9e33a896c814b1d34037806d007e01c403980a50566018c581867514d615944c440a5857612ac37880a5280612ac0388017002a0b9410c87070de21d3439f803b007e0acc03186630cea3d444b6895b0a56265c1c4835d040e570c1699108814b01c400b801505ca0864383873f11b250041d3802f807e0acc7998b2a802f17c405282e7002e00bc3128fbf10fa0a9c232870709561cfc2dd86e185760e9a052c2e7014a005c0178625069a1a6a312c2a7014a0b9c00b802f08ca1c1c378873f12da0aec1a692ac88cb00bc00b80a505ce11944f9869b069a2582232c02f002e119405282e7062a189434d96f514dd1a6e378866b26663efa312c315067a161e158836a802f01c4037806d00e6005c2ae8465014a1d3417382a7007e1a4415980630c9600bc255856f0c4a161c504964113ed1896052874d00c6192c232898f2c8225d22c3c2a70e0e193417380a50de21cfc15d940311b20e9ca008587165500be052803f056600bc173806f00da01c40398a6b1312159458145f1814a1d341064465814a1dc415343b582322482017c02f014a1d34173803f0be20acc03186750ab60ed423289208c230ac43b345f1805e0294173803f05665b8c1da8921128a24342b2c38907710ed608c82e6805f0b9c05286f10e9a00ec01c802f007e0ed448688fb069e16ec2ee866500c64e04325867511b225b442e838908ca0284266903d0ab605a40bf84a71d6643a21dac3b5014a0b9c01f81ef0be20d3499588dd0f8a18442b281b928820acc4a24611807600e481c826b0562443a2f8c0a50e9a00fc15980630cea29d22b2c0a5067a0ed40f7866d05ce0294378803f05660ac41b8830b062a234415d8a0e876b0b9c037803b007a01cc1da85650b1615ec29290ff1262144449e43b5807600f488083b521b214dc2b2c03b007a0a9c87c876322050ed601d803d014a440401c90370e9a0a9c0bf90df21f21d8c88185b90ab6083633a8062814b02942b281790aca08341da8b31014a269c173895103de28e43c28a7d07fa00ec01e811921f200e481b969100de004ca1f90d91432536c0bf90cd21be0bac1b190f48acb08344d383b5166207bc173803b007a25442b2811922025b8c2aa43b585ce08344d386fd0be20ed42b2ca7d007600e44a8855908790ed610686fd0be229f44d382e7054e00ec01c89510232029c820855b076a15ec821420da96a0292095c03b007a25b49648920814b0b9c153873f014a07dc52a85cf0dea259c0f7812b13de1c1c15d891b069604647c882e1144a1ff428587a5095628f2095d41f12ce0b9c037807312360d2c7c8820d144a567c29240a585ce02940958a190c22254408c89a712a200ec01c803d06aa5a4481c8b31014e1bf42f88a7c871b04e417f412b814a52cc1c6833d05ce01bc039869105625bbc339860d2e8204aca0f820d28de1492095c12b122a130637a86692d2d083634882b10ce61acc23a96ef0c1a159412982e7054e01bc036807100e6005ca0f8315041a)) (q (ReplayFast.packedGroup 6 0x106432089f693df27bc4fec66d133927be56086f10d1e00dc00189ef160a4c8c12687d7006200d47a888db0fca27de13c899c93df27bc56049f3acca09c24f7c7d70de212acb0e885d11b24cac4ce49eb8de212acb0e885f108e00c401b866b28551f5e3eb894893d300d401b86ef0bd11f5e1a8899c8b7700d402287d70b7513660a2814b21a9004600884d893c700447f349df80224e524ecc0111689274e0088b38939b00446ed460b8022182a4e2c0112afd26f600892d68bd700442f5409b8022026a163c011058d1ade00886b6937300449eb49ad80225cc24d3c0112825267e00896f68a2f004428b4997802252fa164c0110591263e00892e691ab004446a4989802252ea24ec0110939260e0088ecc92f7004498c44938022124a4bac011276125b600894ce92cf004497d49618022532a4adc0111e4d255600894b092a30044a5e494b802251224a2c0111ff90abe00882ae927b0044803493780223e5a18bc011062d24c600889de925b00447ed48f7802223da493c0112541248600893e09237004495144018022100248ac01126e512f600884bc921b004499248fb80224c82016c011005902060088080919b1a1c41d48bd8dba1cd2454c207111522366148c5706922d52445d69b110f4dc4b744885843e4fc411e873690ef071c7bf487380220f8c9e948718286049a437c73d25591ae63a086b8857f1bdc15f45b78cda16da017c73d005d005615e801488a715ac229484f86865b0a41ec59d167d20ee382888a906f1d046d4482b8de65b42413c6f11b450ef633483bc8f631a3c3d8481f867e5c7a40dc687104d1fe637a8d908feb199c6b547ed86ae280a3c0c6f90f011e661e087988fbf12dcb6647d9819a5d1a3e5c6f52e591eee39e959c8f731c0c40f43fb8cea0fea3dac741281d1ec61fc96668f2f19d4b49478f8e7a58a23c4c6f71dbd1e0615e96d28efb1be4a17476f8e82589a3a9c01107ce091c7ed46ff8df250f233dc6450c9611b2328c6cd0da61422321c40f2365187e027804b0c3d189600e806903e601c230fc4b50e26142230ec04f0096181625a95aa8c0745c4b2945f58cea096c79985d705123beca62803f0fb64ca4a6845f18c3e3b8a2f1c01126010a5e0088296837f033c0df45bb845609fcac1452b806203343c0444d8bee1944226450b80221b6c398959b04924f6a277c2ff283a0c0a114c67b0df61cdc1b08754825b08a41768311103604b2267c28305024832263d0af215609fc85a44c59c7a07bc37b8669057a094419f84c528465a54449889d25ca1fa4194827903062f42262c4c51c7a2b3c721940302370cfc12882bd03de1bdc33488db11b2234c36787e510024b9495c827325b209e4bae82e106520f3411881830292046a262c7450c1a0cfc12882bd0e8638f40f786690df6197469b84c5098e1c0438987111c4a3904b778cd91de60d5c7b68683104620849fa93cd074e13849c844c7857a1d0c37b85cf060a276c39886eb25ca129c77987a519b21c2c3868e411c4a1a5c2778602898b183432e8d37067e0af471e81ef0cd21b7426289db2d1e3362262c60d2dde38f4721860d0dee1b7415c86d50e660c2cb6844658cea228a227c0d101ae40c2094c14502510ed626786bb098d09be00880811e72091c39941f7802203d497d8f390e6501ce34b95950c0a235caf440718ce2188cade406f8022012c763406d85d6405a031c6f12666579201fc6750d16126430e86ac802f0d941b39228802b1bcc1a196d6802307dc008806f00da00fc03880730566018c33a80150e362d244d693e715061594566401583ee018c33a8645007e0acc008801700de01b400a807100e6086479994d713d22d244d693e7150609bc5a142fdaaa64af2137c73d049e1a0c017425384aa2a8a10bc6f7283507de3a381f6841b1bdc08c82be83ef004417e412b840e5a6a02ec05d217a42fc22090ba80771d0432140138cd2085a008c013002217d40088013158e0044009803b14fa269c7c88950807b1a3c2488577293d00ee008820c80730d6c12a8f9a8023004c01c803f08ca004401d8753121a25b44bd86f70232142cb29898912ea12acb36887d110621749e884c90a1e52cca0f833d06a62584779896680770044232890d00261d4c37b94b3067a0d4c4b3835b057a22fc41188210d9e2174400897b239a5b4c306830b2612278a008c465049e094c009873f007600e401f852b0b76004453a8abf0a16594c5808a9d0696046425583f10ade59b443f812b03ee00f41a98eef22fd04ae1ad8f9a807b094c55f8119069600ec01e81f7098a0d4c13790f68023119429585bb049e1a1c39f8039007e173c334801114c6142cb298ab315120d2c1f8856f2c4e4ad43c7821711d22134419829f28461834b9786b50d1611d4561844f05062302008c4650a5616ec37a8745002e00ec01c8011002a00f401f86730bc61a3cb2983b5025607bc1a98ee9144a099415f8661080629aa2f1c6f5007600f42f18a5f0232142cb488a9306a60afc51545e38dea17c4401887f2cda189428583b5025607bc1a583530bc5189637a81ef06960464a5982e106a60af451e45f1802201b400b80c9049e00ec00a803d00e21b3c3f281ef06960464a1186fb21263f4430682810cba086487945e385c20af451245bb849e094c39f8039007e) (q (ReplayFast.packedGroup 6 0xc643c3839f07422b7c28c819103fe2bfa18cc5710ade2b7c18c8afe8f0f0c5455e86f10cfe1c0c2bf87370c1a17dc4508783132a50b44a1457f806e00cc287851915be12a49a6886709950156311805489bb21b43eb44d786161cda177c6f3083d015637e865d06f2135c2b883a1092e00142ce85d100a6015402c805700e20acc33888a3263645c40e6857f0f0e17a44e587d705de463c26e921485df12c439e82ef0de621b23ebc4b10e064b823c3c73d140a257c4d983f10cda45fc43f973a8bd30d74454457f8b3a014c02a805900ae07342bd928d236e137630a81c1115a1f4226bc4970e061cf4ae486230ce228044c088a30cda271c1ae8207049e1ee43c383ed07e258ac5328ad3296e28d224bc51905bf1c4c7ec420f8de207fe50792531e3d064638994aa800b083c1bc82df000a064433389e91136212441988d910c21bbc2ce8031006e104c4fb81ff2ad624aa0ffc05300aa0164527851310ea215c24241918cce27a444d884913ee1bbc33389e9113621840ff89fb0dde199c4f4889b10c207fc0c88a870dde199c4f4889b10c207fc4248497006200dc558841308ea585a24bc031006e50aa0c8c6ef0cce27a444d886103fe270c377866713d2226c43081ff06f249c4384889311224a9c341820727220e7c0c88acb06ba00f43b2856d156107fe01b803303fd06463418709006e2a9c1ae876509ae264454340058e360b7c377866713d2226c4248861092e22744038893112200dc019800503fe1bbc47f8acb0cfe0644291852109ba07f42fc93590c1a2a1c24886b689bb12fc35e8a2e83230c540c84005892e0c542ce800515962ab433f851903231cdc30686bd0bf20644517400580a6015402c8057006200dc20c89f7149e18e428785130e6e21d430680050bed125e36087030e36587456542df8c4e0b7c3818709168e15fc57442df8c4e1f5c50b82df0dea2b1216fc667006a00dc2f4889b10c20b7c2e98ac485bf2b143338037006a17a401887f51612125c5a3857b1126224444e880712021cdc30688bb073e231c33f889b10c24a9c01b803305be1d3c3b28ae909ae13742654901806a00cc471c30b11c51f5e3138031006a2b143fa94170dea2c24449889b112221842e987d7092e2d1a3ebc3150e6e183438a87350daa19fc2fc87c383fa1fba2e9c0370066143c28c84cb09522ba2107c3790c4e083c53d96e30ba50b7e01a803305de0ba437b82de8ba727842e98585168e1c0c48385810b062ba455087d726b2233c10387c28faf228444a87d68ba7174c2f3d271168d174e48385d315d2146424d896c8ba727842e98b090ada179c47486cf0faf00dc95c89a48bcf00c401988c106b60d740e68a53142e0b1432d87670f66048c88290428ba74ce45748497168e52dc0e6857b14a6174c2f3835b2dd22a823e1c60d142e0c544a845e791ce217447486cf006a00dc01992a9158a1b4c25386db0dea132c9db85e6892f15e43b6420f806e00cc33286ef13d2226c43087c30fae283c24b850f0a32132c25384a9041e2b4a24bc6650dde27a444d8861106623644a48a0f1202125c0e685cc9293283c2a48f51069e24d2480c5dd093617340e881cf12c2007c48083992849238e15d82de8faf24ac33289e910662364377974912f11f0e33289e9106623649c0891e8eb31574a0846bd806a00cc1a196988c4f00d401b803322d2189c35e8759126a261c57f9303067a0d4c55892f114761be440096988eb345a431386bd0df61d64018803712f224ac55e866f06964c0ca158353108228bc43c92e504a2238a3acc3ef006200dc37c8a0f10be216442388790832198c337875512160d4caf789648d7b567c01a803314d229cc981833d06a6298451182bd1425189eacf86270cce19a44b54627a2d200c401a86270d7a261c3fa89788d7b189c8b494b3067a1af401a803725e220cc3de46bd806200d449a87f51255189e8b4959f123e29a44b594b300660d4c15f8a2286f30de43e18a7686f31d6419e86bd160a1f5c59d83791632152c4a480350c4e2ca4560878513391d6635e8b050fae2cec1bc875916311f0e35e8b050fae2cec1bc972116310de635e8b050fae2cec1bc94af14ed0de63eb8b3b13ba1f0c1bc833d296527763eb8b3b006200d401b86cf108e104c23a8479153e19cc34786ad1582188ca0b8b2886f325240188035006e00cc0cb819502d22674978885d06f24af43f38849082616b41da8ac086f31f5c59d8251049e03941bc89dc8d7b1af44a44a1389561be4b0e961b05c11ef601a80370dee17a235ec6bd0696267235ec03100661af431a8633142603940b581950f7a21e4972852f0d920ca2509c6bd133a1f5c59d866925a62ca2504c7c109562174b0e46bd94121be456046bb8d7a1aec018803302d60654a8787bc941300c40198a09032a1f0442e8ac1141f12acb0e4a0982d205ac07287d7167600c401a803306a60cd49bf82b9133a09341708f2504f1280e42e88012c3a1b2417049fd9d9227a2482d3692c411f5e3eb890493ef00c401b95fa920b27f448249ef863a1cda482c9f711b6234c36792a725ca27a4594867113de2a7c48285eb0c462d04ae488a314262774779870706ba0394b7496ed15ca235458249f79ea21bc456049ef958227bc53b866b0fae00c401a80370de23d4446d88470fca) (ReplayFast.packedGroup 6 0x149c9cd446588ca1d4447584ed01ca15fe388861b1df60d8494c42a78d2e096c30d8f33007e3b4c77d93b3054e1f6c300446591d613b4072859d0aa2119447584ed01ca1fc42ce877119720a2401f868b0cea096c30d8f330d0e3c349d982a7049a1802232c61b08c913b633f93bc89cf33ec2a895dd1c2d125e255856311d62094246833d0927167429394b30aa912361bf83270d865bca20ac8590ffa1be408c8781291213221bcc1732a8a592c281406387e2018caf986352b990c0e06081c903690b262fe92e3018a0b22178c4952a210b8e2fe892085bf07240e28080839719bc3f28847014e4bba02bc7412e6900061bc800100ae0cf401a803305be0b8c58f894f134a072c1818a1705760bc459787bd0dee3b6a181c037006200d401983150e2a0b1425f88d706064074880903721f610b42ad42f1934a241c0188035006617ac31195c90ce22d1c95288a3142e19fc4f0824f06ba09e43f087e7254e1f140ffc7650b52065a0e5c907067a18d4331862f0cd219bc5978a7b03fe17acae493b311462d1c9528a17158a2a844f086f9039615a41ae96bc85c70644171866d131a23e44ca85eb0ee226aa171c2f105c61bcc9c088d903962ada178c90b28061bcc46c81cb12550b8e379938111b2072c3b8874715950b7e16f837885b31bfc37c82d885bf015c1aa41ff806200d401b860d0c462cbc33485e5164209e20e3c6f30d79015e19e835300ae071c0ff974284eb00dc95c8b1283ff0cf43a881fe84bf188c35641ff806200d401b8ab714c224ac4bc8a2f25e219bc12888330f7a4af455e87e71092104c96e847503fe2a1a0e3c035006e071c511891912ca1be40e592f0838f00c401a803700661be415e81cb05c21f8c4028861076a071c48f890b0cde094413c41c7908a1f0401880370066065c12f898d038e25aa12fc03300621f040cb8035006e4bc42d78a6c838f16b420940578df61d1497a80570ba2097c13a893514762ac40e38ad30e860af437c87010dfe0b66254961284eb1d0413a892b145e2ab40b586bb057a157c25887d522d909d60188035006e00cc25586f9099a072c43187e310fa201cb2382e1057a28a44f9896480af290449d8ab700ae2be212fc713038e097c520893b00ae2ada0e3c035006e00cc4c38a3b15620af437c82e110062014367886125720ed40e38afe84bf00c4019825f125625e4517825102d60af4a92425f8e2600dc0018035006612ac37c81cb099a21f44319647100e0b8417182b9057a0aec18586eb145227b439a84ed2b921c7a0ffc623111d072e01a80331405071e2878fd8832319944fe8f5480af00c4019816b0d7628240ca4055acf60b82029c85d25e100160e381cb0101000631380550bce0de4313800500aa2cbc2e88703092e2ba400080530c1a18a42878ac50952016402b8aa080b319fc1d0857110d5015e4838931158a143c249805711760e7c2c1913a80af00dc01988a110b60ed2029cac509521cfc37e865d142e2b1415d86f90f4a21642e9400186f2189c02a8005165e188c39b831d06361bf432e8a17092e2ba433f8907039a06440ff8aa1074217a44f080010bc60abc05f94e705264c6cade4001965e0004029805900ae097c2e5857b1612114c05c879f105a185212fc031006e0f741eb85ef210a4b3c0f9802320b507fe0e6858326ca0bc42e54191839a1bf4311865d142e1cdc24b8ae9032207fc5508583091a172a0ffc5e92d6627820c8c90706160c5418e85e3142e0aec483803500664d9455088cf0bd222844f087ff055e0b6419e954880ab001402a83790ba249c439e8031006a00dc59a89090c4619c40ff88a3099626ac55389e7150219b412783ed0d121f8442082752ba6105202ac00506f201540c8825f03fe0b7a178c48d0bc50b7e1788a5d05be2a444f58a8685bf0bc452e84e70afe0b7c545457f91fa15744c4820f145227d4543970f06922492273c66b11fa0de4381873d0ba200dc2878519150e2a2c37884a91322216442e81cd13121e9446c8a2905823d444fa833d25fd0bc647e84ca84bf0de40028055032219fc381825f11fa0bc452e84cb8dfa188c38e83931242148c4f742f1806200d433595c90c4619c44fa88a312e626fc1ae824f0eca23a43f2827906a2249212fc379000a01540c881ff8c46550a0c8ca9b157a1744381867f032207fc506873d0de2097c248949684bf00dc019850f0a322b7c25484cb10b24a9c43287a50eca0bc427341ff8e7a00dc01983150e2a2af437881ff0a1e146456f84a90996216443287a509ce0ae4a3f41ff957a240c0ff8aff0aee083a0ffc6f1141e217446c940313290646481855d032228340ff820f8e2a0c5439a86d50e6e07343b385fd12ce172a0ffc9030a4614840e689210ecd064648187030e7a174401b80330322143c28c8abd15be1bc4254856d09962bfc42c89890f4a0b0452341918aba097a02ac00506f200dc019843f00aa240c0ff8a0d041e15c42b78adf15fe14640c89455131242dc0998123148e0d64890420f8f0e07fc506867f0e06083c57f87d711ce2af438186f10afe17da3ebc9030eca0d644c48a468bef19fc3818035006620049ae85f70c1a238c39b420f841e2af23c3c1ff141a1c0c2e8839f07422b7c28c819115fe1bcc15d856f157a0c6639e84ab26ee3c7a0ffcabd0de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb82313c16b0d725c3230acc2506ae303a300c35b06b22ff22fbc497140e32742f7c6912dde0ac4315820f09cf5ad42f18370891b0c5438a82ff09de013415893af0c22182c42a953a84b319cc34896ef05624ebc315969e83a31a3ca71409b813632240e8899b02631c5418a936b0df61974a0f84971e5a083c308876709de0adc098826e841f07140e4860a813709646198b5f03a21234645899b013631dc3b88c7f0af60c547b1820f056e0ad449842dda3ba48a416a911884b30744162848d1916266c38a825919121dc463f84bf062a073c1b88239056e24c439b862b05c509660e8899b0e2a0c541a984e683e35c2488c41d1983e1234645899b03e232243b88c7f039e0b741ac876306ba30cc60496e313125b746308c4518ee0cf434d41cf83a2073c12c860b0a42171435b42dd983e1234645899b05ba0dc415882b5056e302449882570b96564c39b855d190e1834a0342dd983e07c46448c610de21234645870706160aec16e8b5f29e2046477a912911a25a8c3358c770a92311216ecc1f03e232241a78b5e84b307440e789610c161284a664257894612842f194050e6d07c6144848d19161c1c4ca8999092e19ccba094b30df6321c19e83530ba219fc15d8c3316be0d642f78c7f0bee31dc97a8c610232095c37c81f10ec9095e2468c8b133615742b3856918da3154389837908061a3c96181e18fbe05dc4ad898f2e8a078433041f185761c1c39f88e711ca20047f792bf05ba0b8425684af26a20c3412b825903e117de2468c8b06b2084c63045ef8a9e152c6228c6118ee1be4b01448d891a4c4c604448d8e36307c3b685970b2216646368c7718aa12343498c86891b081cbab969a813705ac1a4848d0ada15bc6368c55013620949e8937b11be31842f3c6f12d11026e4cd85e71812026c60f835927f1179e12a835b064d12361a4816b091a0d641ad8c1f18121dc463f83152de91236985848d27ee0c9c9bd86c92a190b3616681710669174e341966e8b27439c0c6903a89cf139c1b5441190921042289c38925ee505a165c353059644da272d3f509c64e4200ac3570029124e15e83a688bb0b8c3b343e18ace15b4732437b87c20dec1cc4227828a0f1426d851284130bac0e087a710e104a60a28513142a04a2055c0ab081e1e6a0a9c2110ac64e2a05cc30b042d002e11981528013089c005879f0172001c004820888b7057cab742f786b650ca109c70704224dec2b1873f095614a431c863d0eca084c47242118ee20842153c7110c321bf4399421189260a9c475856305ee084422e845b2dc233343b296e90e0e17dc652445b854e124c17b82110ac6117412d839f0c3610fc9d985d319821c14258930724ee21f422d886924de16ac272445d8d16186c12d859d0562228cb9786b529ce0cae1eb845d2b49084617b821109260a9c2b188eb09da33ec072825d0d220ac414a955f06550bde1088493054e158c47584ed0d0e1d94383870505ee356c07295c9097e0cae7408c8d03ea07bc8f642f784b6186c79982f7065637fc69f93b32b9207d493c91ed02e639642ef926086573f24696908b1af50bde79985630eba1cfc17b843f04b6167429383152b2649dc279859a85ef0fc413e82371a6a01c4b238d57145a308a108c4930ac623ac27687f10e7e179c108868704aa1d9435f87070e0a356c69f8f0d1f92198cae78d2c84230cac3458f330c36179c24988eb0ac6235c03882110eca1c1c6528d57056234d4b9785931a3d0846342863706563ccc0fe861b0e22179c24988110e7e1d7c10885d3194a12c416082f70d960c2c376873284231d7c79982110d0a18ec2f3868b11ae01c430d825b09260a9c2b182b12e5e1ad40b985ef1a5a355c22d8fae8bdf096c30d86b507ae3ccc0fe868b0e221f74408882505820bdc9a8830b067a564c1b9816301e60202195c5e70926158c47584ed104a356c38387650c760cac5fb45e789260a9c2b188eb09da179c1f896e90d0a17bc2fb95c91d02583464645f785ca096c30d8f331da6462ca5195c9062a404467b959303ea13cc7d745ef91d6179cb7686bf0d0a0fc43f8873f04aa17bc78686630f29179e2f384930ac623ac27687f11c2e1a2c30d8f331da607f466696e126b60a7caaf972f1c2636f42c98df28bcf23ac3f888250ac6179c34382550bde1d9479986c303fa0e5c143833d062a0a7c1b545e78926158c2f3861b1da64ecc66095c919ee164c66b45e78926158c47584ed19f60c54158836b067a179c5fb45ef8926158c47584ed104a1a1c3b286c3239205ac5fb432b858205ac19545e782d612322bfc16b27c90a9e15384938ac6124a273c6fb25321cd43a9836c891b23ac412848c892723ac276882529660cf41a9849701ca124c246c3250d92123224bd4b30ce615fa153c4970a4e139c2f382a70e2216743b8868b0c361f742a88e231a6a00fcb9783151242147cac942a78ac623ac276859d0a4e1c14b7487650d0e1dc415345e78ac623ac27685270e0e1d94b7686870ee2167415345d3999a3f2466f44e78ee2125c2b188eb09da38fa153c5510cea139c144861b054e4ecc66644978b3a149c2aa94b308cb11942b188eb09da16742e985270aa6155433a88250afe124e072816b290e2d82232c59d0a4e155424985270ac6125c1a984648bcb1c1c6ad45d38b3a) (ReplayFast.packedGroup 6 0x46426a8ba08d771bec32e84130c5e0ab4a598353092e039438180550ce607949b386bb1b3212ac10992e11b421b8c6bb46bb8df61974209862f055a52cc1a9849701ca1c0c2e880550d764a6438982bb03de30bc61686b90ada239c27646bb867a0c2c15d81ef16a25a8c617462f8ce6228c37d865d082652cc1a9849701ca015497a839d259e01dc31786bb0d8653c435e81ef1822081c5ff46c3a9660d4c24b80e50df6197433988a308260e7496780770c5e1aec97a80550e6e510c31e86bda1f247a408c8389172918f631e85df14f11aee6868207196918f689682d5246901fe35a86af0d1e52e203bc6730df60e7496797430a962cf40fd807f00ee01ec18d89610a4a1c4c94c462f8ce61bec209839d259e4bd4451865d00aa52cc24b800106a61294af6836106ca4c548ff91cb231a48448329207046a03540a685df079a292ca2644a5873a1bec97a97430a9619cc451865d00aa52cc24b80010d6a1abc347862f094a01dc03a80cb01d203cc10f81230c6f472c8c69211240e441c854822f0bbe0f340a38041289918be03e807f07c6048c10f920b240e130c883439d8df64bd4ba1854b0ce652cc1ca93672c960e7439b83dd06c21ad21cac39506c2571439b802b2bfd0e5635a86af07ba1a3c1ca84a5005601dc0f944d5923a2e5c5cd868f0e260b1a209d4b306a6125c07280552e860cf433986fb09aa57240388623263a079445183830c5e1c0c5cc8d05185632b412782070c7a360c31b92f51ac6029c95e81cb0fce23a442488c10b4a104a31ec6e3116235c44458d7e8c6f36046c185530ac610947a0829f0d4918be3a394b306a6362a26ad4b306a61d1c6c584d50ce6228c37d865d29660d4c24b80e500aa0cf4ba1873f0cfe2e646828c2b1b0a32b4334824f040e18bc6b1854d276636046b883f10f7118be12781ef293a4af41f687e11ae21fac3478f29050d17de15d8d12857f18b433982bf283d135626a85b38b66507a26ac4d5057652cc1a98d0489ab1834a598353092e039402a833d0df617dca0f862f09aa1cd418586370c7a4f3c3c48d0c8c7b1e2465a463798224f3c5ff44d58bee507c24b862f110a52cc1a980e500aa1c3c38994930c1a362c6828c2b1b0a32b46bf873f0dee07bc4098207021213548e8462f8bee19cc9d782b10d22507c31594b306a6125c02a96a90092118407485e306e2073c34495a7173230ac6c18d63014e41f22fbc62d0ce617dc15f85f704fa18da2fbd4b306a61c8c306849701ca0cf437d85b31a0a30ac6c28cad101a19a40f785ef9122276a2f6cc29284635da2d9d4b306a6122409840558ce6125c37d8055283e1c5418a865d1e5a0afc273c4ef009604c2260cb690b6632d215fc3e7062a4ebc30880f312f6058c17f820d809a182a02ac497057e01541ad8359041a32644ff85ee841b0afc02a835906b652cc19e8673092e17b4317863d0bee139c2608689041a2d9a344c62b0d220ac49d796a9093e012431c44e78c560d64300896309cd18f624b82bf00aa0d6c1ac85ed0c5e1834ba194b3067a19cc37d854b25ea13043008c1d18261a4415896a92266031c60a44c18c1a18f42608b808c7b19a47c88b670d220ac4b5487cb018e2e0a317c62b0c46328450884e7841e1a4415884e68bdb52cc19e8673092e1bec4518b6717fa328c12885d10e060af437c81190c4e327497a8c951f223284038862f2639015615f94b306a60cf437d85ed182234145bf86f9023218d415692f51a023e446868071263a07941c192f110ba200402a42ada9660d4c60886730c6a228c649824f1a0a125c072867f0ba25d0c68482ad0aa63404371866f00ae366c68142ada9660d4c37c8b7f0df6567c9d98d0b1a060ab428785110e621c4c6834635a9660d4c5bf8d0518225d0c30686231a1a3e44a118d011126226cacf854d10f221846858d092cda1bfc6818d070b2a1c7a2f6c2bf29660d4c24b80e50cfe1c0c39f9743067a19cc37d835d0c6e18ec2f68635185e2ffc2a592f50d225bbc15896b88c7752cc1a9849716d224742f74637a9660d4c24b8cad146617ba31ac2bb057e0d74a598353092e039433f87030e7e0cf433986fb0df204642f685f900e2188c98e81e511460e0c1708cb110064bd40e58ca88bf30464a598353067a5d0c33984970df617e42a592f50c6a228c6548f91196918d6306862b077a32d434882b1275e5aa4b5a96b68bf332c46cc96ef0c1a0ef22f6c1190df20aec2e884ab2d46577c3d2830b05d2228442c85f9261a132215fc74729660d4c19e9743057e30e45d38d131b16046415d86f9099a36b47c883bd03de35bc30682e12b3e15349d987fd1b4e367cb858d7c899b1be408c974329660cf40388623263a07941c182e1100620140e588611ade13342a6973e857f1d1cba194b3067a19cc37d8635184a2e4c69b825102320af437c8637057e356496785ed0706079417088030ffa072c9728d21065215340b58d4a857f04647c882bf1a4215346a546378c1a188c1de8d588c6b1d1ca59833d0ce6125c16083570c6a1834311862b0c6e1a4415893af2d52012407486398c16178cae8463799b2303c5be85b319f118d61ab82c10e8e52cc19e8673092e1bec4518cd9181e2df467e86f904a204642e8870b0c4e33ac97a8cc31f2233e496785ed0c5f0e0c0f281cb1006)) (q (ReplayFast.packedGroup 6 0x125c38381e11816174403b8c030c4e30120f0c0551042408404482c10e0e5c049e888ed1002208c0ca803b2966125c000833d05ee07840f3830b0f02318a0f3c62300e2125c94c871318de01dc2b68c7883c31a1c38393cd267a081c3f68253101a4fd41459687046a050c0cbc0d1078e48b20cac03b0c461d1c33988a32b92022402a94b3067a125ca418195169e2d345b28b610e0e3bcc34382070fda094c41193d127ea0c2c14f933d279a23b494c955f05165a1c27687130d1e112c2718c4e832b022402a9487092e52cc19e8001011200ecae486730c46228c3a38823279a06549e888ed1042200403881e500aa0af40f08197171e13b40f38b870d8e159c5c195431715079e31180712b921bec4588b8b00ee158c5c441e1a90a471c5bc82db16ea13b4185856725321c4c5b8419780aa2084810849729660cf4ba18001011200ecae486730c46228c3a38823279a065438382bd2e024f444768847263a0bdc04f894d032e0adc15a836125321cdc389893117b2159c5f5419787061a94aaf8475084a1a3c5d78bbf0cde568204fc2070fda094c4069687264e0c3c150809e832b2e4c5fc895716fa1c2c34182070fda094c150880d27220c34187809f878e513201dc03b013e1d1c5fa409f8e8e026c0448055032a027c2bf88250f8a4dec411884700760944a59833d0df6065c73c854f1bca583c71e419782d653ac70a81971bca1c7cb2b8e3c832f029c3379738832b00ec04d808900aa5d0ca59833d0df64bd40cb854b014e1d1c73c8e3d290e04644118821104a211c42e87c525ba1bfc0ca8e152cf2396a0cbd6af1bc9027e01d87471cd900ee04d808900aa5d0c24b809f179600ec0f081971b86153471441e1ae86152c7144197892e0154044809b013e2f2c01d8e391c52174433f948710464f44b5088ed1be213b471885670b523884b3c93c2807738e42bf93d111da52cc19e85d10cfe13b42b1803b1b86567c718403b84a219bc01d409f813602243a1805529660d4cba18673092e1bec3a2809f17e2251c2e88703057a521c37c882127a21ae47f788ed17c2129c25484ed0a964bd45eb855d17d21c4c1bc8569177a516c201868f03c1027e044809b04a20154ba194b3067a125c37d81ff040a027c7348e7525ea521c08c8de11046208441280a7108e21743e292dd0dfe065470896791cad027e24b94b3067a5d0c02a80890136094437d81ff040a000433f87030ba21d0c15e94870df204644118821104a4f449e688011fde1f144768a5105c2079c25684af095213b413c85a90ad251040cb809f07ee09a213cc67f0ba21d34731877725ea23bc6ec883f2d4215ca102c4ab02d6054c73a85d10e060af431341ff84a2153c2a581ff1cd2583c6f041ff8ba21c0c33f8251057a521c0ff862710465bc46e987e52c9107fe1288743057a521c31388231ba657dc7024089a9660d4c19e9743092e03942e88413055a1834311808917421be42d98d0d0e160aec3a38dad0e7e07fc6d0854b1b3212acb51810906165bd465a41ff855a188c04494b306a61d1c6d685b31a1a0aec24b80e50e16104c5d081190136183402a833d0df6084c6cc92f51ad2029c0ff880d0bf107fe33f88a126ba1efc47381fe811352cc1a98449011208143a38d12840b0ab430694b306a6112404482052846226c43084130dea0cf4a0f871b0a1e2e9c08c964d07790816608871b1871022622482ad0c46183420994b306a6125c0728001067a1bec31a941f057e143c232808916a230bc08c92f5184e47341c4889b10c20ed2044c67f0e061cfc37a860d0ba2508c33481ef1126227444887e914a2231c0fe84cd0d9212b42578789077a13049938149049e0814188938504f220540448778899b1e9415c87ee88cb112415684130c6a507c28794b306a6125c07287030e7e1bd430685d100aa5d0c25583a308ca508c44988910f4a231c15c87c288cb12ac5a88c270232567c2648c3110c21192224c4130dea0ab4311860d29660d4c24b80e50ba2015438582bb08921cfc26684ab25c21e940848893284647342f68bff2bba309a266d4b306a6125c07284490cfe1c2c156860d08260154ba186fb099a2d4461781190a964bd46188c27239a0e24449889b254e21843b285a107691336a598353092e039415d82e5055a1834209833d28460ef444981191122203431d444985760ab4311860d082652cc1a9849701ca0cf422484cd28460ef4449811911222e9c40693130981133661c8c2f0e1e1db42bc94af0b1216346188c27185a19f4614444985761c2c37a85d10e8212ac3d281091126508c5ff931318710ab620994b306a6125c07285d1067a1bec32e87470c5e0ab46cf85f71a2630e45d384cd0e8212ac38586f9023236b43d281ef0ffa0b82156c62f0ce6228c37d865d082652cc1a9849701ca174402a833d0e7e1c0c33f82ad0d76135437a82bb0d7a2e746588c2f0f0a0464103824f0cd2359417093b3100635d499e93cd112e0a2c22496868d7b1cfc25586b90f4a239c3fe876505b60b842b6830b02324a643898b9a89ab19fc381873f0ba252cc19e86fb0df20aec26a8b9d1962366408c8207263a0b841c188030ffa20149e692a710121e94430880d2d0e1d9417d84af09520ed41e385a10251135637c873f09561ae497087a511ce1ff43b282e10ada) (q (ReplayFast.packedGroup 6 0x62483c817320f5065688990f9207644942d8840f2a9644840b9912282db04c409391250b6211fc9a48776824f06240934131af0e2d4a093c40d20bd01de01d85dd00aa52cc24b800106a619cc3a2840b00ee10fc223909b114a122c9d9871f2bba0d841b28921292604f409380031f623d847a297732eda3f8c007901305f208b41e48480824f1a3cad180912ca655dc012802b04c901deba1854d2b3e00ec2ee808900aa52cc24b800106a619cc3a6874500ee1834a498127062a1cbc1b1836102da1a243a381950262166c0ff81e103ce08142d785b124d908168d585ab2351079e18e862b0c5a1a7c20e849f0cc2178caab801d04c907863a286fb092e52cc1a980770c56049c18a87250e9a5d0c000805500761774a49872f06c60d84339959f02da02242a6860d0d121d1c0ca81310b36078426881e72416463490491f9078a053c06d8eba83cf01dc09383150e5e52cc1b087472b3e5d0c2a6874d092e000402a803b0bba524c1b187450ce605b4044860d0d120654098859b03fe1bec1a9862b0e4a0784a78862d03ce08120ffc31d015e5dbc24f89e283cf134420586e903ce1424015806f03560e64065849f03fe08a41e083750eee23bc47888f5106a20c442b87990716121c4da84c324d908a60228228840b1d1437d849729660d4c03b862b024e0c54392874d2e86000402a803b0bba524c397836306c219ccacf816d0112153430686890e8e0654098859b03c21344a78831d0c5a102c37584ff06f6081406585e32aae5d14b654205808a07fc1028229a3d2448492f822502960f14ac342058eee081447890e7235620c423842058eee3b04477912722c21eac07d951883ff499c92e8ec1234d079e37482cf026e14220f0c4fd076e0f6c7854131a4ea46bc8f79223241e053c06d85af045601143bb88f311ea1e44a9e83c524d5049e03b8673092e04c424b8055011200ecacf97430a9a01dc30681270aba1db431681950e2a139a0cad787032a078463a856918a107862b1856f18a506560ca8c590ac232120a8c3c12459049eacf97430a9a01dc09386fb03c252cc1a9862d0c561d1424b805500761774a4981510246079c31687470b360684107871309de007400d8735059e3bdc27a41e786e20adc102892083c31d1c2cd87130a3e1cd20a8c0770ce6125c098c2bf0d11049e02a92330df6049c3898735026200ec2ee80772926015416a91ee8263510c02a912a824f04c4093813d0246054488b814b247505460a48151227d049e03b805500761774a4991ef00aa049c80e912b05aa48ca0b6c62d0d12087a093c131092e52cc02a80890076567cba1854d00ee1db4a0f85dd292618b4093413180ee18acacf852500ce04c4acf974300ee18ac2928159027a52cc24b876d00761774a49862d0a9a022402a81278ce61a2410f91ef024e07840ca4127a4660cf41169165241e0bb4ab382ed025a049c25882c302da0dfa03bd7430a9a567c01d805529660d4c3a3807703ce08a494c87370e26166c7ba954d0bba07ec0ff422986360c741b183610d6a126424f8081040b5564aab817b2d9507fe931927b0bbe47ba0f3c7470ce6228c37d865d2e861534acf803b01120154a59833d092e06540f0871325320c2c18d83610d6a127c0f38731063a0f8c04041e793a2281c3f68b0683c303e40f084ed032e381a0f0c8e711ca217495f948718ea31745ad86ff18d1065e34287652dd213b43838d3c832b1d0c63e8ceb1ce2352c70582510cd23c54a4340f981f220f4733409f86c20d9494c96612e4613ea03bc7470ce6228c37d865d2e861534acf803b0bba52cc21286b5056e0d841b28229253254d438980290b3613ecb30403b81120154a5984972e86000419e86730df600ecae480710c464c740f288a30e8e065403b819704a2027c0b5857f104620943f2937b03c2567c1c993b3084a18943528921053e08a4139851f0c663dd429641e181120784160819700aa065424b94b3000200ecae486730c46228c3a38077013e15fc412937b1042200419e931d070601c40f28823039605acad981e71b8e4c146da41e78c4601c4aa1839483c3065c0448055032a125ca599743000200ecae486730c46228c3a38077013e15fc412937b067a4c741c1807103ca208c0e587e502d609440f09623095614bc3198273053e1a94aaf84250d1e34520f0c197011201540ca84972966000401d95c90ce6188c451874700ee027c2bf882526f60cf498e838300e2079441181cb1a2e567c9d98d3329d6348a04fc07103ca52cc19e809f057a521c41088012b6634c204fc25100e20794a59833d05820c8c4118821279a200416095b319a638bc7158ab5013d065e01d80772b92022402a94b3067a07840f38c1b032e22fa0f3c08903c209540ca803b0c461d1cae4805529660cf424b86fb02d60c9c41293d1032e4dec4768c25184222e427682bd0ba21c0c60c85630c4e22c462f41e1807601dc0ca86730c46228cae4808900aa2ff460281972b1d01de311807700e1065e04482c10076188c3a38673114601c441081970c7e0954607870700ee300c35c8c04832f208c9e6933d0076188c3a386731146022402a94b3092e000419e81e1191e26bc607870b0d06081c3f68253101a0a2c9c8830d061e065a0f0c08905820654339803b0c46228c03894b3067a) (ReplayFast.packedGroup 6 0xd6473e409f98ce13146c540898e265974398407f97fe0d7460840778c021852030c0611b4e354c1ab8cf280c30184659835d1a1501861ad8359193d015602a92550b52467202ac5a50b62468a01dc8d703f60aac14a40018df6125ca598673067a0154044803b00ee018404f80010e8e049c62389711886312c09e84ed0ad2159c61d807f187d04f624b800100ee52cc19e8055011200ec030941f013e049c6238c130e162d4c15e874311ce23941d392bf094e22fc19183252b1e300412681691882516c12c407f83724b6a000c1e1007605b41c480032e8652cc04f80770aa60cf402a808900c2049c15e85dd0ce61d14000868f080659cc330925f049a0c8c972819516ba14445ac400183c200ec0b6838929660cf402a808900c2049c04f80770bba125c00087370c1a18aca48813d0776497c2d5925d190231ac1d08c52800300ec0b6838929660cf402a808900c2049c04f80770bba0d8c000860d292201fc09e91a524be16b44c940018076177418d81fb29660d841b19743013e01dc2a9806100aa125c00084a5073a011493291a524be487c8f4822f07a6053ca8b407f8076177418d81fb29660d841b1831d02da0e2419e8055011201840938077092e000430694910c1604f403f91a524be487c8f480cb079e053c115922c83c300ec0b6838900065d0ca59809f00ee154c19e80550112018409385dd092e000433986fb0e26187ca9087310e6a4b1cb99860d06c60d840dc91a524be47a409e807f243e053c0f6951a8373111c1b088550bc505b6a59833d00aa022401d8061024e1bdc15e809f283e01dcba18673092e1bec2a98c5f18c6305c3a3870b18ce05b427688e5257e0c940b481b92c3e59520dccc4d07da015424b8c632e86027c03b85530e8e319c37d867300c2317c0b684ed11d219fc01d86670b9e02243a196ff112e300c126825882db25fc2ae85690ace313462d868f088e100c38982f10bc61cd204fc061283e00ec2e780890e860154ba194b3067a19cc24b86fb0a96027c3338127057a1bdc0b68b5712fe318c60b8c5d0e160fbcac7816b10422094a958fef26f6300c258852d2dde0ac49d78c5b0aba18b431596f113061c4c7c18fa882db1bdc15e86670b9e1d0c0b68b6116b6243c5a7870b09560fbc0e786b92e961b2c422887d10c23efc65b87f882db04640b6898b039e065497288bf180a095c9d7419591261ff48e6878102e7183426b416dac1221643fc409fae86152c030941f00ee00ec044805529660cf424b809f024f0af4bc394870c1a208c41087370d9e20041858404813f173c3a18c1316a6311c61e8c41057a1bdc385960080ff5e1c023804512ee26844b786810bf6228444a91cd12f9018603f8497296619ccba1807700c20d4c37d8745024e0d94a9d86b30c9e058c2e187230c5618b4107804b003a006400d848d059e5d14a64809f0a49049e03f87230c56125ca5986732e86015401d8077024e018437d837105620adc0b695e32cc23e0c490416d8e8a125ca5986732e86015401d8077024e0dc4a2185dd00fe524c1588ef700c21a8404c87470c5616d404f859b0a6e1494098c1590359027e2da858b0aa501fea59974300fe0adc15a8365013e16d4af18930813f19ccba1807700c201fc15b81310076177415a81fb092e228c37d865d262a52ccaf6836500aa049cb2594430002027c1df863d23e2472c8c391d921f247ac82f8235008a051c2d880dd0312205a04fc6732e8601dc030807f056e04c401d85dd056a07ec24b88a30df61974a5995ed06ca015409392990e26592ca2185530a4a056404f85370c7a47c48c391d923d247ac82f914f22e60f3411a955482631704a5c407f892e52cc339974300aa00ec03b812725321c4c35a85c125da01fa07ccf7501f1049e2ee964b2886000418d83150e5e0d8c1b081fb11461ad49f895c10b8201fc06580e90c6e049c0b681312362177c8d2416da25a177c890413183de07b402281470262177c90f90792a2e06243078b608263420c91290b9031256a2093c04523e2461c87c91d523d2429c1e68233028e0a0499b40618ce652cc34780610e5e4fb2030c673296601dc347968100761774b25944300aa125c00086fb00c2197445186af262a0ad41b281fb02e618f48f891cb23b243e48f4905f079a08d4022814d024e03549dc40618ce6111c306862d0e4605b43558495026201840dc8370827b1bdc15e8667239a0e2444985e125ca1904191413180ee00ec2e780890e86015424b86fb02620af4bc386f712e2311c040851f187a30fc25487090f4a1052030c60d0076022402a9787032a05b424a862d0ce6111ca21807700aa125c030816312f6444c305848d21a201344b182ed220d01860ca816d092a1aac01d85dd292618b433994b300ee1a3cb4084472886125c00090e1206a437c11580d705521fec35890e907120e144be897f00c204f4040419582da00ec33994b300ee022402a8497067a1bec33384950d561c8c316860d0d1e111c1b8816312f6182c24680492d525e1c4b1895d13460b0440693cf05aa17ba0b6c03b0bba524c33994b300ee1a3cb40843f2886022402a86b306ca05b40b9d197230e0b54873416d8bba524c306874d02da06540b991eb05aa48ba0b9c5b10e9a1ddc06e81470bba23d444488570fa212140e183850786)))) (q (q (ReplayFast.packedGroup 6 0x37a43af843d2b821a923cccbfb1cfe390c28788a51c36485c739879387fa4e623c3c7870f230194224478b8cca026a3c3c6230c5a183430593e713822a123c2caab164e485c58887818b1618723bec8d9100256ca3bbc00106a91d7e6f48e432c965d4c74244f18e26563427892cc8ea30aec3be411b91b6046cb34474d86360dc23a2c0710dfa0acc9d693be8e77188cad6860a8e0319b405246fb8c46182c3b88b1715322aec57e89930cd20292184c04906110ffe1ff80c88def158466546f580021b1e363855a8ddb426496184090191090e12193ac8dc700042aa46c7a9421552361c4b5259519163a096428bef0af42fb42f18d1e0bc2295c0410a550f0e1e1864489af051c26b46bd8d1e523a0c8c24103e502860c880a083ef0f8c0fb444d8d021132005c0df00151aee37988d08d631d24af093750c5d18a637e86290e651436a9a94e5096e1432344c1ad09ee06ca33ec6cd2cb50a8e06880bd0f460a8a322c6570c9e11ba2b0c5610ad2158c664456199d6158466745df8bbe19145e18563177119162b0856917cd177e5f78bbb0ade2f7a0eed43903ba51922b9c2eb05d24552262c2ff047a1972192c279064a3212238d1db246e48f491f85df08e1103e949908f081e4a1225cc573226909b625c826d177215c45e944b997ba2f9c2b58bc288e34feca2897591cf10d4e2ec85d70cae193c25c43019bbe37442b68dca852b19143268294830b235c9d68300830306045f784c517b906061a984c508e105f60be818521de060486e418582fa062c0c2417da23a46840be917a8cf7460c8a0817d2385199e9ef833a8c870fe433d84328c7f56d40a0463d8c86415a31dc2cd023d18de84b90310306427231ad3df26fd18ce31992868c0318048e2452d840e355a06dc0db0a5918ce22590c48a2b0f8c21843c18006205c28a83c1200118be0ce83708c4f56d41b846258aaa4d82273c6f110dd036e06d84e689071914b7d41d78906075a0c3c36d035a059418a813a82ff05fc0c391a08c3f03b413745e18de65022267c0010ab50c26073826e85030a0418444c7899e131c2f092208c2b050c2c9460fa70e17ba0c6c431004a0ffc9f5417f831a41d40bf917a831b06040c64601a286062484845f98bf246522fdd5e106a9043e08794270275153e2a790968bf341ac0c491108bdf191c32b8432890b537c16684848bdb098c01645e1850a47ea2d9c5370aad105620a890e830b06148b7410382065b622c9c2ed001114e629c85548903056408542819f1243740bf9040825b120409682812092435a2c6c341069e34422c4cf191d2a3b94747817d1d2506360c6904c830f415c0c3916e8aff411c0c490d48af32fb41a18b9e899f133c26343c3a0260f0a2b9c189211105062b9814121dd15ceafc818d031641020a0d5f520ad04fe0a0813e8a9f0624818454b8b9e174474141d983b207e2019d15924520bd48fe4031806600dc018903c827f04fc865814321c500d60198035006240da2a3c2eb05ea480205dc64d272d022e04580ba8a2b00dc06e85468907036c24141d783ae120a0a0c1470281075e06f8514805707cc01581d728c9151e1e48816891b013411c808084d316a41344149891a142209fc149028e04fc8a342cf80920b3a296c52d213e033482740d98a8e152c06c80d32055152e82a80cd2141151e06a80dd019e40ba0a0c14d0282433a241d193090642b2296c0d5019e40b20dec1470379145606890a087ab013c1ea808089f709ac04d44e781a2035c81541bd829604fc8a440bb81761e740de44d78282053c86944d5808e1e4a085c10b0275133645182b129cd13162b3855f17cd13060b1956e895f0a0cb6344ad86b20d6c64e44a78b4a450216bc22d0462475a169c2d305ae4762252c14d2ec1125e0ac89c4891b069c281448784720862242d3ff0059054e2558152890304b40c6873a851b029ca154281830a061c81a412d91320a32004c281001102ae0a1812c801b0a0c17a8008800f14542618007001a02aa23fc24711f511c62b18bd288cb04cc0b34449841e0dc2213c13b035910965c887711725105648e834712a5104e48a83810059103625893472e75101628c9382858f1bf4163425784ae128425188f70bc60ad41b843f78df250a21edd41926824caa1e7c04913bd04a607f83cf02510f0e32b864f08d90eee07783dd084d0ed60b18524873b0af408c969d2b650e568f6923105aa44a21c2c6cb10c21bfa17cc11903de440203bc07705f10dfe0ef821c86f30e2421e809a86eb0d5c5c942798eba0c9413c8c7486a72f542b68bde864f33742b68ce2864b0c942b1856718d10c9663e855f18e50c8e38387030e0a34f2155c2bd05550c461ab835b1a410be603f8c3885b744ec4d64167838a059a167c0e701010b0e161903f01ba40d2161c0d901aa43aa15fd08f2306060c8a042ad8096013417f42ab8576342a11ec04d047a02020fdc1fb29260c6c39b42a983b607e20c7c18f031a43c213cc56d18d509ce0cd836e84db15b42b78bb683e307c4829919b031e439a0f8c1f10316164a093c33f024d09a62d885af252109961ae8b6884b330741ae8c0684531e2c44f4205a0ee447c0c491a283ff09b42ef809a83cf03ec0ad41e1834206642a341b9818e539a0cad5592aae05eca64416d9a520d64707413d9a9e) (ReplayFast.packedGroup 6 0x54634896a90d5d0536347847281970f9c9dd40a187be1452022c35d0e06529a018c0010062000c32b86e50baa176c2ec8713067a09ec0228b23157607a458b855d0cca0e24538909b1532209c0a98afc808b0f6c28e803129fa147c389826f000600dc32786470bae1764368837912421dcc3998fbb13c61acc7d38f932eea0284a8582d7019653bc0228f4f076e3dc4756814d200a09ac0a843db8ab600c428e94fd0a3e1c4c137c6570c8e1b441ed94d304dd0f6e32786470d5e1acc24f947c877b403c2d88f4e84f700c432b85db0bb2054c3a38031060a15543b8803106f23eec3b98f930a3e1474268827b015613dc79143798e5e5dea13dc64f0dca191c38981e906f2408c4f186b3092a1ce20a9c58b04f6162c30e89bc8063054c018851f0a3a162c1bc41538002054c018851f0a3a0cf41b2892106f25b2c4c98b2315fa2aec2ae816907b50ece024804f08d50de61b295e31241054e00080310a3e14740a987811241054e1bc80310a3e1c4c28e908b02a50e8e21a86ac82a70cf41b288b312420ac4b6595e302d215741d1877115922c3450d89e506ba054a1d1cb1116962b441ed89b086f300c428f851d06ca0adc49082b52bc6555caac96cb0b1605ea13dc4b50ab614fa116c64b0ca61aca06fc3830565035e15d84e68143215430540318e32000405087770766156c01880df045a1ad4b72847501ae1dc45e48dc118be389cab580a7120908b606f80310a3a1c4c1d98629014218343b88bc91b82317c33b8e3081bf00c41d9851d0e261ddc314964b0002156c0509443067a143c37880df0d6a5b94ae080d70ee2045c24188d910ba046489884c906f212ac6e8411797562fa42b28b5c81bf00c41d9851d0142147c19e872f0ee21e443cc40318766147438987770c52592c000855b0142510c28f80df0d6a5b94ae080d70062371471a8c65179e38ec71680a703de158c820906b211e418408b84f72b4e235ca609047089e40c4834859320dd00c600080310f0d035e25a85450d6214fa018c0012b8200c4287822d04f604648889115228644c48208233079a035c1bc8de318920e8c17c88d7097d0e8e53f8d1f1baa0c3c109835d266d09ee37c8bb116c62fcc5f281ef0956144a116d5c100020d8c18d94c1079e08b408c85f90c023e54820909704660a0c13d422d97622d8c2158bf281bf000439780df1592112206fc7770e5213c428e8713076618a4a49872f0c3618b4306964b0002156c14494430a1e1e1c1d181192202444489880df22725704820826b01360e2462440dfa22a440411680df0792129c27b84f521aa0dfc1ca8143221615cc2dd43b38eee028433a88a51df60ef4317852d2dca228c3af86c30ee2317c1d98e331bde33547139403049e4612296c0a10eee0ef4296862f8cea229400087130a3a38d45648df30ad21bec35a94312dca228c24f8cd70bc61ccc36a908b273234d42aa862f06ba49da37dc00115921cbc22443bd8cea3bec452877701421c4ca21851f0a3a0cf41de86fb0d6a50c4b7288a3093e1e1436187010ee21e4c18d83150bc64fc41e784c713ad1e4e39986d50c5e5b3c08c97548e031dc45ae8bbb0e022f7a3c2c6fb2dca1e4c3bb46fb877a0284296c0010a3e1c4c28e87290ebe14b41fe85fb2a4114b6397862d114a19d4000833d0a5a1acc312978101d60dc2296c49f0df5120ea168f5501350ef6452877701421c4ca2180010a3a0cf42418bed19062c8c08c83bd0d6a50c4b72849f0bc61ccc36a93990aaa1ce43d243bd8002183431187291cee13c41de82bb1aa1120e33a8efb114a1ddc0509443000214b435a94312dca228c24f84830f361e143d186d50e5a1e92361c6c30d62459a3d2d6cf0c5f18bc19d47a38002147c389851d09e21ccc18d85e327e20f3c26389e48f371ddc29696e50f2700049cc8554890700045b5908b27322e442418be48a5b19d43bb94430a3e18b4394872f09e21d7c3c9852d0d224ebc1e793628a5b188ca49862d0cea3bec000821f0a5a32346068c230232081c885452d8cea3bec316821f0c4600043cd811905f2442c2968cf68f370be474047938002254c224475f8eee00043c9855487472ec45f9875f07464b142558be48f33188c316860d0c164fbc4e08a708f0f2fb46ee92d11ced1e162ae91cf0e711d7e5d88bf322662f02352d2c105ed17963b889408a1b0af41ad839727a223b427685e505ed120e1ae821281431c4ca2180010a3e147419e850f0eee1a94241855b0ebe1ad423a95c10c52592c0508c6717a2371c71e866d2806029c0f788db108e1f94ba8841681431d142868c4b135e026c0508169116d1436378942d11b22174400843d0a1a37923a2cb65176615945fa462985121bf43388745107218a23afc72f0f0e319ca018ec90ebd120e00087770d4a19d44528efb0906319c7208df50cda500c46d86cf0ebe5b944518cd9049e19149cc8e2e8ebf183431194231c79120e452833d00021ddc35287130a3a1d7c3cc86b52e5e50c4b72849f090601c437e87330bc600740c8450d823207bc26486c92b65120e00087130a3a143c3c293990bc6155439983710daa0cec0ce95e7033214342414799867a00043bb86a50ebe2294287872f0f0a11223afc8a516ca2fbc5e1932b11a621e4b23879317cd1a96a218e4317f6525464887990ab6)) (q (ReplayFast.packedGroup 6 0xd74aaf80b3032205bc90d401780a2005a134c0d10c29034e11884ae802f005c0b181c90eda034c0f383e70c5a26b20f3c68f07664d1423486b681a7072400b816301a60a6c0cd81990a2a079c30d860b0b7609a20f3c16301a6005c14d817901f2079a14dd4c9043f083c0b186b5268a1adc1b2848508020cd20a1c7f32191034e0e4801702c6115c0cd819901a61ca41f3820f098a013c56e8a0b164e2a6452283590ae22312069c00102c61ad42668365056a0cfc82889c504b616a410f8061249a4914914924b22ba42c4901907107a208d40a182ed01a6111414d852a88af00040e4801702c6532430586b502b60d94061833f0a82112607c925883cf066400090870aaa49dc94b923d22d6079c8a044438dba1cca200c6e916150f6615d86f30f6a500a181c04d052609a20adc6d30db61cca00bc051002d045622b9706802f005c2cc858f06060dac0e4819d034606840b1815b26fe0cd431d86550cbe1b74374811508fe11b20adc00106d6058c0ad872907ce1d4c2628afd16462b745058941164e502c522415b80020f642ab833f02b50f6600083b5098215541ec864282b7496c924917b2456056c8af401786060dac0d181a100021d1c2cd83b509820f641f3858708021ccc36a94a52986005a200c0010b360dac0d181a10dba1c54a52801780c20cfc926801721624914920924322ba08d40a180d3006e110c4e441158e660ed434686d516160452193c3d907690c0e1b282ff81960ed2148c33b06a909a658e8add14162c9c54c85e913ad08ee34e93df0531070e7f2836c837f135c0de90ec83570f5c231409d84c602720bfc9550a8905de277821e817705dc13480ba82ef09a48e085a5237105be46191dd09f641c2023c0470082430a094c48b0d1e5574a7a40ff8e561c9437540bb8b5616848de4087810e1b44323875b1faa02ec215833e8177164c043d48d010e02ec094816f01fe537c07c817108025a940ba818101f205040bb80ad00ea042c1814177a6a61184af3846e82df246c9ce81b10302040c0be4129810e05dc113925881ff14b405d40cf8bd239ea05dc08702ee02ec07f80cf01f211247a38181069206cc063812922f605ac733835b2491033eb1a80cf02fa40740d840cf819e2fba05dc177017603fc22481811e8e0d2407c8169010e0af4192825106524f4446f956b2bb20c02094c32719e503fe0438177067e496206ac5f5062a564a05ece1f1c6e15b471340bb82ee0cfc04384bb24b202ec1fe80bd0a7d033e5ea8571177502f636d86d307fa19d4398959b1fb218b418e957709ee10ca05dc33f0a9e2fb45f78bd5173e2f245ae92571fa63f5ca0186f10e0a134c15e93fc81170a4417f4087a91a05dc05d808712360cdc9ce859b087e022c23081ab025205fc5f78b7506ba2e2a045c1ad020605f45f686c30115021e19f917b24ae46840a780bd08c205fc83a8bef173e035404381c30f921edc067859b0356031c37d8128819f45ec29381ab02de03fc8af40bd835a407419f817d223a45ec92b91a1216649245f78b9f02960d6c0df40bb835205dc0d380bb0a5a537c2cd843f0b76089c92b91a122be42cc9248467029e033c17a82eb0382481491587c904761e7410c827d0179089e2bc82268b3f307426d8c06844f1b0c5f640bb834e0cfc92b91a122be42cc924814f019e07043e487cd0f3a3fb4113925125fe018413e80bd0b3e10fcaeb95b52bce192405d95eb053115e61a786b08a870d3c64183451b49136e1ae88cc88cf495c8d0814f2342457c85980cf0a86070222fc34f0af1022e92b91a1029e468485980cf011504a622f846724de45f4939916324d2136c094408ba2f642cc04591a08e031994b2746fb86b62dd2361c34d16b91ac6641834b17d916ee38a958c867f0cfc1a68eae867f320c19f8da4860f03bc18344958b762fea183d5c127be0c1a0adc0ff02b505de23994c702ee12542cd467982ae0c54085467781aa033c818462f86b64722314cba5067e2d8a2f6c7050e0e2e1a2d6cbfb069a2d922d4c71509dd150e14d87c88a7b0c5439b41778a5a05da28ac25d2b2105dea6381770932127c27ac5e306d905de9be853d09ea05dca46812302fa150c3b88bd11f4a14545ee454397f62dec5d28bdb17822f3c5d88b630e7e5b841ad82550a225ba433783ed20324ada29ec54302ef4df423985a909ea421ca4687490aba14f40bb836d062a0dbc35486ab29a21f6c31f94371e6656f42d685db8ee216ee3a28bd08b5b2fec5bd8ba516c60cfc28645a98b1e11ca2d1cdf30b46335a2d3c66d0f15168e7118d350bd238fa24ac48f092a178c78387368b3f41d43ec90b28b273d3c2d7901a8aff1c143838d3a8a9f548caeb81408a5b05e448d44938e86124a28ac51124ad13c628a84f10b46169c9474515a37e470c2cf91ba8a27182c39844f7893e126404044f580fa5c4a239c4730b4216a48df44f1a52616b494a44a78d561cda239d2950b5e470a227c7e52d5a01c2224cd971b4d10ae32c86e713a60cea20ec46101625704049846e87b73dac828867a876f03a420e88af019103de24f80f6862315fc8a542d78a9e428a16ad069221606248c8427ba25245f40c1907e84df330c1888d6e84d719e4a6e41e98cea197c13180bb0876127c0564115822a09842f6833a82a747dc91e82d52281) (q (ReplayFast.packedGroup 6 0x78c2bf400bacbe1cfc0e0800b1bba383467883ed293a064473b400bacbe078c0c8807b11a64a9c3b2800b06ba082469d400b80f6236c36782750fca211c33689d5197e332c64f8ced0576029c1f6882b03de508c20b8271061e002a104c73f049e0d7410441918c4601c40c88736841319b468e8d292ad60fb401788db11b2225cb088d4d10d21b148868d4e8383320c6218c072ad6234c0f192a7183a06e61ae8764830f157408941738aba03e42aa95d882db276412e8c34827b383467880d51cf6078c2f48d508253239c472966b0d71049e2048407041600b2089c1792992265a04ac001012904260b58530812b004c2a180951ca6369471a84a91cfe078c6a883590212091c0e041099cfe394c3828cf102263bcc37e8821092639da04ac0130a8602546d38d8f1b061c1425481e31a16042434882b12abe04a4087c5cf0cca1eea084cda700c232cc6858d8f1b0612a4378873d04120aac072810902e657c204ac0130a8608140c386910562557c123810f0a9639546a98e790cca0252087c2b1048e0544348955f0de615fc0878d3b1c9e0d640938c6a821f1cf40dc8359027a05b469985d1021e063a0dcc1b905360b0497c8def110e063a14dcd33057a4be2123c2b104b6186c06a84cd06561ad20c3c543040a01840c38e551c6e58946a941878026061a0dcce331a9e0b0497c41878afe08240c38d3b19ba394477987ed10460c2c9e687370c1a06e20c3c6f3057a4be466a8d33030e38ca104cf3304b61c44ac980d5046e55c47ec94f10ab60d5492791e3025207bc62f42058026078e38a83150e6a1cdc15686d50c56083c22e41c19cfe394c73d82b102a24a2470684ed26e2063a089ce7f19e20d6c2be8e7b0e0619fc5918e53022603ec38a855d25120f843988735080618ac1788316837334ec66e880d1ca1054606381b902a1063e158969b119e07f430682951145062e3158638830f095407d85d1040e146c26f93f4830b1a44158955e82ff07f4b4d40958e1a39fc04a8e36822739ec6a88cf12cb20954103850d10464f34272410f89520af43e940cd89521f4a065c0c30a81024e05980ad060e108c2108675012610ca036c4b92369011e20d929c802f166c07c83da80271d1c000811317de2f54382873f128201b4023855d002e2fb4976954d1792043c0668b7516ba1a1c127818504c2032c11381f3053e01c45f4811700261e5c1f5817e830b2e7c19f80fa821f011c036811317da2f2437892ed17de2f5438289410aba005c2aa855b0a6a14cc0c2842b021e061a0c2cb5d17da2e7c2db8db11716234c95382f70c222dd20a9c5e917d5044e000811300da005c976954d02a60614140845b2b0210c407a418580da044c0a9954d25da1a3402380b3015a19d44dc802301261ecc10c8f3311961ec40bfc17f0b35054e02380170aaa156c29a867502a606142c481878d1a26e433a858f2a9a4bb43a58261019607cc0388187086e0f7ca9a8525004a05644b44187aa82534404b81ac830b5534976845b2b0210da0a9c0470aaa1a3429992ed002e043e230874b0cce06b421586d50dba043a089c00102a6155400b806d0225054e00092ed008e163c036801728860d549be812d01c602b401081868253393c7188da12e1e3532087c159021d044ea21835502f903ee1ad86a5117d03d6000855b0166510c140406d808e05a40d481a700da2fbc5ea80f5173e05e45ef85150b762dd426d8b8a81eb01b45f78bd50e0a250402381690aba005c15e80f516ea4bb4066c2b1019501b602381a9002e1a3497681130b3610fca6c81a70002032cabd863f06c256d409f8f9505ae0c4407d9563019a1e7c3ce87af0f920704877806d233103ee820905720de03ec33b820882275364976868d008e005c29b81792e86032c1aa863e81970dc406585e281eb0bdc960862e808f1db402340e78aa657b414040d98aa6518c7b5405180a20812067c0f90cf6040c0d840bd89063d54718409589521eea045cd51019e383203dc701270101460c790590316410a023c001002e578c09480470e521c8c1f3872f048e0db415886ab0512188c30d86a7124205640d8972902ee0d4c089835506620cbca4981e3134d011e09480172bc60004023805105620a249d9807b02b205940af81b1036a0db40ad8d7901161aa404a806108560cc422c40958ab60a6c0c092768117005caf18129008e01ec9d9800102ca056c6bc855b02be0adc059868f0d5a19c494d815303020c9405e843d060101460238129002e578c18a871500a201ee15a887303cd0146af1807b00a1011e09480170116011c0b2831502de039c15897252cc1022eaf183e301ea0ac4b8b8920808f04a400b8047011606c40d981590276039c01082b10191022e0238129002e12041589728808f04a40008017008e06cc04b936f06aa0db2023c7150252005caf1800101164b8c15b82b5124257241b6862706aa06144e283bf07be048c06c899701f215548fb80471ed6470c25284708117025407381a501160322094c01728be005c0948165063605bc1e786b4853750d4ae5416f836619e40da4129802e0dc2028c1590ef6056416484ef07621a5200bc0170e5e058c0e4836300020d9c18a831b138a1d1c06586b52862096c2f183cf27ba0c0c00f801d164625045938a0b13ae1a3c2458129069e) (ReplayFast.packedGroup 6 0x35ec03f809501ca0e84084887f10a24f3403141099af60356b368d88812b295c34580951ada00fcb8e892106aa0c4a04ac3f1255602546d5940d08ea0eac61b409583f621fa03fc4b10e0a4b8201cc0170016061c01c8cff1cc2386c739816b0212220c9e888ab040a357a01cc00b00fe05ac43d80951bfe337c1f8881b03d600e204ac705012a04249bd88eb2dd20bdc1ac820519490256666810f229901fe725870501a9018eb4d82852829005e0058187002e018c6cf8d951afa5cec43f937b11ba01fc1a88c3880ff296c7aa8dad056601c42658c39070607940e58d6e80c7005c0c380631b1a35cc65782051a0e1c1c1ae92e1095635fa031c017030e1c141028063012a12c4b9d92e110fe4dec42387e511ba05cc1048cb50dde5d2403f420993760acc2658bff070632a4336828c82e70d742c689f11eaa343403884cb18220794b8c8d00812b3424658835d2dd223943c18c2f285a3602031c705242635d46558d03096215b41ae876511d2239499e93cd26f24abc2948d610c82126c2fa80e5040e2034aea8286802f061c1a48017012a3804726816b040a350416080631c4902560b98349040a02540b5856b02124c2c9bd9615184a3bcc6074095869202546a541739c16333c0b5817311560814697417382d60d2441293d126f6237c2f38df4802f08141a4818702e60904104834904aa0d6c00b85f50646082c2b78ad71c3a34e426586f105825b547234241998e37dc6f58d2504aa0d6c37884ab0836146a0b9c3490e0a05cc2b8820b04820424440937b2c2a01da120c4ad193a5aac669420b8d0a0d2412a835b229a0bdc47488e5257e1e0c7799637140e1e3c68d8f55099635120b9c34902e60d6c4408d272d5637b2104ccdb193605ac2b782c106b24fda102c1cd03c60c543b385230a420ab449041fba47230da0f5c34518e107063fb88d2830f15ec023c1cd2bc6095c4b688770a42248435b872f1ec5005e12a834906b6005c0c3866b07da011c20d96f92101061e6df8d190de216dc61f4017869234946f58db705821bc400b41738692333c662970f192d011e1a4804682a712a41d0870911b623649e688692c72233cb4d82f30c1a4c24274413d839a4bfa087c345111904262b5810881ab21ec67480cf868203ea04ace2f2e3633aa045c6f10dde3612015c7110dfa43f430c95e9054e1884120802a80f70d5497f4013aca645c435e400b80161c3c00940178cd62072009c8b3001700040058bed17de2f544a080130de601ec00b822716ba022c1308bdf083e2eac4dc8b7503c6064406a8b8b17d207ec5f58885019d022e005807b002e2fbc5ea89410026022c1308bbb03c606445c58095137217d40a98b74812b2fb408b8bc88117163ca2d970509161c7c35e86d30cea5314311944680f7002c5f6807b0116002c5ea817917be12c40c086f317de1cfc00980d503c607ac5f58b8b04162eea045c07b02d2002c5f68bd500262e7c22f82bd16ba0944194882101aa2facb1c8bc880f705a40058bed0de62eac00b817903022f7c11383a4802f002c5f68bef17aa117c5cf801303c62f24b878b8a80170254a5a800b190a39540098e7f06a238dca16811911b2078c4008e3709521bcc39e8d530e1a0aecb1c82e1074e39f40f295e91cf1002e000800b012a005c113826100f605cc05e808a81f30fc49ab973a8117004c0c8808a817b097434882b11fba26e2045c0130412078c04581fb01aa221405e8cf11aa239ec0678e76817b004c104808b0cda02f466e8ce3193e33bc25885d10f7502f60098209017a022a067c20706ba07bc8e540bd8d0e1bcc33a801304121d2c0c397490d1e122c84d83f9114a234c2158661056e4a9c13180ad0eca10dc1ae838307723532045cc8318ea31ac60e809b0962043a03dc095002e098411380130016155c05e807b02ba1454158943f214a50d42cd80cf28ea0afa03dc20903c60644045807b19ba338c67882ef197d01ee39f868700f639949ea8ddc80f71a1c03d88d310f24a9c3b2835d1a3a350c9578d3a817b157407c80bd0d1e1072045cc8318ea31ac1778c42802f02540ba800b038219d404589d90a2a0ac4aee93af017e066c1db8017023a0dc2045c00b002602540b481c1040a04f40b9817104121cfc06a888503d6022c66e8ce319e2332c64f8cef09621bcc105c2bb09b907ae33a874b0d1e426c1fc93b3114a111c2158661041e0adc19884f48117093c06a859b0116394c7228df91a76394433683f106ba081c3dc408b81aa022c06a8227030e064415986230aaa537c3248737252a49dc90c928b063a0d8413f9156830f1a1c379974911b6234c3f293cd254e061c3b241c180260254113817102d2002c2ab95d7017a070428a82b10352066c1b8933f1ed50706104820b0d0e07040f581e304e9082e6718cf104b232fa0f5c68706ba41fc10581ea84eb34746a18d5104b31bcc1d2420ba0fe20ec0538dd0827b31d42cf8c6a817b1d8c180963d04f1002e04a8179059602540098227001605b40bc820901aa078c13081910226163c2ae80bd027a394a05ed65f0e7e1bcc05e88db11a61f949e692a70eca09640c38cdd1996327c6778cd505765ac20c3c24f06ba34a469d8d4d1a9e3f4413f969a801702540bc9705030e089c00982610412002c0ae9671066e049c2ad85fa8413))))) (q (q (q (ReplayFast.packedGroup 6 0x3a1c25487091b66390c3a182bd0df20e120abc34f1cc1014e63e8e4d1bae38bc0ab944b056601c41c181e500a60fda0e0d115233206248374017808e52d400b415798fa375c0ab8e2e82e71a3c2308f73083904f60538dd6826b17443418056808f00ac00b8047001502c6103835d0cfe174415d8705016226dca74880b09c60bea023c1eb0b060734248877f02121562017c70d0dc100ae0059271002e002c0158047005e04f470d8e610ad604d209ec0470056149c43d8017005e002c09ac5272dc615640ae81cd0a2a5bd4230933f1ed606a4140402f808e00ac005802f1cc233fc70d973b10fe15ac1f884b116961d04648824f24723a1409a84cb1bd104d633783ab0c8a11d4b9e402f808e00ac293800b10f65b840178dff19be31c409a835d040a34fa09ac1350cde19a46e68e59093650347118fb7294d04d612783f10e8204d436086c5256e5bb209ac3f10e824a0c970887f0d7e45fa017c00b002e00ac02387050962149c43d8741027a5cec43f887d005e30341a589e5040a329415d83a719ee01c415984cb03ca0e0c0e58cc0805f5cec43e886910ba21fc38284b125c20fc43a0852706ba4f34102802f026a05cc91c8d5700e20acc26581e50706072c68f413d8e0a12c4b708ccd027a14a49bd88eb0eca0d741028d2c827b1c14258874107de36f433a849b1be61be410294c51a5a02c470b4135867a0d2c09e8c22805f1c1460689a906ba308c16287b30fde0c542dd802f03fa319409281352d36046437c83f7099213ac64683830a1e0e7c10a959b082505ce4f2835d1435037ea01956b1895011e02380170016073406f409b909a1e0cab540478056005c0058047060a1d043a581cd013638046708c7307e219b4a01824f11b6234c3b78645247221e43628e5f1cb64a0c297868b0ce2185c2ae8169013206ca04dc34f0de605ccb9d973726f62374a018f55189626c4265809a82e71bcc258874118b2500c46c8aab039a081412b8d2f0e1a0aeca0083a71c32503470a40b18d0e0d7415d94012d79011e0158017001602c402381c102e6500c9c08985099651120b9c2050bea15bc1f8874111b6234c43c92a72cda4a0c0cb86c502e507060fd8205038107eeab59403187d07062b7868507e21d0446d88d310f24a9cb3692830d821b143b2817399a20d7460c866d22fd011e6638687189e500c46992a702e636dc10285f5008e34943ac8dfc82e7500c46d8847049e19b43a083ef014e527402b96211bf6174423a940d1bf902c638280b102e65cec9bd88dd09621d041a79403030e3d5404d82bb0381018e1d08062838308144b184ca830f237437993810c621b2a0b9c2050de615b438284b1069e05cca0188db11a61ed43f2887905720aec45c852913f205a4265833b1a561954b8e829f0c823f420b9cc150576139c62640b18e0a12c4058973b25c24dec46e82052ad6500c609835d180102c62b68527005e15b438284b101624aac9bd88dd2ad502c668a83d9187500be0e682c50f66196c2dd80b1024615647b581a7050100ae00b800b005e07ac01596e3039a31ec0ae8dd51c5a1564090843d2bae01d2015c1eb1ce6392c3828e091f9a33a41028d4906ba0aec2f496e91cde239ca2983a7005639aa05cc49b0cea10e2017c017001600bc0f582051c9a352c386944b01721eec3368c7c8173173c2e88e6d005639c2017c017001607ac0b9802f069e02e4b7186750936336c60289d1298a08142658ce7193a33940c3942d19a5061e15d88db11b2234c9e68801254e5a6c10b82e92dd102e60f581cd040a02e406fc25d05621a44b7a85151fba0c7405f8257030d02e660289cf1396327465e866d28060aec1f680a711b6236442387e51002106420b838308ee11ec1598ce503de085c138830f061a4cda017c1eb039a00bc1a780df18d22b5c12784cb04ae011c33a82051c8e1574a628d390646392415d835d040e13b47a088e7053e200405c8f6281bf07ac1a782050bea037c0e08a071a8e132c6a281fb285a34c20fdc24f11b6234c3f293cd254e3f44b4d827f2dd1037e60d85e918f100be34281eb039a1cf406f8c6915ae3724336824f04ae0fb4ab5802f11b6391cb08940d1c91037e0f5820501be07ea0e0c1c12805037e127866d0d0a500c46d88d3108e4a9cb74835d1a360fb4053802f0832037c6a241fb98363104ab581c186ba07020b9c00b002e07ac0b98cc903d62a540e682572dea1454158831d017e061e30586b482e7002c00b81eb1bee1c1437981cd18a22a540c38687049e05cc26582570cea081470294c51a4e07bc70382bb06ba081c023855d0eca3d04473829f10023de47b1417383d6314412786870cda061c0b98db9270200bc46d844f1c0907ae2bd811283cf0d2c64841879c120d446284075816202cc23080210f6601d4213417f8d2e0a620b9cdb9014e31420abcf911cd9005e0008016821706d408581b2821f263c25e4017802e002c2488583039a1dfc084855923a603042488583039a172c1d988770c16079a084c6bd0e3e3dcca0684610c050356128822904ed02560ab9476802f002c938800b278e005a03fc3a10ba212c4941845301f221fc05a824d279a05fc14e4039903231c200bc00b030e3f3400b80391b66367443d8d93197235ec03f8d1106ba5ba4472937901a901fe6c984b11972) (ReplayFast.packedGroup 6 0x38404d8675013e319c31195c90cda228c69b801519b1038615e86f30e7a144425486ff073a217443081e511b2061c0388f550e123a0a04dce410136371a05ec7110d161f74163809f01ea120a05bcd8b0dfe217446c9403187101d600b819280a7005c015859d00a601d405e8fb31bfe03842cd8e4b0b3a02dc71140e19bfe1a14015859d1f661cfc0bc8c7104c203847db8e5d021237340b68e2303f6337c08c8d3f04420d74103824f220e3d04a9394f128cd04261f692dd0cde2104425960b29523ee4127812681c32bbc12d813d073e373442194a8817b005c051805280eb00ac2ce87050ace028c07080750b3602f4342859d0aaa074471f8e2d0742042205ec02b0b3a01d42cd80a30ace16746f9855503a101d607080a30056159c382859d02f2098403a868502ae02f40fd85a30dfe037c42c83a12e564a9c0dc8d5a82af00ac2b38705021e0492093c0b50a2a5caa087c6ff01be217c1d08847021d049671f8c6511923712087cc8d25ba379a03ac17901c2028c01585670e0a1cfc5528e1700ea26e46f98ccd09521be49cf80b1024a16ec6964075954a05e4015859d1b7a01d4087962f0ab6249a087cc57014e05e41308d2d02ae0574b388691024e1b7408741579a5a385c666822106ba56ea087cc57014e2a94215817904c2044c3a582c71c2607e40f7905f20ba0d741968ccd0cc20ac428a829503461d3481240e1814600ac2b387050b3a1c44070859b021e1a14345825b0fba0e7c09e80750aae423c08481ea821f00ac2ce80e10b36028c2b38aa5027a36f403a85572756315a070c711014600ac2b38705022605e4070868b1e66096c3ee88d7073e04f416380df0b3a31946e2855b1c7611e40d581ef23e90386051802b0ace1c1412d839f01be37ca051c7710055014e00b802b0b3a043c029816b1cc2055c70080a30b3639342ce8e25016f155490b96cf0a1e549c23940a39cbe1a043798af115ea16740bc8c7304c25d2446d88d911be211c9e6880125ba373c712816d19c207740dd847d054202dc05180e083bb07746a081fb83c612fcaa6821a83bb0aec3a882070e162034ad9830f061a4e441e381ef289905ae02980170056043c0b58e871c361c241d080df1c8505ae015810f032605aca018c8f18ce1c241d080de82d7236c46c93cd10ba1bfc0b54193832600aa0e8c51102324504a21929483271bcc62c974911b2217437f8df482d73904b4d818f03fa336425f8f3e80a7005c01580531cc22bdc700813d1b9e07ec63988db108e4b72029c711002e00ac0298b4b1c361a2c09e82c71bd23a1423c83ed262e390a029c017005616740b5859b069e1bcc388810f0aaa1a2c799861b04b61f7446b8649027a0b1c7d78053281237920b5c17902261c44015859d0d16186c12d87dd12ea04f42ad854503564d1209ec7110d16186c01f972f0bea0b14171410f8aba044c41e410987e25cec206887f0b56522a04dc09b25e5037e37f886725d5005e34c8016818b229415b909b0e9610ac09e95a2802f005c2ce80df0d1e122c062819300024b52062c6750916426c1fc87490b1e074435e871f018a175437e83930722188c087954f03b903d69c786fe81bf037c00b80f500020424347816b042a0d541068210842b1a3cadc821184221dc466f421184221dc46e642118d0e158c39f83ef0ee231c4127866f014e3e7c23a8193293a39620c9c67104bd05ae3b88e4a81eb000400b80df021203d41aa820d0b3a155c2b38705029a1dc40c9816a841b031c158937d099a539c42a9675038a08320c9c7710ace1c141088193105241d414f943b06dd08466b6914d1981064e98380a726f6303461b835b042105ae0a6816b03d6031c158907529ce215411d40f580ea56e42ce85570ace1dc407a81930696312460693070d0e21fc43e885d0dfe08520c9c1931892330410b835d1a3e572425f85bb1bc6235c80e82f91b89085e10888610dfe37120c9c4b10ace4c1c43f887d11064dec423885d0f8e084437f8761042a30344f2866f014e0eaca1584750b6216ac1c181930c7a581c0b4821e842b319433780a7049e3aac02b40f580ea155c67481eb211e41fc1ae8d490b76078c0d381a125da03d20f5cdd5014e31ea03ad5d7287601d20b5cce9019e3672084c0010b3a5c140bc8109029b0d2c1a0834f186d037e00b859d060a0534000828901be2294ad182b7027b4f7c2aa95fc81bf079c09e8e611c9a31cc6e780df0cda0fbc05388db0d9e211c3f28417083211d41c182b3042e396a09ec1e7002e04f410a855f03d605aca0186f311a6502443c95031add08566cf8e7318fa375c12880df042a0bf209ec13d192239cc6f4866f014e12c42af93071e2221fc23a86cf108e1f94a15838305663a1410bc1ef28465754138413d8de6037c46d88d90fca217437f813d0abe50246e3413d98fa375c09e8215257a09c4127829f214a33aa10ac1e503de01c4736416b9b66324415e825102d60ca438b9500827b04f463e41e7869e079a0f5cc910bc2312a0a6c0170b1e00040898fa5021300042c7811306aa05cc0a6848b0211053634780010b1e100c2ce9705029a123c23481d103363fe20a6c59d0806163c0a681ea841724841b541eb80025c142ad8d792a4607ac0a042098dfa0e4a0a6c049009e05320f5c6d303920ed428541cb9c86)) (q (ReplayFast.packedGroup 6 0x10c204bc01506e206fc1b5409180f23eac00a40798002005c0ce837101220adc00a82b106da0d548459315075a12342c0807900621192048c015002e067431381a70b02134403c80910b66070418880ab05a9024603c8017033a0db400a85810062005400b81a7033a189c1b882b5056e024433a804f09e6059c1ea88fb09ee0e8a048c7132b361422042c61d021101e6a918017802a005c15a82b1056e021402484610dda02441b281cd038a068c0cf82df027a0eb4a93809b0ce64c0ca4691370aa61c7c33e84f700f1024600b808500920ad400a80910b02145c4cf81b08123000400a8017010a0db4230804906aa2354048855705024074ba7809706761b5436e94430e690246024842b11aa1d2c23082b10cea031404c86a30c49021600b82b705620ad400a8085038a0274048848d075a4c543908176813b005c04283652966005c04e95ed002a02141c681c5039a0d9415b82b50e32029cb6d82610c764dfc19a85570c9a195432f86d50dd245e413d80cf05be1214a3083a92ce60e02067c04b0ae6033a053d527013502760008015002e02140e281cd06ca0ad404e80a7013609849bf83352b8a1b54363947303d21aac24c84f7003e5612067cf011435026e0e68015029a1bd404d40a7802e0214ab980232b8a0d9415b8635029a027400a81cd0d8e051a04ed527010b005c15a8015010a16040d780938096267c28b4091827204cc98a83ad0919021600b8015010a06cc0d6858b203a039a042c0012d96005c15a8015035a04cc15b8081026e1a241b6835504c210ac48a8085071e0272042c74b0cea0244350873681071b1c0be401780020dc40e481cd002a005c02481d6802f0dac00a83710392020c3b98093002a0dc40e28083002e06ec042401786d6047c00b81070c9a0a4200bc11f014e057400b4085810a45e2049c18706aa4f7c3a5908b04c2024c3458220814f047c013810726be06ac10c4083837600541b887190526020c21f85951ee606f40db848f203a131c4bd822302e609ec2178637057e1d8c25782a31986029c8264083852606ec00a8371039a07240dc87190106033c0db901d057e131c0ab40d38c9a2baa067c3710376020c0d0952701a645e2041c01506e20dac0dd81cd039206e40e2871903a253240db813706aa1d2c1308667085650ec9ef9573122a024c33a80cf0106072c34f84332712088c14984c702ae050c91341cb83961ad20ebc36b0062062c39b41d1802a0dc41b581a1037d072e12584f6819f1b5412180cf07761ad20dfc1cd0e2600c4acd85090e6e013c10741bd8d1e460435941bb802a0dc40e686c68373528484c92c3045a5a9cb7241ab8be208820cbc5390a0d064e01982eb05d245420c4c5470ae6456a0abc6f70ac2338c2b78cf2813f1c4c04f413d866a1b749bf8263066e53240db81570191021613d842f0c6e08c42578429010a4132069c27b085e18dc069813c830f4f7c9ee41838e961b5c047417f8e4213ba0bdc1390359049e26b812682db089c0f3834f1f45038638995890ca6197cb3f858b22ce4f0425a84d12d06141c28184f1034a075c14c957100c2498493991ad079603820b5d5db04ba0a4c0bf837e82af537c166802d128a0eba0a3d11d2b6e48aa0a2c6cd0da6141a04dd075013645ea09ed145213a45dc1349174801300e426c831105ae002416a412f8c66110422290c0821f578c09c8721021d049e0de81bf028a432a03cd0b7024e10dc03c837c821f52640874127aca20ffc21b408f811e043a092c237225e4d8a051c0a3233d043e22a894b026e05ea084c51f0a3a020207ac0f521ca052c8cf40f5829e051c88d40e1829e3aea04ec09d0059037e16990f905a2444a067c2a903b609aa05ec8fb0a1102de14980eb2ae64f7c011817f0439028e88d818920e5027e0918121288604ba04dc183223901d62aa960520ea060c8bd40538b36112201fc58f022500560008014807344f48df8189211900563a38014805719d4388861b0bea3bec01f865d0daa0b8a00bc2b11f19005600b802b0b3a014c00a807501363ecc6ff8d9301463edc0678cdf0562027c34882b12abe39645748aed1a7e0d6401c81968147364c57787110c361a2c1638c7106aa3964051918b06b2551a051c35b2a8d026e00a8017014501d600b802b00a600543b885670e0a1cfc2ce80750d0a026c15e80cf017a038433a80b701be0b64b9581851f7902de71f8cd70742063c158869111464ebc453809f2d5211d442980b681c300ac2b387050ee20494087802a817b00ac2ce825b073e0d5406f825b19ae091c193937c816f02d4228409b8056159c38280b701ca0e8404d40b784b60e7c04dc0df1b1101d600b802b00a600543b885670e0a1cfc6bd82bd019e333415886912abe384c2e782d91be5005600b80151cc238040298d951f4a01d472f85d10d02026c6ca82bd1cc21bcc57b8fa51c4a04641aa8c730cda5d2435d88d9061620041b5836d2b660ad416f81ef0412396a04fc1e305fe1d9a04dcdcf2ad6236cb508c7280eb0af457b8af50e221a2c1638e5b18e63d5408d81ef0ef900560298fa5002e00ac00a8075169636cc2f987110d163ccc30d825b058e07d43248e8506aa32440f791df23ce1dd41e688f3105a184c11a8233103d01d674385d1039500560298fa5002e00ac03a80b7017a) (q (ReplayFast.packedGroup 6 0x2f245f4893f17d600f41c3800f06d20c5440b951f171608040f68f5680ab001c001838300aa17bca7d80090085015600380550002016cabd8f5280b700040048bc92af6016a02ac0070cb21b9cbb7800106c20ce4a7b833f00e9010e00185d52cfa2f22003c6d90da21cd4003831d08ea002436c86470bae1b443988b330c1a1aac1248efd0946126c4c187a100de253405789331252248c384804307420fb42264051928e24bc1c48922800f1b64368873529e2001a020c0030706195c32384370baa5de47ae8bad03de2d4a003cfe10b3a01e4323804105ce17342e5800700da015400183830cae10dc02f8009006e175c2ec85590aea14dcaba85010782542c003806d00060da402882251ede3ba4a968f2e80f33f84124976f063a03b4323864f20125e0203ac0031e863f3c778952d1e61001e036800900063d347a580071dcd01b600183c90796403202fc7a92a6101560048003001e0b0c7a68f4b000f001c74a40518012000c74c8f8f1f16001c77540418db21b44bbe8734807b000c1c18e8880731aac39940178b3a011a00ac01b00ce047a006c3fd06aa1534b1992f4801300540048713002e00340b08719000207340e48367063600e40288041007a12d49e081990a0d010618d81c906c61c4c0b080410e5623ec282932f0096066449e833a80a31474084890d0092131c149809c80831c4cac587310a0e1b54049403d802e003400a800903920c6c0b08041007a23ec282804b041d010628e8195021100f600b800d002a002418d83670e26562c048850280731b1c2aa8199010a00f2016c48502ea00b2006c001002a003428e80170e5a14640188009013e1c4c0b2803902820104af1861e80830054006851900620dba01cc017062a0c6c00a87190012027c006851900621474396871302ca1554089861d0072187c157887303e2053402a80608073005c00680150a3a14642aa8009013e00c4041861d0bc6156c13980f7002a003428c80170a3a1cbc2aa80090c3a178c07786b4801b002400b8015001a172c2e3831d00020c6c4cf850528aa013c24e8558801b005c020811d002a1c640368009001a01240d281450a0a1c4c18e8001063602242838731007a020416784b5096e3dac7ca80c1017e17e42ff815704fe0b52006c0170082047400a871900da002418584d1001a0004028833d06c2036c03a84731ed63e542fc87631c6e354c73f82d70072046415d828321de1aec0a7866d00bd01d6028804100f21ddc028c041002a005c004806d023a06d40258001063a00340b48719061607c40a0836f00a201d404bc1130aa901d614f876300023e9405185a11aa601846d382af190a207c06a8e790412377a020c0090082012403a808f84ae172a03ac06d002a002404f8001012d01b6004806d0b961e342e3406d88c2005438c8009002e010482895b52bae579c032871300da03840c1808f13a60dbca34807480db00042aa81132789010600481b2807b1c4c0cb400da11605ecb41810e8013005401e908b0e9600340d481a7033a005c08e85810b16134404d80010aaa05047ca82d700620cbc1b08041024e00e406d80090bf23da40928283006a029c1e983c50c0201b427e80fe814f029c2d78eba814f4ea48c4822b0549026e006803d02ea05c400a874b033a005c2c0858b20a256d4aeb95e72c8a0dbc389803128d201e403acfd90d6a08b433a80ff06f610ca01ec015001a067400b811d0b02162c000835506de1b8c31f400981b63e5400485f8801b00542c08017001a00f4a78807500621cbc096836728624dfa03ac015002e53c4006858100ea00041b1809680eb005400b803d29e21c4c006812d02c2068419a831b03921b5437480bd0e6100f600680150b02162c00b830b00020d540a68074801b005400b803d01d655cc00c800d0a3a178a006c03d01d6005c00a858106c618d41b3957300460684230858b06160c54000831b029a02dc10c85552c0a481492492572166457c90e814b001900f604d80150b02005c05380310e5a00f404140a780020054053908b013611842c0858b0aba005c055833d06c20c6c0b596cb035a098427f82190aaa131c06780c52b82531c66a8cbf19e21a6c67140cf81560d8436a872b28620cea062c461002e0d84263842b063a0c6c3a580150e26160418587310dd60ae433a84f70d661a7c7ec94c719e233b44158c068157160404140a78002026c00a858106aa020a02fc5af1d76017c0e940098622002417a82d4801b0344006409da7c6279204dd4f1002d00ce0c9803322ba0bb490140978d8e0a02049c199066901e60bc939a807b4aec3aa87570aa6192c84c4017802a005c03c803d03320dc41b682b5056e024c00a8133012e13e447d8736812f00c43a74093856a024a01ec0010079024602781c9038a23ec16f83d70d6900f600a8091007a013c04b82b5056e042201ec079002a025c15882b70136073451f877f007a1af42ac409b812e005cada82b705620244a6c8079002a134404d819b06da04fcb9483550d7a0c7c0bc855301b23e540e083110ec60bac1af409b80f200543028079036a024404b8365002e56d4a6c8015056e071404d855b2e9a0ac415a867d0e321c4c12d81090e6614740bb817f0d560b6c067923d02da48aa04dc67d013618142aa409b81421c4c39986ab0e76) (ReplayFast.packedGroup 6 0x188c1fd959f09360154102854900265b8c3a380170b72167400f909b009655dc023804b002a013c024826d125e009449440178936001c84d8009125e245c4a689391252256402280828027007431183fb09360154acf850f0a321c8c2e185b50ed6004c00b85492b3e3f3400e86230c1a126c02a806d00ba24cc4a6892912b21b2402c406797222fec5ed8bc10bd22fda02ec953126625344a3892f12521bbc0424007800e1732012c05d11c2130c863401d804a073c38e849b268a007405c806700d201acbc140258e3a126c9a2801d017217342918521004a01a4bc140258e3a126c00e85cd0a424d1405c8675086603b4498823f2b7a0e640129104803b026c39b849b063a007204dc49b0cea1ab438e85190a4614842da85c30d6e0ad4024801f2f0610d41cc95c90215007638e86750d5a026cacf8737000e0914035801f003a5e0c21a81910731026e1b3930e80870534021404b80963f0a04cc597001502563a19354812700245e4409180122ea2042c5d10e1203344674083810a2df40418b750ee200045bd40898a3a00c428f820a810b1c6c5b3871916e21c345b482c101062dd43a1948512261a645b6876d0b222dcc25885eb16ee173c7f7887d2c8e2dba041d3cb040a2da45b3949b290a16dc5a640818a32023a03dc5832dd5010e021862880f316d401b40758d1e11ba039c06f16fa0dd45d3406f80a22dfc1ad8b6680db00dc29185210b822484a2f86b6806f000401b800680c72f745c98bc302562fe2001c0030129016e00194768083000c04c403d8006568a017c0032661001e0038549008200bc5f2803d00b615245e38205173a2f9c3788b890b6e2d6a02dc54917ce2f1c2e5858117a612a4378873d03c62e2433a96e3298a2dac0588be2805f00f4020802f00b62fec5e784ab080a172c5ed8ba50e0a160c5e092e106b201ec5c8405b805e010400385cb00b601b426585810cea5314b7184ab0de215742c182050bda01bc78f92e110fe014442893cd170e2e3c0318b6680df2e5c5c18b6d177a0b04b3182f680db2e9c33a84cb2dc653145fa854b16fa2fe433282550d0616043a08bdd0b0603e45e1405b8aba2f445cc867509965b8ca628bcb16de2f342e7866506b61a1c381876511d220dc2c18bb4805f010402d8bfb0b962f3c255855d0e82160c2c08bc117b63c7c382887f10fa4b84367802f17221c5418a8b630e6e1cd430686fd28462fca017cbcf0df20aec017805110da2fcc0398bf680bf500c5b2405b83c60104003805b0b961604b718b6b099612ac2ae858300be1a1c2f6806d169e2e0c336834d014901b63a0805125c201b43b2405f80be2e4a036c8e70dc22ef202fcbdd0b5a1c3406b405b8b962f442c18581176a2f1438284b125c25b8c10280511709015633a94c480a30d64132404d8c9a19543564043869a0d0c5a8402da9be00b2020c59d2706011a01ec5850b9500ee36a88bc807304542354037839e095a00dc1d9007500463788318801f18fc0be400d81ba556a003c5cb0af61562001c01b000e000c2e28010800700dc00183830bde0034024801b0786002400789411252248c23c900e806f001c00d85c30021006e00680af009e012c003800900060e0c49980a9002216e42df85ef0079004600680090db2193c4a080010ed200444a9400d800e003400d816301e61b6436881f713c5006ebb68007001a03cc00d83e30bc5006e0038161001a03cc14b8fe080231dc4182400f8a32003a006c011000e1b64368800d2ede1d4c39940118db21b4439a86d90da21cc4003862b1399003e00380090c9e16f495983530099001e00380670036047c0219537001e00dc776400780861b64368800f0e66001c1f380372a6e3bb40af8920801f191c36880070086091439781650012000c1c186d90cae54dc007801129a617bc4e281f70072409a008c00f008654dc01b86d1000e1cbc0b280090db257b401e81f700a20102007c043048a001c0b2830b053e00dc004800307061b6432786570cb21b9c32385d70da20154a69800f07c600440fb83cf062a0ccc14e8489122e2444407894c80ab00dc32386d10eaa156c021800702ca1b6436885190a4216d4184816e80a3000c2ea90271ee207fc75640438c8e193c35780372b5e001a01bc05b006e001c36c86d10086183c35593c8809b195c372853f04da408a021c03700b6001c01880090db21b44026868d00a21ccc0b281f70085014601b804d00b600243558043877a010a026c00700b6148402a403d8006175402840398baa175c026894d0f5a251a018c519006100de36c86d1006e00f401c805b806e0dc201ec0370db21b44399800707ce00f4bb780030706195c32395b5086e016c00080030706195c32395b51e2d016e00380558012000c2ea852300a2248201ec0010cb21b9c148403786f2001a007c007001b1cbcbbf4007aeda53c40068055000e164c323800900060e0c32b800f0876010a007cb33001203bc4a085e2801b000402a800d000e1b6436887310d562ccc12480090c9e156cabd849f114a4acc03787a12b320c140548bd50ee22f6a006c00f0b26000400380550f1a002432c86e70ab61554205831d001a0ce401b84151fc2127c14b400d8cb21b9c19d800c806f000c7a18fcf1de23cc474f84c30dbd003e02f80070012000c01b85d50bae)))) (q (q (ReplayFast.packedGroup 6 0x57c4e2825b262a0254000805c802b00cc00687370d56531c15b82b5001e013c005400f80aa00dc00a8736801b0ad415b803300fe008c15b80470c5601fc0269345063a0d84006833326fe1b5436e86e902220274585802c801b01fc15b8047063a0d84027805305620004019800f001a02cc315804d051200f407180210e4e1cb402d95b5035900860438043085a3fe404980610122491a007c0470c5601349a2831d0512000408f802f0052009c010810503860644799800f007a0324035400f810e15441cd83e90091003615b80470c560d84027805305620004019800d010e003c05083df008601d4159929b092a01bc3b888c317e5003615b80470c5601fc9a2831d06c2014c15a82b1000200cc2ad82090cea10dc94d83df07aa00d40218ff900c249148cd91dd249a07c492180f5001a0374117804480ff0c741b0804f056a000401980650102026c2ad808680d7047480e81ac809f0ad415b80010066004c38980a31fb2013c1b08047063a18ac04e958b0daa01ac04d83dd07ae194480e855b001e01d424a807f0086052419a407f8ab6493c3b88bce80d71c4c15b82b50146013c18e809d0daa011c315836100260004019804d066600240218ff900e9013e15a82b701461cdc03595932b361c4c03f8595009e119203fc1331f55014e18a803306da00ee00b877680670d9c0788365039a0ad40008747007600cc00b94c302aa067c05480390e6e056c9a28069138a0664b8381a100860784061805280671d1c0008033039a01760048b9317161dc45c8403980ba020439b4033aa4e01fc0ce876d001201fc0ce819905ca0d941b38039014e537c00082b100a2121c2d680328073002401c407f801202b401cc09906ca00e4981836506ce02ba01cc1c505ca0d94078836705620ad404180a900fe010c39b9315014a480c24b80790342067c10392430072492c858844b177d02661b2836729be571404c40ad86ca0d9c00480ad016200ec19a40b186ce0d9405381a10002010c01940ad80120b9405640a785621db40418051014d02961b28367014a00ca057d29b013101feac9825b02c6271201dc03b0daa1b7403f8732815b0d943ed937f05624c5403780830d26029e1ab8ba6814b235c04c40958312025204cc0df05b90256906818922c60bb4918408d811a0632048cdaf248101d604980750de202240488b9f012a1574005859517762f7c78f937b11ba36c45ae4091812a02645f7800b21162e2c383808917be157400080750576089c04840958eda2fbc0448bdf0016000403a80930e2601a47ec8227022e1c7c2d380a51775024627380928113002c2c5876d17de002c2c584b50002032c0bc8b9f01220d645c5831501125a0a048c00b0b16000425a80cb02f22e7c049816900ea22d45ae40078b16001a03ac00117d901665fa807517cd008e02a803700b10046008874717b900465cd800117b61dc45ea8005012219ac0538bb707da1a140088bd7030a572415980710c462d640418b870c9208dc1a38607012a17445ec4011973600045ed877117aa029c5db8685000a02441f6866b010a01b4008861b003a11d40118bc480232e6c0008bdb0ee22f540028091014e2edc1f6866b010a01b45ec867f00222f1401184750af61722011c743004609445ac40118b9e00045ed877117aa029c5db800501221d745e9826d178a19fc381866b014a00441909334814f00140488bdb010a01b424885c916b215742bb8347178a1a6c5e94075814e001400085270aaa002405385dd0f2e177c004800117f6199403a80a70bba16b43cb8827178502ae1f983f50ef1029e2ee80090002125203ed677280501d60048bd0804b16e40124069811200c428e851f0e5e011ca6a8068809f4074a2181230242142403e934e8047173c1c484110f29007604286b50b9a0adc15a8054803300045d840178b7612fc18a801d0046005c1b8823900f2129a00bc0f302aa005c29e83e30b8a0062011c01d097e0c541b586ab0472013a00ec5bb003a0b140cc833b066a0d94069401d8b7612fc18a800106da0dc446b8239014e02ac29e865d00621bf438d8f37056e4d140258055138a0f7c12d821b004609840048179034a44140d38555030201d400e8faf051e103c6dd40ab862a0dc405380a9856e01aa053c715058a17f203cc1590101013e29e831507c6013c1b64025804a01e2047c025011d0226012808880db00940364037804a00da016c0250059028e012810880570094015409f804a062a04ec0250a25021e01280868137009427b4085804a073a040c02510e501fe012875280d700943054069804a1ada032c02513050176012896680b3009449b4055804a24c2027c0251259012e01289208093009425e40478bc600960048024808b13543e74025804a00044a940258e8e25642f281cd2bc6157401285810b0615ec499892912720814027804504b62532022c9170e8e25642f489130d220114b718922808b1a1439e866b00fd00964a087470ee2256200fc70b0ba500760978608803300c41da401787ca08f200ac6ab0b99004e2c08007800e073c04080078a321604025400580260074315862d2b3e001429187230e521cbc00a861f1ec5001624d8015000a001a00ac01900ca02b2009c205003a188c24d80552b3e0fec2a480132dc61d1c00b81cf003a) (ReplayFast.packedGroup 5 0x10402b8075005201b40028b950cd600740068b7f0016004c0088029004a2e5c07e80410e660dcc311861b17320cf404580e502a63d42002c057000a01d2009c057002500a602b808500e9009602e805700ea0094014807a804b015c03a805d010a009202ec057092201d202bc05700b71d1c5d340578ee2010202ac00b018e054430d84cc80a7002caaf40038e92162c00140018002019a021c0010085013e0008fa4809b000484a404b80022f92024c00116c5011e0008b90808b00045ed404180022e9201ec00117ed00ee0008bc0807300045f9403781d20f3c04e403580022f3a00fc33d1ea900563a382550016007c345861b1df6185cb978663109e00343b8827d063e0d5c03b826f143e00542b2811b2805007e0068009063e09f40398771001a00d43798009063e17dc39e83971046208499e93cd1002071c01b801f172500de3b8800917f100d618f8a8e803f408415e868304aa081c38587ed04a65004406801f27ea0a2cb808231061e040406884e1078e4c7a019c687049e07bc33485cf0e7e0aec383835d0eca084c47488e711da1b3c02b889720421b843de942325720ddcb8084b3079a0e2c41780ab04060752018c00117f500560048b8c801f002c1b840078b16001c0009095096a162c00a800e805f021401284a30942011a00ec085063a0c6c00e80650e5e009200ec31d00ca0072014c5c300d9009601b85cc80431dc403a4013802601d200ac0310e26141c0cc808f02660024000800b06e20c6c00a8075017611cc04d8556802b00240188001011202ec239809b0ab5003e38984b50b16002c00780690a0d003e0cc836e801b00ec18a802280171d1c005800106aa0052005c00900660adc02982b5001a003c00a82b101060cf4010804f0bea002c000802f001201d42aa8025007e098403381f300e200a2017c001012d00b636a84428053169c7ac88db279a1dc40314025804a55ea011c02306d5009e2558128804700cc1b6402180660adc15a800d001e133c005c00b002b00cc006836c801700540278053056a0004005807909020564054813b009a0434148400b856e0ad40198053001a003c0278001001600840048095084900860118021067a0adc15a803300a60034007804f0562000411b84870fb601c40ef835500120cec0bc8083092a06041ca835d170a2e445c0869b1711008e01382b7056a0054019800d001e013c14482b100020284afe802302b200a40d697290b3614ec9748354805319d406480410d460232013c0150066003431395ed08c204c4011c675056a012c01c83df2bd64022010c01500660adc15a8053001a003c02782b10206)) (q (ReplayFast.packedGroup 4 0x540f780032e5e1b8c00c90612016099c8eb4001800a1d1c0188075007615a4342800d11d221449e680070002096c015839f29520062003c0050e8e00c400680470e0e001c00b4001800a00f401d8747008a00040c78082800b00140078020800f162c0bc804c800b1d1c0028bf90022001a002c0050016185c02c4007800a001c041818500b1001e00586b5000a2f9c5b280070cda093c46d8645026a2f0c2458bb2800b0014008c60d0c462fd403e8b64800b0014001c00b0d6a0044006811302f24dfc19d86d50dba00b418d831d06c6000c01b81ac802f005c023804b0576009c01a401d8012001200ac00b013d004e00680548023002ca18400780be00c2002c00f0026001c002818500721d1c018800d008e0d6402487772a8d001e3a38031001a011c3838075000a020c00380110ace010c07d40078e8e00c4006804706b2001c02582130069004e0078075000a004c00a80828027003c0c2874700ea00743068005057a1dc40098bf4803b0614348874700165cbc2ed4013809e2d943bb87890616008a007c08500da0074007400580b6015c03a800500261c9c0174013800a007c00980110e22039438a8b7f004a2e5c02081531731007e0128b97000a1c545bf801300221c4407285e9010600a4020800b030a0dcc00f8ba0800b) (q (ReplayFast.packedGroup 1 0x4c029804b010600e42b18032800300143a38031001a011c383807500161cfc024803b0d0a15a4000876500a21a4428a8185016a02fc23080390036) (ReplayFast.packedGroup 0 0x12007400780050e8e00c40248075001a011c000868f007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34801 : (runProg 6 (evenMask 217) (s34801,get4 s34801 0) p34801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6096 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h26 h46 h64 h78 h79 h86 h90 h95 h96 h106 h120 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34801 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,Z6630,(R u1 Z4 1)⟩,⟨Z926,Z4333,(R Z7584 u46 46),Z926⟩,⟨(R u117 Z1909 117),(R Z5061 u86 86),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2658,Z5724,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z174 68),Z3739,(R Z6853 u95 95),(R u68 Z174 68)⟩,⟨Z1135,Z4509,Z7805,Z1135⟩,⟨(R Z2053 u56 56),(R Z5173 u86 86),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u53 Z2818 53),Z5855,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3942,(R Z7091 u46 46),(R u1 Z402 1)⟩,⟨(R Z1389 u95 95),Z4626,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2233,Z5419,Z2233,Z2233⟩,⟨Z2999,(R Z6156 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z655,(R Z4153 u86 86),Z7380,Z655⟩,⟨Z1706,(R Z4801 u78 78),Z1706,Z1706⟩,⟨(R u79 Z2434 79),(R Z5543 u106 106),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3327,(R Z6414 u95 95),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,Z6680,(R u65 Z28 65)⟩,⟨Z969,Z4368,(R (R Z7656 u46 46) u95 95),Z969⟩,⟨Z1957,(R Z5097 u86 86),Z1957,Z1957⟩,⟨(R u124 Z2700 124),(R Z5755 u106 106),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z237,Z3786,Z6940,Z237⟩,⟨Z1185,Z4545,Z1185,Z1185⟩,⟨(R u120 Z2073 120),Z5216,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2892 120),(R Z5994 u95 95),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4002 u78 78),(R Z7137 u95 95),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1448,Z4666,Z1448,Z1448⟩,⟨(R u124 Z2285 124),Z5453,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3041 121),Z6214,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4171 u86 86),(R Z7449 u46 46),(R u79 Z738 79)⟩,⟨Z1782,(R Z4820 u78 78),Z1782,Z1782⟩,⟨(R u64 Z2460 64),Z5566,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3386,Z6462,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3671,(R Z6744 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),Z4393,(R Z7733 u95 95),(R u68 Z1010 68)⟩,⟨Z1982,(R Z5130 u86 86),Z1982,Z1982⟩,⟨(R u53 Z2735 53),(R Z5782 u106 106),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3833,(R Z7018 u46 46),(R u79 Z316 79)⟩,⟨(R u57 Z1248 57),(R Z4569 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,Z5256,Z2145,Z2145⟩,⟨(R u57 Z2921 57),Z6052,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4024 u78 78),(R Z7167 u46 46),(R u4 Z551 4)⟩,⟨(R u26 Z1506 26),Z4705,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2344,Z5480,Z2344,Z2344⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6308,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4212,Z7480,(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1822 4),(R Z4857 u78 78),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2491,(R Z5665 u106 106),Z2491,Z2491⟩,⟨Z3454,Z6526,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3713,(R Z6802 u46 46),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R Z4473 u106 106),(R (R Z7772 u46 46) u95 95),(R u117 Z1067 117)⟩,⟨Z2013,(R (R Z5151 u86 86) u106 106),Z2013,Z2013⟩,⟨(R u117 Z2752 117),Z5816,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z358,Z3880,Z7070,Z358⟩,⟨(R u26 Z1313 26),Z4598,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2204,Z5284,Z2204,Z2204⟩,⟨(R u121 Z2940 121),Z6094,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4130 u86 86),(R Z7260 u95 95),(R u68 Z589 68)⟩,⟨(R u96 Z1643 96),(R (R Z4763 u78 78) u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2403,Z5521,Z2403,Z2403⟩,⟨(R u64 Z3220 64),(R Z6366 u95 95),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4245,Z7524,(R u65 Z854 65)⟩,⟨(R u68 Z1860 68),(R Z4877 u78 78),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2581,Z5693,Z2581,Z2581⟩,⟨Z3527,(R Z6576 u95 95),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,Z6642,(R u1 Z13 1)⟩,⟨Z938,Z4342,(R Z7598 u95 95),Z938⟩,⟨(R u117 Z1917 117),(R Z5067 u86 86),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2663,Z5730,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z182 1),Z3756,(R Z6865 u46 46),(R u1 Z182 1)⟩,⟨Z1153,(R Z4514 u106 106),Z7824,Z1153⟩,⟨Z2058,(R Z5181 u86 86),Z2058,Z2058⟩,⟨(R u53 Z2822 53),Z5927,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3970,Z7099,(R u65 Z422 65)⟩,⟨(R Z1393 u95 95),Z4641,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2239,Z5423,Z2239,Z2239⟩,⟨(R u57 Z3013 57),Z6182,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z663,(R Z4158 u86 86),(R Z7407 u46 46),Z663⟩,⟨Z1729,(R Z4805 u78 78),Z1729,Z1729⟩,⟨Z2439,(R Z5549 u106 106),Z2439,Z2439⟩,⟨Z3337,Z6424,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,Z6704,(R u65 Z32 65)⟩,⟨(R u4 Z978 4),Z4377,(R Z7688 u95 95),(R u4 Z978 4)⟩,⟨Z1965,(R Z5104 u86 86),Z1965,Z1965⟩,⟨(R u124 Z2707 124),(R Z5762 u106 106),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z249,Z3792,(R Z6962 u95 95),Z249⟩,⟨(R (R Z1208 u32 32) u56 56),Z4550,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u57 Z2086 57),Z5223,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2901 120),Z6010,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4008 u78 78),(R (R Z7141 u46 46) u95 95),(R Z515 u15 15)⟩,⟨Z1472,Z4673,Z1472,Z1472⟩,⟨(R Z2316 u46 46),Z5457,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 Z3092 124),Z6224,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4184 u86 86),(R Z7455 u95 95),(R u79 Z746 79)⟩,⟨Z1793,(R Z4840 u78 78),Z1793,Z1793⟩,⟨(R u64 Z2464 64),Z5572,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3417,(R Z6480 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3677,Z6764,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),Z4398,(R (R Z7737 u46 46) u95 95),(R u68 Z1016 68)⟩,⟨Z1990,(R Z5136 u86 86),Z1990,Z1990⟩,⟨(R u117 Z2739 117),Z5791,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z330,Z3840,(R Z7031 u46 46),Z330⟩,⟨(R u121 Z1277 121),(R Z4584 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2159 u46 46),Z5260,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2928 57),Z6064,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4029 u78 78),Z7197,(R u4 Z560 4)⟩,⟨Z1510,Z4730,Z1510,Z1510⟩,⟨Z2376,Z5486,Z2376,Z2376⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6318,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4220,Z7491,(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1831 4),(R (R Z4861 u78 78) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2504 u128 128),Z5672,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3469,Z6544,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3719,(R Z6814 u46 46),(R u68 Z162 68)⟩,⟨Z1082,Z4481,(R (R Z7778 u46 46) u95 95),Z1082⟩,⟨Z2024,(R Z5157 u86 86),Z2024,Z2024⟩,⟨(R u53 Z2760 53),Z5823,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3884,Z7074,(R u68 Z367 68)⟩,⟨Z1346,Z4613,Z1346,Z1346⟩,⟨Z2213,Z5290,Z2213,Z2213⟩,⟨(R u121 Z2944 121),Z6114,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z599,(R Z4136 u86 86),(R Z7279 u46 46),Z599⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z4770 u78 78),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2409,Z5526,Z2409,Z2409⟩,⟨(R (R Z3259 u95 95) u128 128),Z6374,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u26 Z873 26),Z4250,(R Z7531 u95 95),(R u26 Z873 26)⟩,⟨Z1865,(R Z4883 u78 78),Z1865,Z1865⟩,⟨Z2585,Z5707,Z2585,Z2585⟩,⟨Z3534,(R Z6584 u95 95),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z6660 u46 46),(R u65 Z20 65)⟩,⟨Z950,Z4348,(R Z7603 u95 95),Z950⟩,⟨(R Z1945 u46 46),(R Z5088 u86 86),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2690 u60 60),Z5738,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z207 65),Z3763,(R Z6879 u46 46),(R u65 Z207 65)⟩,⟨Z1161,Z4521,Z7834,Z1161⟩,⟨(R u120 Z2064 120),(R Z5192 u86 86),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z5962,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3982 u78 78),(R Z7114 u46 46),(R u65 Z430 65)⟩,⟨(R (R Z1419 u32 32) u60 60),Z4648,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2243,Z5429,Z2243,Z2243⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6192,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4163 u86 86),(R Z7419 u46 46),(R Z675 u46 46)⟩,⟨Z1744,(R Z4811 u78 78),Z1744,Z1744⟩,⟨(R u79 Z2443 79),Z5554,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3353,Z6432,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R Z6727 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R Z4382 u106 106),(R (R Z7701 u46 46) u95 95),(R u4 Z987 4)⟩,⟨Z1970,(R Z5108 u86 86),Z1970,Z1970⟩,⟨(R u53 Z2722 53),(R Z5768 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3801,(R Z6992 u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z4557 u106 106),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u57 Z2095 57),Z5227,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2908 120),Z6018,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4014 u78 78),(R Z7148 u46 46),(R u79 Z525 79)⟩,⟨Z1481,Z4686,Z1481,Z1481⟩,⟨Z2321,(R Z5465 u106 106),Z2321,Z2321⟩,⟨(R (R u124 Z3099 124) u128 128),Z6254,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4188 u86 86),(R Z7459 u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1803,(R Z4847 u78 78),Z1803,Z1803⟩,⟨(R u64 Z2474 64),Z5580,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3427,(R Z6498 u95 95),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3684,Z6783,(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),Z4404,(R Z7750 u46 46),(R u53 Z1032 53)⟩,⟨Z2002,(R Z5140 u86 86),Z2002,Z2002⟩,⟨(R u117 Z2743 117),Z5797,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3868,(R Z7044 u95 95),(R u4 Z340 4)⟩,⟨(R u26 Z1299 26),(R Z4588 u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2189,(R Z5268 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2932 121),Z6074,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4042 u78 78),Z7217,(R u4 Z566 4)⟩,⟨Z1520,(R (R Z4754 u78 78) u86 86),Z1520,Z1520⟩,⟨(R Z2395 u106 106),Z5492,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3204,(R Z6336 u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u96 Z804 96),Z4224,Z7496,(R u96 Z804 96)⟩,⟨(R u4 Z1837 4),(R (R Z4867 u78 78) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5680,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3475,Z6552,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3726,(R Z6839 u95 95),(R u68 Z166 68)⟩,⟨Z1097,Z4488,(R Z7784 u95 95),Z1097⟩,⟨Z2028,(R Z5163 u86 86),Z2028,Z2028⟩,⟨(R u120 (R u117 Z2780 117) 120),Z5831,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3888,Z7079,(R u68 Z377 68)⟩,⟨Z1353,Z4617,Z1353,Z1353⟩,⟨Z2219,Z5296,Z2219,Z2219⟩,⟨(R u57 Z2952 57),Z6130,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4144 u86 86),Z7307,(R u79 Z637 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z4775 u78 78),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2418,(R Z5532 u106 106),Z2418,Z2418⟩,⟨(R u64 Z3267 64),(R Z6386 u46 46),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z887,Z4316,(R Z7537 u95 95),Z887⟩,⟨(R u53 Z1885 53),(R Z4889 u78 78),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2611,(R Z5711 u106 106),Z2611,Z2611⟩,⟨Z3542,Z6602,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,(R Z6673 u46 46),(R u65 Z24 65)⟩,⟨Z964,Z4362,(R Z7627 u46 46),Z964⟩,⟨(R Z1949 u46 46),(R Z5093 u86 86),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u124 Z2694 124),Z5746,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3780,Z6898,(R u65 Z214 65)⟩,⟨(R Z1179 u95 95),Z4528,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u120 Z2068 120),(R Z5212 u106 106),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u117 Z2846 117),Z5978,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u26 Z459 26),(R Z3993 u78 78),(R Z7128 u95 95),(R u26 Z459 26)⟩,⟨(R u124 Z1430 124),Z4653,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u124 Z2274 124),Z5445,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z3037 121),(R Z6200 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4167 u86 86),(R Z7440 u46 46),(R u79 Z732 79)⟩,⟨(R Z1762 u106 106),(R (R Z4816 u78 78) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u79 Z2447 79),Z5560,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3376,Z6442,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3647,Z6738,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4388,Z7709,(R u68 Z1002 68)⟩,⟨Z1974,(R Z5114 u86 86),Z1974,Z1974⟩,⟨(R u53 Z2728 53),(R Z5774 u106 106),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3808,(R Z7007 u95 95),(R Z302 u15 15)⟩,⟨Z1235,(R Z4562 u106 106),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5233,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),Z6034,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4020 u78 78),(R Z7159 u46 46),(R u79 Z538 79)⟩,⟨Z1498,Z4692,Z1498,Z1498⟩,⟨Z2328,Z5473,Z2328,Z2328⟩,⟨(R (R u124 Z3104 124) u128 128),Z6284,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z758,Z4198,Z7474,Z758⟩,⟨Z1815,(R Z4851 u78 78),Z1815,Z1815⟩,⟨Z2484,Z5655,Z2484,Z2484⟩,⟨Z3445,Z6512,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3707,Z6790,(R u4 Z151 4)⟩,⟨(R u53 Z1043 53),Z4418,(R Z7763 u46 46),(R u53 Z1043 53)⟩,⟨Z2007,(R Z5147 u86 86),Z2007,Z2007⟩,⟨(R u117 Z2748 117),Z5805,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3876,Z7054,(R u4 Z347 4)⟩,⟨(R u26 Z1309 26),Z4593,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2196,(R Z5276 u106 106),Z2196,Z2196⟩,⟨(R u121 Z2936 121),Z6084,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4048 u78 78),Z7238,(R u68 Z581 68)⟩,⟨Z1566,(R (R Z4759 u78 78) u86 86),Z1566,Z1566⟩,⟨(R (R Z2399 u78 78) u106 106),Z5498,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3208 u128 128),Z6351,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4230,(R Z7513 u95 95),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),(R Z4871 u78 78),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5687,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,(R Z6556 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3733,(R Z6848 u95 95),(R u68 Z170 68)⟩,⟨Z1101,Z4494,(R (R Z7792 u46 46) u95 95),Z1101⟩,⟨Z2032,(R Z5167 u86 86),Z2032,Z2032⟩,⟨(R u117 Z2785 117),Z5842,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z387,(R Z3902 u86 86),(R Z7086 u95 95),Z387⟩,⟨Z1364,Z4621,Z1364,Z1364⟩,⟨Z2224,Z5302,Z2224,Z2224⟩,⟨(R u57 (R u26 Z2956 26) 57),Z6138,(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4149 u86 86) u106 106),(R Z7349 u46 46),(R u79 Z641 79)⟩,⟨(R u65 Z1689 65),(R Z4779 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2430,Z5537,Z2430,Z2430⟩,⟨Z3317,Z6404,Z3317,Z3317⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4328,(R Z7569 u95 95),(R (R Z915 u86 86) u90 90)⟩,⟨(R u117 Z1900 117),(R Z4897 u78 78),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2635,Z5718,Z2635,Z2635⟩,⟨Z3548,(R Z6616 u46 46),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,Z6634,(R u1 Z5 1)⟩,⟨Z928,Z4336,(R Z7588 u95 95),Z928⟩,⟨(R u117 Z1911 117),(R (R Z5063 u86 86) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2660,Z5725,Z2660,Z2660⟩⟩,⟨⟨Z175,Z3741,(R Z6854 u95 95),Z175⟩,⟨Z1137,Z4510,Z7809,Z1137⟩,⟨(R Z2054 u56 56),(R Z5176 u86 86),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u53 Z2819 53),Z5856,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3950,Z7092,(R u65 Z415 65)⟩,⟨(R Z1390 u95 95),Z4628,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2236,Z5420,Z2236,Z2236⟩,⟨(R u57 Z3010 57),Z6158,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z657,(R Z4154 u86 86),(R Z7392 u46 46),Z657⟩,⟨Z1712,(R Z4802 u78 78),Z1712,Z1712⟩,⟨(R u79 Z2436 79),(R Z5544 u106 106),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3331,(R Z6416 u95 95),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R Z6690 u46 46),(R u65 Z29 65)⟩,⟨Z970,Z4373,(R Z7657 u95 95),Z970⟩,⟨Z1959,(R Z5100 u86 86),Z1959,Z1959⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z5759 u106 106),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨Z242,Z3787,(R Z6942 u46 46),Z242⟩,⟨(R Z1203 u32 32),Z4546,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u120 Z2076 120),Z5217,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2895 120),Z5998,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4004 u78 78),(R Z7138 u95 95),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1469,Z4668,Z1469,Z1469⟩,⟨(R u124 Z2287 124),(R Z5454 u106 106),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3086 124),(R Z6218 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4172 u86 86),Z7450,(R u79 Z740 79)⟩,⟨Z1787,(R Z4821 u78 78),Z1787,Z1787⟩,⟨Z2461,Z5567,Z2461,Z2461⟩,⟨Z3388,Z6468,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3672,Z6745,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),Z4394,(R Z7734 u95 95),(R u68 Z1012 68)⟩,⟨Z1984,(R Z5131 u86 86),Z1984,Z1984⟩,⟨(R u53 Z2736 53),(R Z5788 u106 106),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3835,Z7019,(R u79 Z321 79)⟩,⟨(R u57 Z1254 57),(R Z4570 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2151,Z5257,Z2151,Z2151⟩,⟨(R u57 Z2922 57),Z6054,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4025 u78 78),(R Z7168 u46 46),(R u4 Z554 4)⟩,⟨(R u26 Z1507 26),Z4706,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2345,Z5481,Z2345,Z2345⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6310,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4213 u106 106),(R Z7483 u46 46),(R Z784 u32 32)⟩,⟨(R u4 Z1825 4),(R Z4858 u78 78),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2493,(R Z5666 u106 106),Z2493,Z2493⟩,⟨Z3455,(R Z6536 u95 95),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3715,Z6803,(R u68 Z159 68)⟩,⟨(R u117 Z1069 117),(R Z4474 u106 106),(R Z7773 u95 95),(R u117 Z1069 117)⟩,⟨Z2014,(R (R Z5152 u86 86) u106 106),Z2014,Z2014⟩,⟨Z2753,Z5817,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z361 68),Z3881,Z7071,(R u68 Z361 68)⟩,⟨(R u26 Z1314 26),Z4600,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2207,Z5285,Z2207,Z2207⟩,⟨(R u121 Z2941 121),Z6096,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4132 u86 86),(R (R Z7261 u46 46) u95 95),(R u68 Z590 68)⟩,⟨(R u96 Z1644 96),(R (R Z4766 u78 78) u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2404,(R Z5522 u106 106),Z2404,Z2404⟩,⟨(R u64 Z3221 64),(R Z6368 u95 95),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z859,Z4246,(R Z7527 u46 46),Z859⟩,⟨(R u68 Z1862 68),(R Z4878 u78 78),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2582,Z5696,Z2582,Z2582⟩,⟨Z3530,(R Z6578 u95 95),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,Z6644,(R u1 Z15 1)⟩,⟨Z941,Z4344,(R Z7600 u95 95),Z941⟩,⟨Z1924,(R Z5068 u86 86),Z1924,Z1924⟩,⟨Z2665,Z5731,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z186 1),Z3758,Z6871,(R u1 Z186 1)⟩,⟨Z1155,Z4517,(R Z7827 u46 46),Z1155⟩,⟨(R u120 Z2059 120),(R Z5182 u86 86),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z5954,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3977 u78 78) u86 86),(R Z7103 u46 46),(R u65 Z424 65)⟩,⟨Z1394,Z4642,Z1394,Z1394⟩,⟨Z2240,Z5424,Z2240,Z2240⟩,⟨(R u57 Z3014 57),Z6184,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z664,(R Z4160 u86 86),Z7408,Z664⟩,⟨Z1734,(R Z4806 u78 78),Z1734,Z1734⟩,⟨(R u79 Z2440 79),(R Z5550 u106 106),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3341,Z6426,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,Z6716,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4378,(R Z7693 u46 46),(R u4 Z982 4)⟩,⟨Z1966,(R (R Z5105 u86 86) u106 106),Z1966,Z1966⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z5763 u106 106),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨Z250,Z3795,(R Z6967 u46 46),Z250⟩,⟨(R u96 Z1213 96),Z4552,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2089 57),Z5224,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 Z2904 120),(R Z6013 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z517,(R (R Z4009 u78 78) u106 106),(R Z7142 u95 95),Z517⟩,⟨Z1473,Z4674,Z1473,Z1473⟩,⟨(R Z2318 u46 46),Z5458,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u124 Z3093 124),Z6226,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4185 u86 86),(R Z7456 u95 95),(R u79 Z749 79)⟩,⟨Z1796,(R Z4842 u78 78),Z1796,Z1796⟩,⟨(R u64 Z2471 64),Z5575,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3422,Z6484,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3680,Z6769,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,Z4399,(R Z7738 u95 95),Z1018⟩,⟨Z1995,(R Z5137 u86 86),Z1995,Z1995⟩,⟨(R u117 Z2740 117),Z5794,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z3854,Z7038,Z334⟩,⟨(R u121 Z1279 121),(R Z4585 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2160,Z5261,Z2160,Z2160⟩,⟨(R u57 Z2929 57),(R Z6066 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4030 u78 78),(R Z7198 u46 46),(R u4 Z561 4)⟩,⟨(R u26 Z1517 26),Z4732,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2377,Z5487,Z2377,Z2377⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6326,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z793 79),Z4221,(R Z7492 u95 95),(R u79 Z793 79)⟩,⟨(R u4 Z1833 4),(R (R Z4862 u78 78) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2505 u128 128),Z5673,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3470,Z6546,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3721,(R Z6825 u46 46),(R u68 Z163 68)⟩,⟨Z1088,Z4482,(R Z7779 u95 95),Z1088⟩,⟨Z2025,(R Z5158 u86 86),Z2025,Z2025⟩,⟨(R u53 Z2761 53),Z5826,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3885,Z7076,(R u68 Z371 68)⟩,⟨Z1347,Z4614,Z1347,Z1347⟩,⟨Z2215,Z5291,Z2215,Z2215⟩,⟨(R u121 Z2945 121),Z6118,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z609,(R Z4141 u86 86),(R Z7287 u46 46),Z609⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z4772 u78 78),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2412,Z5527,Z2412,Z2412⟩,⟨(R (R Z3260 u95 95) u128 128),Z6376,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z877,Z4252,(R Z7533 u95 95),Z877⟩,⟨Z1871,(R Z4884 u78 78),Z1871,Z1871⟩,⟨Z2607,(R Z5708 u106 106),Z2607,Z2607⟩,⟨Z3536,(R (R Z6588 u46 46) u95 95),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z6662,(R u65 Z21 65)⟩,⟨Z954,Z4349,Z7609,Z954⟩,⟨(R Z1946 u46 46),(R Z5090 u86 86),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2691 u56 56) u60 60),Z5741,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z208 65),Z3775,Z6887,(R u65 Z208 65)⟩,⟨(R Z1176 u95 95),Z4522,(R Z7837 u46 46),(R Z1176 u95 95)⟩,⟨Z2065,Z5208,Z2065,Z2065⟩,⟨(R u117 Z2843 117),Z5966,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3984 u78 78),(R Z7119 u95 95),(R u65 Z431 65)⟩,⟨(R u96 Z1426 96),Z4649,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2267 u60 60),Z5430,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6194,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4164 u86 86),Z7428,(R Z676 u46 46)⟩,⟨Z1750,(R Z4812 u78 78),Z1750,Z1750⟩,⟨Z2444,Z5557,Z2444,Z2444⟩,⟨Z3355,(R Z6434 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3641,Z6732,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R Z4384 u106 106),(R Z7702 u95 95),(R u4 Z989 4)⟩,⟨Z1971,(R Z5109 u86 86),Z1971,Z1971⟩,⟨(R u53 Z2724 53),(R Z5769 u106 106),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3803,(R Z6997 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨(R u120 Z1218 120),(R Z4558 u106 106),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u57 Z2102 57),Z5228,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u120 Z2909 120) u128 128),Z6020,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4016 u78 78),Z7150,(R u79 Z526 79)⟩,⟨(R Z1495 u95 95),Z4688,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2322,(R Z5466 u106 106),Z2322,Z2322⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6260 u95 95),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4193,(R Z7464 u46 46),(R (R u79 Z755 79) u95 95)⟩,⟨Z1808,(R Z4848 u78 78),Z1808,Z1808⟩,⟨(R Z2476 u46 46),Z5586,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3428,(R Z6500 u95 95),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3686,(R Z6784 u95 95),(R u4 Z148 4)⟩,⟨(R u53 Z1036 53),Z4413,Z7754,(R u53 Z1036 53)⟩,⟨Z2003,(R Z5141 u86 86),Z2003,Z2003⟩,⟨(R u117 Z2744 117),Z5800,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3873,Z7048,(R u4 Z341 4)⟩,⟨(R u26 Z1300 26),Z4589,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2190,(R Z5269 u106 106),Z2190,Z2190⟩,⟨(R u121 Z2933 121),Z6076,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4044 u78 78),Z7219,(R u68 Z574 68)⟩,⟨(R u96 Z1530 96),(R (R Z4756 u78 78) u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5493,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3205 u128 128),Z6338,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4226,Z7498,(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),(R Z4868 u78 78),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5681,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3486,(R Z6553 u46 46),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3727,Z6843,(R u68 Z167 68)⟩,⟨Z1098,Z4489,(R (R Z7787 u46 46) u95 95),Z1098⟩,⟨Z2029,(R Z5164 u86 86),Z2029,Z2029⟩,⟨(R u120 (R u117 Z2781 117) 120),Z5837,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z378 68),Z3889,Z7082,(R u68 Z378 68)⟩,⟨Z1355,Z4618,Z1355,Z1355⟩,⟨Z2220,Z5297,Z2220,Z2220⟩,⟨(R u57 (R u26 Z2953 26) 57),Z6132,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4145 u86 86),(R Z7311 u95 95),(R u79 Z638 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z4776 u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2423 u15 15),Z5533,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),(R Z6388 u46 46),(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4322,(R Z7542 u46 46),(R (R Z911 u86 86) u90 90)⟩,⟨(R u53 Z1888 53),(R Z4892 u78 78),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2613,(R Z5715 u106 106),Z2613,Z2613⟩,⟨Z3545,Z6606,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3586,(R Z6674 u46 46),(R u65 Z25 65)⟩,⟨Z966,Z4364,(R Z7643 u95 95),Z966⟩,⟨(R Z1950 u46 46),(R Z5094 u86 86),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z5752,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3782,(R Z6913 u46 46),(R u65 Z218 65)⟩,⟨(R Z1180 u95 95),Z4529,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u120 Z2070 120),Z5213,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u117 Z2847 117),Z5982,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z462,(R Z3994 u78 78),Z7132,Z462⟩,⟨(R u124 (R u96 Z1438 96) 124),Z4654,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2275,Z5446,Z2275,Z2275⟩,⟨(R u121 Z3038 121),Z6202,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4168 u86 86),(R Z7444 u95 95),(R u79 Z733 79)⟩,⟨(R Z1763 u106 106),(R Z4817 u78 78),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2448,Z5561,Z2448,Z2448⟩,⟨Z3380,Z6456,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3649,(R Z6739 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z4389,Z7724,(R u68 Z1004 68)⟩,⟨Z1975,(R Z5127 u86 86),Z1975,Z1975⟩,⟨(R u53 Z2729 53),(R Z5777 u106 106),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3809,Z7009,(R Z303 u15 15)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4564 u106 106),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2126 121),Z5234,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),Z6036,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z543,(R Z4021 u78 78),Z7160,Z543⟩,⟨(R Z1499 u95 95),Z4701,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2334,Z5474,Z2334,Z2334⟩,⟨Z3105,Z6294,Z3105,Z3105⟩⟩,⟨⟨Z773,Z4200,(R Z7475 u46 46),Z773⟩,⟨Z1816,(R Z4852 u78 78),Z1816,Z1816⟩,⟨Z2485,Z5657,Z2485,Z2485⟩,⟨Z3446,(R Z6518 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3708,Z6793,(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),Z4420,(R Z7764 u46 46),(R u117 Z1062 117)⟩,⟨Z2008,(R (R Z5148 u86 86) u106 106),Z2008,Z2008⟩,⟨(R u117 Z2749 117),Z5806,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3877,Z7058,(R u4 Z351 4)⟩,⟨(R u26 Z1310 26),Z4594,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2198,Z5277,Z2198,Z2198⟩,⟨(R u121 Z2937 121),(R Z6088 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4122 u86 86),(R Z7244 u46 46),(R u68 Z583 68)⟩,⟨Z1568,(R (R Z4760 u78 78) u86 86),Z1568,Z1568⟩,⟨(R (R Z2400 u78 78) u106 106),Z5501,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3209,Z6358,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z845 65),Z4232,(R Z7518 u46 46),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),(R Z4874 u78 78),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5688,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3501,Z6560,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3735,(R Z6849 u95 95),(R u68 Z171 68)⟩,⟨Z1102,Z4505,(R Z7794 u95 95),Z1102⟩,⟨Z2034,(R Z5170 u86 86),Z2034,Z2034⟩,⟨(R u117 Z2787 117),Z5845,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3903 u86 86),Z7087,(R u1 Z389 1)⟩,⟨Z1367,Z4622,Z1367,Z1367⟩,⟨Z2225,Z5305,Z2225,Z2225⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6140,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4150 u86 86) u106 106),(R Z7358 u46 46),(R Z650 u78 78)⟩,⟨(R u65 Z1694 65),(R Z4782 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2431 79),Z5540,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3321,Z6406,Z3321,Z3321⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4329 u106 106),(R Z7574 u46 46),(R (R Z916 u86 86) u90 90)⟩,⟨(R u117 Z1903 117),(R Z4903 u78 78),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2636,Z5719,Z2636,Z2636⟩,⟨Z3550,Z6618,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3569,(R Z6638 u46 46),(R u1 Z7 1)⟩,⟨Z930,Z4337,(R Z7593 u46 46),Z930⟩,⟨(R u117 Z1913 117),(R Z5065 u86 86),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2661,Z5726,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),Z3750,Z6856,(R u1 Z176 1)⟩,⟨Z1146,Z4512,(R Z7812 u46 46),Z1146⟩,⟨(R Z2055 u56 56),(R Z5177 u86 86),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u53 Z2820 53),Z5862,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3954,Z7093,(R u65 Z418 65)⟩,⟨Z1391,Z4629,Z1391,Z1391⟩,⟨Z2237,(R Z5421 u106 106),Z2237,Z2237⟩,⟨(R u57 Z3011 57),Z6162,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z658,(R Z4156 u86 86),Z7398,Z658⟩,⟨Z1724,(R (R Z4803 u78 78) u106 106),Z1724,Z1724⟩,⟨(R u79 Z2437 79),(R Z5545 u106 106),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3333,Z6418,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R Z6692 u46 46),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),Z4374,(R Z7658 u95 95),(R u4 Z973 4)⟩,⟨Z1961,(R Z5101 u86 86),Z1961,Z1961⟩,⟨(R u120 Z2704 120),(R Z5760 u106 106),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z243,Z3789,Z6946,Z243⟩,⟨(R Z1205 u56 56),Z4548,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2078,Z5220,Z2078,Z2078⟩,⟨(R u120 Z2897 120),Z6002,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z493,(R Z4005 u78 78),(R Z7139 u95 95),Z493⟩,⟨Z1470,Z4670,Z1470,Z1470⟩,⟨(R Z2290 u106 106),Z5455,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3087 124),(R Z6220 u46 46),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4181 u86 86),(R Z7453 u95 95),(R u79 Z742 79)⟩,⟨Z1788,(R Z4824 u78 78),Z1788,Z1788⟩,⟨(R u64 Z2462 64),Z5570,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3399,Z6474,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3674,Z6750,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),Z4396,(R Z7735 u95 95),(R u68 Z1013 68)⟩,⟨Z1986,(R Z5132 u86 86),Z1986,Z1986⟩,⟨(R u117 Z2737 117),Z5789,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3837,(R Z7023 u46 46),(R u79 Z322 79)⟩,⟨(R u121 Z1274 121),(R Z4581 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2157 u46 46),(R Z5258 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2926 57),Z6058,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4026 u78 78),(R Z7184 u46 46),(R u4 Z555 4)⟩,⟨Z1508,Z4708,Z1508,Z1508⟩,⟨Z2346,Z5482,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6314 u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4214 u106 106),(R Z7484 u46 46),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1827 4),(R (R Z4859 u78 78) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2498,(R Z5670 u106 106),Z2498,Z2498⟩,⟨Z3456,Z6538,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3716,(R Z6809 u95 95),(R u68 Z160 68)⟩,⟨(R Z1070 u86 86),Z4477,(R Z7774 u95 95),(R Z1070 u86 86)⟩,⟨Z2016,(R (R Z5155 u86 86) u106 106),Z2016,Z2016⟩,⟨(R u53 Z2758 53),Z5821,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3882,Z7072,(R u68 Z365 68)⟩,⟨Z1341,Z4601,Z1341,Z1341⟩,⟨Z2210,Z5286,Z2210,Z2210⟩,⟨(R u121 Z2942 121),Z6106,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4133 u86 86),(R Z7262 u95 95),(R u68 Z592 68)⟩,⟨(R u96 Z1646 96),(R (R Z4767 u78 78) u86 86),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2406,Z5524,Z2406,Z2406⟩,⟨Z3237,Z6370,Z3237,Z3237⟩⟩,⟨⟨Z864,Z4248,Z7528,Z864⟩,⟨(R u68 Z1863 68),(R Z4881 u78 78),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2583,Z5697,Z2583,Z2583⟩,⟨Z3531,(R Z6580 u95 95),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,Z6654,(R u1 Z16 1)⟩,⟨Z942,Z4345,(R (R Z7601 u46 46) u95 95),Z942⟩,⟨Z1931,(R Z5071 u86 86),Z1931,Z1931⟩,⟨Z2666,Z5736,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3761,(R Z6874 u46 46),(R u65 Z202 65)⟩,⟨Z1156,Z4518,Z7830,Z1156⟩,⟨Z2061,(R Z5185 u86 86),Z2061,Z2061⟩,⟨(R u120 (R u117 Z2834 117) 120),Z5957,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3978 u78 78) u86 86),Z7105,(R u65 Z427 65)⟩,⟨(R u26 Z1396 26),Z4644,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2241,Z5425,Z2241,Z2241⟩,⟨(R u57 Z3015 57),Z6188,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z666,(R Z4161 u86 86),(R Z7414 u95 95),Z666⟩,⟨Z1736,(R Z4807 u78 78),Z1736,Z1736⟩,⟨Z2441,Z5551,Z2441,Z2441⟩,⟨Z3351,Z6428,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z6719,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4380,(R Z7697 u95 95),(R u4 Z984 4)⟩,⟨Z1968,(R Z5106 u86 86),Z1968,Z1968⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z5766 u106 106),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3799,Z6976,(R (R Z275 u78 78) u86 86)⟩,⟨(R u120 Z1215 120),(R Z4553 u106 106),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u57 Z2091 57),(R Z5225 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z6014 u46 46),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4010 u78 78) u106 106),(R Z7143 u95 95),(R Z518 u15 15)⟩,⟨Z1478,Z4676,Z1478,Z1478⟩,⟨(R Z2319 u46 46),Z5462,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u124 Z3094 124),Z6234,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4186 u86 86),(R (R Z7457 u46 46) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1799,(R Z4843 u78 78),Z1799,Z1799⟩,⟨Z2472,Z5576,Z2472,Z2472⟩,⟨Z3424,Z6494,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3682,(R Z6775 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z4400,(R Z7739 u95 95),Z1023⟩,⟨Z1998,(R (R Z5138 u86 86) u106 106),Z1998,Z1998⟩,⟨(R u117 Z2741 117),Z5795,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3861,Z7039,(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R Z4586 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),Z5266,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2930 121),(R Z6068 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4032 u78 78),Z7202,(R u4 Z563 4)⟩,⟨(R u26 Z1518 26),(R (R Z4751 u78 78) u86 86),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2382,Z5488,Z2382,Z2382⟩,⟨Z3158,Z6330,Z3158,Z3158⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4222,Z7493,(R u96 (R u79 Z794 79) 96)⟩,⟨(R u4 Z1834 4),(R (R Z4863 u78 78) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2506 u128 128),Z5678,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3471,Z6548,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3722,(R Z6830 u95 95),(R u68 Z164 68)⟩,⟨Z1093,Z4485,(R Z7782 u95 95),Z1093⟩,⟨Z2026,(R Z5159 u86 86),Z2026,Z2026⟩,⟨(R u53 Z2762 53),Z5827,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3886,Z7077,(R u68 Z372 68)⟩,⟨Z1349,Z4615,Z1349,Z1349⟩,⟨Z2216,Z5292,Z2216,Z2216⟩,⟨Z2946,Z6126,Z2946,Z2946⟩⟩,⟨⟨Z618,(R Z4142 u86 86),Z7297,Z618⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z4773 u78 78),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2413,Z5530,Z2413,Z2413⟩,⟨(R (R Z3261 u95 95) u128 128),Z6378,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u26 Z879 26),Z4313,(R (R Z7535 u46 46) u95 95),(R u26 Z879 26)⟩,⟨(R u53 Z1874 53),(R Z4887 u78 78),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2608,(R Z5709 u106 106),Z2608,Z2608⟩,⟨Z3538,(R Z6592 u95 95),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,Z6664,(R u65 Z22 65)⟩,⟨Z958,Z4352,Z7616,Z958⟩,⟨Z1947,(R Z5091 u86 86),Z1947,Z1947⟩,⟨(R (R Z2692 u56 56) u60 60),Z5742,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z212 65),Z3776,(R Z6892 u95 95),(R u65 Z212 65)⟩,⟨(R Z1177 u95 95),Z4524,(R Z7843 u46 46),(R Z1177 u95 95)⟩,⟨(R u120 Z2066 120),Z5210,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u117 Z2844 117),Z5970,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z436,(R Z3990 u78 78),(R Z7124 u46 46),Z436⟩,⟨(R u124 (R u96 Z1427 96) 124),Z4650,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨(R Z2268 u60 60),Z5443,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6196,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4165 u86 86),(R Z7430 u46 46),(R Z677 u46 46)⟩,⟨(R Z1760 u106 106),(R Z4814 u78 78),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u79 Z2445 79),Z5558,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3357,(R Z6436 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,Z6733,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z4385,(R Z7703 u95 95),(R u4 Z990 4)⟩,⟨Z1972,(R Z5110 u86 86),Z1972,Z1972⟩,⟨(R u53 Z2725 53),(R Z5772 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,Z3805,(R (R Z7005 u46 46) u95 95),Z281⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z4559 u106 106),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u121 Z2121 121),Z5229,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u120 Z2910 120) u128 128),Z6022,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4017 u78 78),(R Z7154 u46 46),(R u79 Z531 79)⟩,⟨(R Z1496 u95 95),Z4689,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2323,(R Z5471 u106 106),Z2323,Z2323⟩,⟨(R (R u124 Z3101 124) u128 128),Z6262,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4194,(R Z7470 u46 46),(R (R u79 Z756 79) u95 95)⟩,⟨Z1813,(R (R Z4849 u78 78) u106 106),Z1813,Z1813⟩,⟨Z2481,(R Z5653 u106 106),Z2481,Z2481⟩,⟨Z3430,Z6502,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3691,Z6787,(R u4 Z149 4)⟩,⟨(R u53 Z1038 53),Z4414,Z7756,(R u53 Z1038 53)⟩,⟨Z2004,(R Z5142 u86 86),Z2004,Z2004⟩,⟨(R u117 Z2745 117),Z5801,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3874,(R Z7049 u46 46),(R u4 Z345 4)⟩,⟨(R u26 Z1302 26),Z4590,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2193,(R Z5270 u106 106),Z2193,Z2193⟩,⟨(R u121 Z2934 121),Z6078,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4046 u78 78),(R Z7223 u46 46),(R u68 Z577 68)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R Z4757 u78 78) u86 86),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5494,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3206 u128 128),Z6340,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z833,Z4227,(R Z7503 u95 95),Z833⟩,⟨(R u68 Z1848 68),(R Z4869 u78 78),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5685,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,(R Z6554 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3729,(R Z6844 u46 46),(R u68 Z168 68)⟩,⟨Z1099,Z4490,(R Z7788 u95 95),Z1099⟩,⟨Z2030,(R Z5165 u86 86),Z2030,Z2030⟩,⟨(R u120 (R u117 Z2782 117) 120),Z5838,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z379 68),Z3890,Z7084,(R u68 Z379 68)⟩,⟨Z1358,Z4619,Z1358,Z1358⟩,⟨Z2221,Z5298,Z2221,Z2221⟩,⟨(R u57 Z2954 57),(R Z6133 u95 95),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4146 u86 86),(R Z7328 u46 46),(R u79 Z639 79)⟩,⟨(R u1 Z1663 1),(R Z4777 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2428,Z5534,Z2428,Z2428⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u60 60) 64),Z6392,(R u64 (R (R (R Z3286 u32 32) u56 56) u60 60) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u60 60) 64)⟩⟩,⟨⟨(R Z913 u86 86),Z4325,(R Z7553 u46 46),(R Z913 u86 86)⟩,⟨(R u53 Z1891 53),(R Z4893 u78 78),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2623,(R Z5716 u106 106),Z2623,Z2623⟩,⟨Z3546,Z6610,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R Z6676 u46 46),(R u65 Z26 65)⟩,⟨Z967,Z4366,(R Z7648 u46 46),Z967⟩,⟨Z1952,(R Z5095 u86 86),Z1952,Z1952⟩,⟨(R u120 Z2698 120),(R Z5753 u106 106),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z225,Z3783,(R Z6928 u46 46),Z225⟩,⟨(R Z1181 u95 95),Z4530,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2071,Z5214,Z2071,Z2071⟩,⟨(R u117 Z2848 117),Z5986,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z3996 u78 78),(R Z7133 u46 46),(R (R Z487 u78 78) u90 90)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z4656,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R u124 Z2276 124),Z5447,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3039 121),Z6206,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4169 u86 86),Z7447,(R u79 Z735 79)⟩,⟨(R Z1764 u106 106),(R Z4818 u78 78),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2454,Z5564,Z2454,Z2454⟩,⟨Z3382,(R Z6458 u95 95),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3651,Z6740,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z4390,(R Z7727 u46 46),(R u68 Z1006 68)⟩,⟨Z1976,(R (R Z5128 u86 86) u106 106),Z1976,Z1976⟩,⟨(R u53 Z2731 53),(R Z5778 u106 106),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3823,Z7010,(R Z306 u15 15)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4565 u106 106),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2128 121),Z5250,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),Z6046,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z546,(R Z4022 u78 78),(R Z7163 u46 46),Z546⟩,⟨Z1500,Z4702,Z1500,Z1500⟩,⟨Z2336,Z5476,Z2336,Z2336⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6298,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4206,Z7476,(R (R Z779 u15 15) u32 32)⟩,⟨Z1817,(R Z4853 u78 78),Z1817,Z1817⟩,⟨Z2487,Z5661,Z2487,Z2487⟩,⟨Z3451,(R Z6520 u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3710,Z6796,(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),Z4469,(R Z7769 u95 95),(R u117 Z1064 117)⟩,⟨Z2010,(R (R Z5149 u86 86) u106 106),Z2010,Z2010⟩,⟨(R u117 Z2750 117),Z5809,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3878,(R Z7064 u46 46),(R u4 Z352 4)⟩,⟨(R u26 Z1311 26),Z4596,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2200,Z5278,Z2200,Z2200⟩,⟨(R u121 Z2938 121),Z6090,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4124 u86 86),(R Z7248 u95 95),(R u68 Z586 68)⟩,⟨Z1571,(R (R Z4761 u78 78) u86 86),Z1571,Z1571⟩,⟨Z2401,Z5502,Z2401,Z2401⟩,⟨Z3211,Z6362,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),Z4233,(R Z7522 u95 95),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),(R Z4875 u78 78),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2560,Z5691,Z2560,Z2560⟩,⟨Z3503,Z6564,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3737,(R Z6851 u95 95),(R u68 Z172 68)⟩,⟨Z1129,Z4506,Z7797,Z1129⟩,⟨Z2039,(R Z5171 u86 86),Z2039,Z2039⟩,⟨Z2806,Z5846,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z392 1),Z3930,Z7088,(R u1 Z392 1)⟩,⟨Z1375,Z4624,Z1375,Z1375⟩,⟨Z2226,Z5306,Z2226,Z2226⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6144,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z653,(R (R Z4151 u86 86) u106 106),(R (R Z7366 u46 46) u95 95),Z653⟩,⟨(R u65 Z1698 65),(R Z4783 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2432,Z5541,Z2432,Z2432⟩,⟨Z3323,Z6410,Z3323,Z3323⟩⟩,⟨⟨Z917,(R Z4330 u106 106),Z7578,Z917⟩,⟨(R u117 Z1905 117),(R Z5058 u86 86),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2639,Z5720,Z2639,Z2639⟩,⟨Z3563,Z6620,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R Z6640 u46 46),(R u1 Z12 1)⟩,⟨Z935,Z4340,(R Z7597 u95 95),Z935⟩,⟨(R u117 Z1914 117),(R Z5066 u86 86),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2662,Z5727,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z180 1),Z3754,(R Z6859 u46 46),(R u1 Z180 1)⟩,⟨Z1151,(R Z4513 u106 106),(R Z7819 u46 46),Z1151⟩,⟨(R Z2056 u56 56),(R Z5178 u86 86),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u53 Z2821 53),Z5868,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3966,(R Z7098 u95 95),(R u65 Z421 65)⟩,⟨(R Z1392 u95 95),Z4632,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2238,Z5422,Z2238,Z2238⟩,⟨(R u57 Z3012 57),Z6176,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z660,(R Z4157 u86 86),(R Z7402 u95 95),Z660⟩,⟨Z1726,(R Z4804 u78 78),Z1726,Z1726⟩,⟨Z2438,(R Z5546 u106 106),Z2438,Z2438⟩,⟨Z3335,Z6422,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R Z6694 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),Z4376,(R Z7682 u46 46),(R u4 Z976 4)⟩,⟨Z1963,(R Z5103 u86 86),Z1963,Z1963⟩,⟨(R u124 Z2706 124),(R Z5761 u106 106),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z248,Z3791,(R Z6950 u95 95),Z248⟩,⟨(R (R Z1207 u32 32) u56 56),Z4549,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2083,Z5221,Z2083,Z2083⟩,⟨(R u120 Z2898 120),Z6006,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4006 u78 78),(R Z7140 u95 95),(R Z514 u15 15)⟩,⟨Z1471,Z4672,Z1471,Z1471⟩,⟨Z2295,Z5456,Z2295,Z2295⟩,⟨(R u124 Z3088 124),Z6222,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4182 u86 86),(R Z7454 u95 95),(R u79 Z744 79)⟩,⟨Z1789,(R Z4825 u78 78),Z1789,Z1789⟩,⟨Z2463,Z5571,Z2463,Z2463⟩,⟨Z3413,(R Z6478 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,(R Z6760 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z4397,(R Z7736 u95 95),(R u68 Z1015 68)⟩,⟨Z1988,(R Z5133 u86 86),Z1988,Z1988⟩,⟨(R u117 Z2738 117),Z5790,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3839,Z7028,(R u79 Z327 79)⟩,⟨(R u121 Z1276 121),(R Z4582 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2158 u46 46),Z5259,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2927 57),Z6060,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4028 u78 78),Z7191,(R u4 Z557 4)⟩,⟨Z1509,Z4729,Z1509,Z1509⟩,⟨Z2347,Z5483,Z2347,Z2347⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6316 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z791 79),Z4217,Z7490,(R u79 Z791 79)⟩,⟨(R u4 Z1828 4),(R (R Z4860 u78 78) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2503 u128 128),(R Z5671 u106 106),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3458,Z6540,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3718,Z6810,(R u68 Z161 68)⟩,⟨Z1079,Z4478,(R Z7777 u95 95),Z1079⟩,⟨Z2021,(R (R Z5156 u86 86) u106 106),Z2021,Z2021⟩,⟨(R u53 Z2759 53),Z5822,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3883,(R Z7073 u95 95),(R u68 Z366 68)⟩,⟨Z1343,Z4602,Z1343,Z1343⟩,⟨Z2212,Z5287,Z2212,Z2212⟩,⟨(R u121 Z2943 121),Z6110,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z595,(R Z4134 u86 86),(R Z7274 u46 46),Z595⟩,⟨(R u96 Z1649 96),(R Z4769 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2407,Z5525,Z2407,Z2407⟩,⟨(R Z3258 u128 128),Z6372,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u26 Z869 26),Z4249,Z7529,(R u26 Z869 26)⟩,⟨(R u68 Z1864 68),(R Z4882 u78 78),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2584,Z5700,Z2584,Z2584⟩,⟨Z3533,(R Z6582 u95 95),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R Z6658 u46 46),(R u1 Z18 1)⟩,⟨Z948,Z4346,(R Z7602 u95 95),Z948⟩,⟨Z1937,(R Z5072 u86 86),Z1937,Z1937⟩,⟨Z2669,Z5737,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z206 65),Z3762,(R Z6878 u46 46),(R u65 Z206 65)⟩,⟨Z1158,Z4520,(R Z7833 u46 46),Z1158⟩,⟨(R u120 Z2062 120),(R Z5186 u86 86),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z5958,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3980 u78 78) u86 86),Z7108,(R u65 Z428 65)⟩,⟨(R u26 Z1397 26),Z4646,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2242,Z5426,Z2242,Z2242⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6190,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z669,(R Z4162 u86 86),Z7416,Z669⟩,⟨Z1739,(R Z4808 u78 78),Z1739,Z1739⟩,⟨(R u79 Z2442 79),Z5552,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3352,Z6430,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z6725,Z35⟩,⟨(R u4 Z986 4),(R Z4381 u106 106),(R Z7699 u95 95),(R u4 Z986 4)⟩,⟨Z1969,(R Z5107 u86 86),Z1969,Z1969⟩,⟨(R u53 Z2721 53),(R Z5767 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3800,(R Z6978 u46 46),(R Z277 u86 86)⟩,⟨(R u96 Z1216 96),(R Z4554 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2093 57),Z5226,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z6016 u46 46),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z523,(R (R Z4012 u78 78) u106 106),Z7145,Z523⟩,⟨Z1479,Z4685,Z1479,Z1479⟩,⟨(R Z2320 u46 46),Z5463,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3098 124),Z6238,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4187 u86 86),(R Z7458 u95 95),(R u79 Z753 79)⟩,⟨Z1802,(R Z4844 u78 78),Z1802,Z1802⟩,⟨(R u64 Z2473 64),Z5579,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3425,Z6496,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3683,Z6781,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z4402,(R Z7744 u46 46),(R u53 Z1027 53)⟩,⟨Z2001,(R Z5139 u86 86),Z2001,Z2001⟩,⟨(R u117 Z2742 117),Z5796,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3866,Z7042,(R u4 Z339 4)⟩,⟨(R Z1282 u90 90),(R Z4587 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2162 u46 46),Z5267,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2931 121),Z6070,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4041 u78 78),(R Z7206 u95 95),(R u4 Z564 4)⟩,⟨(R u26 Z1519 26),(R (R Z4753 u78 78) u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2388,Z5489,Z2388,Z2388⟩,⟨(R Z3183 u46 46),(R Z6334 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u96 Z803 96),Z4223,Z7494,(R u96 Z803 96)⟩,⟨(R u4 Z1836 4),(R (R Z4866 u78 78) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5679,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3472,Z6550,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3725,(R Z6835 u46 46),(R u68 Z165 68)⟩,⟨Z1095,Z4486,(R (R Z7783 u46 46) u95 95),Z1095⟩,⟨Z2027,(R Z5160 u86 86),Z2027,Z2027⟩,⟨(R u53 Z2763 53),Z5830,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3887,(R Z7078 u46 46),(R u68 Z373 68)⟩,⟨Z1352,Z4616,Z1352,Z1352⟩,⟨Z2217,Z5293,Z2217,Z2217⟩,⟨(R u57 Z2951 57),Z6129,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4143 u86 86),(R Z7303 u46 46),(R Z621 u15 15)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z4774 u78 78) u106 106),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2415,Z5531,Z2415,Z2415⟩,⟨(R Z3263 u95 95),Z6382,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u26 Z882 26),Z4314,(R Z7536 u95 95),(R u26 Z882 26)⟩,⟨(R u53 Z1879 53),(R Z4888 u78 78),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2610,(R Z5710 u106 106),Z2610,Z2610⟩,⟨Z3540,(R Z6596 u95 95),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3583,Z6666,(R u65 Z23 65)⟩,⟨Z961,Z4361,(R Z7619 u46 46),Z961⟩,⟨(R Z1948 u46 46),(R (R Z5092 u86 86) u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2693 120),Z5745,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z213 65),Z3778,(R Z6897 u46 46),(R u65 Z213 65)⟩,⟨Z1178,Z4526,(R Z7849 u46 46),Z1178⟩,⟨Z2067,Z5211,Z2067,Z2067⟩,⟨(R u117 Z2845 117),Z5974,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u26 Z452 26),(R Z3992 u78 78),Z7125,(R u26 Z452 26)⟩,⟨(R u124 Z1429 124),Z4652,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2273,(R Z5444 u106 106),Z2273,Z2273⟩,⟨(R u121 Z3036 121),(R Z6198 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4166 u86 86),(R Z7435 u95 95),(R Z678 u46 46)⟩,⟨Z1761,(R Z4815 u78 78),Z1761,Z1761⟩,⟨(R u79 Z2446 79),Z5559,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3373,Z6440,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3644,Z6734,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z4386,(R Z7708 u46 46),(R u68 Z999 68)⟩,⟨Z1973,(R Z5113 u86 86),Z1973,Z1973⟩,⟨(R u53 Z2726 53),(R Z5773 u106 106),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z291,Z3806,(R Z7006 u95 95),Z291⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z4561 u106 106),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u121 Z2123 121),Z5230,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u120 Z2911 120) u128 128),Z6030,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4018 u78 78),Z7155,(R u79 Z532 79)⟩,⟨(R Z1497 u95 95),Z4690,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2325,(R Z5472 u106 106),Z2325,Z2325⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z6280 u46 46),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4196,Z7471,(R (R u79 Z757 79) u95 95)⟩,⟨Z1814,(R Z4850 u78 78),Z1814,Z1814⟩,⟨Z2482,Z5654,Z2482,Z2482⟩,⟨Z3441,Z6508,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3692,(R Z6789 u46 46),(R u4 Z150 4)⟩,⟨(R u53 Z1041 53),Z4416,(R Z7759 u46 46),(R u53 Z1041 53)⟩,⟨Z2005,(R Z5146 u86 86),Z2005,Z2005⟩,⟨(R u117 Z2747 117),Z5802,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3875,Z7053,(R u4 Z346 4)⟩,⟨(R u26 Z1305 26),Z4592,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2194,(R Z5275 u106 106),Z2194,Z2194⟩,⟨(R u121 Z2935 121),Z6082,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4047 u78 78),Z7235,(R u68 Z580 68)⟩,⟨Z1564,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1564,Z1564⟩,⟨(R Z2398 u78 78),Z5497,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3207 u128 128),Z6350,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4228,(R Z7508 u46 46),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),(R Z4870 u78 78),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5686,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R Z6555 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3732,Z6845,(R u68 Z169 68)⟩,⟨Z1100,Z4493,(R (R Z7791 u46 46) u95 95),Z1100⟩,⟨Z2031,(R Z5166 u86 86),Z2031,Z2031⟩,⟨(R u117 Z2784 117),Z5841,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z384,Z3892,Z7085,Z384⟩,⟨Z1363,Z4620,Z1363,Z1363⟩,⟨Z2222,Z5301,Z2222,Z2222⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z6134 u95 95),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4147 u86 86),(R Z7339 u46 46),(R u79 Z640 79)⟩,⟨(R u1 Z1677 1),(R Z4778 u78 78),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2429,Z5536,Z2429,Z2429⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64),Z6394,(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64)⟩⟩,⟨⟨(R Z914 u90 90),Z4326,(R Z7561 u46 46),(R Z914 u90 90)⟩,⟨Z1893,(R Z4896 u78 78),Z1893,Z1893⟩,⟨Z2634,Z5717,Z2634,Z2634⟩,⟨Z3547,(R Z6614 u46 46),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,Z6678,(R u65 Z27 65)⟩,⟨Z968,Z4367,(R Z7652 u95 95),Z968⟩,⟨Z1954,(R Z5096 u86 86),Z1954,Z1954⟩,⟨(R u120 Z2699 120),(R Z5754 u106 106),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z236,Z3784,Z6934,Z236⟩,⟨Z1182,Z4533,Z1182,Z1182⟩,⟨(R u120 Z2072 120),Z5215,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2891 120),Z5990,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4001 u78 78),Z7134,(R (R Z490 u90 90) u106 106)⟩,⟨Z1447,Z4665,Z1447,Z1447⟩,⟨(R u124 Z2278 124),Z5452,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3040 121),Z6208,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4170 u86 86),Z7448,(R u79 Z736 79)⟩,⟨Z1765,(R Z4819 u78 78),Z1765,Z1765⟩,⟨Z2459,Z5565,Z2459,Z2459⟩,⟨Z3385,(R Z6460 u95 95),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3665,Z6742,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z4392,(R Z7728 u46 46),(R u68 Z1008 68)⟩,⟨Z1977,(R Z5129 u86 86),Z1977,Z1977⟩,⟨(R u53 Z2732 53),(R Z5781 u106 106),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3830,Z7013,(R u79 Z315 79)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z4566 u106 106),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2138,Z5251,Z2138,Z2138⟩,⟨(R u57 Z2920 57),Z6050,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4023 u78 78),Z7164,(R u4 Z548 4)⟩,⟨(R u26 Z1505 26),Z4704,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2342,Z5479,Z2342,Z2342⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6302,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z780 u15 15),Z4209,(R Z7479 u46 46),(R Z780 u15 15)⟩,⟨Z1818,(R Z4854 u78 78),Z1818,Z1818⟩,⟨Z2489,(R Z5663 u106 106),Z2489,Z2489⟩,⟨Z3452,Z6524,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3712,(R Z6797 u95 95),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),Z4470,(R Z7771 u95 95),(R u117 Z1065 117)⟩,⟨Z2012,(R (R Z5150 u86 86) u106 106),Z2012,Z2012⟩,⟨(R u117 Z2751 117),Z5810,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3879,Z7068,(R u4 Z353 4)⟩,⟨(R u26 Z1312 26),Z4597,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2202,Z5283,Z2202,Z2202⟩,⟨(R u121 Z2939 121),Z6092,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4129 u86 86),(R Z7253 u46 46),(R u68 Z587 68)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z4762 u78 78) u86 86),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2402,Z5508,Z2402,Z2402⟩,⟨(R u64 Z3216 64),Z6364,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4236,Z7523,(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),(R Z4876 u78 78),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2576,Z5692,Z2576,Z2576⟩,⟨Z3505,(R Z6570 u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3738,(R (R Z6852 u46 46) u95 95),(R u68 Z173 68)⟩,⟨Z1134,Z4507,Z7800,Z1134⟩,⟨(R Z2051 u56 56),(R Z5172 u86 86),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u53 Z2817 53),Z5852,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3934 u106 106),Z7090,(R u1 Z398 1)⟩,⟨(R Z1388 u95 95),Z4625,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2228,Z5312,Z2228,Z2228⟩,⟨(R u121 Z2977 121),Z6150,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z654,(R (R Z4152 u86 86) u106 106),(R Z7373 u46 46),Z654⟩,⟨(R u65 Z1700 65),(R Z4799 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2433,(R Z5542 u106 106),Z2433,Z2433⟩,⟨Z3325,Z6412,Z3325,Z3325⟩⟩,⟨⟨Z922,(R Z4332 u106 106),(R Z7579 u95 95),Z922⟩,⟨(R u117 Z1907 117),(R Z5059 u86 86),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2649,Z5723,Z2649,Z2649⟩,⟨Z3564,Z6622,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34801 ok34801)
