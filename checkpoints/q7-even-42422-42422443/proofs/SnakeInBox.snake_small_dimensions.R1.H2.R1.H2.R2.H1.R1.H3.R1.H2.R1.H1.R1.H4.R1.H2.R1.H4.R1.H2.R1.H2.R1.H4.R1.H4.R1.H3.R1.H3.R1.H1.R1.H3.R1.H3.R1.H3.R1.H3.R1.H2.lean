import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s24720 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277145) (lf 90117) (lf 90117)) (node (lf 810740302977712260) (lf 102266124582956) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489704943750) (lf 1022401787740766228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 1153043562209460272) (lf 8389501029) (lf 8389501029))) (node (node (lf 1253521) (lf 95666437472284) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 1035926877187637300) (lf 103915728511117) (lf 103915728511117)) (node (lf 1974477) (lf 140752723410980) (lf 1974477) (lf 1974477)) (lf 2023603)) (node (node (lf 1812111379) (lf 16643981317) (lf 1812111379) (lf 1812111379)) (node (lf 31339638579237) (lf 139652339056726) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777865) (lf 1044959922884509788) (lf 1777865) (lf 1777865)) (lf 14020088513050138345532)) (node (node (lf 51129237069845) (lf 1135039056419192944) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224218816401005428890) (lf 9150621006130030886998) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076771388835266596) (lf 8191075026037589147668) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162395))) (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 1080958476085919788) (lf 1384489) (lf 1384489)) (node (lf 1908937) (lf 1022407285433204758) (lf 1908937) (lf 1908937)) (node (lf 8523735143) (lf 1153049061109858372) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 783720902088310828) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 131953878499386) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564352197) (lf 1022438073504071728) (lf 14564352197) (lf 14564352197)) (lf 2040053)) (node (node (lf 12147957909) (lf 1080976069681348684) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759956) (lf 136355548954736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725718491165) (lf 5903651734897633214476) (lf 68725718491165) (lf 68725718491165)) (lf 14093884496544365527102)) (node (node (lf 85837127663780156267462668) (lf 12482723868) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100905971885) (lf 1144050653250650202) (lf 139100905971885) (lf 139100905971885)) (node (lf 62129454243913) (lf 6936696432321592819738) (lf 62129454243913) (lf 62129454243913)) (lf 3227943))) (node (node (node (lf 1351813) (lf 3408241) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 139649654702126) (lf 12416524453) (lf 12416524453)) (node (lf 51132458688581) (lf 1022420479841370138) (lf 51132458688581) (lf 51132458688581)) (lf 1974385)) (node (node (lf 112711552835723) (lf 1116988374025961518) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 9371909862027747311674) (lf 1450033) (lf 1450033)) (node (lf 1098999269451923604) (lf 1130512370738184252) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 17114783959)) (node (node (lf 2214797333) (lf 117656804606038) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974287270054) (lf 9371981929517390020684) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 2089183) (lf 7231979437793722482700) (lf 2089183) (lf 2089183)) (lf 3195139)) (node (node (lf 14966513807) (lf 1117004865827602460) (lf 14966513807) (lf 14966513807)) (node (lf 17114325167) (lf 1022405085738827788) (lf 17114325167) (lf 17114325167)) (node (lf 1080992019110232232) (lf 1153043561135718432) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3359035))) (node (node (node (lf 598021) (lf 3219847) (lf 598021) (lf 598021)) (node (lf 12550791339) (lf 117659824472116) (lf 12550791339) (lf 12550791339)) (node (lf 13893197967) (lf 1022435873407041568) (lf 13893197967) (lf 13893197967)) (lf 958515)) (node (node (lf 3288473615) (lf 13825064967) (lf 3288473615) (lf 3288473615)) (node (lf 1080961228892078224) (lf 138552156323916) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976631495) (lf 1022438074846249028) (lf 122609976631495) (lf 122609976631495)) (lf 9445854497302812229816)) (node (node (lf 1269787) (lf 139646903238746) (lf 1269787) (lf 1269787)) (node (lf 1116994424494424216) (lf 1144027563506303054) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17248755873) (lf 1153024868229808142) (lf 17248755873) (lf 17248755873)) (lf 3211535)) (node (node (lf 1319057) (lf 1144031961552699420) (lf 1319057) (lf 1319057)) (node (lf 918844288368394372) (lf 140754333827084) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941707) (lf 7305739412282139934768) (lf 1941707) (lf 1941707)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 117659287601196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 1022413882368851988) (lf 7047028807) (lf 7047028807)) (node (lf 7315497005) (lf 1153043562746331192) (lf 7315497005) (lf 7315497005))) (node (node (lf 1646745) (lf 1105948) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 9150620987438333214772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1974417) (lf 1022420480646676518) (lf 1974417) (lf 1974417)) (lf 1859795)) (node (node (lf 12013707411) (lf 16912539772) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 16643981402) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885001) (lf 140753059471464) (lf 16711885001) (lf 16711885001)) (lf 141304224522429)) (node (node (lf 18143888187405) (lf 1144050653720461432) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504349) (lf 9372026971011221946454) (lf 33539064504349) (lf 33539064504349)) (node (lf 108203214782563847118798886) (lf 8191147083631627206676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522845))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 810743597149618222) (lf 7046766631) (lf 7046766631)) (node (lf 5167996995) (lf 1022425977131155478) (lf 5167996995) (lf 5167996995)) (node (lf 8523735087) (lf 1153043564893814872) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476885643) (lf 918828890909671468) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 9371864826031473524794) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832836805) (lf 140754334122032) (lf 14832836805) (lf 14832836805)) (lf 2007221)) (node (node (lf 10256777027746147745798) (lf 1144026464464650316) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416606359) (lf 139654620758136) (lf 12416606359) (lf 12416606359)) (node (lf 16980353229) (lf 6493974566855176880140) (lf 16980353229) (lf 16980353229)) (lf 9445881521099733975230)) (node (node (lf 14966595739) (lf 14362001436) (lf 14966595739) (lf 14966595739)) (node (lf 138551150198956) (lf 1144050653250650212) (lf 138551150198956) (lf 138551150198956)) (node (lf 66528037642281) (lf 8191201130125690634266) (lf 66528037642281) (lf 66528037642281)) (lf 3375405))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (node (lf 15637881001) (lf 9150512897748741242926) (lf 15637881001) (lf 15637881001)) (node (lf 12249124504285601153036) (lf 1022438072027676698) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1657386792662171696)) (node (node (lf 918828891447050372) (lf 963869285229969460) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215841098488869093392) (lf 1035930175722520634) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587207) (lf 990895278759051324) (lf 48934106587207) (lf 48934106587207)) (lf 2023639)) (node (node (lf 5972959257) (lf 1080981567239487574) (lf 5972959257) (lf 5972959257)) (node (lf 1107989973884518550) (lf 963883576666538062) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1827037) (lf 1153042460281896972) (lf 1827037) (lf 1827037)) (lf 3178761)) (node (node (lf 999903581619568790) (lf 113256409186332) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4765294659) (lf 1022413881831981068) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 1153025969217847332) (lf 909421) (lf 909421)) (lf 3506491))) (node (node (node (lf 335897) (lf 3441021) (lf 335897) (lf 335897)) (node (lf 1417261) (lf 131953475846196) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 140752723378208) (lf 14966972559) (lf 14966972559)) (lf 811091)) (node (node (lf 9731956877) (lf 14362402902) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 13825245262) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061571270) (lf 1022435875957178438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056315)) (node (node (lf 10404369013426366930962) (lf 131950321729636) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33539064487963) (lf 9372062995410194464846) (lf 33539064487963) (lf 33539064487963)) (node (lf 827491) (lf 1153043559927758862) (lf 827491) (lf 827491)) (lf 3178773)) (node (node (lf 11476983971) (lf 126450683117596) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1022407284896333838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 1153024870511509552) (lf 1958091) (lf 1958091)) (lf 3375437)))) (node (node (node (node (lf 548883) (lf 3539291) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 131952938975276) (lf 11342766243) (lf 11342766243)) (node (lf 13490512069) (lf 1022425976996937748) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 1153040264479834172) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 117656804573212) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 9372062981116543303732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586627) (lf 1022435873809694758) (lf 6107586627) (lf 6107586627)) (lf 2007157)) (node (node (lf 14161240211) (lf 17046757502) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447603) (lf 16107044964) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825608357357961242) (lf 6493920523659648335884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513899808129212)) (node (node (lf 51129505521677) (lf 95664222879772) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860061) (lf 126450683117658) (lf 68723570860061) (lf 68723570860061)) (node (lf 131407143297191) (lf 8191345242015231868948) (lf 131407143297191) (lf 131407143297191)) (lf 3277089))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 112161863598126) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 1044959918186889238) (lf 6107521091) (lf 6107521091)) (lf 16175194319)) (node (node (lf 42333143965709) (lf 1116987274514333740) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105904783) (lf 9150512904345811009594) (lf 105015105904783) (lf 105015105904783)) (node (lf 14564237461) (lf 1022438074040942648) (lf 14564237461) (lf 14564237461)) (lf 8523800679)) (node (node (lf 1237139) (lf 113258758094926) (lf 1237139) (lf 1237139)) (node (lf 12416508055) (lf 8855401037858544992332) (lf 12416508055) (lf 12416508055)) (node (lf 69825364451407) (lf 8560009903114404757516) (lf 69825364451407) (lf 69825364451407)) (lf 141304358969585)) (node (node (lf 14966595727) (lf 16107044892) (lf 14966595727) (lf 14966595727)) (node (lf 174826577149998) (lf 9372081023002843512934) (lf 174826577149998) (lf 174826577149998)) (node (lf 136905372803303) (lf 8117360113933724549152) (lf 136905372803303) (lf 136905372803303)) (lf 3522861))) (node (node (node (lf 1237127) (lf 3473779) (lf 1237127) (lf 1237127)) (node (lf 3154468899) (lf 1116988373153300526) (lf 3154468899) (lf 3154468899)) (node (lf 15906480325) (lf 1022407286104293408) (lf 15906480325) (lf 15906480325)) (lf 17248952553)) (node (node (lf 9961593089371192508422) (lf 1116991672560844852) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132503030849709) (lf 9372062984415078187066) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470535) (lf 1044938474623098940) (lf 52232641470535) (lf 52232641470535)) (lf 13872496543863466164280)) (node (node (lf 12416393367) (lf 1144031962022789206) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 9298122896727891165262) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 2105567) (lf 8117315068041846112270) (lf 2105567) (lf 2105567)) (lf 3293449)) (node (node (lf 1318945) (lf 1135020364117164060) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1022421578413490188) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 8191147093527231856678) (lf 909387) (lf 909387)) (lf 3350935))) (node (node (node (lf 1187975) (lf 3359103) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 918833286070501428) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695949) (lf 1022418281489170468) (lf 1695949) (lf 1695949)) (lf 2023669)) (node (node (lf 10805715085) (lf 1106010) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 138552290541646) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 140752723689542) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007675)) (node (node (lf 12550627467) (lf 139646903238756) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 1117010363385856086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892579) (lf 5903651739295679725588) (lf 1892579) (lf 1892579)) (lf 3293461)) (node (node (lf 88253503491431971867082756) (lf 1117019159478976540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486189767) (lf 846754801915494414) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056363) (lf 1153029268558086192) (lf 2056363) (lf 2056363)) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 927836087278747692) (lf 11745419427) (lf 11745419427)) (node (lf 1646789) (lf 140752723279892) (lf 1646789) (lf 1646789)) (node (lf 7584211047) (lf 1153049060572987452) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033385995) (lf 131948911755271) (lf 5033385995) (lf 5033385995)) (node (lf 34637904994343) (lf 117660227125306) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728659) (lf 140752723427366) (lf 1728659) (lf 1728659)) (lf 8389566565)) (node (node (lf 83417800140907063963435012) (lf 112159112331340) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 131956831289446) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810525) (lf 8191020978444014092300) (lf 1810525) (lf 1810525)) (lf 69826438225983)) (node (node (lf 51131384569877) (lf 98962757812252) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570745373) (lf 1117019159478976602) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 1153049057888632852) (lf 1908841) (lf 1908841)) (lf 3309861))) (node (node (node (lf 303109) (lf 3506539) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 11677761582) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 1022408385213284378) (lf 13758980235) (lf 13758980235)) (lf 16040911023)) (node (node (lf 81000834017446539126980612) (lf 963865986829303854) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 963872581550260282) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269854691524) (lf 855787289937690684) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16712130791)) (node (node (lf 1677910037) (lf 1117005966212005966) (lf 1677910037) (lf 1677910037)) (node (lf 12819161239) (lf 1080976068271964236) (lf 12819161239) (lf 12819161239)) (node (lf 14967038159) (lf 8191147079233580695564) (lf 14967038159) (lf 14967038159)) (lf 17249050865)) (node (node (lf 12819062927) (lf 927853678659469340) (lf 12819062927) (lf 12819062927)) (node (lf 12819325103) (lf 1022395190134030348) (lf 12819325103) (lf 12819325103)) (node (lf 136905372803273) (lf 1153024869437767712) (lf 136905372803273) (lf 136905372803273)) (lf 3178809))) (node (node (node (lf 204807) (lf 3424633) (lf 204807) (lf 204807)) (node (lf 11611234467) (lf 102266661453876) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 846764697520144416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9445818464107210014896)) (node (node (lf 7600842263877932630150) (lf 13690830853) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1080961229026328744) (lf 13690945612) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103367511432038389123694614) (lf 140752723607612) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141303956054201)) (node (node (lf 14563877013) (lf 131950321729626) (lf 14563877013) (lf 14563877013)) (node (lf 16711622825) (lf 1117005965339344974) (lf 16711622825) (lf 16711622825)) (node (lf 2105565) (lf 8117360104038119899150) (lf 2105565) (lf 2105565)) (lf 3244301)) (node (node (lf 158331889221648) (lf 1035945568885194780) (lf 158331889221648) (lf 158331889221648)) (node (lf 11953832472922519257092) (lf 1022438071088152588) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 109412288176133264657432618) (lf 8191210143922015158310) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260741))) (node (node (node (lf 1187973) (lf 3473791) (lf 1187973) (lf 1187973)) (node (lf 103915728511147) (lf 963869282344288308) (lf 103915728511147) (lf 103915728511147)) (node (lf 1974479) (lf 1022435873675477028) (lf 1974479) (lf 1974479)) (lf 2007219)) (node (node (lf 1319057) (lf 15436128358) (lf 1319057) (lf 1319057)) (node (lf 1466515) (lf 126458199326806) (lf 1466515) (lf 1466515)) (node (lf 12691900403601495359512) (lf 1044959922616074328) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2072701)) (node (node (lf 33537319477275) (lf 1117019160351539302) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399583387) (lf 1117010363385938006) (lf 103916399583387) (lf 103916399583387)) (node (lf 64328208785445) (lf 1153006176934510612) (lf 64328208785445) (lf 64328208785445)) (lf 3227927)) (node (node (lf 95119098552483) (lf 95669054717996) (lf 95119098552483) (lf 95119098552483)) (node (lf 7896134315035445444742) (lf 1044959917650018318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194661) (lf 8191345257408394657840) (lf 7584194661) (lf 7584194661)) (lf 3473751))))) (node (node (node (node (node (lf 155653) (lf 3293529) (lf 155653) (lf 155653)) (node (lf 810742502000967812) (lf 9371783753541599313964) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 1022405086275698708) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 1153049059767681072) (lf 7315693613) (lf 7315693613))) (node (node (lf 1384593) (lf 95666571690012) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 1080962874132430900) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679505) (lf 140754334023716) (lf 1679505) (lf 1679505)) (lf 2056419)) (node (node (lf 1812127763) (lf 16644087928) (lf 1812127763) (lf 1812127763)) (node (lf 33538661834789) (lf 819290) (lf 33538661834789) (lf 33538661834789)) (node (lf 2040025) (lf 140752723869788) (lf 2040025) (lf 2040025)) (lf 114852565098911132447113276)) (node (node (lf 33537051025421) (lf 1135039056553410672) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227823600260169882) (lf 9298194958719975735382) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 8560009907512451268628) (lf 1892455) (lf 1892455)) (lf 3195163))) (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 9372026947921477763116) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 1022408384944848918) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 1153042464174211142) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403045515) (lf 11543085061) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510375) (lf 136351925076026) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564352149) (lf 999895880944042032) (lf 14564352149) (lf 14564352149)) (lf 16712114357)) (node (node (lf 810731505810817156) (lf 1117004866700378188) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 138554572243056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810637) (lf 6936669403027247153164) (lf 1810637) (lf 1810637)) (lf 115457101795695841518534718)) (node (node (lf 10805797015) (lf 1116994970222805020) (lf 10805797015) (lf 10805797015)) (node (lf 103916332548268) (lf 1144052852273938522) (lf 103916332548268) (lf 103916332548268)) (node (lf 66527500755017) (lf 8117288053041151606810) (lf 66527500755017) (lf 66527500755017)) (lf 3260711))) (node (node (node (lf 1613957) (lf 3441009) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 9371864819434403758126) (lf 15637749925) (lf 15637749925)) (node (lf 51132458688525) (lf 1022421579353014298) (lf 51132458688525) (lf 51132458688525)) (lf 1657386792662171752)) (node (node (lf 774698310208405636) (lf 12080685108) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695688749) (lf 102261293006906) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269854576788) (lf 972880880249536572) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 2089207)) (node (node (lf 3825410069) (lf 117656670470230) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974287270038) (lf 9372026965513663807564) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14967038159) (lf 8117423153333391573004) (lf 14967038159) (lf 14967038159)) (lf 3416479)) (node (node (lf 14966841495) (lf 1144026463994478620) (lf 14966841495) (lf 14966841495)) (node (lf 2089151) (lf 1022407284762116108) (lf 2089151) (lf 2089151)) (node (lf 1117020816129196200) (lf 1153049058693939232) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3391803))) (node (node (node (lf 204817) (lf 3375485) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 12080332852) (lf 11745452171) (lf 11745452171)) (node (lf 14966972615) (lf 1022438072430329888) (lf 14966972615) (lf 14966972615)) (lf 974947)) (node (node (lf 2214731789) (lf 14362001413) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 139651667968076) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1044959921273897028) (lf 118211661586583) (lf 118211661586583)) (lf 9187586568371679461560)) (node (node (lf 50031738724379) (lf 139647037456474) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 9371981930616901648462) (lf 1531963) (lf 1531963)) (node (lf 2105505) (lf 8117423154432903200782) (lf 2105505) (lf 2105505)) (lf 3244303)) (node (node (lf 1335331) (lf 131948912263196) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1022398488803180558) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 8191183127821809025072) (lf 1941675) (lf 1941675)) (lf 3260743)))) (node (node (node (node (lf 286731) (lf 3440987) (lf 286731) (lf 286731)) (node (lf 10847144904496058220550) (lf 11543461932) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286981) (lf 1022418280415428628) (lf 5973286981) (lf 5973286981)) (node (lf 16980517101) (lf 1153025970828460092) (lf 16980517101) (lf 16980517101))) (node (node (lf 1646761) (lf 112159246352412) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 9371981916323250487348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080977173958426768) (lf 1130506871703568422) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 1859763)) (node (node (lf 14161191059) (lf 17046683653) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 16912449626) (lf 64325255864341) (lf 64325255864341)) (node (lf 52233044189211) (lf 140754334580840) (lf 52233044189211) (lf 52233044189211)) (lf 9445872513900345131228)) (node (node (lf 33537319477269) (lf 11543085084) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860085) (lf 9298276023513268551766) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563297027211302) (lf 1153018271562596372) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178785))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 9371756733043346669614) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 1022435872735952918) (lf 6107537483) (lf 6107537483)) (node (lf 7449731119) (lf 1153043565162250332) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 927836090164428844) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221927) (lf 7896134307331279798330) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443482329) (lf 846777891659677752) (lf 16443482329) (lf 16443482329)) (lf 8523817079)) (node (node (lf 1252047977019793414) (lf 963883578881130574) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12819308711) (lf 139654889193596) (lf 12819308711) (lf 12819308711)) (node (lf 1826911) (lf 6936696424625011425292) (lf 1826911) (lf 1826911)) (lf 9445881521099197104318)) (node (node (lf 10805764239) (lf 737308) (lf 10805764239) (lf 10805764239)) (node (lf 138551150149804) (lf 1144052852273938532) (lf 138551150149804) (lf 138551150149804)) (node (lf 108807456308923179341512744) (lf 1153024869035114522) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391789))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 9371873826633658515502) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 1022439171539320858) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17248952559)) (node (node (lf 918828891648401540) (lf 98964972798004) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11216124826914660876304) (lf 1135009369001066554) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232775721031) (lf 1022438074309378108) (lf 52232775721031) (lf 52232775721031)) (lf 2039929)) (node (node (lf 5973155865) (lf 1080981567373705302) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 8486466157483194499150) (lf 1515577) (lf 1515577)) (node (lf 17248805085) (lf 1153043559793541132) (lf 17248805085) (lf 17248805085)) (lf 3211529)) (node (node (lf 999903581619568782) (lf 1035941170838618140) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 13356277955) (lf 1022418279878557708) (lf 13356277955) (lf 13356277955)) (node (lf 893027) (lf 1153043561404153892) (lf 893027) (lf 893027)) (lf 3522875))) (node (node (node (lf 598057) (lf 3473789) (lf 598057) (lf 598057)) (node (lf 33538124898341) (lf 136351522422836) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714383) (lf 140754333990944) (lf 16040714383) (lf 16040714383)) (lf 811059)) (node (node (lf 10805715087) (lf 737285) (lf 10805715087) (lf 10805715087)) (node (lf 3959840787) (lf 126457662455886) (lf 3959840787) (lf 3959840787)) (node (lf 8191327264458147414166) (lf 1022438074980466758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1024123)) (node (node (lf 10404369013426366930954) (lf 136347495727109) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 34638576115739) (lf 9372081009808703979598) (lf 34638576115739) (lf 34638576115739)) (node (lf 843875) (lf 1153049057485979662) (lf 843875) (lf 843875)) (lf 3195157)) (node (node (lf 8338730055520019054755) (lf 131948912345116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1022408384407977998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958059) (lf 8117423173124600873008) (lf 1958059) (lf 1958059)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745435815) (lf 136350985551916) (lf 11745435815) (lf 11745435815)) (node (lf 1646791) (lf 1022435872601735188) (lf 1646791) (lf 1646791)) (node (lf 16980484269) (lf 8191345264005464424508) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812045835) (lf 6711115783) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 9372080995515052818484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586579) (lf 1022438072832983078) (lf 6107586579) (lf 6107586579)) (lf 8389599349)) (node (node (lf 1220629) (lf 927853682350473292) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 16643981412) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584825608357357895706) (lf 6936642381429482881036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9335178535360133824700)) (node (node (lf 51131384602653) (lf 1035923578652311580) (lf 51131384602653) (lf 51131384602653)) (node (lf 33538661785629) (lf 131948912345178) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076870068535266394310) (lf 8560280123490093989908) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (node (lf 7046832169) (lf 113261375242286) (lf 7046832169) (lf 7046832169)) (node (lf 6107521035) (lf 140754333909014) (lf 6107521035) (lf 6107521035)) (lf 16175194287)) (node (node (lf 42334217805837) (lf 11678031918) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458745999) (lf 9298086856935755857978) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443449493) (lf 1022439173552586808) (lf 16443449493) (lf 16443449493)) (lf 8523800663)) (node (node (lf 14429642899) (lf 113258623959118) (lf 14429642899) (lf 14429642899)) (node (lf 16577405095) (lf 9150548943038434689100) (lf 16577405095) (lf 16577405095)) (node (lf 69825364418639) (lf 1153009474932572172) (lf 69825364418639) (lf 69825364418639)) (lf 17249067257)) (node (node (lf 10403111055) (lf 16643981340) (lf 10403111055) (lf 10403111055)) (node (lf 12819325103) (lf 9372081032898448162936) (lf 12819325103) (lf 12819325103)) (node (lf 132506789404841) (lf 8191147090228696973344) (lf 132506789404841) (lf 132506789404841)) (lf 3211569))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 3959808043) (lf 1135002771931217966) (lf 3959808043) (lf 3959808043)) (node (lf 13758931085) (lf 1022408385615937568) (lf 13758931085) (lf 13758931085)) (lf 141303419314353)) (node (node (lf 81605370723237347941498886) (lf 1135006071070359604) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030833321) (lf 9372080998813587701818) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232641372183) (lf 1044959920737026108) (lf 52232641372183) (lf 52232641372183)) (lf 13872496543863466033208)) (node (node (lf 14563877015) (lf 1144031962157006934) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 113256409284686) (lf 12416622761) (lf 12416622761)) (node (lf 1826977) (lf 8191102044336818536462) (lf 1826977) (lf 1826977)) (lf 3326217)) (node (node (lf 1297054836503805968) (lf 1144027563506122780) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8338874188302428700867) (lf 1022425976460066828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909355) (lf 1153018272770555942) (lf 909355) (lf 909355)) (lf 3547567))) (node (node (node (lf 1253511) (lf 3383707) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 927840485325258804) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174932173) (lf 846766896543399972) (lf 16174932173) (lf 16174932173)) (lf 2056437)) (node (node (lf 11879456909) (lf 819205) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 139651802185806) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 140754334302278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072827)) (node (node (lf 102264984453258) (lf 139647037456484) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178115550791936065562) (lf 1135024762163773526) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859779) (lf 6936669407425293664276) (lf 1859779) (lf 1859779)) (lf 3326229)) (node (node (lf 88255274378863047984037892) (lf 1135033558256893980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393151171) (lf 1022425976594284558) (lf 118211393151171) (lf 118211393151171)) (node (lf 1663147) (lf 8560181059691454447664) (lf 1663147) (lf 1663147)) (lf 3490127)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 9150548925446248644652) (lf 15503515811) (lf 15503515811)) (node (lf 14564270277) (lf 140754333892628) (lf 14564270277) (lf 14564270277)) (node (lf 8523751535) (lf 1153043563148984382) (lf 8523751535) (lf 8523751535))) (node (node (lf 9597722763) (lf 136348368306204) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 12482986042) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 140754334040102) (lf 14430134467) (lf 14430134467)) (lf 8389566517)) (node (node (lf 10182728842672787832836) (lf 112159246549068) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101716973625493) (lf 136354877866086) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718605901) (lf 8559955859918876213260) (lf 68725718605901) (lf 68725718605901)) (lf 14093884496544902529118)) (node (node (lf 51131384569869) (lf 1035926877187244060) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399665325) (lf 1144040757645852762) (lf 103916399665325) (lf 103916399665325)) (node (lf 62129454243941) (lf 1153018271696814102) (lf 62129454243941) (lf 62129454243941)) (lf 3326245))) (node (node (node (lf 565253) (lf 3539307) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 131953073193006) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 1022413882771505178) (lf 13893198019) (lf 13893198019)) (lf 17114718415)) (node (node (lf 81000834017453136196747268) (lf 95666437832750) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8781505959783715651726) (lf 8855401027962940342330) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 990910679371776148) (lf 882808887701962812) (lf 990910679371776148) (lf 990910679371776148)) (lf 16712130775)) (node (node (lf 2214797335) (lf 1144027563976278094) (lf 2214797335) (lf 2214797335)) (node (lf 16577454231) (lf 1117004865827799116) (lf 16577454231) (lf 16577454231)) (node (lf 1827031) (lf 1153018271025725452) (lf 1827031) (lf 1827031)) (lf 17249018097)) (node (node (lf 14966546575) (lf 963882476215304220) (lf 14966546575) (lf 14966546575)) (node (lf 140200551866543) (lf 1022398488668962828) (lf 140200551866543) (lf 140200551866543)) (node (lf 136905372803241) (lf 8191345248612301635616) (lf 136905372803241) (lf 136905372803241)) (lf 3211577))) (node (node (node (lf 139269) (lf 3449251) (lf 139269) (lf 139269)) (node (lf 12550774955) (lf 7600896326860307644468) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 1022420480244023328) (lf 1695823) (lf 1695823)) (lf 974965)) (node (node (lf 1187857) (lf 13691297868) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 126457528238156) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441748119) (lf 140750105829436) (lf 119311441748119) (lf 119311441748119)) (lf 136904835801273)) (node (node (lf 12416458905) (lf 131950455947354) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 1135020364117262414) (lf 16711622809) (lf 16711622809)) (node (lf 1810593) (lf 8191147080333092323342) (lf 1810593) (lf 1810593)) (lf 3260685)) (node (node (lf 158331889188880) (lf 1080981565829988380) (lf 158331889188880) (lf 158331889188880)) (node (lf 11953940559313576148996) (lf 1022439170599796748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958125) (lf 1153025969352065062) (lf 1958125) (lf 1958125)) (lf 3293509))) (node (node (node (lf 1253509) (lf 3506559) (lf 1253509) (lf 1253509)) (node (lf 97318390292621) (lf 9150548929844295155764) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695889) (lf 1022438072698765348) (lf 1695889) (lf 1695889)) (lf 2056439)) (node (node (lf 1450129) (lf 15436144742) (lf 1450129) (lf 1450129)) (node (lf 12550824099) (lf 131955757547606) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248486395928) (lf 140752723837016) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 14020088513050675347548)) (node (node (lf 51129505521691) (lf 1135033558861054054) (lf 51129505521691) (lf 51129505521691)) (node (lf 9224227824150620029098) (lf 1135024762163855446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280644) (lf 6493974571253223391252) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277079)) (node (node (lf 99517413499043) (lf 9371729710346070769708) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 140752723230734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389533805) (lf 8560280138883256778800) (lf 8389533805) (lf 8389533805)) (lf 3178841))))) (node (node (node (node (node (lf 90119) (lf 3342681) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 112161729380396) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1022407285298987028) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 1153024871048380472) (lf 8389501005) (lf 8389501005))) (node (node (lf 1646737) (lf 229381) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 1116991671688265780) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174915729) (lf 1022413883576811558) (lf 16174915729) (lf 16174915729)) (lf 2056403)) (node (node (lf 10134659219) (lf 16912449541) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 15435874394) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777817) (lf 1044959923018727518) (lf 1777817) (lf 1777817)) (lf 141304224719037)) (node (node (lf 51129237069837) (lf 1144046255673950320) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548349) (lf 9371981935014948159574) (lf 1548349) (lf 1548349)) (node (lf 57731273252903) (lf 1153009475469443092) (lf 57731273252903) (lf 57731273252903)) (lf 3244315))) (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 9372062976718496792620) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 1022413882503069718) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 1153043563685855302) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 11543814188) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 138550948364346) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832787605) (lf 1022439173015715888) (lf 14832787605) (lf 14832787605)) (lf 2072821)) (node (node (lf 1237015) (lf 1117004866834595916) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 139654083887216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2072797) (lf 8117261023746805940236) (lf 2072797) (lf 2072797)) (lf 9445881521099734106334)) (node (node (lf 10805797007) (lf 13690830876) (lf 10805797007) (lf 10805797007)) (node (lf 1135011022429913260) (lf 1117019159478976612) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 66527500754985) (lf 1153009475872096282) (lf 66527500754985) (lf 66527500754985)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 12416589993) (lf 7896134300734210031662) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 1022425977399590938) (lf 51132458639373) (lf 51132458639373)) (lf 13577312605488510992432)) (node (node (lf 918813498284261508) (lf 12080701492) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695688745) (lf 1080966172667232314) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 1022435875286089788) (lf 1761367) (lf 1761367)) (lf 16577781975)) (node (node (lf 5972893717) (lf 1035945570965700694) (lf 5972893717) (lf 5972893717)) (node (lf 1107986675349635222) (lf 9372062994310682837068) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 17114587351) (lf 8191345237617185357836) (lf 17114587351) (lf 17114587351)) (lf 3514795)) (node (node (lf 855771900466610318) (lf 963883575726948380) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 17114325167) (lf 1022408384273760268) (lf 17114325167) (lf 17114325167)) (node (lf 9150666052579047833768) (lf 1153018272636338212) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440955))) (node (node (node (lf 335889) (lf 3391869) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 12080414772) (lf 12550758563) (lf 12550758563)) (node (lf 16040714439) (lf 1022439171941974048) (lf 16040714439) (lf 16040714439)) (lf 974931)) (node (node (lf 3288473613) (lf 14362386518) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 117661569302606) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 140752723673156) (lf 135804653068487) (lf 135804653068487)) (lf 9445854497302006923448)) (node (node (lf 50031738707979) (lf 126452763508836) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638710399027) (lf 9298239990318203011150) (lf 34638710399027) (lf 34638710399027)) (node (lf 1153043565163249824) (lf 8191210130727875624974) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 3260687)) (node (node (lf 2617548835) (lf 136347495645212) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 1022399588314824718) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958115) (lf 1153022671488221232) (lf 1958115) (lf 1958115)) (lf 3293511)))) (node (node (node (node (lf 548875) (lf 3473755) (lf 548875) (lf 548875)) (node (lf 10847144907794660253702) (lf 11543543852) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028805) (lf 846758100450377748) (lf 7047028805) (lf 7047028805)) (node (lf 16175177933) (lf 1153029269363392572) (lf 16175177933) (lf 16175177933))) (node (node (lf 7379454317793767374980) (lf 113258757996572) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 9150666023434607001652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1022421580158320678) (lf 1728595) (lf 1728595)) (lf 1728691)) (node (node (lf 10403111059) (lf 17046741118) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 17046683738) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909905995) (lf 5682263784414951669772) (lf 52232909905995) (lf 52232909905995)) (lf 9445872513900345131196)) (node (node (lf 51129505521685) (lf 1035922479140667420) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064438813) (lf 9372062999808240975958) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407277777095) (lf 8191201126827155750932) (lf 131407277777095) (lf 131407277777095)) (lf 3211553))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 102266258800686) (lf 3825541157) (lf 3825541157)) (node (lf 5167996939) (lf 1022438071759241238) (lf 5167996939) (lf 5167996939)) (node (lf 16175194343) (lf 1153049062720471132) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 963864887183458348) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 927843783860142138) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832836757) (lf 1022420481854636088) (lf 14832836757) (lf 14832836757)) (lf 8121147495)) (node (node (lf 1252047976952643590) (lf 963883579015348302) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12819308695) (lf 927853679464792140) (lf 12819308695) (lf 12819308695)) (node (lf 52232909938767) (lf 8117288045344570212364) (lf 52232909938767) (lf 52232909938767)) (lf 9408965512754617893054)) (node (node (lf 12819112087) (lf 819228) (lf 12819112087) (lf 12819112087)) (node (lf 1564735) (lf 9372026979807314968678) (lf 1564735) (lf 1564735)) (node (lf 108807751456828358694338600) (lf 8191345245313766752282) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440941))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 963865983809404974) (lf 3154485291) (lf 3154485291)) (node (lf 13758980237) (lf 1044959918455324698) (lf 13758980237) (lf 13758980237)) (lf 141303419347177)) (node (node (lf 1171471) (lf 1035926879268028468) (lf 1171471) (lf 1171471)) (node (lf 97318524526761) (lf 1144016568390025274) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775720983) (lf 999902478013808700) (lf 52232775720983) (lf 52232775720983)) (lf 66527500640313)) (node (node (lf 10268893333) (lf 1117010364258517078) (lf 10268893333) (lf 10268893333)) (node (lf 1405154423310975000) (lf 8855401038958056620110) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1827033) (lf 1153049057351761932) (lf 1827033) (lf 1827033)) (lf 3227913)) (node (node (lf 999903581619536014) (lf 1080977167783411740) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 14161584323) (lf 846753702403866636) (lf 14161584323) (lf 14161584323)) (node (lf 893003) (lf 1153049058962374692) (lf 893003) (lf 893003)) (lf 3277119))) (node (node (node (lf 79791760605869320014184452) (lf 3506557) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 138550545711156) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439695047) (lf 1022408385884373028) (lf 122609439695047) (lf 122609439695047)) (lf 679987)) (node (node (lf 11879456911) (lf 1089626) (lf 11879456911) (lf 11879456911)) (node (lf 1482931) (lf 131955220676686) (lf 1482931) (lf 1482931)) (node (lf 9076798002144061571222) (lf 1022439174492110918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1040507)) (node (node (lf 10404369013426299748362) (lf 136348368306276) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 94905178124558541550665770) (lf 117654455795798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 811075) (lf 7969669061156398088212) (lf 811075) (lf 811075)) (lf 3227925)) (node (node (lf 1351717) (lf 136347495727132) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1022413881966198798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859787) (lf 8191210149419573297200) (lf 1859787) (lf 1859787)) (lf 3490125)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 127005338443943) (lf 138550008840236) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270279) (lf 1022438071625023508) (lf 14564270279) (lf 14564270279)) (node (lf 15906480301) (lf 1153042463503122492) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812062219) (lf 126450682527751) (lf 1812062219) (lf 1812062219)) (node (lf 1433647) (lf 112162668904506) (lf 1433647) (lf 1433647)) (node (lf 1761491) (lf 1022439172344627238) (lf 1761491) (lf 1761491)) (lf 8121131109)) (node (node (lf 29139004465171) (lf 963882479369502796) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 16912449636) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584816600607743361050) (lf 7231790286609372577804) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2089087)) (node (node (lf 33537050976269) (lf 1080959575597105180) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 136347495727194) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266394278) (lf 1153042460818767892) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195173))) (node (node (node (lf 106501) (lf 3391851) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 117659421818926) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 1022405086678351898) (lf 13893214411) (lf 13893214411)) (lf 17114718439)) (node (node (lf 80999653353768227677749252) (lf 11678048302) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 9371873833230728282170) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832672917) (lf 1044959920468590648) (lf 14832672917) (lf 14832672917)) (lf 7986798679)) (node (node (lf 1761431) (lf 1035941172919189582) (lf 1761431) (lf 1761431)) (node (lf 16577405079) (lf 1080976068271882316) (lf 16577405079) (lf 16577405079)) (node (lf 1576312102422495310) (lf 6936714439023520940044) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 17249067249)) (node (node (lf 12819062935) (lf 16912449564) (lf 12819062935) (lf 12819062935)) (node (lf 1564859) (lf 138001326563388) (lf 1564859) (lf 1564859)) (node (lf 136904835915977) (lf 1153018272367902752) (lf 136904835915977) (lf 136904835915977)) (lf 3309873))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 3154468875) (lf 1144009971320176686) (lf 3154468875) (lf 3154468875)) (node (lf 14832738445) (lf 1022413883174158368) (lf 14832738445) (lf 14832738445)) (lf 16175145137)) (node (node (lf 9961593105863866925062) (lf 12483338298) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132503030833297) (lf 113263388508236) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 1130531062436134972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141303956185305)) (node (node (lf 10805780629) (lf 8926298202) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 1035941170838716494) (lf 12416622745) (lf 12416622745)) (node (lf 17248805025) (lf 1153012773601722382) (lf 17248805025) (lf 17248805025)) (lf 3178765)) (node (node (lf 1297054836503805968) (lf 117653784674332) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1613893) (lf 1022435872064864268) (lf 1613893) (lf 1613893)) (node (lf 811051) (lf 1153024869840420902) (lf 811051) (lf 811051)) (lf 3178821))) (node (node (node (lf 1384583) (lf 3408255) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 8855364995867386429492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214353) (lf 1022420480512458788) (lf 13893214353) (lf 13893214353)) (lf 2007267)) (node (node (lf 1187981) (lf 1089636) (lf 1187981) (lf 1187981)) (node (lf 1532083) (lf 14362034262) (lf 1532083) (lf 1532083)) (node (lf 1777753) (lf 1022438076188426328) (lf 1777753) (lf 1777753)) (lf 2089211)) (node (node (lf 18143888236565) (lf 1080990363332509798) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559963) (lf 1144031961552732246) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 8117261028144852451348) (lf 1859747) (lf 1859747)) (lf 3162391)) (node (node (lf 88255274414891845003001860) (lf 1117024657037197340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486173379) (lf 1022435872199081998) (lf 127007486173379) (lf 127007486173379)) (node (lf 9224444023323630321834) (lf 1153030368069730352) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 1138823) (lf 1138823)) (node (lf 15503581351) (lf 1035922479141044268) (lf 15503581351) (lf 15503581351)) (node (lf 15638012101) (lf 1022401787874983958) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 1153049060707205182) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 136347495137287) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994319) (lf 12483067962) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 846773493613166640) (lf 14430134419) (lf 14430134419)) (lf 7852564533)) (node (node (lf 10182836929063844724740) (lf 1035940073407561804) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 138553901154406) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133398229021) (lf 1153002877862707212) (lf 51133398229021) (lf 51133398229021)) (lf 14093884496544902529086)) (node (node (lf 85837127663781805736280084) (lf 1080962874132037660) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021045) (lf 1135039055815114842) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500755045) (lf 1153024868766679062) (lf 66527500755045) (lf 66527500755045)) (lf 3162407))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 136351119769646) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 1022418280818081818) (lf 13893197963) (lf 13893197963)) (lf 17114718383)) (node (node (lf 81000834017453136398098436) (lf 1035923580867362862) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715618958) (lf 9150548933142830039098) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269854691476) (lf 891816086956720188) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2040055)) (node (node (lf 3825410071) (lf 1144027564110495822) (lf 3825410071) (lf 3825410071)) (node (lf 16577257623) (lf 8855473095452583051340) (lf 16577257623) (lf 16577257623)) (node (lf 17114587343) (lf 8191201122429109239820) (lf 17114587343) (lf 17114587343)) (lf 1157564759124410608)) (node (node (lf 14966841499) (lf 112156226453532) (lf 14966841499) (lf 14966841499)) (node (lf 17114325179) (lf 1022399588180606988) (lf 17114325179) (lf 17114325179)) (node (lf 1117024664621465800) (lf 8560280130087163756576) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3227961))) (node (node (node (lf 204805) (lf 3473785) (lf 204805) (lf 204805)) (node (lf 11611234443) (lf 112162266251316) (lf 11611234443) (lf 11611234443)) (node (lf 52232104501263) (lf 1022421579755667488) (lf 52232104501263) (lf 52232104501263)) (lf 958563)) (node (node (lf 1140973581) (lf 13825064965) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026328720) (lf 131955086458956) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 140754334220348) (lf 119311441649815) (lf 119311441649815)) (lf 9445854497302812360920)) (node (node (lf 14563942553) (lf 136348368306266) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280873) (lf 1144027563506221134) (lf 136901614280873) (lf 136901614280873)) (node (lf 2105561) (lf 8560081961807954444302) (lf 2105561) (lf 2105561)) (lf 3293453)) (node (node (lf 1297054836503805968) (lf 1117010363385823260) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13758931139) (lf 1044959917515800588) (lf 13758931139) (lf 13758931139)) (node (lf 1941731) (lf 1153043561538371622) (lf 1941731) (lf 1941731)) (lf 3342661))) (node (node (node (lf 1384581) (lf 3539327) (lf 1384581) (lf 1384581)) (node (lf 103915728511141) (lf 1080962874132348980) (lf 103915728511141) (lf 103915728511141)) (node (lf 16174932113) (lf 1022439172210409508) (lf 16174932113) (lf 16174932113)) (lf 2023651)) (node (node (lf 1204243) (lf 16107044869) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 136353804124246) (lf 12550824083) (lf 12550824083)) (node (lf 1777879) (lf 140754334449752) (lf 1777879) (lf 1777879)) (lf 14020088513050675347516)) (node (node (lf 15944730714125) (lf 1135033558995271782) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 1144031961552814166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280612) (lf 6936696429023057936404) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293463)) (node (node (lf 99517413531813) (lf 98967589650476) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 140754333843470) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194637) (lf 1153042462697816112) (lf 7584194637) (lf 7584194637)) (lf 3211609))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 10846892702916925472774) (lf 113261241024556) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973286983) (lf 1022408384810631188) (lf 5973286983) (lf 5973286983)) (node (lf 8389500973) (lf 8560280143281303289912) (lf 8389500973) (lf 8389500973))) (node (node (lf 1384601) (lf 1089564) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 8855473082258443518004) (lf 103915460010125) (lf 103915460010125)) (node (lf 1974473) (lf 846767996055027750) (lf 1974473) (lf 1974473)) (lf 2056371)) (node (node (lf 10403094675) (lf 16912523388) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 16107044954) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711884953) (lf 140752723886174) (lf 16711884953) (lf 16711884953)) (lf 141304224653501)) (node (node (lf 51131384569883) (lf 1135043454465704056) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504365) (lf 9298239994716249522262) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563847118798918) (lf 8117360107336654782484) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490077))) (node (node (node (lf 1335435) (lf 3408231) (lf 1335435) (lf 1335435)) (node (lf 3825541159) (lf 9372080991117006307372) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 846759199962005526) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 1153042465382170712) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 11543830572) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 139650460008506) (lf 105015240155303) (lf 105015240155303)) (node (lf 14161584277) (lf 1044959919931719728) (lf 14161584277) (lf 14161584277)) (lf 16980549813)) (node (node (lf 1252013892092182534) (lf 1135019265209892940) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819308723) (lf 138555109113976) (lf 12819308723) (lf 12819308723)) (node (lf 16980353229) (lf 8191048000041778364428) (lf 16980353229) (lf 16980353229)) (lf 9445881521099734106302)) (node (node (lf 12819112091) (lf 13825064988) (lf 12819112091) (lf 12819112091)) (node (lf 138551150198964) (lf 1144046255204073572) (lf 138551150198964) (lf 138551150198964)) (node (lf 66528037642341) (lf 1153018271965249562) (lf 66528037642341) (lf 66528037642341)) (lf 3326247))) (node (node (node (lf 122887) (lf 3482023) (lf 122887) (lf 122887)) (node (lf 15637815465) (lf 8486430111093989425198) (lf 15637815465) (lf 15637815465)) (node (lf 59929625468941) (lf 1022435873004388378) (lf 59929625468941) (lf 59929625468941)) (lf 13577312605488510992432)) (node (node (lf 7527046280383705464964) (lf 918833288956182580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672337) (lf 1144016568389943354) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775721043) (lf 1130522266342981692) (lf 52232775721043) (lf 52232775721043)) (lf 2023655)) (node (node (lf 3825475609) (lf 1035945571099918422) (lf 3825475609) (lf 3825475609)) (node (lf 1107989974287171734) (lf 963883575995449422) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 17114587343) (lf 8560280119092047478796) (lf 17114587343) (lf 17114587343)) (lf 3383707)) (node (node (lf 999887088542466190) (lf 113255738097692) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1597507) (lf 792710506875322380) (lf 1597507) (lf 1597507)) (node (lf 1117024664621220008) (lf 1153024869706203172) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3473723))) (node (node (node (lf 598033) (lf 3416479) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 126455917625396) (lf 12550758539) (lf 12550758539)) (node (lf 13893165199) (lf 1044959918857977888) (lf 13893165199) (lf 13893165199)) (lf 974899)) (node (node (lf 3288604689) (lf 14362001415) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 13825163342) (lf 3557187603) (lf 3557187603)) (node (lf 135804116066455) (lf 140754334285892) (lf 135804116066455) (lf 135804116066455)) (lf 9445854496202495295672)) (node (node (lf 10404368996933625331722) (lf 126452897726564) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 34638710399003) (lf 9372026966613175435342) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859683) (lf 1153025967741452302) (lf 1859683) (lf 1859683)) (lf 3293455)) (node (node (lf 11208532131) (lf 139646433181724) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 1022405085873045518) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056431) (lf 8191201142220318539824) (lf 2056431) (lf 2056431)) (lf 3342663)))) (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 126455380754476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047159881) (lf 1022420479438716948) (lf 7047159881) (lf 7047159881)) (node (lf 16175177901) (lf 1153030368875036732) (lf 16175177901) (lf 16175177901))) (node (node (lf 1138699) (lf 117656670355484) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 9372026952319524274228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 1022425978204897318) (lf 6107619411) (lf 6107619411)) (lf 9224480056518695862450)) (node (node (lf 14161207443) (lf 17046683655) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 15435874404) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357961290) (lf 5903624713299868942348) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 9445872513900345000124)) (node (node (lf 33537319477261) (lf 11677319196) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860077) (lf 9372081014206750490710) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108608413863) (lf 1153024868632461332) (lf 128108608413863) (lf 128108608413863)) (lf 3244321))) (node (node (node (lf 1597603) (lf 3309929) (lf 1597603) (lf 1597603)) (node (lf 7046766629) (lf 7600896323561772761134) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 1022439171270885398) (lf 6107553867) (lf 6107553867)) (node (lf 17114734831) (lf 1153049062854688862) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155085) (lf 1035922481221517356) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 8855364999165921312826) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443449541) (lf 1022435875017654328) (lf 16443449541) (lf 16443449541)) (lf 8121147479)) (node (node (lf 1253527) (lf 113258623877198) (lf 1253527) (lf 1253527)) (node (lf 16577454265) (lf 9298086866831360507980) (lf 16577454265) (lf 16577454265)) (node (lf 69825364451415) (lf 8191075021639542636556) (lf 69825364451415) (lf 69825364451415)) (lf 17249067261)) (node (node (lf 14966595735) (lf 15435874332) (lf 14966595735) (lf 14966595735)) (node (lf 69823216705583) (lf 9372063008604333998182) (lf 69823216705583) (lf 69823216705583)) (node (lf 108807751488355205353373736) (lf 1153043560733065242) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457325))) (node (node (node (lf 1171591) (lf 3424627) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 9371909855430677545006) (lf 3959791659) (lf 3959791659)) (node (lf 14832738501) (lf 140752723329050) (lf 14832738501) (lf 14832738501)) (lf 17248952557)) (node (node (lf 9961448974183116652550) (lf 1080962875541815348) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524526737) (lf 9298239979323086733370) (lf 97318524526737) (lf 97318524526737)) (node (lf 48934106488855) (lf 1022439173821022268) (lf 48934106488855) (lf 48934106488855)) (lf 13872496543863466164312)) (node (node (lf 10805780631) (lf 1135024762768031830) (lf 10805780631) (lf 10805780631)) (node (lf 1405189058262794264) (lf 9150548944137946316878) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 17248805081) (lf 7969660050658608447502) (lf 17248805081) (lf 17248805081)) (lf 3260681)) (node (node (lf 999903581216882830) (lf 1117005965339246620) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 13624729795) (lf 1022420478901846028) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 8117360117232259432486) (lf 892971) (lf 892971)) (lf 3309887))) (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 139650057355316) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092016033906830) (lf 1022413883442593828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 111830139851395718072385586)) (node (node (lf 1187983) (lf 737287) (lf 1187983) (lf 1187983)) (node (lf 12550840499) (lf 136353267253326) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 1044959921408114758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007707)) (node (node (lf 12550627475) (lf 138547391594596) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 1080981565830021206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 811043) (lf 8117243013746342936596) (lf 811043) (lf 811043)) (lf 3277077)) (node (node (lf 55528894341157) (lf 1080990361923141660) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393167559) (lf 1022418280012775438) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859755) (lf 1153025970023153712) (lf 1859755) (lf 1859755)) (lf 3440975)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 139649520484396) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 1044959918052671508) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 1153043563014766652) (lf 1957999) (lf 1957999))) (node (node (lf 2885902347) (lf 126452897726492) (lf 2885902347) (lf 2885902347)) (node (lf 26941189349415) (lf 113262180548666) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728707) (lf 1044959919260631078) (lf 1728707) (lf 1728707)) (lf 8121131061)) (node (node (lf 29139004497941) (lf 112159112249420) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 17046683748) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825607806998102042) (lf 8117234002149041668108) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 69826975096895)) (node (node (lf 51129237020685) (lf 12080021532) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810909) (lf 1080990361923141722) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870067985174806694) (lf 1153043560330412052) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260709))) (node (node (node (lf 172037) (lf 3457387) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 11677679662) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 1022407285701640218) (lf 13758980291) (lf 13758980291)) (lf 16040911055)) (node (node (lf 81000833945388945089052676) (lf 918829990421299246) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 963872580879171642) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443285653) (lf 140752723574840) (lf 16443285653) (lf 16443285653)) (lf 17114800375)) (node (node (lf 1253401) (lf 1080977169192976462) (lf 1253401) (lf 1253401)) (node (lf 12013854871) (lf 1035940071327170636) (lf 12013854871) (lf 12013854871)) (node (lf 1576329145188302926) (lf 8117360102938608271372) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 17249050873)) (node (node (lf 14966546583) (lf 17046683676) (lf 14966546583) (lf 14966546583)) (node (lf 17114325179) (lf 127558583541864) (lf 17114325179) (lf 17114325179)) (node (lf 136904835915945) (lf 8191201133424225517600) (lf 136904835915945) (lf 136904835915945)) (lf 3424565))) (node (node (node (lf 139271) (lf 3408249) (lf 139271) (lf 139271)) (node (lf 11745468587) (lf 8855473078959908634670) (lf 11745468587) (lf 11745468587)) (node (lf 15906480269) (lf 1022418281220735008) (lf 15906480269) (lf 15906480269)) (lf 17248952497)) (node (node (lf 13892968591) (lf 12483354682) (lf 13892968591) (lf 13892968591)) (node (lf 797232803100295312) (lf 117661435084876) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511432038939215151126) (lf 140750105632828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303956185273)) (node (node (lf 12416393365) (lf 126452763508826) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 1080977167783510094) (lf 16711622837) (lf 16711622837)) (node (lf 1810649) (lf 6789194530728616263694) (lf 1810649) (lf 1810649)) (lf 3195149)) (node (node (lf 158331889221656) (lf 117654455762972) (lf 158331889221656) (lf 158331889221656)) (node (lf 55530505183301) (lf 990868890479984652) (lf 55530505183301) (lf 55530505183301)) (node (lf 614443) (lf 8117423167627042734118) (lf 614443) (lf 614443)) (lf 3195205))) (node (node (node (lf 1646727) (lf 3441023) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 9371873829932193398836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695945) (lf 1022421580024102948) (lf 1695945) (lf 1695945)) (lf 2007251)) (node (node (lf 11879587985) (lf 15435874309) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 14362116182) (lf 1466531) (lf 1466531)) (node (lf 1549287205854838808) (lf 1022439175700070488) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 2056379)) (node (node (lf 18143888236557) (lf 1117019159478976517) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399648923) (lf 1035945568885309526) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 8191048004439824875540) (lf 57731139018789) (lf 57731139018789)) (lf 3211543)) (node (node (lf 88255274414894044227608580) (lf 1144050653250650140) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023109831) (lf 1022438071222370318) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 1153040263674527792) (lf 1941613) (lf 1941613)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1080958476085837868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1777865) (lf 1022405086409916438) (lf 1777865) (lf 1777865)) (node (lf 7584210991) (lf 1153043563551637572) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 138547391594524) (lf 11476770955) (lf 11476770955)) (node (lf 34637770743847) (lf 126456320278586) (lf 34637770743847) (lf 34637770743847)) (node (lf 14832836819) (lf 1022435874480783408) (lf 14832836819) (lf 14832836819)) (lf 16980582645)) (node (node (lf 10182836931263069331460) (lf 1035940073541779532) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9002857885867424759972) (lf 139653412798566) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718605853) (lf 8117243009348296425484) (lf 68725718605853) (lf 68725718605853)) (lf 14093884496544902398014)) (node (node (lf 85837127663781805736280076) (lf 1116991671687872540) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021037) (lf 1144046255204073562) (lf 139100906021037) (lf 139100906021037)) (node (lf 66528037642343) (lf 1153042460952985622) (lf 66528037642343) (lf 66528037642343)) (lf 3211559))) (node (node (node (lf 1220741) (lf 3375473) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 138550143057966) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 846761398985261082) (lf 1679437) (lf 1679437)) (lf 16040714415)) (node (node (lf 95117487743115) (lf 1080959577006932014) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 9298122885732774887482) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098997070428668052) (lf 1022425979681292348) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 17114783975)) (node (node (lf 5972893719) (lf 117656670388310) (lf 5972893719) (lf 5972893719)) (node (lf 855785096216887446) (lf 9150621000632472748108) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1827023) (lf 1153024868095590412) (lf 1827023) (lf 1827023)) (lf 3162371)) (node (node (lf 12819030159) (lf 1080976068271767580) (lf 12819030159) (lf 12819030159)) (node (lf 1564847) (lf 1022401787203895308) (lf 1564847) (lf 1564847)) (node (lf 1117024664621465768) (lf 1153042461624074272) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3309881))) (node (node (node (lf 335877) (lf 3187075) (lf 335877) (lf 335877)) (node (lf 11745452195) (lf 113261777895476) (lf 11745452195) (lf 11745452195)) (node (lf 12322920488879339946054) (lf 1022425977802244128) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 958547)) (node (node (lf 2214731791) (lf 13825515598) (lf 2214731791) (lf 2214731791)) (node (lf 1080961229026295952) (lf 136353133035596) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804250415255) (lf 1044959920871243838) (lf 135804250415255) (lf 135804250415255)) (lf 9445854497302812360888)) (node (node (lf 14564139161) (lf 138547391594586) (lf 14564139161) (lf 14564139161)) (node (lf 136901614280857) (lf 1117005965339426894) (lf 136901614280857) (lf 136901614280857)) (node (lf 1777825) (lf 1153018271159943182) (lf 1777825) (lf 1777825)) (lf 3162383)) (node (node (lf 1319065) (lf 1135024762163740700) (lf 1319065) (lf 1319065)) (node (lf 13758963909) (lf 140752723214348) (lf 13758963909) (lf 13758963909)) (node (lf 2056429) (lf 1153049059096592422) (lf 2056429) (lf 2056429)) (lf 3162439))) (node (node (node (lf 1646725) (lf 98964972404743) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 1116991671688183860) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679561) (lf 1044959919126413348) (lf 1679561) (lf 1679561)) (lf 2023635)) (node (node (lf 1543675923) (lf 16107217008) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (node (lf 16711885015) (lf 1022439175968505948) (lf 16711885015) (lf 16711885015)) (lf 14020088513050675216444)) (node (node (lf 33537051025429) (lf 1144040758115811430) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150619963546) (lf 8855473100950141190230) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598382910851810972958756) (lf 8117288049742616723476) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3326231)) (node (node (lf 774711505958748292) (lf 9371756731943835041836) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466157489772093574) (lf 1022399588717477908) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194605) (lf 8560289146082511536176) (lf 7584194605) (lf 7584194605)) (lf 3227993))))))
set_option maxRecDepth 524288 in
private def p24720 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ac3ab4c1b80a2014c1a4497d8d3a213e42d884f0cdd23ee244808c8fff214c3ff48d78f161d7e42f875e918b1ffc3e5c8530f1d130e3e584c316e51f2e297853316b51f1643087568dd303dc04645af80a2014c1a2450d8b5e3c9c341867b0bce19cc32c86df1836091407d850d0f8a023473880550b2a1ba44be450d8a1a1f1602080431a16320c2bb8ce68a1b1a6430080fb0ce619ec36f8c1b0ad21432374cd0b19361614679450d8bce1a0c33d8e710b2a091404680550dee235c47d850d05a2229c1c78c8b06ae0e92286c6f512221ac431088f10dee235c37488b5075e094c1ab88c507160b941b687c70f8a1f2c423885b0fa620dc427887d0bb219bc286872299173354645858519813c9e33d86730b723c9620f86dc98d703e404645af8b5e337463586f7153931ae58a83911359306e33d86730dba057c36f45af8b5e19ec33985030dc12f862978531169116be2d78be1183619546544c1b844a08ac64d8c83062e3a0a5f0c5af0db616e437b86cb17c2306c6358f230ab61a1433984bc983732a40738cfd02921bdc7918c1b006e1a1433984bf008633f424083e1079633cc02684070e9d3a1e0368e8710013c8e18c83a697c319542d7479585aa02323a7c06d0e9e20f440084fa8b5f19ec2f386730c821b2c32c86dd048a03ec20f815f1a163c8c134828104fa2f846418035045e3c942d7882d10c21e540f981e5193623d47384f25881210346798ce700aa010c0464f238dee0ea2790c04f057d25ce4b8897301193c7e077808c9e3b057c0464f1b89fe13b2261c53116a112ee25d867709853c661e883cb09713c5e3e587d310213aae37a86bf0c6a1c9a748c6f31d211fde42d87f6906717643218eab10651fce40c87f29e2b387c2bb8dca9e2703ec0464e5d8de2058c28e8e5c9e231f4c3e5482b908e20aa787c8710f821c76376871d0cce0db2786ce5910c53c2e32282c1056d3c262ef85db078638c274bc56b1d2d3c1e35886210e353c161f385869d773b9475d4f038b7e3c0612283609dff10740464efd8f161e0642f87809df71e4477cce8700d93bde3c787bd90a61ef23dfc8150f7d135e24784d69dd713f477547478e8e1c6a749c61b0e35219641b85d88d831b0439247438e8621923a3c51f0dde21c443a87470e86218c4048e930b9a1c0277ac1611dc13a9e377842b0c0a3a9a779c74710c61bf2778c2610be93bbe21c85f49ddb096c74a4eeb892a13b2774c873100d3aee37785130a22174475d47218dda1c82773c6270e413b96375887110ea1d1c3a1886310123b9271dc6f71c753b9628985110b9a197c37d4ee384ce05c475bc3b51d6d3a5637b82f51d293b8637b82f5076a0df276fc497093200c216ec13503910b6616e808305b13b7637b83b71c613b6e37b83b70e593b66364813506913b5e364834889e304d4275c4f10cfe13aa21ec43d087600c276ac6ed0df63a74769c6ed0d62188438e458b8ad6162a768c3c10e4d3b3e2b88575043d203e3a388330bb11d163a2880e9d9b147c7644ecb8c0a146c764c5310dda3b1c37d88630e8e201c4388e469d8f14c421786270dda196c32f871b1cae143a762c867101110e621c84370061395e72b88089d870e7c309828a9d830a9c16f4ebf8b36162275ece9910ed3aee332871a9d7315cc2ba80309d6f1bdc17a83829d6b1acc299871a8fd7211c3f547118a4e18443884eb38bfe109c05984489d631914757c86510ce2102756ce37107d3aae439883e9d5318547394ea790ea1d0c40488710e8e218c28d86fb0cbe143a752c61b1d471bb438e4ea181ae09841dc82ba9d3f1b2409a83429d3b3a244384e9b8d1a13ca74cc85b105120d641a85d89d2f0f9c2c54e95876a0dea728ce510e453a4e377851f0a1e197c37f471b8dda1c6a748c5250d4a1c2a747c50f1d1b112440388730fd13a2e4038e8990e6218a743c83d0e9d043e17c868f021e0d0a742c3cb07f53a0e020823703ce0802061c03d0502030a740c76b02d721843c6416982d600240b4410b81c6074a084c10b02121a3a73fc2ef06f539f617683429cf700fc17682f9024538ce3638e329cf300fc0ab808c8b2315c42c885f49cef079c0ff4e758d520c82236c46d079e0fe2739c6f704b617d221ac637086a17d2738c05304760232737c1070245139608381570245138627284e10d1d39b602a8417011939ae14082e09cd300f4733c1070636048a732c4210dae19442e24e63807a030a730c8610f290006005800103e2180c0fa47df90be1f7a23fc47f0119397e3758e5f0a260dbc40386610e8e218c3814e5f8dd61f043e487470e8a218c40785110a26197c2e687029cbb0dcc33685148b9f108404645cb8b961c0c43187470f82212c1b685d50cdd172e2e585cf0cde0db4427885b0f89396e31f846e9cb321cc3e04e578e8621d272ac135039d394e37683af0c52094c3908e519c7e0dc2727c13509d9393617783249c971de442987629c931b243474e478dda189c217871b0cca143a722c2f50d1d07f60fe808c9c871a6c30383950df9390637b82f506f538fe43a87c390ce1f0a71ec2e506d938ee17a826106f538e6376880710121d1c3a1886310ea1bec2e4871a906b219c41a4e3790e621c271ac6a50e2538ce2b88639043a165a718c6c30e5916fe040808705c116f62de808b0b7d) (q (ReplayFast.packedGroup 6 0x4a60248128825b0124096412b809204aa093c049024d047601b811c819f011c06740d3808e034a06ac04701a9082602582088417012c10542078096081a107c04b041d047e01b811e83ef00e40fb420d8096083208dc03702350fae02683ea87db01341f643e9809a0fa238fc6ed0e3d16262b585888f57219c3d5481990ce20723a9c8730ea51fd643988248fc721cc3fa47d9907a1f623d1c83d0f451e5e41e87968eb720f43ad4765907a1d923e9c83d0fc51e8642987a08ef3214c3bc476d90a61db23d8c7d30f611e263e987888fdb20643f6478790321e1a41cc84710c920c64238844903f216c42c47b790b61eda40bc85b103d1f463e888168fbb1f443ee482f8fa220c2402c7d110091f9e3e887e6902b205441747cf902a1f3a3dac8150f691e9640a87a48f3320543cc401390c2004a3ebc8610fad1e0e43087828e7f217c39f481390be204a3cec85f0f3919be428866e8ea7212c33745d9907617623a8c8390bb101b63a9806c8e971d4403647498e9601b23a0c74900d9004e3a080129ca30ebc31486ed02c6094c7284ebf8c3215ac75f4f3190ea202643388090a2d3b9e3768ee686db1bc41b6436f8de20dba1b9c6f106e51bee37586fa8e071bac38147018dd61c02391c6ed0e45144e37785128a2f1bbc28b450f8dde143a288c6ef0a21145637785148afb15a42be457f8ad215fa2c0c5690b01330637a8cc0905315c441445078de6141a360c6f50d81030e07980c29c6b1bcc71a4e8580aa3a12761c25b1d853a8631f8ea08e231bcc3884eb58c4e3ad273fc6f71cfd11b602a846c9cef08dc73b44e5807e1392737c03f1cdd39a60ab8e689ccb0924732421f80a6087a1fec05507f9100602a840087f701541fd43f980aa0fe21ffc05507fd1ca637a87288e4f1bd4393472b8dea1caa392c6f50e491cb637a872c9c631bd471841ff808207fa1c1c6f707051c3e379870e819300f406440c5807a03120f5c57503d50f4e2b983d2824700fc09140d9809e03622cbc5710b2d031e01e80c6819700f406545958ae216522c9c5710b25080602082008407010410143e180860f821bdc6f706f50df637b837c86ff1bdc1bf43818dee0e02721c6eb1c851c4e37987128e1b1bcc386470b8de61c2a010c04100413c9e3078f269d9f014c767473f8e7e004a797cb23147e0b0c50a4f2d87fa15cc1e8868e9e57126c24e8030815b17bc2f680ad1d713ca631085889de719d433e86dc9da7013c02982b8874b15c410e83a49d13180c0f782749c9f01542754e3d8d621acc5c14ddb8a76393a6b3cd670536376a619c35b1c791b9e3508c328dcb1b9433886e69a4b05d40c48d249c7b0d640464dc99b9206340c88d189b9336440c48d44804301d401082009a831a847924c8b8d7a0d6c097834290e31bac77948378dd63a223e0c03f00861f02403c87310e23b4a3f7c6990c021bf637586fc8dff096c146406f8dfe01bc793890700820bfc47a88a5072a07bc3f78f2c8f5f211c3d747ef80de098417f8f270a0e3caa3e0c503097501be03786890cea322a3d6c17d186901be03786ff9a2a230a221c6eb0dfd11061298e3c874b16c435c882884f309e42fa406f91ea1af448382ff00f201f4283806f05ae110c22083a5008222941ca81ef1b8d110603c807d05ae18042b4869b05fe0bd4220890d114a0e540f788b311f218a412686b10f820eb479485eb0cb216642be881b103e21cc42d88250f5a162414c82748f8301041da8dc8888716c4316865888830edc660406f920e18042b486bd0d361bac01e80430a0e1fbc660890d116618a403788d50716094c17283af06da1f043e38873108e218c41b87030bb21464212845911b6110c2208d4080df1af401e804104b60a34443865505ea0dec1c2838302c21804375806f003201f4476851f0e06218c43988071e1e239476c821f0c5a164c2c883f7084a237c29885129e1f123c29785109d131bf47448f0e8fe3211c3f84da18a5e1c6a3f7c7ef0b6223e43f78599075a241c30085690d361bac01e8043116618941da88d50716094c1728f2f06d934ae6918d2b02fa3682691c1750312348a779cef30f813cbe3e087c710e6211c40d8863106e15ec38185d90a321104212845911b53cb61d28dc69e570bd41d98f2987560dea793c03d00820b4412b828c9a2b1a8c01f804105da0d5c1914d0b83de31d267ec223192d320e641806c8fdf1a843f74cf3854a0ab41c14ce780da320c05e4cd584c20ecc15f4cc18c5e1c9a64dc03f007a010c68d85771a2920a631685948fdf140c35e86dc8d0b20a442d87ee8ce70bd41a045078a0e00fc02186850ce630ca410c8471041322e01f80431867140c25f40d1808e03425fec6210b0d1d36429874d00d922e634c86010ad20c8c19081ed070a15f437e881f10b621a2426c78b03b51f2e0a8808c854f0a9c10f47758ff61ba642f87748cf7056c374450d90ce213433745078a1a3c9c24485068bcf179c500838b13f9179e1c7839514b1141e33d86730a0e1b8432a85bb0bce0d6c04645f183aa1f2c3bc45e799fa32a4342867b0be2179c028804f00a601546198bfd19360ae467984ef0536133c45c476b90c21daa462c8c503b9320e3e2874a8a0f122436d85bb0a0d1a1e269845d1259141e283808d00a6014433d868706891d5e07f812882d7) (ReplayFast.packedGroup 6 0x41a4601508582f6063462384e5182541e6680817b20f141ce3a69072a107057c046824504820a32792c67d0cea108479250818482080283fcc5718a20c24601507d99da33dc2678c2ea0f71a2433a84bca0f33134680818d0322305c5ee863b820e027475c45478c76151c71850778c361aac7514e879d0e13da83ac5db0bc60aea400c1050245139e3ec880089c7138c273868ea0e71e3c0ed50718d4a391a837c2f50d8e0d0a514c69b0d3228a2836c2fb04ca0dea835c615052141a60ac8e6ea05f1a54817506780a2013c0e74fa19f42145a832c48f0a2d418e79c84bea0c3182c7c4c39d1f113e4e24a8f92a0bf1d1443d8eb49d7738a428d8ebaa0bb3d5c38d485f8ad6217a7cbc62f1f2d416e7458514a0a31bec7458d249e871afc8284edb8df63d0c367453d8c7614f476d47f58fea218a82cc86b1062190a1fbc3f70d8a13a26d0c6b31b41415e35e8e44a0ab169c36750538c2214a471a5051876e404a724c4951c9110d62b884349c8b1bdc722504f90ee207c367504d8d520c7a825c23f05ad13c62a184f08f671f143d950498da2207c42150478a4a1c4a822c60b1d21410e40787a8a08312e425d867f09323ce4370503f8cfe125c36e841d07c140f625c84bb0cfe0c64370503b8e723a4281cc3e71d6a14cc43c87f18fe2117a81bc49510a540d637a86c31fe940c63978e90947317ec51c869920621bea819c3dd07a540c628f8a3690332064420502f8b4e15ea424c7b1109107ee149828f03f60974018502d8b3615ea815c6bd06ae39f2814c69b07161bf2813cead0e3540961508206a0470c240f850218c720ada3b8c34d0f7e1dc280fc58504114076374812688a311441f0501b831202f280cc1890235405e08081750235231646284f68fcf1f9c3bf5015822612fa809c6350e59404636183c30e513e960438fa4a01f049c0078206a01b19c433f84bca01718547c14eb18bf63ac2804c4090e99401e1768fda9d371b2409a8e9b1db140163638639043a1652801c6130d4e1c4a1a3c44d08ae17d219fc3470d020cfa800c14501fe3ffe26781289ffb119c06c4ffb89fa3d4a7fcc0ff02353fde08d8fb10ead3fd6176868e9fe70c540914ff1866a0ca43474fef813a03127f6c09101a202dc7f5c7c50ec13fa608c8fb102513f9e17c80309cb3024406947858206059c09487790f091c7671b8e590e393f96345867d06893f8e3788fe310721f1c43c871c9fc7198c3358fe19d463f7e71f836c9fbb08fc1004eb19d621bea7edc6bd06813bfe0218efe9fb314bc7284fd7903e1b427b4c52f1ed13f5608181269fa7055c18c83609fa302540684fcf8d8e165a7e6c1e504153f2e6748c910b0a33e2795cf2b09d93f263408fc78d1a13b245cc41111713f1679f8fc3903e21da7e0c27f03fd3efe1c689969f7b3ef41c3838913153ef6500839313413eee1cb898a9f73181c3804fb784b63edc7ce4e498dee0bd47244fb78cf20e027dac2f51f453ece08c8fb18ed61dda7d7c6290e453eb617a83429f5708bc77c4fa98d26110a7d3c75b0edd3e9604082de9f470ecc1308382889710ac2254f9f9df23e7a7d0c16107013e7e40084f89f3b184c1cf870c9f3708741a44f998c0a1c027cbc6c3076e1c9a7cac5eb07053e1e35486bd1f0d3e4e354868e9f2318dc36283f70b253e3e0f7869d0af93e3633387229f170e2c2204f898d4e1c32428c6c30c7a21427c3c3570dc13e1612b82ba9f07095c2fa4a218c02181c5104f81887a17d27bac7290e561a047ba4f7f8d36181c7bf4f498c0e1bea52bc62914ad3cce34d8f489d7718147994e398d3638e475d4f7f872a1c0a7bec2ef06f93dee772871e99cf18ac673437f84ce0dfa7bcc3970d36110a7bbc75310c53bee77d81d29eeb17ac1bd4f7385de0c827b8c39d0e253dbe17283729edb096c1bd4f6b85de1a3a7b4c6ab0d263d6a7b3c6010d321bea7b2c25b1cfd3d8e13282671dbd3d8604f8e629ebf07ec1454f5d8d7e18d43924f5b9c72143c2e685d10df63a7438d4f599c6e143c2e8871a89ab13d41f184d49eaf3a7437e4f5581de0aea7a9c3cb07f13d4631a86bf0b2e164c11e85c68a1314242da86dc9e9f125425c4f4d87c212e27a5cec50a1d3d261cb87029e8f0f643ee806c9e8b1fd442a450d8a1a21d27a1c74310ad3d0612485c09e7f1a542ce86d09e7b09242e24f3b8a4a12f279cc15702453cde130837a9e6b04240914bfd97fa38ba799ce8b0e053ca611a822710b13c3e37487409e0b18443854ed18d6e1c92747c6050df539ae3498e678c0a146c7148e8b0df5397678683709c8f1844294870a9c53123c28d842b0a1d382631d853d0e49376e12385c09a4b10bc2874d238e961ed41654cf38c021c0a673c24d10712ff670486cd1c5122e61e583fc90e700d467348678dd622e2432c6ef1d1d172e37585ca90c310ac72e485f8d6a3c1242dc5311c8d21662b58f2890a71b246ed48518dea3b42425c18d1a49211e37b8cf2908b062c69144418de211023abc0490ead20f62b58bfc854f014c153467b848a19ea41dc6ed1e1d20960ab8e66903b03cc73543718de20dc22bdc5690af5046601b81188b0f15ac2c341f3807207ca0fac03903e907c601c81f087b300ec1ec43db80760f6a05cc035017102ee01a80ba816b00d405a40b7806a02da05ec0350179))) (q (q (ReplayFast.packedGroup 6 0x4236124808c950b04e48468a84a1b3024406e80d0a1af057c73850d5882a0fe2869c78d03b9421607f9084a1a3026c07480c4865f0f2426983e8864f0cbc193868e9cdb090c736400d8f8a1f5c00650cf894612cc7f8400d888a06441ec800d016d007e0269008802f005c00f808c802b005400e808ca19b002405b50cb82461a8408450c9809a0f247a350c78c6e165280bc141202d0446088817281430c64272409f813e02842fa50c58542033a861c29b019d2a2601b8a8887d70f242c283eaa183149485fc6a50e1d11ae0748e6288c3118423585f4a17b1f5c3f050038d261bf2157c3a120050a9615282af0be942ee13780b8a173012c20485850e9642d63d2820a9f5700e409f8049081e3eaa403c13b0206201a858c22d069942be11181e503e9426624a84ff0d4212fa847c13901fe06047fb508d9f62046a842c18d1d030754740811a8b9f03ec2e7507b8076102c77c5073812a033a422c8451a1a05e4689501b85160a4407980c49fbb038c80d4cad81463ae2638c04f00e20afc16f4305860a31c4656830d181533f61ab9080967f04e4542c0ff024d2a0e2cd8b3e950315c45408a850b3e2a0a636cc6d19fa31fa0f8c00f03e12a2677c876f0235201e40381d2851f17bc34585750cea0a3c145863b15112a362ba8fdc95130c841004307951a2a22182c307181e0c146024307860e0c2463a504781de026c7e2c455018931b6117822918d9321618d90808617184c1858675208d30ee025804717d52e0604d80d896ff2dfc6538225192d2dfe119822919090c2e185855d21650c2e309830b1d212dde40d8d089337020c040836086170c2c1d086890ae215cc39b899b13d6214c1fe49eb8112022c1b0499b87420c2c84c87090e6e1ce4397899b0a5614ec85889eb0d1219d45c08c6718be2dfc629858516ee133c8428c1e96ff1a2433a8b7e970342c44f5834b0ae241cc61d84cf170227744ec89d713c21ab47e28f06970342c44f59073099e41ec0898fd309ca423411d8b8116ee16146494c3b99d633bc40d8c3b031a13946085073a1621a2433a9073103630c4842c801097941ce83984e5211600f404e908500a2043475c508597fe06346165073a0e63124616817510023052839c18d02f630044008c1c993733fc0bd8c4a987733ac0bd8c449703101c0268149210206440c6817b177e42346008c37187600e411780e71d0d266e39b873907420c2c85890990e1227ac33e868909d2421433a899b18ce317c63284cb16ee16146298b7f84763f4c25e4b778ae22ddc5c085a716fd266e18583a10e6e42c43849099210205244cd8d01211e31ec675840f050200e4117804d1942039c839499b8e721c242b8818d211a326c4cd8b190b3a2c424cdc7391335326e38487391336063484681910ae2326c855c59f161d4236846803f182d326e2d38c7f19364232842c81b1a0a33bc26589a893d715c46308cf519f242144f54c138276050461588011825426633a861319c140ee09f8e868617184c33a830b19c3158c2ad870a93df142c616477582521dd427b430b8c2640ec1858c57074227bc65b49f58b362c6a4f7c5710e121cdc65885bd196a27bc4f5c9eb13e927be0c8818d02f62f2c60590b718790c2e30990b50616338485c90990d9a27bc85590b30e1242bc2ae8c12a15f06342ae90ae93df19d439c870b0aae27ba84cd0b919c242d433e85e50cea184c85d87390cb2426436f8c19050242f44f650bb8742184c85d50bd83122f7a85dce9113371c2439b899aa173338418583a10ae231a460187090e6e1ce4631881b032e2f04143907f21722a245428a8d8b362a32670c30b0742338463487090e6e1ce44cd90b98d9a1574630508781ba3be2670c3a1061608d40a390b30e121cdc39c881b19c2421c4cd4c3b850242dc61d5087a10e1b3485b855d188d42de73780730c753386400817b02ee30b45ec8049050e0a0463d8ca10072039c4cd81db215e1e3c258874d081a338240dd0ab13e90c2e85a8d09216a0e8438487390e5e0c2c40d909510030534400416b82d6075240dc03f211a319c043812301fa0414618814703ae201e80e878a86173404633867d0d1615c460b818d132e0c2c84983091d0626b44d789b7136217e42be834110360eb440350b58ae242cc39b87390b7942ce3098e90a16315c412485c301120d82840c5752101426633a861321321c2a843c1d1210e42bc0c88bd50d9a2f2a857ccb10d9a33d2856c6890cea12e2855c57113d727ac854c59f135d429e09d8128a14b1f643bd4d2381ce348a851c04d009230a2850c0250245427e33e86890ae215cc27784ed08c60fea4f7cd0919f61b3465b49eb8ae227bc2ce89eaa13b15d484dc243040122064408883011942662f285730cb2342413e8c810aee3394227c44f212f10641f045af8cfa1a2c2d7463b807e18ea84ac67d0d1615c42ba8343068a0efc10f509398fe305c1848cb493eb15c44cec9ed13ea166c4f8499b8ae216f458d89b312062c4c590859b211926662b8899d1336166c4cc50918ae201dc03a85c0a11f318c5ec818902ee30542728c48a11b3404633817b031a41e46268c1700e639ba845d08917b2062460a5089831a06445dd5087a10e318c5ec818902ee30548348c48a10f421c5e0817b031a2efc8348bbaa10f06440c28197186a) (ReplayFast.packedGroup 6 0x17ec37d513d848a39e20ecc043007a11620ebc1d700c607623fcd13d0ff13a767478e9d1d6946fe12991be9f130e7473f85e31f11457e378824f084e457a8e9c6ab1d25474641d8e579cae36828e7c61b1b4147363018750a2c70e3412785ff22c5472e71f9076a39315c48e3c5bd1a11463e363918e81e3027407851c581ce3bea8e1c2e50d563f861d7862904a63f828e0c57d06021b428dfc62b084e203a8c3c42f230d46f6307828ca37718842c55151a2a241b410f502990da3de272ece5d08853f9e12983729eef0b947bb902885ef0bdc7f351b9816634ea8dbc041007e0c928dac627084e3f8a8d9c86d1d1d39561df8e54a36318a475151af877e44d2414c6c7105146b611b821e9eaf186c2fd8f569ddf014c37b860d0c663ed4130821902de465c77751ab89da13ac24d83fa9de31bd431e8ef08e4f0f0c39351a98d86469e1e18cc0a327464c1c151a586f217d28d1c3c31c6115161e185451c6146861cf912c9f6703fc09c8fb2a33f06546904f838c260c2c7c143c58c7a0f14396519d83ce0a328cdc56b0c4610bc41c51998d8e0d028cbc67d05ea0ed475b8171183605bc75c519582a23c027cfc40f1f3d464e12d83aaa3230efc7855163a2c60dca8c7c6370b2546362cd912e8d471af435183570dc5462e64190ee9a5b05f4696518985de3e8a8c3c62b1071461602980550b2d460e10387a30ef5456630c9158a303022c10f517f83ce087a8bec6190b3e1ab42c4444981c619242e88448a2f7235c0ea50eb8126038c0bb90ea9f673ecc09351798b3e1ab4368517782c2455e17a9156a2830edc8a051678ad6459a898c2f7226145d610c9006a2e70efc7cd5171877e3a7a16ec53b05b945be28a85d706e145b6363821d068921264248648a2d71f3c3be5169a05e206640c8642a2cf1ad44274289808200f414451658c7a0f0471851638cd620e271dc3ab1c754586059860904ed457e3048838a2bb096c177839b07013d961cd8f64a2b710bc28b51598b3e19128abc3b7070617ac76e51558856145280dd01b013a0a428a9c39f1dd943e687c8380a2a30ecc71d5133877244ca8a7c23b043d453607a90f69abb357422e8df2a0430874810514b848e0b827cdc6c71f354526028804f0399451e07d82e0a28b2e845b4852d1719450e0599042a28339042f58e309e8b1ab430c859f0b123d14368513f8a7e035c0e5513d9056162a89dc2d11d41176621585d910723c4440688609e973684247852f1e9621d289cc09d0191448e2939122a26f105c2e34f5f84b23d7a136c821106215f41368644a26b08743639005068216641a586d0a267098473f513184be08640f5512f8c021a642be447f890611fa785c639200a08742cc8f0aa25b096c72051279c66401488fc41707f1410e161824d208609da824d0490c8934d605983931a691ec61ca824d0586390c74487b110dd3d5e7ab8ea291f7121c47d4f8ba0523c347c543d988160f62740c1411d01432620290c8a17308a485c4c7180ea31c2147c5dd051d40fe250903ea07b1a8c81e4f2d80aa3cb2432c42b10c9444e0a5911ea217103c88950e381ba438a86dc10321b542c609d90b0841b08a41065001880e4002879c6ab21e50036071800ca187025486150398c4e40e27fdc4191ff5439e20790e6a177050c88544e780a2139a811c0e521750fae20683ea9fff04fc7ff4c138292304a80cc14120313fb606e8feca03f08a480f4fbf845a408a1c3c3871f7d3eee1ca8fba8a131ae42844f3f8d5a3cfa88bc0f3224d441620b911688a310842284465882e119287dc39d21f540be2fc902ea00f0d5c803485f8c46217a7dbc39f1f6d396606e8e589f8308fc7e04f298d623ca2510c5fb1441216635888588eaf04e43ab483d8d6220f2153c239054d209601f8824903b091440e50458e6e44125c0c739208911ae04d846a81d303a45c050138786151a7a9c6bf2025177e2088f528a0f177c2834e8588223a1273bc0411ced0bce31f80d7057d0bc617982f0a25714c428947278d861c9a894ce570e453c761228f1ca24f08fc13f82e0a24b091c2e340cb81ea032a891c6110e254486209846307fd12de20e85c2894f129c25b868ea23f1b341a7511d809204fc3a6511b845215dc88cc1e503e5445e2c783faa22b04040a281810235444e11a911182961d32873c14b21cd443e07990f6a21b17ac2f9846ea2170c2408f510981ea11547f750e3888a3fb22e7c0ef01b1031e07a80c68b1b091c2e740ab815602a42fa44658b1a11941fd4c6b81ea438a178c2f10061139e0a78c6a87b3139c1ec4f6b8dee3daa883ceaf0c91441634f8e46a20715cc2b886890cfa13a4880c41307f543fe25d84b90d5239ba15ec75f0dd203440048126856b0af42f582b4a1fb15ac30c880ea1f739fc35390f98bc61c4a2c0c86b10421602816c5f9205943de04e8e62a1eb17ec81450f38d264172542c0ff150943c609c8ff8818f114c06350ef812243ba106c2a1041943be06e80b6a1db079410350eb82d602da874c4150119439e36684faa1cb104c23383f8a1c7114c0624fc581ea3f12106c58504190a4e24283e085130a242f18292a1c31f9c1f650a58d8e170a800c3c9200242941ed44e789ce13da85ed0bd07b503c607880c4a1bf03c473150dd812602da842c1412109436e09d85f10251)) (q (ReplayFast.packedGroup 6 0x1ad434e8cef0b0e22e441384f121591a765808571163e132c1f38d050a7e2bca264cb2524fa34245928a2124d20c2c93b8b170bf215c47a086db082e1a741858b2b14de2a9c1c586eb136e0e9c6628cbf0992218c586851f1e651a764868f8e89932c5c34e8571163e2434344856710a63e3c5808aa70d6a13241728752a4d329bc840927d162e15c450b81ef18fe16f436b8c80944349a451092829833320465b830918314a0e2b885bd0cfa486a510c55914414a0611e8ecea4ff3e3c1d34a21a4d228842b887370b7949e62b89235810a020c2e04a218ae249a42de86d50b321a2c2ba8675246a49245958a21162e285c34c90ad07aa15ec40b88691c861fbc5378385063d49d62388e84a46b2cac592926924ea15c42de86d50d1219d42fd8b1709721a642cc85ef0bba15c41ea841d0af6170440b824310d248d414552758ae249a42108ddaa4d32c9433e867524d21b7c93a5269964a49a434485710cea49e42ae8b170a4a12e41ea85f9163e2ca430c9168a4fb15c458b859b163d49ee52082c3142d49e6592873724d349a493bc73d24eb15c458b8b1f0b364722939c67d0d1615c42ba821f249549c62ba827d24df08fc0ff526d8bca17bc1df909503560aea934c67d0cea49a2935c339057549a628186e2a4cf0d040d68344a4cb106c25e501980124062656c10d1959498e2108ea29e77125427e86a51e7549862f185eb0cb1497e07181410312074a92ec42b085e2b5278fc41f1e3d496e8e685a71faf3f5c43452599e0e3af48cb5257946e0b0c5055193a3260df292ac42510693da639b8e909d1f123c7b445bb8c0a1a4c2cf90591d1d16e62dc85bb01193b6e3498eda87df189c1f74f83885e3d2a1e7c639043a0f3c7c15253872e4732736c0411cd9003e08e800f03e9494634f9056a49f014402a84f2886310c428b50e980aa43a20ecc5f30bc6076288fc6130e2520de31488368e471acc39145c9a23e1d1428f838d02c610ac92791e10a261c642e4524f849e0e3437791e10c1219a42ec524d8a363a3a925c341036a0d128adc48f22b521262fe861f058621248b04fdf88260ff274bc6b51d2d21c643883728b9719a432e86630cd6172a751c5710b8520de41b8ea30cc23f7a751cea30cb620da8e6c5fb0df9447e1c78607049e1f24436851f02c61c0c33083728b2b15a4378824f23990f3e2cb8595079e447a924c24303fd0bee17d8265070539263528e488ba338dc774848f0a5e17446d04e978c463a5a923c48f0a5e1acc7ad512b885e44aa2e4c66d0cbe174c2e4887106d949160e480a30399490e3548041007e0c8a81ac6a92346179481a52418b4e167458c4cc18e6a330291fc59d10bd3c3678687eea37f15a48df883f247d0f162a083c4a47f1874919522f8ad248ba8dfc6f1237d48f61c889b6a47737c42bb8dc49d63169c30f82c31d6148e61f192378b3a20f291ac3850fdd48ce2d3864289e3146427852318aba157c6e051af8d2219e48d74f599dd23d62917c60319cd28be3138629145d48b60a381dd1def3bdc1a64fc38d56474c7e19054a34f1acc4ee4e5f8a3e0e4472f4f8d8e6a469a3fcc25b07363a523e3c6ed0c4e109c41c87c710f23e341b644d9824a08143fc84d88e43186c390522b8b36217a914c6352345489e15b860f05a2084c32c84210b853b6e35685fb0b3e3b6a912c5fb22fa1fd437d52238c4e14c438d51298a5e44a441d4729877a150439452218c3a187c525521f9612169c581521d90863a648be521b8a061a843705219882a0ff290bc3d509714236210908c90cb147443252158a3a3d2a909c61b1e95219630480b310c93cae3598e929db3147c9024e558a8240422a1c0d71cb611dc1fe44f18e863d9a1f9c52f1ccd0fbe355871a861f044c18740a9826a1b242a1863f01ae0efc72a81cd01f20fcc10c82131db23cac27884ed01520fbc34682bb0cf60d0a76cc15d083e02321f9c3bf0a863a6c76c82f307e6098c17b503789fa40da78dc4951e354846013802b02e5403e3bc87a1201d483e04880cea41b0a04887520b8836010c02780ed1e3948261cf8dc8a40f055473751b38e8a46ca902c48f0a5a3492225c51d0895000e3ba80031d0d3aee2968ebaa40703fc5445201885620e28edc38b14dd444e11a9112a187038486143f78a720fda8ddc6b323b5465e35891ba9f071bcc7c14f8f8bde465a782c6031f1d37263098e3493ff0e241c689fe9b7737246dd8d81032e34ba360c5db0d8117564058811109e3c442ea83728d4f1a9c78251f5811247d28ffc735136147f63538e468893039c22451fb8e6a2bea8fcc38d142d47de06b8e5aa3eb02042454785812a1e127f4c0ff1fd147ce1e583e08f67186c32142c98f660b227c0c6311f011dd609f877482431aa425c84bd07be0482280c4bd098214041f051f183ce426a8f7c5e908b147b6353870ea3d740bc82a83d509ea12e282ac69520a9475e37991d682430484046487d936a058c58542b784ae18cc16882b68e473c4443e87c90e8a123c29787230ba3174428b51e989da479e3628e84a3cb125427e84eb09da19c43628e85097d478e2cf885e87ef125427e83f6a3c3058c8aac51d22a9477e2998af494eb189c53a51dd8c4e14c439151db8c4e14cc39151d9849a0b0c8b042d784b60b5a8ebc63f1f0545a62d39168a3ab) (ReplayFast.packedGroup 6 0x13ec3db8bfc96a7154c2a88c68969715cc20c8b4988e20f82278cce5096a13c46318b478ac6340a278c52b19ca12c42b8857308320f8423884811d0a440c2788c6118be11742658b4716922d2c5a6851f0bf218645a89169208a2d3a278c52b220619f42f285dd0ae219d42b18ce10e4a01bc261851f1fd62d5c5aa8b530bf218642cd84f10c853fae22e8cf09fcb3fac05a4ce59fca15746724fe5a15a15646724fdf8cfa1a24028805509dd3dfe0828eb89e7f137425c4f33832204ec0ea4857809e215a791c5710ae63f7a77bcef703b53c8611c82a91d9d3abe21085c0869b050c11683090699348e119801e8db7092436d926299fb012c114874886431a2c33a927106422a32671c7b906990a1e143846a99b32c0c0f78a0a997f17942f7926b2501326606f80e717d9320647a8f051149309611e9262922316742cd8b20921f30940828c089217013c02982be90bb191475791cc85270a4c02985e50bde0ee479082938d160a4a42bc03f0aea15cc051810700611ede93c914a8f5b308c61885851851179e2818ef28b7349ec59244b7896e317a2c0c45b1d091326204840719f1113e2b9844e896f314c2c28c6686730ce468443d78c021a642c08f66867332642c28cf085270a4c7d1431f848a451a187cd0919ca15dc640429382de05c475c428b954e48f45954281837a0e020f6c7ad031205dc60040af8aea49ba037c06f17021322037c6890ae219d4057806f049207b414085c303fa3f4c9434281921a244403780af09920d6c24485b883db24345958911162e01bc05784c903da33f41ab835b0b7229bc14082d50f6d0a0605781ed06ae29bc03786db121a24442648cfd16562c5c1a585ef0bba0a2c1498a17061e49cc7bf41ed96562c5c34c86010ae22c7c057806f04920d2c34486751652170c0fe84231e7e215c3a192690df501be595890d1f1e0a04057834b00de1a2c2b88675162e2c7c18f835716523cfc42e885710421d0c89787ef03da0e14192431f954e01bc8ed83a719a50a06140803f1f1d0a060578f2300de17bc3458cd305020c7c85b83811656476c553431f80de02bc8408c7f19a617bc2ee831e850301bc66980af0bde177418d8b2b18fe0a0418fcbdd052209cc50b4281922217bc345863b070248f455341fd8ae2092425b41fb978231541378c50815f07f43458675063e0c8c485890f121a2c5c19c81fb050216bc03784c90c8219f44db80af06863f947c79095075232fc110823d04d232d46338ca720f2051c25a84551a46338c1eb8ae2815f24342d781fd0d1619d418f8323020a3ae44db811316562c5c34c860103f60a041c285ef0bba3b8c1d48aa7051a03040578ae30a421c0c43687870342058c586457b847a087a18fc90d03fa07ec93f8280860b3c14169c81710d2390a140c68b0cea0c7c58b9283165507ee0fe8f4503f619d4345831f10020c1453741fb9e8a0ce40fe806f0992179c14082d303f60e6c400857b14dd1eb63d68c028af741fc84989b721121a2433a8b171656180434c8f3310d620842bd83d5097e1b9c2118ea283f71a2c26485e703fa07ec92183a68bcf179c1d44c6f84723b3a2f3c68b0756490c7c74339899215c42ba8c6f1e8a471411c821f05a20ce41d481a31f690ce62648c6f238a15c42ba8239043e0b447a2833903fa01bc2f7868b0cea0c7c7208b2b0bce334c3298cd8a38b31bc7a2867d0d1606b41a04c6f899215c42ba8c6f250a08f4936821e98df1a2c33e926690cf08b41188c6e851f1f7c1f441fd8b5e01bc26481fd151a427402091c483fb0104264867d0d1615d4147823f03fe0b4476781fd06810a3e345886703da01042d7806f099217bc2ba91c52492090c1478381162e2cac553912f102e21a491e87eea38b17942ee8573196a19646538481090e08c41f092850aba156458b890f12162b8c6718c6719f241e41eb81492389219e18e806f10cd4a1e21184bea50b17942ee85630cb1219e3458675162e219c59552178cfa19d437186510dc10b2e11880e7059501be264867d0cea166403792170e761b7a941c5ef0bba0a2c53787b78f6e285a93ec45307c1342e344867509811e562ba8041047e1e540ff44dd8ae215cc26e83fc83fb15c42ba82a71e8a16bc33e868b0cea2a349388fc1064204140df924b015907ee2d7867d0d160b4416982811d9e32fc1a040bf9d7217742b981fb017e07f23dbc3951a150c3e43487b70d321a2433a839503de0c3a93bc043052549ce344867524d3146425c430f861e12fa149c57308320a4c619406f8b32177426485e500de196434485730cea120424385590aba3d32037c06f242f2c5c2b88b1f0b3a2ca2037c4c90d12177433a8911242e010c01f806f0db212fa90bc4c90e763c9407d8c329e8b19f434585710aea0d0c1538fe4997f19f42f7868b0bba0a3465f82d105a60d149398131037e02b265fc5ef0bba0a3416882d31d9d288635a858890a700e41168efa8d3b186430e8b6289e321043a18843102e1a2433a86991ece15ec28c9216899328841a58b250ae215d493e84c906ae0d4c2de927716520c2c0ff8c7f0616285c2b88b1f0d5a2c5c34a86190bf249f42f285ef1e8a412410282c1058609bc5208bdd08d60ae2264cb2514421a24934830b165649dc26486d70db2214c93e8cf90ae22c7c30c8b171602)))) (q (q (ReplayFast.packedGroup 6 0x15c4540814f1222169c54340ad82061dd2044c0890ac602b2044c0ad01123394344867517ce02ec0fd844f09f612f20fdc573017612d46318857186a12c4630841d07c210fc2b887b70ca2083473286551782170462f8c5718aa0c1c0c28221009a101c0a587668177013c20c80ef017607ec89e87b71782113c6318857186a06142588c610ae2083405d8f21096e319c33e867518ae1b8c36689f083f7080c05d865718ce113c344868b0cea300c25e84f1241641fc19189988177106407787b7089e080c62886890cea07ec05d8c03097a13c43ad40bb8f6e2f0462a80e50bde1774101828d03f6319c2b8820d18be1024026857308320f8421f844f18c603bc628822f008612c442b8c61017630d462b818502ae21cc738813f096e307c50e850b03823192101cc67009e010c34485730832113c07783e104060904840808d02be0482101c571041a317c20487b7178200d42ba8c570ffe09a405782031cee315417f8c5301ca09c462d831d180613c40a1811f0ed633f23ffcc57046a15c41068c5f081201342b9841907c210fc3db8bc1017612c4601832109e2050c62a876781ca21ca05dc57308320f8421f87b71782113c63186890cea318425e8857186a061404980bb0eb21ffc87340ad811202b4634475b8962300c2b983e1087e2f0402187670ede1d6c3cb80bd017603940058c551f7e482c62b47679806013c2f785dd0ae243c485d8c1f18ae13740a990831ce212dc4c645e7849239e22d2c31d213913ee3db84190caa0c1c5e08c5501ca15cc1f0843f09621b6c6018c5709e2050c05e87590eda047c17f909d20fd0c1e2ba8269249207ea056cce50d1202b42af8675089e12f43db8bfb10ae340c5ef8185189d08362338e84829f15c41838a80815b33942b9841907c2157c6208ef309022dda044cce50112053c1068ce5015a1a242278675194913e609c8fe8815b33943db80cd008613e40288105034602b227ccce5096215c422d8e850d1219f4277857308320f842f285dd0cea154c5a9856319c212045fe85e70e4a01bc31389d713be276c4ee860122d108362b8845b1d0a19f4344857318be11746328419089e1edc1f08bc1087e00d406e90ef0eb21ffc27d84b118c2101c1068c1f09de133c88e813f13b2088427c85a50d963a8c633420d8f422f0406e8035008e03341068c670caa32fc62a8c53053608941038b4903ca315c6428c5089f71a2433a84fa829f0224672814f139215cc3b38c5e939333942b8857308320f845a384710ac612045fe89cb1392179c4888cee968f15cc3b3c41907c207b62b89274829f02246728b471882053c2b9841907c210fc7f6414f8f6e011c5ee840903da2f240708233029e068c3db8bbd0ece2eec3bcc13924051d9e3db8bbd0ae610641f084b117aa427c26784711389053e07084190f6e010c5df814f177a3f443b1876d0ef230b20a7cbbf012a08cc070840901f2011c066805109ce053c05680fd020a2eec5448143179639c41208bc517860a6c0f280d3203e0f7e3d2876683db1edc5ee8419019a010c0f68bbf012a0f7c03180d10ec61db43bc8c2d177a0144056867b020a2f2c0a18bba87bf1edc2048c5d052a31bc5e282a117a206b45df83e3177a040c2a9855f16a60f7a0f6c3e303d931763db80cd00862efc04a80d50ec61db43bc8c2d177a014405680fd020a046c5dd41ed8ae610641f084710aa6157c0f64c418ae610745fe83e0987b19445ef4c2da1e2040c5dd8fff09622f525fec67d0ae219d42b184810abe16f47a086e08cab15c432a4b49880e44425a3c5710ae6106422787b707c22f0421f80350122037405b87590eaa1d7c0698295168e4a04629829b18aa195632a8dda968f1db40238c670812083463084b1180643c460f8b4718ae050c11a874c968f0cc462982a1065a3172106c4090f42011c344867509ea442c25e8c57190a3144117911d183e0cb41988c5d041a314a0f6c67d0d1213a40d18b53138902e634485730cea49941f0408999ca02e404487b7186a2f040f68185096a318a044c0b916b63394227841901110f7e5de877517a902262af857116923a143448047019a010c33a84bd011201d411080ad01fa04141ef8c47177e311460e8407006a037409f8b2f899e3a1a1efc3df030a2ef45e98bd5099e101c3ba43df808e33ac5ec8cf5185a00d406e8407027e3c3c7ff40898d1219d425e857307c203e4044857116923a1402184e707be02345978b47030e06145e783190b5d2cbe0238c47177e31146248c1d080e00d406e819b027e133c6208319063a30f461b822d1d0d022602186890ae6022404380730102057459783e0969317b42f280cd1692154c2374b498ae610445a44b5b8f6e3392597c12107bf1a2433a83df097a055400b8122965b2d6c597851f16592d6e28e852116b51ede2b9841924f902e605c8bfd0f6d333e67f8ceb09a630b25fec6890cea2ff4652c55f09792ff62278ce496a741f45a5cb4b099613346144b4b99d2134c61547b78172339460184f18ae6106422783e118c6114c27844fb8a9a12f2278c197178102e667284f1096a12c402385710ae610641f0843f08a62d2c7428b5319ee33fc5ed8c6519da00d404880dd033605542038ccf1cde028418e8cb318fa052c116874d00da1d6440290230172329413484810ac6) (q (ReplayFast.packedGroup 6 0x4cc90681fd182a064c60741fd99ca007c2548089031a062c665413399ca007c25484b109f60222090c57516fe3f0463640d3a03202da05fc17721b9007e672844f003e1a2433a84bd011202fc01a80e3032205dc0c78cf51892332c0a4885701422fdc658804701a6340420786cd046a1d3a069c089003e0644344867519ca106425e81771892215c5fb8091031e332c0508cb101c615cc1f0843f0caa19442d28ca11926219c63d829b04de0b2481140bf803e1a2433a8ce5083212f42b983e116b6022402185710aea2f545ec814902f6064c5df8bcf10ae041c0508bb91796011c06f81210caa19442d280bf17922f14138886700ea021c14d80311cde023c17f81330d961d3c1a884070f722f4c3af8e8508b6034a099c571187a16f2090cbcb17aa19f42b8867517ba1b8c20786cd046a1d3c2408977122225aa05fc57104e63a8a00fc6890cea339420c84bd0ae60f845ad8089008619f434585710aea02fc0fe820309060c1c3aa80e3003e048415382391cf202340a6834282430d6c653401f99ca010c20c857307c202fc09082030112007c0a48b5b0ae20c1c3aa8035065608342c081330522320a195c08916b615cc672841907c2007c05f804304060c1c3aa80350242052426484b706561d343ac8132840702fc3448675097a01442d784f1190a080a099c0bf0112007c0a4857319ca10641f0843f16b6010c2b883070eaa0d1405b88b9011e427c0998eb882431a2433a84bd0aea08846368b7f190a08047a2805101f604821a2c035016e43bc0058bf917d642e45f9432b817e022400f81490ae6339420c83e1087e1a2433a84bd16b6010c2ba804f01de0c1c3aa80e3068a0884636812104010c1e33e86750eb907f605f8089003e05242b98ce508320f8421f86890cea12f45ad80430cfa15c4073830703fa013c077820d09920cac25b83450eaa1d7661986e2868b215c01a874d0e821d6405b808f0012024c1a7901d18390cae05f857119ca07f410684c90d1219d420c84bd10ae0c1c04480e7003e05242b983e1087e2d6c021832b0eaa0d140268893112a22742ce8cee868b00d4439874d04d209bc3ac8e7721ba30da0fec6890cea339420c84bd017e0c1c04480e7003e05242b983e1087e2d6c02181fd0b020cac3aa829106891d565ee835b8902206a195c67d0cea1b8c1ad832a8b0315cc20c83e10ae201340238893112a2fcc5fc859b1d0a11cc44c4291881e0a445fc4345806a1d34439875904d209bc8778e7717d10c1e119822b046231fc6428cb4852315cc672841907c210fc2b884c91d0a116c7f641fd8112039c16080bf003e05242b98ce508320f8421f8b5b16fe30ec0fe80350522325c5f5840f23150a460448b5b0ae6339420c83e1003e02fc0fe803518760b045bf80e7029210fc1488bf9081e3bea148c0350ae243bc14d87590eaa1d343af84c90b0239620fec5ef0bca0b0415c857117ba2ee45e2829b1322264c2cd8481132902fe044801f0d1219d46728419097a2d6c2f285ef0caa1d6c32881fd057202fc5e28bb905222f2205fcce50832195404481490ae60f8421f80bf060e2fb20fec6510cfa1a2c02781fd068a06fc1a0465180a6194205fc089029215cc672841907c210fc05f8beb060f05ac87740bf8bde179467284190caa0ae411280bf05230a6c4c740bf8ae6339420c83e1011219f434580bf03fa2fbc1a2880105fe48b205fc4812121007e2b98ce508320f8421f86890cea12f45ad80890bca17bc5ea80e305221d643ae87bd0f6a007c32a8c9f060e2fd405f80531da6220c14d8c90860f339420c801f0d1219d425e857307c210fc5ad8bd50112038c148875d0f6a1d643de804f017d0b2e1248efe817f339420c8655193e1944648822501122d6c5ea86890cea12f4021867d0d1615d40fe8307068a0b2c4008105029a49242d280be8ca310642b88c25047a07f4139d2170b81007e344867519ca106425e857307c210fc5ad8bd50112038c14887c50ece00d467c801f09923f2c648827319f90a4605b90ef01262fd442b8c4684e72f542f785dd0ae2304c1838319190a0a446628c7904e6263200fcb5b17aa1d9c2648cf919d2013404480e3006a15cc672841907c210fc3448675097a010c02987ff17ea03bc42b8f21188e327c0498233016e19443ac8801003e04823ffc0e3006a15c42ba90ef0eb21d543af801f043e0a54907401f844208ec183801e8ecf15cc672841907c210fc2b88e85041a116c7f68bf4865717942f785710aea08ec10f8e71065603ec7aa44fb89f631240ba8c1489f705ec0c68c00869f01447bf41fd883a15c47a0927703f90b2e2b88c7904de13ec65782cb069e190436585bc89f715c47328cfa8407022406f857119ca106484f88b9099213ec85187b704e2080c5ee8bd5177a2f4c5e184cf045e3a1a101cce50f6e09c404480df0ae610641f0843f012243bc3ac87550e9a1d7c1018295019d13c62b88ce50832427c45c84c921461a2433a84bd0f6e0224642827109e2013c0778e7904420914328875b81ce038c5e4465189f63bea264c4c919d2103c67744fb829204ec61544f184e2428c5fc8bf517d22ee45f28bf3081e052411780e3165d12de026804b191d0c1e0a48147195d09c601c80351785080e1108ecf18d907ee8bd9072829f30c42048c288177) (ReplayFast.packedGroup 6 0x3c8c209809908c6025c22a84c500c6019c03283d50d1219d426e8bf5097e13dc0a681050246200c06582ff0f3209a40fb409780aa00141ea86890cea3cfc01e867d0d1213b402bcf1d1e89011623380988003000433a9109000a0f54027863b0d121302000c04f007a026c75c801f1e4202bc2ba8fc100ae036c34580450002036414a8847012e026409880fd000a15c460e8c21184630a43d681e50792407c54f80b90f3d02662b885732201025e00f809b01b6000406c8295008a013c01e8eb901fa3c8405785751f82018c0328c31192e313463f834f182e05d46848657017a04643b4879d21d90006022804f007a026c75c80fd003e3c8405785751f82015c031806700ca001401d867d0bca159c22d846908ce02dc05d8cef1862325c6268c7f176e0f241a781bf03ca305c3968cdf02ea01bc38b87191a12195c05e81190ed21dbc3ef87810e7e1e5c1f48099012e000485784d10a5e20e42bc816906d619ba05ecc170aea3f0463f830d2126207466940bb8aea007c7e0804508b611a423380bb1e42001433e85e50bde1a2c2b88c39186e307462283eb03ca06fc2c287e50e5a0e0c6218a9f0f4a01bc1d7901e817715d400f8fc1015e026c027803d1d7203f4022845b08d2119c05b8f21017a06fc05d40bd800a15c461087ad1f8a15dc4f78b908177026c027803d1d7211a40e88131039102e6002803b0ae207942bb801302ca2e4205bc68b003e3c8402b8005007617bc2b88c9518fa312c6178ced1a0a07941e485770b0a0fac5c887e1037e004c1c18165159102be2108654808b007c04d804f007a3ae42ba8fc101fa3f1402280db015e036422d846908ce03f4031812700ce1dec37487d30f1602dc0bd81d6816f0014625832f188902be2ba801f1f82026c027803d1d723c840328295016e1df405787a5187243b461b40b781fa018c09340af803e0ab414a809b01863c842ba8fc100ca1df43e787a5016e02bc63b90ed191902de64490ed18e902be1b383b0808b007c790806300ca036c63d8c9303ca011406c82950113460c0934045824a018c033800508b611a42338ccf19d604a41e4877b0fa60fa200fc0e719321d6c04d801f1f8a328200fc0e70eb63264027851901b6007c092809b03a200141ea86890cea130425c863b21a2153423881c9077e036200fc04f007a026c75c800507aa1a2433a890f0226411c2604005811201140a08037000a339400f84a9096202e421f87b70eb6422c05d80af017a1e343c780b71792348c5e940bd8112339400f84b109521edc84580050eb601140a081dc81770224672801f096212a43db908b000a1d6c0228141017602f4869808919ca007c25884a9211600143ad8045028202e421f876b016e047c5e582ff061242745e140bd8112339400f84b109521edc84580050eb601140a080b9087e2f7405b90d28177007c36d855d1a1102de3e2876b01a50116672801f0ae2011427e88b8808b339400f84b1182202240028ce5003e12c460480e7095202e421f85750f6e422c5dd8045182e1b6c605814703ba1e343e280bd04d209bc9248c04808b339400f84b1095202e405b8c0b0906011205bc409000a339400f84b1181208cc3db8bbb006a0224254908b009a039c0fe4045800a339400f84b118121edc5dd80890952422c20d80430bde17742b8815f1ce2301c2c2804517c6013c78f908304823014137898c808b339400f84b10836057c0218e71180e16145dd80890952422c0028c09017210fc2f285ef0ae20334877829b05721d6445e87a1011a407c12081e518090016672801f0962106c02180fb0caa001460b80af1822011411a82291816435c603404581120014672801f09620114605814716b62eec07180350836195460b8133009a102477d404581122d6c672801f096200145dd80e3006a106c25480b90caa305c07d8133087e010c9058f1d17c60144022805521de2ffc608875902764022002cce5003e106c25484b101722d6c32a80890d1619d400280e301be2f745dc920b06420c8c5e58bc30612120428180ba800b04cc00287590eda02240a0811f05fe2a34672801f0962157428285031e023062057cce5003e12a425881ed01710016672801f095212c405c8b5b0ae209cc138800524ea2f4a002c27304e202bc044814102d6339400f841b095212c405c8655026610fc02180bf21de02dc047800500122a24842814f00a2137475c810d1889053e2b8814f041a2f92139c16b19ca007c20d84a9096202e45ad8655026610fc044804317ba02fc8778c4d17f2013c6569085186109c60268089028200dc672801f095212c405c8b5b01f604cc21f841b0086102405787790e922a243b58009023e02dc17f8bbd151a01445e18f1d21762f2a057cce5003e2d6c07d841b008608d41178229015e2f2c86b8bc4815f339400f841b095212c405c8655026610fc04490ef1fba09a40578c6d1e422fa20b5cce5003e106c25484b101722d6c32a8133087e022460a8bd91a0209c40a080e319d60134204816b21de02dc7ee8bf7001209a47908a89015e31b20b5cce5003e12a42588b5b01122f640718c15028204cc0b5427199ca007c2548b5b17b212c405c8133087e15c4742820d08b63fb45fb40bf81c6405c7d380be8407102477c41fd828e3bea099cce5003e12a425880892116))) (q (q (ReplayFast.packedGroup 6 0x7f43558ecb0a3649347478869103e0cac153c32f0b3a169c4ba89491f220a9a197c9691266250c2cf83f712c90cae3548691007e00f40198041008638846a68dcd1b3238b436786d10ab6102c1168309028a370c43f80e31d0d0c864b785a713010c7e01f80430a4a12ec27a807d00fe2e042e38f3b061a0c8447a81fd0d561a5418f89490a5e40144ba859d209e3c1a18fc1fd00f601e403e807f063d0c860fe807b00f201f403f895512b20c7e05c8fc2861b09c40fe86ed007e010c18685190a4a25744c3842b1d96181449c831f129a125427e83f70a7212fc4bc86710d2215ac3108ed509d249341d683e310d620ac41c919704960814179431f8d66123c2978f5b0d3225b2186c96d017e253413881fd061a261c5c08b2112ba186c2158f4b0a3a226a186c271017e25340fe869907e62572185c42b0a363d2a138c1fd007e0104021807d00fe09c44918523061625b2138c1fd04e2034e48c871500f601e401f803d0066006c021807d00fe148c25d8481017e15742a684710b8e25a44a183f901a6352c9188e2f1b2e387c712814101c616a4864427183fa00fc020804300fa01fc1388523061712ec24080bf0aba153423885c701863c5471740c38e2a030a138c6950ad207f4355830709ea13f4185885510c64154369892106963c9c5c088a9124e180c37d8e430a3209c4463430b922a07f43768e370fc6245c0b2848f09ae1c7c7838753024a0eb448e82e31f350c1e34a803f008612ec28c8525122e249c74786010df62454764886b092a244c41584bf07ee14e4338891d247213a2164c6a90d4a234a156c261043a0bca153c9371e4e22aa0fec1fd12190a462b4897c84e717ec38041fd83fa45942a5885083fb07f48b24271807e010c35492430d1a13020fec03f008612ec2a7885083ef00fc02186710cfe13020f6cd7f1a5a368a0f2cd131afa05dc6b941dd81ae4434179416b85da490a07ec42523ad033604880dd1fca483a05cc015002e02e404680cd03da40dc295801b02d60b048b280d7077e11c423c8929130a25c40ee85fd01fa0ff44bf85c1221a18640f282f30c8e2624102921c83db02e4046903711ca14bc47641e58d7a1f0428186a10ab21b720eec0d7077e401410e85c705e61f04130855b02e6072a0e2c9430a5e25520b5c0d70c7e0efc15d82b50be608742a14165922a14bc48b414f8ad2203c3d48e88819b02e4046803f0a56033409a91e4819b053c05c808d0a564594061c0c30199053e05c808d0a56459481b80c312c104ce364813509da46ac346917281fb26142cd897e81a725cc2998932819b24fc299892e8187030c297852d1275030e4a88531125502fe01f804309fa12ea05ec6a905da46da05cc52b22ca013c02a80b9017a24f472d83bf017502f602a852b22ca02e402983bf1d36254c29689628177014c02785f30bd20afa05cc0b9017602f4496852f126102f62998531128102ee02a805300a214ac36484f30d1a0efc1a440b980aa014c027852b0c7e44341df82be814f10448f940a581b200a401380a5014e16448c083fa816f05bc17e8fa2808f00d40239086815f020c04390a11cc5026e25184b30d1d025e00283d51a15015e00283d52159011626680ac803f156c00283d50d1219d42af84b88003019c00280e301be007c0008bb9015e3c845ee8bc5008a2f4c1e4858500ae2ef404b8bbf0206026c1f687e7214d026e0228bd309a6133c5ed854d17a9025e002804517a60f2442b81bb17762f6c26990e10ead015e0718001003e02bc5ee80df17723c845e2804517a6161404b804f195a015a04bc0050ae2010404d896480af0004071801f01be2ee47908bc5015e2f740228bd30b0a17bc3458571177e025c5e78381153e0d9c02b409b8aee2f0a04bc00101c6007c06f8bb91e422f140578bdd008a2f4c2c280050ae249c45e18577161d015e0df8bd0800315d400f8fc101be001433e85710cea02bc0008bf917d215dc04b8bf3016e015c5fa80b900a60a9c05d83310dc62fbc04d86cd16be0f9c09a8b7881772fd45f981d1000a2f948008be30c76071205cc0df0002015c04b8bf3000a007c0578bf90aea3f045f4857700ce019406d867d0ae219d45f58585013602e45d285ad0dba20b432b8e61063e09a488d40b9848a17942f786cb17f6195c18f82df06160afc1e0873c81372fd45fc867d0ae219d43718bef0d9a2e9202bc0df0002025c5f98005003e02bc5fc85751f822fa42bb803d01b615c420f80b901362fac2c2896700ad02e620f800501be000404b8bf30792007c0578bf90aea3f045f48577007a019c06d805102a6023411c8beb0b0a02e43ed83da8173079403290b4816f001406f8001012e2fcc1e4801f015e2fe42ba8fc117d215dc01e806701b6116c05b80510172107c0a9808d07b608e43ea8beb0fbe0faa05cc03d000215d400f8fc101be2fa404b80b700a2116c5f98005015e2fe403380db07aa1a2433a847701722fac11c808d029a40545f140b9800a0f242bb90bd07d502de22d80df17e611dc06f8be5000a0f2400f80af17f215dc03380b717ea133c85e83e8816f037c002801f00ca036c04d8beb07d616143f287a51f99026e0298056812f007c06d867d0d123c8c209809908c6025c04d855709d9026e06d80df003e000400280af17f215d47e08be90aee) (ReplayFast.packedGroup 6 0x3daa192c6a906490db6378916286d717fc8214367807643221b0c05318e10d6e33b903e823303fc08c4351869e163c796434f8d523a0a13fc27f221d0c2e1858399072e27f21a2c3911cb90cbe73d809a84eb125427f8274865719c433b84ee86470ea41d5837706431aa4191431f829205ec0ea430d85da0c32188c01921190c363648f9283f7037c0fd430b9f76265a142c12722d60ec204fc0cb018a0a1404f43078d8e1b2433f867111720ffc20a84b8810b021404185c4860b1abc30e83e70b3e0a9e2c3868508bd0a2606b863f19a909d635084bc84db123c296851f20a108be14e829b1bad05ae6ac8d510532358a06ac5ff049a0b0c13a40d39b1e062469f40c1805200b40b940bd81de3ff205cc61504ba0304146407f827e04a203cc7c91e221d1443785150b9a1c0201fc2a1204a002c06a4033803201443e54019803205ac019890d0dea01e44818019017a1aa403f83110d8602e433386ad0d5e00fc47c88e5075a0c142b88f510c6a138471840b9869601e400c80bd070a240c15388f50d3202e492d88fe817300cc020890c807f006405e8385007e235405c88b304a60a9c47a8f0d06d902fe2a08f5280831b0c7c6403f8066243447682a7003234544818693017222cc354803f008239341cd88a5049a181c44380bf070a1bac28f870310d61ebc8b088db11ea15a4758918704da23fa05fc3b700321b0c354803f008239341cd80b9116622941618cc111fd01f6399872880f3345400cc0d3120e08bc46d8019114a02e445988c305121ec447a403d877a15047184019817201e403e801905be034c05f803c85a735ac70e82a11bbd08be03c807f003208bc21f848a845f00cc117890c8513006447f422f803223fc1538547118602e445985fb075a3e2c1db88d480f71b0c29e403d874e0a2200cc8c300660064486401b891e145200cc07d00f608bc1b082a711ea00642cc807d00fe170c00d88d51f2e194c326803d114a0b4c640403d807a010437f401b8d7e0c1a00cc0190616235200cc019003623e200cc0b9003201f42c1821f05910c2e36188f5060f180405c88b31f160c161d68cc085931b0c1db8672854f034c483401b8d7e18bc00d807f0b26151480983f8845f08bc39891a8845f00cc48641f78e16184c1d141d98bf246fa0e2c2f50691034e1648b81038a00cc03e807b00f201fc4b980d303b214940fb8e09091507660699070838b034c05c807b00f201f403f81c5118222045c085c703b241c445b41d981722e0445f85a7117600f428e8e910a4a184c6a380b3114107165c081c50ad22c842fc861f12ba1bbc44d80d320e23a4486089230c260e14215914311610716069888720e201f403f8b810b8e034c05c807911da236c47f82df0a3a169c74885251bf6184c16188a4829f1bbc2ec40d380661cbc48640c38c06053a019c0330592034a019c9030d56071443c8831017201e403e803305be034c1828629008223fc47a85f90b4e191416188a501860a2476188c311aa0e140b241c5860a18a481b88e51b4223b2019c0331702241a0b2c2e51fc1034e0198906818702e403c807d07420b7c14440bf817201e401e804100fa185412d82df0519010e1d7830c80670a9c320803f007a00cc00d8041008601f403f830b017e0c8406984bb0f82030c0b285c708e215742a6923107f238bc6e58d4b1b2e387c0a08e25045e038c8644165807e010c06984bb09ea0c2c05f832101861f0415389231f862462069c30b0a46236a05fc30b0d4202fc29184ab12460c1c48c40bf8d421aa4348830b054e00fc01e8041008612ec05f84f5038a47341c280c301a6248c46881d91c8641ac45840d38d423f0c06940c382ca11c406141c5854e21a4431881f1c6e0c7c3559055038a474a18fc2a70c3625346d0895c854f0a9c185c0b9116618a481b88e5061623b2186c253106d0c1605c88b2854f23fc24088da84db11cc46f41fd8c3619120f7c2610766408205cc30d120e23d413681ef008600fc84c8601054e01f403d807900fe02e40fe886b10c620c471b8f07060a0c7c30d8f2b0e4222b41d682571e150c7e0f783a511fd0c160fe88af128a3c9c795897484db07bc021803f2132345403e807b00f201fc05c81fd04da0c147838945119a1acc75a8f2b0d361c6c49a897508e62474733831e860b07bc68a88750e86390c461426d8c0e07bc68a807d00f601e403f80b903fa0e948028599060a21e443a87431c86233c465861b0d3209b43f7430586560c144678f2b11910cae4b48f2b12850c7e0f781fd0c3618844ac83a512ad0c360f782c98a4a1f02153c1ef03fa00fc02190990f821b9c28c85230a4a19fc7b3895f129e249c2158f4b0c3618844c0897b0b621a84281873b0db909c630d85fb20b907be153830d06560b2418f896f03de1aa41348271007a010444f83ab1a690cae1958271054e23b40fe88870b922352195c30d0d5219e41538269063e0eac1dc8f36861b07f4186827106420cac476851b1d1e2392195c31f120d0c8601f8043092a13f425f42a7863e0c3413881fd0e2a01f403f88ed114a3c9c39e85c706560cbc1908ecb0a363a3c153432f807e00f40218e211a9a36642228e2d0a92155c2ad8e2f097e370c29784950312223a195c07d00fe07f4186831f04e223b44528f270b8e1c5439e89070d22)) (q (ReplayFast.packedGroup 6 0x365c0cb8d4a8afb20642be48b1877e41d2398c8b10e62271c29989d4916327844f3852d13a5228645088b09183451446085310a5e2d3a460cb590a662dc217bc2f7233122fe0a0811a917b17ec879484b936e0b3e4d5852f13510b3616782cd011905de0bb884b117a34840cb8d70917b06140c08d0e8c5f18bc72248bba04e192245bc5f90bfe2832458ca83167506660cc88b11b0906660c6819891373fbc0e34895913636f444a8d8281a7034c6dc472983ee1a941d343e1805a0f820fbc1f7074d1a061de87290e561a047ca48b5831e062c68e48b3871a0e4450a48b18326363a0ccc1991b7122be0ba818b1b55212e425817702f6064468648ad8bb647ba005c0e1001522ae34f870e845f48ec70141ed9dfa059a0bbc17703d905ae117816b115637aa005c13d0015226e44d8d930312351a44cc899115a06440c68d10915b34dc0c48d86901317742f68458887310e440485a886ff41b417e837e91570a846e748a98586262a40dc2ed1ce91e5e349826c84f3079c27041e5850609e20bbc84b1aea05dc68b4183903607940c1919f1ae10d9e0a38366848f091c3cb48a79a3e06246b7422f845e05aa452c389072e2a9244ccdb1113235ea084c15902123fcc04d48a3877a0732450c5a70b3e2cda44fc6412152267220ac41507fd227632085bc913706340c88d1a86430bb41904899832e34a244ac1971a61207640e876890af215c509469d8c361a72449c3b71f5916a62d48030911f35746ff488786121dc2442c5fb20b2220e34d91cc910322048558b128c7b18f45024845812a2112440c5a713e921fe0298239011921ce0db8da68f2f013c3cb486f887a396a35fc6bd0d7d219e09d8262802b106400a485f953e2a5c42f8a9890bb17ec349885c802b03d400a4857858628f2429c8b50586229a428c6392309104602a8411011921262ef83f9108f0f442604845a2f60342063c13b029235b200ac015018d080e0268202907302540b348378d860bb41a0477182861dc408f47578eae20a67d890f0904700ec7a3481d8dd22cfa3dcc1d311ae033a0f8c14710a5049e11690b10f721eec3748e6103e2049a1bfc37f0061206e0f2818f10890a5e14b9158830705fc0c18d0e83cb34ac0f2400b8536002a407c22d04623712404c3dd0061200e303824d0dd610bc3158803107220344358d250cbe3d22401c6690cba41420cdcdbf033634ca3ffc6a90ae21b1c7fa47ed88723aa23f2c39f0e210c462b2815b82b603e418844f189e226923f1c6790d1a12e2007c1430612003a3e9c45318d600a484b47cf829223123e5c0ef009e057c18847c98dd63dda3e0c6a91ee11ede11e81ea8f6b058c1b98f1710751ec62ee870a8f5b1a7c292850320811e5e076808c8ef349140b9476d8c3629d20bec17d1a8a34640c08d2682fb05f46d681971aed05f60be81851b211d9e0288053067d1d7683381cf039203ac046475b80a608f404647598c3e187430c8a468eab06540c78d808e9f11ec23b808c8e9b17842ed804f00aa11ba398c52f0a622712396c569029d1c8669e8d8d031236da38fc6bb1e35053e1c6814e8e33178c2ed890a8e2f058c8e8460982c644aa00bc015002e05ca0a7c24f0c12053a381c6a905de0e7487c46ff87120592371c6bd06ae486a36fc8750a5e123c21788088da7147c923437da00e39dc1be46bf8d520d5c36f46b784a60ebc1b846918d1e12e41ea80048d0b1ce4830437d85da0d5c19042fd85fa05bc1be467b849a2122339c40b07b5199e2a183bf0be610f410c82f28cab3d64431465385ca0a4212fc21d04bd1946310861b14ad193643c88310f65191e71b91d28c7b2b741618a308c6b40dc35986b115f118be2a28eb68c07203440885ef9e220db2044c2ed2099002e112900f0ec6033c004800b01110afe1de8f7484c703748bd83ea84bf18dc7e783f501ae0efc15f826304be0bdc018813122e517661d78fae8b9308fc82645b58d7216d46a0436f8cda0dba2e2c5c50b9214b481b8af88b93404c57585c58a5648a21a2c1630a3e0d122e1c42b249a146c82d45c1846e45fa2d9c2170b6620a21fec3fd07be081a2d8c6ef24010f4e21b83d28b5f00bc2d4c4fb07a5112e2158f4a8073112c475888511e6147c01c45a586ba39e22c9c0f5091515fe20c848a889723dc482890108961cdc85988a28897411401a803b170223f446c85ff11e615fc41187ed110a112c475457f8bf215fa2c8c1df03c202321ebc85f1d7a3ad201cc03900760f5a2bfc0390076166c2bf458d8a4a0aba149c51f0e023a2c902401980320a4a2c0c01921d115e600c8f8085ef006417b457780323bba2b3c0191f1d11fe00c847e8a97006447d44e78032139a178c01905e1151e00c858c8a8b00647b1453d803230ca27fc0190cf510f600c843c8873006421c44fb80323b7a279c0191ce100c600c8030811b006404644318c5210c2278c51b135513be290851d161513a634c8cf28153006405444e18c7a18d410f44dd8032107c78944d7827a049a268c53f0a8513260b18e5e889317f4224436b8c3e0daa22ac0e31e650f3e36383ce889f1a4c75844318d6644a220dc69b24a50ece3499224823304e408c42ad87660ab2204c22321d901f635b807c87fb037c83943fb892210c21fbc61b24410fae06e920e87831aa47b943818d52) (ReplayFast.packedGroup 6 0x19b42cdc59f1db6132c2c344bf8bf60e44577829316110dbe3998e5485a712fc169836f17122e3c5608b850d3a0e445ba851f0bf609cc43588310c86166c5be44d98bf613621b7c2d3097e0dbc5a88b87157e2e0c71e8b730986058c21787f51716167c1f7887910ee21d4410881f1d8a18241fd85170a3a197c8bc86cf16f6052c1ec902e8feb2afc7838b73085e058c43c887510423b1430485170a32123432f86a10a0612e41ea902d16f50dbe42d82d3897e0b4c1b78bb116d62b4c5d187f187ce188c296842f0fe225621b7c2d3097e0dbc3fa49418a3e3b64495c74510da3ea23facb67175a0f9c3118b9f0a5a10bc76c87f18fe220321b7c36f156a2a7c5638ed9101a20ac9158acc86df0e441b7892b128217ec14987f5174125062fd8293173524ae2fd869d16c62da426cc6930b3e416437e436f872217ec49583910bf62d8c5ae856b0d6a123c28f81630f9209cc03c8a7710d6218c4158ee906de0eb480382051d7e2d82169c4d905a62d943138acf173a0f5e72b895885a712fc26c894115662a7c16983d692831a7426186b312c1136625f84d912822c8434986d3158a2d5c5cb83910c4e248c5c949418d3a25742fd86b30722242c4a0853321e6417434c8b9492831acc5ac892916a9136625f84d9153e18844a08ac5155e147c7c149418c42250443c887510563b1454b922b1db22b0a26cc4bf09b22bb41c88963160d136634e83910bf6010c48586b312ce14cc75a905d10ea197c34d874314720efc58284d914c5259e4858ae689b30f9c26c44bf897e2c0457f885b92ce2dbc55d8b4d0a3e0e4442d49678bf6259455b8ecd155525961c88ae515ea258e28f885a897f12fc595828b164a2bcc2fd892b85262c3225fc4bf12c62a9226ace33235e135449549638d662c8c578861b0a66258638d895f90ea3b145788959161512fe25f895d9542186c4a7c94110ea3b1454b8ed9153525066d08eb5155912fe25f894116422c1c4a6c6930da525061c885fb0c36242c573894d161112fe25f839112820eb41d7894f0ba7147c36986610ba5253e51b821d200d250628186a907221acc3b68ae71d6a21d43a187ef17260e444aa894104e51db6359851f02c614bc7bd44bf8d661db44a78a370a061a8435c84bf224e38cc90d802d07a2177c83149598a5a24b24abc5fd236925561c885fb1d4a010c43a87431471254e24781630a5a24bc4964951903e1a5c2fc85a723820a424a7c3910dfe010c2fd8a7c929b14cc879476d8d66147c0b1890b0a5e38e43b64949872e0e4452d47f5a3c61fd480144d98d6a401c26c902a928b0ef4361856705ea3b8c7228c1b09f514a629482ae8c5f0bd460d85670c5e1aa48c9436f86de45ba49fc48f0a5a24fc692487182c2464a336c6fd10c63ba40b1851f0a2614442eb866d10e1250e8be829922b1250628c892a91f70ebc47d493f8e8a40a249ec74510da3e6249dcd4b1a8a1c2469e493990ea3b1428b81611d6d24de8a78348926b0ed417a8567120e1af460d49338b4e3c12498c51f0d36491a3dace111b3a133470b45d382c61ed42e991d0925f0b9434b85d58de21752496c16322b524ae3638e33200a214412f84171e320fe247bc48f23c11b5e0fb88aa897f0efc35e90051c66087442886d71fb6097c47b868d0bbe12fa345c67d0d15248e35987ef0c0221ac434905d1056207c2ce8923246d24a62fd86930c36473482e886b10d220ac40f883c924f0ebc8e586b6907b167c41e892389961b3a25fc801097d1f2634d87c89217058c48549218ace18ba16bc26105ad2476349848f0b85060e6c78db902ea36aa0bbc1770e12060a225c51d08950b3606b82cc92330e7c88f47558eaa46ea166c63f059a3e12481c51f1dc91c8669f89031c29062e6dd870903161c8247dd1b10eab38fc35b4199833223ec70a418b8eaa34bc0c58d18922f36ac6dc88af02f6363c2568e14922b0a741508dd092271794791846e921f085c863490d89f6415a485c51f23a1211e90c88b9108d241e350905705ea15141c1488191022c449208b208d1719d434586890d21241620e875a920706446dc43cd879a425a480c0f501963d841a348ff9c4e367c2678e2291fb19fc25c419b8336063c0c98d4891f706646df818b1b2923e607a8fee91ef087419f48b38856147490948458c36395c28b46538de2194a1c3c61b23a10d7e7de838713f90d761af835c86170c2c4da8a15072629b21c7c38f116628041cc8aa4871f26844c5838f136916962d28f3884b30964018460d81be211221cc42f1e62477205cc0b9087112165508163160d116630685f304ce11642428e6291eb057c78048f384260cfa10dc21b00611ac60e68375038d143637686b10a1a3c1a1aec35d0119216e763844310c63ba471b885a91db2a841d78a3a91d70ce44b346c18d821c2a472c5fb0085237e2df91d71f49236e2af81cc91b317ec883827291af1a4c53f48d59ace0a6414e8d5491a7392c1f548d1879210141f641298f161e3437487c5219a04a2467c0df03a91a062a08680919b08e476048cb8dde466a111c2231f99224e3618892818f050406348c98446446213cc23704f1231e024903a800704fc00148c58c66489a153c623054d16ee30c85ba85a72a7c2cd8aca819b35ac6a682d301991ec633a87b0918737040c88d4a9033))))) (q (q (q (ReplayFast.packedGroup 6 0x2ccc0a78a1a87ef386c71581a71185094e2928b8104a62c9451d86a507ee11d61c2838d223e28421fbcaed15f6121425f42538a4a0fdc23a904504a6414c1c290450a4a2ca41ebcaf316022c342c38163085e2564157880d102217bc50b425387ee094c51b8a3307ae28d2129d053070a0fdc12983af0e3a20fc26386ab124e1bfc0b1850924ae282c2ff86488a130abc53144758a4a1a941d285150a122ca423a8a4b149e290c52a86af091e14b44a9886514560abc4fd44758a4a2b8c2c582af08e9162e579858796022c3453786af12a514561c2838d223e28145038a1313f20764506450987ee14245188a33084e28dc90a8a348a13094c1d78509098e249c0b1871d0f522b642fe91b523b22862284c3af04a6149415784c70d56249c37f816314e6255c53844c79182394c0b18b0888eb19ec50b43e384a60ebc7f143a58a4a1a9439b85031f0e1b5a1acc65d0a29095e5a28a2517521cb45d0401b80362a9412b901304ae006c1ac43718d7216dc48743598a7e0d6406b863f077e097c0e581e103be11dc2ad855f043217cc15d82f390fe0bca10cc0d70a7e47dc26882191172030435484bb1002073a10cc53f23ee3c6426841cb877e035c8a481cb043207321acc47110fa2cac57f8a3f16162b841d7851d0861006e12b901300350d163498afb15f20d148e6401b803611e412b41db8892076a03cc6ab0d662af200dc01b00f1097e363825e80f32a9c550861b00f22a6c28f8f67153901e64318e3700872a646d08a9a8037010c03c825706b22c9400d8b00868b21ac41581dc80370e4429f8b290d261abc8e6886b10c620ac774834508e20efc0ee8b9b1682147c0b1842b0035077630c859f22fa161c10283e303b90d16520825307221a4c8e6886b106220ac35785fb163e250c1a24359808601e41ac8b210d262bec3698b0686b3095c1ac847115ae2be457e85210b750d6630d83910d66242c58489291609010e12b807900862c041ac869316510d665868163059b123c2e1828a80871b1c12f8043059a2bea021c3910bf6010c1668a3484330304086866680f3095c10c80790d7a1a84281921b0dba0d6475740798d7a0e4412f807916022bec4728a3485a71af431b9185243616d423d853c80f31af412f8391059a2c945208b0d04a6147c247816306e209cc03c83ad10c63f9c77482e305ca47846458a6f15c61aa435f900708ea14243ad42cd87220b3451d8485160e23b439186b6859b0e442fd861b00860e9210cc25704321af41c88b0115f623a42fd861b008628d423883bf04be180456b8af515f2322c2b5814f059a282210cc21904ad0b3623b82cc84331af41c882d308e2097c2e58219161a2b8c28f848f127a478210cc3910ba61af412f83bf08e2035c1c8853f160e23c45828ad90bf6186c2908f9910d6218c4158e371e561804263902b200e04c410282190b160f8c43744c78ad60e9c53187c9091a131c3508503198a331c3474601877e14fc17c86670182158c89f425f90a2097a2ead007040a3afc58b434586e20d122e5c6b30d6a2c7a169c2d31476290430d83a5921628da1b8c3910a3e123c0b1807906e10d16583895516190b4e1c882d300860ebc300876d16050b4e1298391164a2c342fd851f091e058c380807910c63ba4430828b88e22b8a12bc2d300820b4c1a285cb0baa2e3c5b58ba315a614b449688111e22202c406882b02c6123c1df828b074a2ecc357892f15260bb412b8a27049e0dcc33086af0a5a24b4405881f101a20ac89a8bb1247e2eaa12bc25705a20adc81082051d2e2ec21d2c73b074a1b8c5d88a930d6a194c5d545d5954a2c2c57f84c315e2417c49645cb8b961d5454d8a990a3e3a3c551851f0e760e943718a9f0c423e0c29786b312921d1a2e5c6690baa172a334cb0d0bab17541c8866912c62b92334c1630a3e0e4441d874510da13a44b18ae88bab175457a45d98d7a486a2eacae7072213263cb8eb4868b0d145528345165613242618aff0d662bc44ac874510f6176451f44c989862dcc52986b312be17621a2c4c9068a17545638ac1156a2b4414589408bab2a6c28f85d515563b243008ab88bab147c5178e8f1f062ac21a2c3450f8e172e2e58b008a2b19a4331866b0baa14522e5c51f07222bcc2e592048f8f2c341a2c3910f8e258c3fa8b4f148a1a4c12983af06891fd628f83910d6614bc7478e5114911f1e1c88ae70f8e2934021860116d91f1e51b83910a661acc2ec879790ea1d0c32fc7ef1605132616984c90cbe1d565638ac1156a147c76c874510da0a2c2748acc8cbf132454c84c9145e253a264c4c916022bcc1c88b0d0a3e25642e5c74510da13a458b44c98e76140c7c3848112ca197c29986b307221b3c1c884c9075e28dc5148eba8993109c29086050a660e442e587c70992094c51b46cf95b23944518465f87221acc5738fd91465136635591b0897f0ebc3aa42d385a612fc552854115fe48a45858b1d0fe22bc225fc2d3097e2a641b784d923f6395226cc541072248a457c861915f2136457e44bf85a612fc1b78aa10bf62a6c5518797152d12fe169836f097e2c84576865f160d1a7620983fe8cbf0e4428f892b12b112fe2a084bf22ca48a432f83910d264734435882b0bf60a4c336d1e31609197e3ac83910d264734435882b0d5e17ec5738aeb0a3e) (q (ReplayFast.packedGroup 6 0x96c5958aff15e2130c2478eb5085e24e20e5c0fd0a3e072c1cb8a5f14de298476386d28397072c07e420787aa40b20e5c51f03962bcc537893f1601072e4b18a5f12622b9207ec0fd1616053e1cb8a6281fb2c2c5738b0d0f2e3ad457a40c18d42243203cc6390575010e02190130037030400d80fd00f203040a78a9880f32b1c03c8a030a4a41c455480b30a3a032c6a441638a5e38020a7c0fd0036010c060807905d62a5450080b30a7e149454d852f0a3a093a07ec0c115320304553801b0e720304021847115422a6c4598a9480f32a643098e9104322a6c39c8aa7091e14bc03c8525055e1bbc5508aa323a621e443b882107ad0306021901300362e040608b010182006c02180fd039642cc1758b25142e053c57140fd8036010c0e580c101fa2c9450b828b029f17fc47b851d085602cc74640fd83961cdc247816316521abc2928dc9055e0e14537892f11ee0a2a060c01b1702006c02181cb040e03f413b82eb0182053a175d1fd07461c42127c0cb1a89030613b80fd0396058c29f852f1b5e44e406086ab0a4a3a44860824f1c560fdc2f083850a3a206446183ad0d9e0c4c0d18f9b0a8509de85980fd839603f413b8471029f058c57d8ad71412186c28e842b029e0e341ac427781fa11c429286a5039614bc0b1853f04ee2b7423a8a110a3a02cc6d69139127509de29786ab0a7e186c38b851d140a0e3413b86ce849f149435281cb0a5e1aac0b1853f07460d7c3898e131b5223ec2f0851d018228c412f84d081fb072c07e86ab0396058c2928dc9070a23ec29f8277146903f6238852f091e1aac0b185251b920abc1c28e5101fa29a41758adc81fb14bc24781630c36474c38b88750a3a3b1451880fd0a2d081e00d80430396093c00d80430396081c39b824f9642186c2388afd0e2e147456f41cb83962e0458342198c263da20fbc2c31469072e57a853f0a4a072c8388e910c26032c0fb85e10c8214fc8fb841308f6035c2f185e111620efc46f82f283ef190492b82d91bfa380469d81850322369c6da81a7034606946cd84cd11b637da0e5c5250e6e11c40fb82af16121abc586861b16121bc429f8ad9141617f4127836d146e097c1df8b05039615ac0ee8561104e495410c436d871a19ea0fbc73703ee2c34332853f06da09de12f827686db298c37f8a3684ef158c0e541f783ee2c245868a630d6a15ac37882e50d2e19bc3a9850d1056215441e41f783ee1abc5868a630dfe2c1412f8a3683ef2e8453f8b990d661bfc12f8a508087006c1b681f700362e04550801b03ee2a5c54d83a506e6010c55381f7153207dc03c85310c3a1c6c43b881f0fee21e4415801b0a4a123c1c48aa280872a9c30e8079008621e443b887510421ebc54c8ec50a62414c1c2842f0dde18742478f4b0a2e061455183a1140228b42ff82c3049a09da1d0d05307420f5e52c895115390e268f184d5153d0dce217861d15322a9c7a5851d1529081e2818f87040d07de00d81f706db1cbc72a43198c161ce438542e9877e45d212bc56b0a19094e34f86d683ef006c12986f30a4a2e040fb825716ce2e2418c82af14460ba45d68623173e10bc4ac87450b2a2e9a18ccb8104ae2e245b38a8f040e0e2459086af12a62e7a12bcb810a4a095c157837320e21ec418c8b210d562bb4583853106da488a1b9cb810e6e2c843558aed160e488c43a8afb1d8a25621b6c62710f221d4762836d125a182428e8b3086db2cd450f8b930ad2457a175c92f11ed095e5c0820716421aac29286a508ea2bb457d8b0712a629a2103c5250d4a1cdc36b41f78036081c03781f70632149415791f915e60bac12b43199702149435286f30e6e411418c88aa85d718741eb42578c3a2e845c68a2502c610bc301895883ef149435281f704a6149439b82eb074627fc8298af30c3a161c12b42eb9b920e145808af3161a2564406882b05d61abc8f18953079e2a2a175c7f1079e2eba103c01b090a094c17590c10a4a1ec483882af17021a9437982070633140c81e835b097a0c4c18c84a70dca1ae491a857e85d7149415786f30e6e081e1038ae515ea058c21785310c362bf450491d310f221d43e1836c840f081c2998eb510f221d44158ec5125a2c248f18b0505d338cc89383d10ffd081e359861b052a2b9c0b1848f0a5e17446d0885510f221dc43a882b0fee3b143e1851707f623744708aef140e175c219838d06e6198417482eb09aa004c575879f0b3e45e45108f29040d121600d85250d4a12140fbc1f72181121600d82530c36149439b85090a56131c1d18e3520a612fc2428af515ca1c6c0b1842f10f221d43e1836d1411131e35284c715ca2bf43558af523a6058c217858a898f37241c2861b0d66131c38d887910ea20ac762892d0a2a2c22284c01b0e6e094c2928509074638d4829835f097e2b9457a85311c26147456b44bf8c3612fc2998eb510f221d441588311d8a24b458491e30bee178c8c88b04897f186c5738163097d1426352850915ca2bf43558af502c610bc29892230b1721e443b88751042207c7628517091a47ac57b45099b920e1426385331d6a21e443a882b1d8a24b42848515a3c60f3c58245098a663ad443a8ec5125a2c22263c61b15ce058c247852f1b4221d476287c30a2e297c2eb8f6e897f2b9c8e8851d15a9121633186ab16e2) (ReplayFast.packedGroup 6 0x28d20a7c3990a3e3ee44318e370c52368457e8afb089e2bda087c53f15ea28dc5838b0911e21acc31482c3125221745828599021d04c65098a0b129a2822063c04300fa00640608479018d043e3638ee30ace0ed435486f7043604c41aa810e822f098475082890c7e084c1b080d58b7e1d3a063c53f076a3d941da8b01164a285c5948b0d0bf60e64357851f0e0221ac41580c714820ab40ee8b1e818f113c58b40c1876a159c17786a90a7e1bdc35e8c8b20ae401c1ab8c1b021e045c39d80c104da18d406a9007040a1af41778c1b1eca1944063851f029e0e647dc874710d614bc4158afb15f23afc57b414f941247440b08906818f28dc5838a0b0432031c435865e818f1ebc8ec80c6822f1afc11e874e81ab035c33382e907a221ba060c3b51eca09b45808b25142e2c7c58685cb0bf60e6428f870110d620ac2ea40b18586187c2ff86970d5e412432288431082459c3d5830101a9006600c807d016211e459140b1808601f400c8b2b15fe0ed417a919302c22c2c1c3851d007311c45704019803201f401c8479008601f4058851f05d60a4c0e5844310d621a443183b505ea20ac418881f1c6e464c0b78ee3076a14fc57d8afd11d217ec83b86ab01820d2c08b8af922fa456414c83451469045e17a83b50d8e41bc1a0812f042e1d3a060c8e90da245e42cc821b15f102c623c83b505ea464c57a8a63160e053c30d86b302de3b8c58488f112522c1410d8599110900e603e8479164a29bc00c8b0d0a3e093c434886b10421bac5948b010d5e123c4a88b16803301f423c80c10032067403e82eb00860ed42b382f5232605840584019818207940ce807d0086045c00c803914f1006629f86f70031045e57a841b10d620c430d85fb008601f401c8ea105821922060c1e500de01f429f80430dee11e408b807d018209dc23c8b0d03b629bc021825b1d6e0584580869b0599079603e80c105a5076e1d582d90b7237a2060c29700fa116c02180c10e7a07940ed8207076a0bd431a84732326058428f82730a3e1a6c7bc86d310d6218c4718afd146a2be44738ad7105638dc31284d90ad618142e185b10922124c12a8251053e004c2c491970fc2168c1f4427394d63a3c5304207829e0794139820715e909ce34d8a62840f28dc5828b090c4a248c58141e5877244ec71d41db808601f4060873d08e62c345948b0115c61a4c24783b505ea21c42e140c1852e01f429f80430dee1cec06080198032045e13080b707723a8431f836105ea3cdc1d581e50876199a060c73b00fa010c0608117033b2c1c57d893114d1045e39d8a8f17121a6c5cf848f076a1af431781610b8611c45a140c1852e01f402183b50ace0bd48c9816104e600e457a80b18d7a298420d88631dd21a84722848d22aa11c456b4039808601f4175814f0dee1af42b383b505ea322c865919314c628dc582869b083621ac41080390a32140c25d8207160500e620d88690c6a1a6c7ab83b5160a23bc35e82f518363b8c2b386cb00721bac22d80c10a061a840f18e45091a459c17380b1018f11c456c40b1883621ac41588630bf61bac06380b1085a095487e40c788520f9487e829f232d02c620d886b10621fac0b0873f00261e2c3b080b10892076c06881170292031c0d98d4e8163106c436878710d620ac30d819f033a02c408b88d905320b1442c85a10e8109ce17a919302c22c3458082770a3e09cc4318ee9091e455414542eb8da61a6c34c8a64852f010c03e826d08f21cf2149c6930d3629ea13bc39714dd09b631b86b9230a0ed417a8c8b06e21d3a098c6c71dc6463c863821b07e2085c0b781310eb9086e363918f218e0fd410d40fd9e32100203ec0fd1caa09b407e804316162bfc39a807d164e2c8c2a083bd1ea6123c5788b1d085e14b48f188271d8a45dc28b426d81fa15048b280fd00860ef413b826d1eca39542a083bd1ea601f414b87350a3e15041de8f5300fa0a4c5088aed147614b440142938a3e1d64149869305d64752149c5fb15de284c1cc829284db03f472a804301fa09dc2a083bd1ea601f41368297a3f6147c57e8ae50d26475443588310bf628d457c83b3052e232a136c7350a3e09b41ac8ed90e8a21b47bc8a6886b31cd4576426d8a3e15041de8f530bf61d6413686930df60bae435886310563ba4357848f22ae0584288859b0b8909b62fd807d05d609b4179c69b14d50bae03e8aee84ef2bd413b8e550e6a2c1c1de8f6504322b9c2a08f530c3a495c175885d0b4e167c5c842eb877a3d9439a82d90a823d4c03e8b9907ce0ef47a98b990b7a2e5434e89111be509de5738e550a820ef47a9807d0e6a053c58385fb04ee21ac37e841b11ad09de415866d1611093e7bc8a8f15221a4c8ea41cb872e298207ec04301fa072c1278b2b09861bbc1778aff15e2123c75a842f10f221d4762851702c245747d18a15147e48bc58a424f8396093c28f8af316023b643a2886d1ece2c5a127c1cb008603f428f827705d6281c5728399049d0bae28f842f12c6189c1cc8f4b141109de28f8f6522ba0eb41dc816104ee14c44818ee684ef2b942188a3283972c2c58681cb15ce2bd426482198732282a0e5c0fd0ff2010a07ec04301fa08640e58b2b09860eac57f8af1091e3ad421788751d8a3bd428b424f9f72123c359852f0ca9086602181cb01fa))) (q (q (ReplayFast.packedGroup 6 0x80c61285710b7a015c2ae8479013212dc93182430442179424086db043619f42a6872500de1a2410980050ae619d427e8501049e111400084c30a421cc2000c001042600146768c7d19662f6c20281f10c76326a127c001000a33c41b38cb68437015c2ae821a8497080c2b888a11672244459e423d8a162e4210dc2131a05015e10980568433014c2ba8fc1040d085e8ca8348842715642f282130aae11e42a491030cfa1c9403780d51a0d084e2ac82030ae222048e34207800a0f542b8830f11d5080e281867d0cea080c370855900ad080e10181570d06084c103867d0ae219d436e8f250b3209247a08479091212042a580990066225c7ef8891111a222c35a8b4b07ce109c15342138ab21a2a103c5030d061a2c103867d0bca15c433a85591da21b743708f250a4a3d0423c91030031081e281854900ad080e00283d50d121b9a0fec53b008507e673e8089067e1b1c8d641ef8b0a251a0f4c07700ea3a8a0f2c4fb0979066e49b83428307066c390417fa0e207920bcc18302fe05e46c241e58d4a3d320efc37f02e200c20eed0d11135076e1148202839708b411a8dcc832b0a041bd40d3a212034a0bfc8af02fe3692069c0d3116a34cc0ca8d8482f305e46bc41a19b1636d40c68dfc833f11c4868419d91aa37bc6e982a11abd062e36c88f482fb07a48ce41778b1e15ea0b1c4950d2212e48f384ea829f200438f41318dee469208bc85716410456338867709d9000e0248002821f1e8c3e640fd8d9a3e7a063c6c9018d008681b80208193445c46681ea81873ef406140c7826a3f1c74f40b3914a02ca061c35f14b100e68369210804b1a0402140218042010c01c85410e5e0ef439585db20610086012803900424302060c41501f902de92b8b06816729641c88a6c816317e42be407d891e2112010c039170200e401280b70042010c8a980b101aa0e141b190711d22178c2fb80c1018649740638627076a3b8c75b80c902c2043c40688110e8a1e2443d807d022a1474059411595ba474c56f40b382c21bb405981171a862f5c6a281a1033e29a467381b70226050408a8285114d045e4328eb3091e1fa43238afc818f2bb457288b315a9030e5738a63160e2c2490f8b0319b2189c34b857c818300e402190710f621eb41ad9250816f149401c40b195e62c0450b8b0d0a5a123c838886515c5009601c8043004a030203cd1d302c62c22012c0390e6e010c01080c300f207840ef8561004a0dd41bb81a31cde1c2406340258e12454c0128ee321bd00962aa81df03c203540be88010246009405b80d9076a073a03cc0c3008600e401087090e6e1ce48a980b102c20dd41bb837902ee0354098814f033a062c235910f00f218d408b418b8e1222640c58f03036e23cc8b682e1010a220444a419d8072035439c873705b2226487b899b039636246fc818d1b65058e8e791d315f9053e30d83751002028483786350e3621e445b8881106207f2098c0210072010c06180d50e7202c40b081770c360de41ba87090e0a1cdc8a982c102c607bc31a871b10f221dc410882b103e04c40ce814f08d6045a098caef16122c6c57e842f2071035609880d482c7030c01080390e72010c058816102ee186c38487050e6e454c92b885702621aac38d887910ee2084415881f033a45340b141cb8a9e06dc8068342833b0ddc1ba8801014241bc1a1833f0cfe08148f5917d161d058e39c816102c605de57d8b0715da1b7c75a4163a4ae04c40a7c551031504c6298852f15c9045e03c82bb056a185c102871b110221e4410882b10b2299c5078b19163624cc587410fa4ba144c28b851d091e2b5a058c0430072454c37b83b50ace3adc2f589010161031e80680c68187010c01c802122a61ce439b80c28163154405840c3870a2bcc5378b01161a285c5928b29085e123c29680c302c2145c406882112662c5a061ca17164a1bbc30e842f14de3ed475b85b90496030c58b40d5a3be2b9a010c039008600841da80cb8a4a43ea010c043004200e2063c349068627ac27940c19d2a178c2928e3481630724400817680432e04010853f016211c41da8ee30192045c09840b1873e4302010c0210a7e1ce439b915308e20ed477180c9022e0b6408781cb018e194403e819d0dde030452e8ad715b62b7c1c9848f0b3e02c2010cb8101aa09b429f802108e2032c12f8131829e043c16c80c70c520674314807d02620b0c0b18ad6829f0b645838a0b15b2495c8dc40218c6e15c437b839f04b6184c7ce8fb70fca17d4338816f02e2406c0108e830876053a06ac6370a7e1ce41da82f504be1b1c60d91a101aa11c4065810f0396031c314807d033a093431486ef0d8e15c437b80c10bfe0b0c52e8ad7072614bc6d08ca31bce21d441a87050e0e109472285450be9031e3778a6f15c6285c59285b90726031a0e5ca63160e282c56c83930cf5067657d844b15b9053e01890c70b2e07e489b40c185861bbc0598bc71a720304297839314c104c630f807d058646e2087ca41147628d451b88b3146101f650b8a090896281201cc019202601f200cc07d003211e401c40d585b20a2410980d480732cac57f8b0b1646186c2258038818f02cc5e380c1816610ac1b54019803201f402180c708f203041da8f65022e0ed47b281310732043c28f8fb910c638dc0a78a3b239e) (ReplayFast.packedGroup 6 0x6946af877509ee1174008828f0ff507b62a98e010abe37dc6fa8407099a02b46d341d19b6a07b42a6822f1bee37c429d81d0845f07b46da81930a9a37dc205822f1abe037c04b88071b4d08be0f6854d1bee36d465481bb08d2369c00680ad1a76131426780e91bea4484209863908da4344142846a83db36d42b280971b4e040c6da81931bfa1534700850b045e34ec22a809303d908be2a68125195208bc23881c9038e03a415882b3050108be6da81931b4e201c6da80df21a2357a0e9c78b03ad074604b8da7037237d420384cf0159046604b8da6801b37f40a4819301c607543c6800d1be21dac3c586e9222a024c6c581191b36040c86d8fff098a37d40dcc4630bbd04660a481d50f161d7c65481c31bde07046af90c51ba60cf419b82a6801b102c0064097850e15340c98097050e32a408c8d8b0966209425184b1063a0a2c0e881cd0f9608bc4d641198326025c700811903a60c746cd41198282044c143841f012e06e40c986a905da0c746cd84f90232134c3b58df50f1a233c6af846710910bb63548ca9098a13e46cd84db09be0bb4139428783a215941438d9b1bee05240dc8097032606ec6af80df03aa1e343c8876b0232362c08381570142209479c91ed1b8a22244da8fab0a8214fc70189b7049208f423f89a4863b0cb419881b3063a37ba0dcc2ff012e064c0dc8def03a6366c19881b3063b374c6af82b5057b0a844c7428783a206dc2b241d3812e13940e941b9812e0bfc2728d8b03260cb46cd882905fe025c1968d9b09ca06e20e9cd8b03262a120dccb3f1b15025e04b8de5028e064c0e881b9036a06f46af8d9b1c02037c467878b0aca13f41e182bd0217116c39840979bca064c0e88287012e06dc0d98e011abe037c2b28153111204d472a922d0e6208843a7409783260a1c4cb8de5028e366c7d98d8b1cfa0cfc81586c706ae0c746e290b1012e1ef4134878f03a6042c06d90f71a750d5e6f4808923da08dc2e09151071e23142de88811c050a1e0c982ff050e37a485f830b136a44b41a8c38b13410a1e17f8193050e362c1a881b71c0204d4808884a86a3064c5428d9a850f064c83488011bee366c39490371caa0cfc83789a9109626dc10289af099e49620c9c1d1034237f40bd8da7032637a40508de500420c7440782ff032234ec1438d5f01be37940a38ef6850f0a1c23580210366371413482ff012e366a1a4c0df0382357a1a3c021132d0d1619484ec86871af439d921a867326d41c58996804b009400d432f853a014a193c1310ac90c3e0288e4e859b1bdc166401b80360062186c5690b4e20ca180c6f305990bde1c78cdc85d700842a081fd0d0a092a174ceab03863d7213bc3df07d5097e12f86a50a4a15743878277073a008213bc25f09fa010a12fc5250d4a157438585db0e4e097a136c42f00f907be0f789e10d5e27da12fcb810a0613f427a825e84c30ed487d425f936226cc4db884b1f8626b200dc0210e06006a12ec021131d096681b804284a31ab4494421b84ba096210cc13f01fe3fda109c60f04ed081e1d78a368263149409840d381a605e2098c5591caa04c2051c0a30b9d04c681b8131003226aa101c25f135d04c60fb89b503ee156428c82030912121c23c8481206e26dc09882610431080e81b81f70ab2146429189b7040609b410d420384a21cc410141318e62081c76582128003000409842e780023cd2170c001065d0426000810885a700043f642cd80020c3204fc001013d0b160008ff08137000404d42c38002433a160c0011c910aee00085788157000405542ad80023bc2153c001094d0a960008380853f0004230429780020a92149c00121950a2e00083268513000427142858002402a140c001068d09de0008e7284e70004347426d88ee11ec130c53d0bb1095638d8f070d662762128c5fb0c0a26fa10dc21b1369080e76482031399093e2a09034849714ec00c423d93563b2c4d3421b936626ac74789a8840f081c4de42199382279476589ce8427271c4e28e6b1371077e83681de840f270c74789ba84073b2403789b883ef40dc00c41f183ee28220f7c6ab234d07a60009056824f0ebc4d0407d8a5e01f2090c62907c5026612d8458812f04ec09340238052008a037c51b1d4e3a4c32d842b0cca46cc2874057899a231a029c0df0f71008e01185ae803f105c1a8400f8ece0bda002c22d001d000600f8213040600141ea800100a601540f480570aba025c037843f101231a4090824f190a081a037c00100ae15340f780990aba0014037844517be000402b855d040607a42ee85e500e201542f6804f0a9a11bc03b848b043219620f7c5e500aa17b4027846f0d1219f4927820303d201446188bf919de1a1c68240998d1219f4927820303d201540298051042615c46808c9319d6333c0f7406f840615c4492891f0b3a246a000c2130d0600043d8855d0d15000602b855d18d2000410d85e500ae15742a6841f0bba07c424484790cb2026427e85050f2a21fc2f2867d0e4a01bc00283d50ae2341c19c830f17c22e420f8c5710ae607c4238910103e2120c00283d50426202421f855d0a9a107c2b880970a0a18ec23f8221049e32142798d070672313c187823c83e315742a685ed083e001427e81f1088a2f7c2c990d1122507c6101824b2391000602b855d18d2)) (q (ReplayFast.packedGroup 6 0xf7c8624143826e2ed4198833d1956050c1708c0c83b3082c643419f8d76125413a82a51001049609289b08243093c1db80731c8102c609089b7016208f44da412186de15044d380b1024210fc4da89b309e216ea090c1211e8626ba090c9a1050a26cc0ec89ac816302c40cf872f218102c611789b3033e08bc4d3852504a61bb4352911f084e18742fe89ad0242262c34a85a7061a09ac0584253849643020cfc6a50a4a05b61c2822f134e109c4d98121033e094c397816d0d8226bc18289a884a70e142a08120833f269c1178385024226ac295852d13521cbc3604121936e048429889aa824326cc4db86ab084e17f41f7819f10f2048441887b30b32167c80289ae824304944c7891902422682117c5250c8210fc8fa869f0a061cdc21f82070d3e1c3c1178f8704a508be1ce8e6f045d0a168b2898e84af274474b89f284971cbc4db4197832e43c20e8c2fd03a108be5c082191dc20ed417d839d00421a944a289b684333b847da822f043200841cf81250d4a0b0449a81a10d8e262c2ff89ab135226cc4d791cf1d5a4562117c219043700844d84219873a3b82103c4bd06b612ea0fbc48f0a5e095a093c1f70a76049a0fbc1270a56149c2c69045043600840f7861b0e3621dc90482070c361c6c0fb89ac840f267c4f289ed13ba268c2478652824f414c2c681270d923cec4008eea824f0e7c1c2858d208a10fc10d861b040e008439881ef0e3621e4418822f131e049c10c422f879e227c3d985f91359086e4db85290041081e2388206843321d43e189a10882265a106c021136d081e103858d14b9081e17f8021134907de2d385f90c9907b60ad926083cb04ec2f8812a802f005c19341df802e086a098c0170261074600b81de82b7005c0ad41c9802e07920e3c0170b2106fe00b85a4837b005c1ae40b9802e02e20d0c0171241066600b85a88327005c169418f802e1d3a0c3c0170595060600b84dc81a7005c2f340a9802e02a2065c017057502ee00b847e811b005c2a54077802e0bc203ac0170a8d01ce00b854480e3005c77f4055802e13fa028c0170879010600b84fa8063005c0184025811a005e0128017032601cc020818f0aae0c3a020c0250326005c020807100aa014403b854d0a720cac723848a80e700942a9855f061d009600b8025111200840658042802f034c0128041111201cc038805500a201d403b802103024524833855f0ac613ac00b80191eca02ec16d88530019034e44480d30303150412540d3808222244c1802500aa01448a4855f0ab6158c275895b1296147c0c3404f81a60662012c04f004a0104444807300e201d403b8021037a1aa400b81bf06ea068424591230301068644480210d520154028874d038e15642ab870d0341071e444874d00421aa43898180809f069c012c88900aa014402785530abe156c2b184eb0049013e1da8889009e01440fe81c6834313ac00c418183020062020c04103421be40fb8888837f01cc038804f00a201d403b88a3002d06865c08908833f186c45d41938aba1544187418f84be159205dc3bb0175061e02a805111fd02ee05d87190559060627e830e82db1cbc7ae41698ef20722092c8a9131d02ce05989b501660d440924163869e09ca092c0b3132d04762758115092a47a47a74119885601f2078c2891dad035618a82a6812f05ec86d404d8ce223f201ac13b1fa90076026803b080a3bea00dc11b023a0bfc010400d803a366c01a800d012e03546fb8149029636d46f2832d1bde049419881ab1caa374c6af82b500360af206ac00d0abe36d40a38de5003a366c0a08d8b19520b0a04bc01d1b3600d40d180971b69003601a80f11b6a046401a80f11b6a064c00e8d9b001a37dc6fe854d1c02142c0b1860d1abe06fc6f780d501ae05b40ea878b0f02204c0b482070a6d05b66da80e3033e34ea0b1c45b01ab00746cd8135001a37dc2a69011006a37f40068df70a9a380428580d5161903c6006855f1bed003601a801d1b3600340d180f11c020494808801b1095049600e81351b3503c600e8d9b035e00366da8035032600746cd84f50aca0d240ea878f0f7a03c46c5814d036e070c0e08da71bde357c00681fb1a760a8407a8dd3066237948898e03022710843ad40f189ea00d400e8d9b022603c46da856503420d24740810110e503c60928e01006a37f400e8d9b0346369c0c091150202142c3b48781035603c2092c01d035e366a078c8391abd015e02180191f12008201ac01d1b360144098401d824a00d46da81d10a92155c02b8131009e00741878fc51a76010c0c786b11bd1015e01a81d10aae37dc2a48e01099a04c41878890806b154c2af855b1c0237dc6fe813f099a00d46f8840b008a369c3ba801107b210fc22280f11a7500d62a98e010abe37dc266855b1bfa00d46c5908f1b4e08bc69d8197043100d60f683cb0aa6049401a820d21ca1b1477540358aa638042af8df7099a04fc2ad8dfd024a32a46af80351b4e040c285809500fe1e143bb877f030e00843c187d11bd21aa40b6853506260d8c22d8163008500d60f680f902aa104411083cb00aa156c2af8df70aa638046548107240e08bc69d803501ba015c2078e0306221144736890508ca02ac01882f103d641341bc8172845f114c07841ed8aa638042af8df7099a04fc6fa840703da) (ReplayFast.packedGroup 6 0x3bc01a879d1099002e0ac8075193a108c0028c27003e034c3ad8cab0016321a00fc56f0ad603d45e6801f190e0a6c13b8208803f03d45e68005184e01642c7801f08fa021436a8cd6803f163c8828415005e13140bb829511a604aa007c7db0faa1e943af801f080601ac205840d080a330c6688cbd001e32740138c0d006a03bc07a8bf1179a0fac86c82950536116c6439105005e05da01ac56f0ad605643ad81d8801f007c2068cd10816330c0078c590fba1dcc0028c2700b201d40ac8c0d000e3fe200fc00f18b21f5437487db0f320014613801f01b6012c01a401f80ca303401d87dd003e330c0028c27009201645da806d00d232741188225045632ac6438c73069e0ccc0844069800a309c02480590fba00ec0368221003e330c0328c0d02b2060201ac035187d01963ea80278dd2001459f8c26803f003c62c87dd0ee60014613801f181a03fc00388be803f15ac0028c270faa1f7c0318cbd00761f740078c59003e30fc374875f0fb620543cc804900b2009c0408157195601a4668804b00da08b4113823118e6321c64e81e702ee0a541548bf109ae00240674063899e2342025c56f0ad2019407380e3193a2f3487b827f04d207cc63940278faa007c61f87d70ffa0f540138bcd0262027427a8005184e01643f190ff0082044427b8265099a06546664027801e31643eb878d00b2009c019c1311991009e071819103a9007e3748005184e01647ea400f8fb61e9400780158ad6102c20684051986334465e815d01f2044c7368c87044631ca007c00f00c6330a007c00f199a155466b400f8fae1ff40028c2700b2133427b4007831205d40c68bcd187e4424664400580b20014643800f02a20cb465c801f1976009c6068007044208a41128cd1193a01c407b80ed01e631645f88bcd03120a841314007801e001c120856f0ad60014643820b0f3a1e2c0138c0d003e32ec20c84e70066316407a925f1799001e2b7856b000a321c105879f1cc2007c65d800f02a2001c661856918e62324134804b081e334403a8249193a00541378bcc809715bc2b58005190e082c3cf8e610ad231cc464800f0652009c19287a7105e1e946068037003e32ec0a8804b00b21d2c06d818719a216b42d586cb058e465464e4027803e32ec007833506522ed4153401f801e0cb465c8151000a321c0038cc30ade15b42b585690816007c114822519a232741ed87db0faa1e943ef820f05422fc41238417197a0fb426581c11999003e6558005190e089c2b7856b04161e7c3b5800719861e9c417806919a20224606881b1cc20354639909b005e009c02c8569004227a408d800f020204f206ac56f0ad20c240fa4089800e330c655856f0ad60014643822704161e9c417806919a22ed4082814d003e32ec091841d0112035412186bd2149007e2b7856b000a321c105879f0fae001c661856d0ad219ca002c00719862ed42b6856b0ad20cc419b833d195600141538cbb08160f6c3ed87d50fae20543ef878d00d23344075834f04e61254252801f199232f41f684cb199a06bc0db81c118b230fc5f880df063d03ae1988005029a04140448122800b0cc465580071986303440d80050f7620b40348cd123e20d3463940698ad615a43668235081e16b2002cc0d195615a43b58e61000a3a0c63940638ac2335a02ec2390301001e02e8c0d176a15bc2b5855f18b2001c25784a909420b146648cab1036063408f8771061231cc034820b00c6321c8f88cd080d306343ce81d2800f32ec0758cbb000e01a42af8c5900ba30342b7856b1956047c09686710cf212ac664818d026e321c1a0820b0f3e1dac80b813d836a30fa09bce83110e31ca096ccbb000e01742ab84c0823f2ed4113822d190e31cc19b833d02c5001e0a980eb1956001c110823103023272003c4db01d601a4010849f092e19fc34686770abe316402e8c0d006e054c02c856d0ad2047c1ed87d70fba1dcc80b88bf187e001c0d9874901be2fc208fc56f081a10146688cbd00ea211c8728c9d0b1e2fc4643924b05360ff461f40eb80d200842af8c5900ba30342b7856d0ad615a419683311972321c075820b0f3e1e843b587d70ec6405c45f83db187e002403381b3218a2fc2075c225193a062c66b40698abe316402e8c0d00b22ed42b7856d0ad615a417f86a910360cc41628c87093e33240c6811f0ed21dbc3ce87d9041601ac1ed4063976a15bc2b584af09420b1465582350416321c19b833d04e50176031805d1956054c5da822700d1018e4008153176a15bc2b580630f3a082c034cc87067a0b82031c05d05fe32ac02c8ce280bb2ed41614059976a016462c81410292051c09d8c0d198632ac1618c2680b301a42b7856b0ad201646618145027e052c6068c2719560cc4643820b0f3e398440082ff063606aa02cc143184e04f46558139181a04dc5da8059190e0ccc1704059827a32ac02e805900d204dc2b7856d0ad615a4105879f0f421e9473087630efa018c5f880eb036206946668c3f0206004c096808f0126134c5e68cbd21be16041348241119231ca031ce61027a32ac09c8c0d00d215bc2b48063012a024461f8bcd240e39a417f81ab83ea31ca031c06300ba01642b7856d218a004c65c8103034e30fa0a1c06300d215bc2b581a3035a06ac61f8cb917e202540a18c870416)))) (q (q (ReplayFast.packedGroup 6 0x4ca007c15905c1002621b9032800f0be4015810d0335001640b8950800700140048d9d000620746c74005801236740018d8f01fe04e400d40038006001c6d58553000a00242af87b5034e26a402182bf00ad001e0048d9d0206000c003855f000600246ce8e1100fe154c3da4007800e38442af8002800f1ddc3c1800f1ac2001c706840b000600246ce85530021001e0048d9d0206000c0038d3f0126004c70a818502ce142c2a98e168027156c001400f801236740818095001e016c06e80e11a7e37a400987d31c19004e001815500ea38643be87bf0eee00246ce80131baa0054707841300aa444c70240158b0a0052009c00301f205540048d9d0092337443f82390826383c1e480150026160c0f1821f05560a8c140809e801f02540048d9d027e1dec3b287770206000c07c8155009241cc14a800f1bd201d470c8fab1b8e08fc012841908263834707803b079200540ed80130b0637540f1821e801f00246ce813f0eca000c07c81550092430c6ea81131c32103c119907b008e38343e98d3e800b000c00284fd001e481c354855b1e9d003e0028e0d09fa384420580091b3a36ac0078011808a385a007c0051c1a13f4708840b001d00162588009000a13ac25a811d08e2029a007c4c5000600246ce80ad035236aa002c5530007001409880111a7e060c2a68e151b72003c29580091b3a04ec7088003037636ac04b90eb098a133c2228e0f03723832001c0091b3a36e409d8cdb00063584433809103aa1e2c3c6875f0f8a034487780b5084e18ac223824d0ea21fcc22f8407099e1f3a008ce151b72003c00280091b3a04ec2a68e11002e025c6d5809d11f231ac21f8e0d07b2102c0088774802f00142a68e111c2a36e400780091b3a04ec02484c5099e383c0dc8463082638341fc840b005e0f1c78c86a90d42005c6d588f909ca39bc21f84811c0a021c41185c70402072a00bcdb9001e00246ce817b100d001600b84fd1b72005c0048d9d02760074002802d020e439486a8dab122e358422d860c800b005c00e84ad0962383425981590012048c00290e521aa358422d847108f6077470a8d3f0306438a002ce15001236746dc8e17027600a40028d3f03061154222878d21d61f146d590ef02e6358489980bc800b00a486080f5018a11c40608f5d0009007600b84ad1c2a12c470684a31b72003c70b80091b3a383c26980971b56041c834801f11f20f4c04e80770039007e70a80091b3a36e409d8d3f030611542228128803b027407a914d11f200c430a81df090200e40648f5e801300d400f8033004e36e4007803706760cf419a8e0b1baa3814113814703ae1e2c004875f0f3a363c01f84b1095a3584706801d1c1e119c1834037804e36e40078153003e337402581d5006e00263c6876b0f161d7c00f8033004e36e47409017001236ac06881b31ac1012e0a980271b7233740a0803785c2363a00fc037004e007c48b81b52022015a007c0e3001e34fa01bc027003e13f400b4033826a009c01b845b003e385c01981b31ac21174707804f08260ffc17487308067009c6dc80371b1e116c6d58179020200cc7404037806a12cc256870f003e385c27e90110032042a01ac027003e005a019ccdd01ce038c06f8de91a7e358486880e9089a115c14b4027826a068c00f8e17004e156c70a40279dc236ac28580431355007e0d78033036e36ac01a8d8f020236e4013801f1d0100d60db8dab02a6007c66e81c30382382c6b08035066a0b8201ac0951b7238140a38053065e0a846f4805d1ba900ce6dc8027003e38440a48033029a070c0db81c11c1636ac0ea8d610f1e07ec3de829d054237a46ea833100ea38148898e18806738446dc8149004e007c6c781b71b5607543c6876b222a04c470a402781be07046b0401f803e20040db81c31efa07f200fc1b702f1003e66e80e701be37a46b090d108d61854226827b053e0a5c074400b8dee1bcc1d482f6800f114c868400580321cc2001c0071986003c0028c27003e303407f8003001632ec024856f0ada01fc3bb8013004e023c6358bcc804f0014613801f181a1dac0cb8032800f001c0058cbb0952332400f8c0d000a309c2af854d18b233342699085197a037c7fd846717e1001e00f8c0d000a309c2af8c59000e1d5a00fc00b197612c4661800f001632ec0028c27096a332400f8bcd004e3164071819103c9009e0058cbb003e2f340138c3f001e106402c856f0ad615a407c8155240e009417f8221006a31cc0fa87930f361e7440284f7081e33444828223190d00d6110800f00060014613804900b2090c120823f19a232ac64e80e501f9009e0078003000a309c024856f0ada040c04980130eee01fa00fc00b0fa632ea007c4c5001632ec002800f184d000e0058cbb000a309c01b805f00c2016c60684b11986000c262800f899a133c66681b91979002e2b68569001e002c3398cc2802b3ffc3f380628017003c2b6856907b6107c00f8c5902ba03e40128221001630342068405002a334465e879f02b639b47308cab01aa31ca00fc00b181a001c0028a85184d002e007856d0ad2002c668840d07b5002e007856d0ad20f6c21181590ade15a40358067080a32f403a8c9d0016316400a80f90f3e00947368e6118e607d40f982ff04d209bc0578bcc8017108c02c800b17e2) (q (ReplayFast.packedGroup 6 0xbe0078021003e1b1c10b924a803f227c44e8e2e80130bd412d81eb0ff200841da8eb71dc640dc74a8269036e06ec0e2833f0ce21b1c4f58009001e017401b920d113e0332004c7f913d602844cd816f0062096c37b805300c60ffc098800911ea0722004c28d00120312008c021007600e401080431342004c008814f003e156413a4011804226dc021802f1342004c1a389b3026a470c7e4898f22e227ac0084043804214ec009400b8016010a019c641006500ae01580428037190400d406ba37a010a034c2130085019e240804280cb026402140638196010a030c2b70085017e2bb804280bb190479e405b8e76010a02cc6330085015e318804280ab18b402140538c1e010a027c2d50085013616880428097195c021404988f2010a023c69305e501167b2825c8013125c00440439362006601c8018807f0e541a3403b89fa004a007c641001d004e4d48039136e1acc00e84c513421bc44d5884b091e004c4d891cf00de21dc43a89a50e8626b42b486990fde213c1b28369087200ea01ec627007711c44d34013803a00e44d584c5109626b434c8e6709022692003c007136d000e009802d000500e60038e54803340dc00c40298812043c1d84005800a00a200fc005003d00d60028256805f0014059402d800a0c2a00cc0050031003e002800e804b00144ef401d800a26d2005c39b0015004e1d580058d4a0014723813104be004c01684bc8027097c00281310632391c01d801d0a7e47d2002c013000e083401782c10026001401089a8800b004c01f8739005e08640b0802500261cdc08c807d085e0d1c0028adf08e22bba002c0250dda123c30d8da110ee1acc0028013004226b2017c02f002600844d0402f805e004c0128559000e1cdc01c820d006a00f401fc021135500f63558021068e40dc4d282e50d2e05944d480b1131e07dc1014039870a37240614035804226ca017c013004a15640038611024e0e8c71a4013806a0094017855904c2001c2c687371366262c81b801300f221e441889ad0bfe186c91940358ab2098412c402fa06e156413080430495009639c89b104b21ce410d855904c1008e010884a8027010c425400f8e7a001e003802300861cbc4da80070046010c1e18733017e404c4d989af001e004a011c6c3078a150478483c3017e404c00386f5026a008c2b081e109d6031c08a803501e2066c0529211039d008e09a803905b9004e2a09013078602fc00391ff0042010c1278135093a126c0b491010ac213aa007c6930bf615048d186170786167c321884310823a6440f874322fa217c8bc90f5040a0d2c41b8346800f0edc05f8541001e0d2c164873522ca001c11c80fb05bd001e007834b11260b243978559206e45948ab812f0e661cd40d98edd0bb601ec00384e1005e1004009817d017623e2009c161017616f40098024800f0edc361800f06960b24397903722ca455c7718edd0bd21704003914100f60bd437a808b04220ffc018803d06460a9c011403d876e003c1a5903700f6022c1ff82c90422020c361916522ae3b742f585db0b82001c14680b91fdd004e0098116802b011c00a402591020092007c563001d004e7978013016e247431e40259bf6223c012400f801e0edc2a087350e5e1ccc1a380211ea645041c289af136226d44d9859f0d5a1a6c7eb8882801f15048b290370a8200f4177800f234601248a0400f807a0edc7b287350a8201140e6800f229a0b640b8872f0e6602fc80982ef0d52156437a86c3234645042f5804b06420a9c06088ad009a00fc0128d571bc611746f0404d8b7a2204703404b8d521564399833106a63f4c0f581c8801f0edc7b2872f0a820bbc35486f523461b0c8a0800f0bd60124191833103d62512024c6c3062e09e49254045807a404c051403d85de0edc1c185eb00790096596802513a2146c4dc403f824a13bc31e403b84be14942b28155003900e60038168804b26f405889e2801744cc01f906100763a541da8eed1dc2099401c9261084204c400581ed034607e2005c56505d61224012800a807f11e489982ef009641341e0864f0cae192c09082cd0dee3b84055816f01463bb474a83b504ca07440ff8041011600fc2d983ff008a002425a87c100320122025c489090e0092024c98f005205aa023c9151aa60a646ad403985de03ec01c82d6808b17cc1338265033100fe11d8237209900ee17786f7076a39fc0e885f3007612b404d84b1004611e4183403b85de39d4192815f0482023201cc2450b91002e001838f06160bbc82691330076263c354800b1cfe3df48368267007206cc0208273067a067201dc0fb209500e6001838f20da07e4185402586a60d54012401f874e007a01bc2b5033a263a01ac68d068900ce4de89c3137209b44df402d879a12ea015c3430a06146439d85070902122424381bd0d42081c0ab8293037e0f84026402989e226d2013c19f0e3d007e19c8002803b1a9400e86f305ce007c20c804c803f0074091802d093205fa00ed1ed073a00741808042803b1a9c4d2801d23da1aa40b682af0e16182c00d85e30bc2176c353825f0d5214fc06b91f70aca104c0538f19038e40f47a7804d09a20854863912505710076354870b0c1626c200dc2d9024a003200bc6bd1f0e003c1be40159bb237b414d8d64802707c457d40118152) (ReplayFast.packedGroup 4 0xb8c7d0401f932e26a435980390d36186c4d7802313561c6c0fb8879060620848c689ac802b02ec0c78014801b090c3db4009802200040078002800300e412d8eb702c23a541c287f900420ed481b800104fa00244c79021136e00744d989af008e26a44d5801d04b63a541c283b507e609444d2805f00c100263fc802103de003400489a8801b1fe40114009936e18a401485cd003a011c82e40018ff2008481b81ef04b63adc0b08e95070a0ed41a38009040a00340008045004a26a4017861f003d00be0348425136e00a6314871b10ea3b14014402583de185c012805700aa26a44db871b10f221d44158ec50e8600d402386fd0b9a00a683289aa804b185c0f7801f936e1c6c43a874311060072000c009001a081412d8eb702de058474a83850ff200841da9037068e44c410e80010052007c30b8059004a00bc12a89b6805f21e443a882b0e86220c01a402595fa009445e89e0802b02c400a401f84b6064c7c281bb21a201ac007801e8053013415580b1032600560198ad6800305bc750863f00a20a0c000400d8ff240dc01140098ff240dc0118ee304b63adc0b782f503d61fe41da86f706c60024006805300c2018c0228015009e03640258ddd1c360a846b4401580c201ac0748014801b003c6ee8e1b1b9600bc00682990051))) (q (q (ReplayFast.packedGroup 3 0x1e01c89b6800740dc00983b5001e00341c2801d206e004c01c8007135226dc008801b000646240b089ab0ba2218c0044011a06e26a40098039136e1acc007800d070a00747b289970d36212c138400fa06e0bd4009400da06e004c0038f6d1e6e006a004c7ef1359001e01c800f000e40dc00982ef0d521af477183b503d2322c2818041034201cc351800d02c20052003c009132e001c00e888310c638dc81b89ab239e26a2004c009000e007c00e4009802200242ac853b004d007e00f89a90d660044016825b0c361bb41c280390dee265c01189ab0e3601bc247887710ea26947628615086a26b44d38291085e) (ReplayFast.packedGroup 2 0x262c00589970d3600ac9238006800340dc0098001131500160068607206e004c0038003076a26cc4d489ab1d1e14640028009070a3a540e883dd00c900360019037002600ac033805b04d21bdc00689a91356269471483b50e8a26b400b886d007e13a2006d037059e001a004c0070e2a40dc425803d21e5)) (q (ReplayFast.packedGroup 1 0x7481b8013000e000c002800100ce00ac4c5800b132e1a6c024800d001226f474e89c6801b40dc00389d515ae3b2c4e24009800640dc00980050002) (ReplayFast.packedGroup 0 0x32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24720 : (runProg 6 (evenMask 217) (s24720,get4 s24720 0) p24720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h91 h96 h104 h106 h109 h112 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24720 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z914 u114 114),(R (R Z5102 u32 32) u96 96),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1817,Z6106,Z1817,Z1817⟩,⟨(R u53 Z2758 53),(R Z7686 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z168 68),(R Z3982 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,(R Z5403 u114 114),Z1116,Z1116⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z6398 u64 64),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4457 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1290,(R (R Z5624 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6694,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,(R Z3182 u64 64)⟩,⟨⟨Z659,Z4714,Z659,Z659⟩,⟨Z1498,Z5808,Z1498,Z1498⟩,⟨Z2585,Z7079,Z2585,Z2585⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R Z5179 u114 114),Z970,Z970⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6178,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2817 53),(R Z7817 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4122,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1146,(R (R Z5517 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u106 Z2164 106),Z6478,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u106 Z482 106),Z4498,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1337,(R (R Z5647 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2368,Z6764,Z2368,Z2368⟩,(R Z3235 u64 64)⟩,⟨⟨Z677,(R (R (R Z4813 u32 32) u78 78) u96 96),Z677,Z677⟩,⟨Z1544,(R Z5836 u109 109),Z1544,Z1544⟩,⟨Z2672,Z7297,Z2672,Z2672⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3827,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1929,Z6254,Z1929,Z1929⟩,Z2859⟩,⟨⟨Z264,Z4242,Z264,Z264⟩,⟨Z1182,Z5558,Z1182,Z1182⟩,⟨(R u106 Z2187 106),Z6544,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z557 4),(R Z4592 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1389 91),Z5701,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 (R u79 Z2437 79) 112),Z6848,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3319⟩,⟨⟨(R u79 Z749 79),(R Z4846 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u91 Z1597 91),Z5970,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2715 u114 114),(R Z7487 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3868,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 Z1064 117),(R (R Z5343 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z2007 104),Z6330,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z4427 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1234 u96 96),(R (R Z5596 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2226,Z6614,Z2226,Z2226⟩,Z3101⟩,⟨⟨Z599,(R Z4646 u109 109),Z599,Z599⟩,⟨(R Z1446 u96 96),(R Z5742 u114 114),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2499 112),(R Z7000 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3384⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4875 u78 78),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1761 u114 114),(R Z6028 u64 64),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2740 117),Z7636,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R (R Z5118 u32 32) u96 96),Z940,Z940⟩,⟨(R u4 Z1828 4),Z6122,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2763 53),(R Z7731 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,Z5409,Z1123,Z1123⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6410,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4464 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1302,Z1302⟩,⟨(R u112 Z2285 112),(R Z6710 u64 64),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3200⟩,⟨⟨Z663,Z4726,Z663,Z663⟩,⟨Z1506,Z5813,Z1506,Z1506⟩,⟨Z2635,Z7115,Z2635,Z2635⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R Z5202 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1877 53),Z6206,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2821 53),(R Z7847 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4142,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,Z5531,Z1161,Z1161⟩,⟨(R u106 Z2173 106),(R Z6492 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R Z515 u15 15),Z4510,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1370 91),(R (R Z5651 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2391 106),Z6781,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3260⟩,⟨⟨(R u79 Z735 79),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5861 u114 114),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2684,Z7359,Z2684,Z2684⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3832,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),Z5265,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1948 u40 40),Z6278,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R Z2883 u40 40) u64 64)⟩,⟨⟨(R Z279 u78 78),Z4278,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1203 u32 32),(R Z5572 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2191,Z6553,Z2191,Z2191⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u4 Z564 4),Z4606,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1393 91),(R Z5719 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 (R u104 Z2482 104) 112),(R Z6880 u64 64),(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3351⟩,⟨⟨(R u79 Z754 79),(R (R Z4853 u78 78) u114 114),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u1 Z1663 1),Z5982,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),(R Z7538 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3876,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1076,(R (R Z5348 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u104 Z2012 104),(R Z6346 u64 64),(R u104 Z2012 104),(R u104 Z2012 104)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z4436 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2236,Z6634,Z2236,Z2236⟩,Z3105⟩,⟨⟨(R Z622 u15 15),(R Z4678 u114 114),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1453,Z5751,Z1453,Z1453⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7035 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3412⟩,⟨⟨(R u65 Z849 65),(R (R Z4889 u78 78) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z6046,Z1787,Z1787⟩,⟨(R u117 Z2744 117),(R Z7651 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z945 91),(R (R Z5123 u32 32) u96 96),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1848 68),Z6142,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),(R Z7762 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4016 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1127,Z5416,Z1127,Z1127⟩,⟨(R u57 Z2100 57),Z6430,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z2946⟩,⟨⟨(R u65 Z431 65),(R (R Z4468 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1315,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1315,Z1315⟩,⟨Z2318,Z6736,Z2318,Z2318⟩,Z3208⟩,⟨⟨Z667,(R (R Z4778 u78 78) u114 114),Z667,Z667⟩,⟨Z1510,(R (R Z5823 u109 109) u114 114),Z1510,Z1510⟩,⟨Z2658,Z7167,Z2658,Z2658⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R (R Z5235 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),Z6226,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2835 117)⟩,⟨⟨Z243,Z4178,Z243,Z243⟩,⟨Z1169,Z5539,Z1169,Z1169⟩,⟨(R u106 Z2177 106),Z6518,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4524 u109 109),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1375 91),Z5676,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2415,Z6791,Z2415,Z2415⟩,Z3295⟩,⟨⟨(R u79 Z740 79),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5868,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2697,Z7430,Z2697,Z2697⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3839,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1036 53),(R Z5289 u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u104 Z1962 104),Z6294,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u104 Z2902 104)⟩,⟨⟨(R Z303 u15 15),Z4302,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1212,Z5585,Z1212,Z1212⟩,⟨Z2200,Z6561,Z2200,Z2200⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z580 68),Z4618,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1420 u32 32),Z5723,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 (R u104 Z2488 104) 112),Z6967,(R u112 (R u104 Z2488 104) 112),(R u112 (R u104 Z2488 104) 112)⟩,Z3357⟩,⟨⟨Z758,(R Z4857 u78 78),Z758,Z758⟩,⟨(R u65 Z1700 65),Z5994,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),Z7575,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3880,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,(R Z5355 u109 109),Z1090,Z1090⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6358,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R (R Z5606 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,(R Z6650 u64 64),Z2240,Z2240⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u79 Z639 79),(R Z4690 u114 114),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1471,(R Z5793 u109 109),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7053,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3418⟩,⟨⟨Z885,(R Z4895 u78 78),Z885,Z885⟩,⟨Z1797,Z6061,Z1797,Z1797⟩,⟨(R u117 Z2750 117),(R Z7666 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z954 91),(R Z5140 u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z6166 u64 64),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2807 53),(R Z7768 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4035 u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1134,(R (R Z5512 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6446 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2951 57)⟩,⟨⟨Z461,(R Z4490 u114 114),Z461,Z461⟩,⟨Z1326,(R (R Z5643 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2348,Z6745,Z2348,Z2348⟩,Z3231⟩,⟨⟨Z671,(R (R Z4793 u78 78) u114 114),Z671,Z671⟩,⟨Z1520,(R Z5829 u109 109),Z1520,Z1520⟩,⟨Z2666,(R Z7172 u64 64),Z2666,Z2666⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3808,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),Z6242,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2845 117)⟩,⟨⟨Z251,Z4220,Z251,Z251⟩,⟨Z1178,(R Z5553 u114 114),Z1178,Z1178⟩,⟨(R u106 Z2183 106),Z6533,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z548 4),Z4542,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1384 91),(R Z5694 u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 Z2432 112),Z6826,(R u112 Z2432 112),(R u112 Z2432 112)⟩,(R u112 Z3304 112)⟩,⟨⟨(R u79 Z745 79),(R Z4838 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u79 Z1593 79),Z5954,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2709,(R Z7452 u64 64),Z2709,Z2709⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3860,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),(R (R Z5327 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1975,Z6309,Z1975,Z1975⟩,Z2907⟩,⟨⟨Z330,(R (R Z4421 u32 32) u96 96),Z330,Z330⟩,⟨(R Z1230 u96 96),(R (R (R Z5590 u32 32) u96 96) u109 109),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2215,(R Z6566 u64 64),Z2215,Z2215⟩,Z3097⟩,⟨⟨(R u68 Z587 68),(R Z4634 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1429 91),(R Z5729 u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 (R u104 Z2494 104) 112),Z6978,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,Z3375⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),(R Z4871 u78 78),(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R Z1734 u42 42),Z6014,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2736 53),Z7602,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3884,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1104,(R Z5382 u109 109),Z1104,Z1104⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6382,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z4450 u32 32) u96 96),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5620 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2266 u42 42),Z6682,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3158⟩,⟨⟨Z655,Z4698,Z655,Z655⟩,⟨Z1481,(R Z5804 u114 114),Z1481,Z1481⟩,⟨Z2580,(R Z7067 u64 64),Z2580,Z2580⟩,Z3425⟩,⟨⟨Z891,(R (R Z5060 u32 32) u96 96),Z891,Z891⟩,⟨Z1813,Z6094,Z1813,Z1813⟩,⟨(R u53 Z2754 53),Z7682,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3730,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u114 114),Z5114,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1818,Z6110,Z1818,Z1818⟩,⟨(R u53 Z2760 53),(R Z7687 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z3984 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,(R Z5404 u114 114),Z1117,Z1117⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6400 u64 64),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4458 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1293,(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),Z1293,Z1293⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6698 u64 64),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3183⟩,⟨⟨Z660,Z4716,Z660,Z660⟩,⟨Z1499,Z5809,Z1499,Z1499⟩,⟨Z2613,Z7080,Z2613,Z2613⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z5189,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z6182,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),(R Z7829 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4137 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1156,(R (R Z5518 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u106 Z2166 106),Z6481,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z487 u78 78),Z4502,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1338,(R (R Z5648 u32 32) u96 96),Z1338,Z1338⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6769,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3237⟩,⟨⟨(R u79 Z732 79),(R Z4823 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5837 u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2674,Z7303,Z2674,Z2674⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3828,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z5257,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1933,Z6258,Z1933,Z1933⟩,(R (R Z2880 u40 40) u64 64)⟩,⟨⟨(R Z275 u78 78),(R (R Z4262 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1186,(R (R Z5560 u109 109) u114 114),Z1186,Z1186⟩,⟨(R u106 Z2188 106),Z6549,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u4 Z560 4),(R Z4598 u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1390 91),Z5704,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u79 Z2445 79),Z6852,(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3331⟩,⟨⟨(R u79 Z750 79),(R Z4848 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5974,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R Z2716 u114 114),(R Z7488 u64 64),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 Z2008 104),Z6334,(R u104 Z2008 104),(R u104 Z2008 104)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z345 4),(R (R Z4433 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,(R (R Z5597 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2230,Z6622,Z2230,Z2230⟩,Z3102⟩,⟨⟨Z609,(R Z4648 u109 109),Z609,Z609⟩,⟨Z1447,Z5746,Z1447,Z1447⟩,⟨(R u112 (R u104 Z2500 104) 112),Z7005,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,Z3385⟩,⟨⟨Z811,(R (R Z4879 u78 78) u109 109),Z811,Z811⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u117 Z2741 117),Z7640,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z941 u27 27),(R (R (R Z5119 u32 32) u96 96) u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1833 4),Z6126,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2781 117),(R Z7740 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4004 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,Z5411,Z1124,Z1124⟩,⟨(R u104 Z2079 104),Z6412,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4465 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1304,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1304,Z1304⟩,⟨Z2299,(R Z6712 u64 64),Z2299,Z2299⟩,Z3205⟩,⟨⟨Z664,(R (R (R Z4755 u32 32) u78 78) u96 96),Z664,Z664⟩,⟨Z1507,Z5814,Z1507,Z1507⟩,⟨Z2639,(R Z7117 u64 64),Z2639,Z2639⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z5207,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),Z6214,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2822 53),(R Z7850 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4146,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1162,Z5533,Z1162,Z1162⟩,⟨(R u106 Z2174 106),Z6493,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4518,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1372 91),(R (R Z5652 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2401,Z6783,Z2401,Z2401⟩,Z3261⟩,⟨⟨(R u79 Z736 79),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5862 u114 114),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2689,(R Z7361 u64 64),Z2689,Z2689⟩,Z3528⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,Z5267,Z1023,Z1023⟩,⟨Z1949,Z6282,Z1949,Z1949⟩,(R u104 Z2893 104)⟩,⟨⟨(R Z280 u78 78),(R Z4290 u114 114),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1208 u32 32),(R Z5575 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2194,Z6554,Z2194,Z2194⟩,Z3052⟩,⟨⟨(R u4 Z566 4),Z4608,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,Z5720,Z1394,Z1394⟩,⟨(R u112 Z2483 112),(R Z6882 u64 64),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3352⟩,⟨⟨(R u79 Z755 79),(R Z4854 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u65 Z1689 65),Z5986,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2722 53),(R Z7565 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3877,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1081,(R (R Z5349 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u104 Z2013 104),(R Z6348 u64 64),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),(R (R Z5603 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2237,Z6638,Z2237,Z2237⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z623 u15 15),(R Z4681 u114 114),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1459,Z5752,Z1459,Z1459⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7036 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3413⟩,⟨⟨Z859,(R (R Z4890 u78 78) u114 114),Z859,Z859⟩,⟨Z1788,Z6050,Z1788,Z1788⟩,⟨(R u117 Z2745 117),Z7656,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z948 91),(R (R Z5124 u32 32) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6150,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2788 117),Z7763,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4027 u78 78) u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1128,Z5417,Z1128,Z1128⟩,⟨(R u57 Z2102 57),Z6434,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z440,Z4470,Z440,Z440⟩,⟨Z1320,(R (R (R Z5640 u32 32) u96 96) u114 114),Z1320,Z1320⟩,⟨Z2319,Z6738,Z2319,Z2319⟩,Z3209⟩,⟨⟨Z668,(R Z4779 u78 78),Z668,Z668⟩,⟨Z1517,(R (R Z5824 u109 109) u114 114),Z1517,Z1517⟩,⟨Z2660,Z7168,Z2660,Z2660⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3801,Z35,Z35⟩,⟨(R u4 Z989 4),(R (R Z5236 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),(R Z6232 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2836 117)⟩,⟨⟨Z248,(R (R Z4202 u32 32) u96 96),Z248,Z248⟩,⟨Z1175,Z5540,Z1175,Z1175⟩,⟨(R u106 Z2178 106),Z6522,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u91 Z535 91),(R Z4530 u114 114),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1376 91),Z5677,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2418,(R Z6792 u64 64),Z2418,Z2418⟩,(R u112 Z3296 112)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u91 Z1590 91),Z5872,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2699,Z7431,Z2699,Z2699⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5290 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 Z1963 104),Z6298,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2903⟩,⟨⟨Z304,Z4306,Z304,Z304⟩,⟨Z1221,Z5586,Z1221,Z1221⟩,⟨Z2207,Z6562,Z2207,Z2207⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z581 68),Z4620,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1422 91),(R (R Z5726 u109 109) u114 114),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 (R u104 Z2489 104) 112),Z6968,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,Z3359⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4858 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1706,Z6002,Z1706,Z1706⟩,⟨(R u53 Z2729 53),(R Z7577 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,(R Z5365 u109 109),Z1093,Z1093⟩,⟨(R u104 Z2059 104),Z6361,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4445 u32 32) u96 96) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R (R Z5607 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,(R Z6652 u64 64),Z2241,Z2241⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4692 u114 114),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1472,(R Z5794 u109 109),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7058,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3420⟩,⟨⟨Z887,(R Z4896 u78 78),Z887,Z887⟩,⟨Z1802,Z6074,Z1802,Z1802⟩,⟨(R u117 Z2751 117),Z7671,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),Z5162,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1859 68),(R Z6168 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2808 53),(R Z7795 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4038 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1135,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1135,Z1135⟩,⟨(R u121 Z2123 121),(R Z6448 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z462 u42 42),(R Z4492 u114 114),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1328,(R (R Z5644 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2356,Z6746,Z2356,Z2356⟩,(R Z3232 u64 64)⟩,⟨⟨Z672,(R Z4794 u78 78),Z672,Z672⟩,⟨Z1531,(R Z5831 u109 109),Z1531,Z1531⟩,⟨Z2667,(R Z7237 u64 64),Z2667,Z2667⟩,Z3496⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3809,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5243 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),Z6246,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2846 117)⟩,⟨⟨Z253,(R Z4222 u109 109),Z253,Z253⟩,⟨Z1179,Z5555,Z1179,Z1179⟩,⟨(R u106 Z2184 106),Z6537,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z551 4),Z4550,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1386 91),(R Z5695 u114 114),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u112 (R u79 Z2434 79) 112),(R Z6828 u64 64),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,(R u112 Z3307 112)⟩,⟨⟨(R u79 Z746 79),(R Z4840 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1594,Z5958,Z1594,Z1594⟩,⟨Z2710,Z7483,Z2710,Z2710⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3861,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1058 117),Z5329,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,Z6310,Z1977,Z1977⟩,(R u57 Z2914 57)⟩,⟨⟨Z334,(R (R Z4422 u32 32) u96 96),Z334,Z334⟩,⟨Z1231,(R (R Z5593 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2219,(R Z6567 u64 64),Z2219,Z2219⟩,Z3098⟩,⟨⟨(R u68 Z589 68),(R Z4636 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1430 91),(R Z5730 u109 109),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6979,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3376⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4872 u78 78),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R Z1736 u42 42),Z6018,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2737 117),(R Z7604 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3885,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1105,Z5387,Z1105,Z1105⟩,⟨(R u112 (R u104 Z2065 104) 112),Z6386,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4452 u32 32) u96 96),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u121 Z1279 121),(R (R Z5621 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6686 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R Z3179 u64 64)⟩,⟨⟨Z656,Z4702,Z656,Z656⟩,⟨Z1495,(R Z5805 u114 114),Z1495,Z1495⟩,⟨Z2581,Z7070,Z2581,Z2581⟩,Z3427⟩,⟨⟨Z895,Z5072,Z895,Z895⟩,⟨Z1814,(R Z6098 u64 64),Z1814,Z1814⟩,⟨(R u53 Z2755 53),Z7683,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3732,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R (R Z5115 u32 32) u96 96),Z917,Z917⟩,⟨(R u4 Z1822 4),Z6114,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),(R Z7696 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z170 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,(R Z5405 u114 114),Z1118,Z1118⟩,⟨(R u104 Z2072 104),Z6402,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4461 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1299,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1299,Z1299⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6702,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3197⟩,⟨⟨Z661,Z4718,Z661,Z661⟩,⟨Z1500,Z5810,Z1500,Z1500⟩,⟨Z2623,(R Z7081 u64 64),Z2623,Z2623⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z5191,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z6186,Z1871,Z1871⟩,⟨(R u53 Z2819 53),(R Z7831 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4138 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,(R (R Z5519 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u106 Z2169 106),Z6482,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z493,Z4504,Z493,Z493⟩,⟨Z1339,(R (R Z5649 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6775,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3258⟩,⟨⟨(R u79 Z733 79),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1548 u96 96),(R Z5854 u114 114),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2675,(R Z7306 u64 64),Z2675,Z2675⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R u68 Z1013 68),Z5259,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,Z6266,Z1942,Z1942⟩,(R Z2881 u64 64)⟩,⟨⟨(R Z276 u78 78),(R (R Z4264 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1189,(R Z5562 u109 109),Z1189,Z1189⟩,⟨Z2189,Z6550,Z2189,Z2189⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z561 4),Z4602,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1391 91),Z5706,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u79 Z2446 79),Z6878,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3337⟩,⟨⟨(R u79 Z752 79),(R Z4850 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u79 Z1599 79),Z5978,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2717,(R Z7511 u64 64),Z2717,Z2717⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3874,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2009 104),Z6338,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z4434 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R (R Z5599 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,(R Z6626 u64 64),Z2232,Z2232⟩,Z3103⟩,⟨⟨Z619,(R Z4674 u114 114),Z619,Z619⟩,⟨Z1448,Z5748,Z1448,Z1448⟩,⟨(R u112 Z2503 112),Z7006,(R u112 Z2503 112),(R u112 Z2503 112)⟩,Z3386⟩,⟨⟨(R u1 Z814 1),(R (R Z4880 u78 78) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,Z6034,Z1779,Z1779⟩,⟨(R u117 Z2742 117),(R Z7642 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z942 u27 27),(R (R (R Z5121 u32 32) u96 96) u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1834 4),Z6129,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2782 117),(R Z7747 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4008 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,Z5412,Z1125,Z1125⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4466 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1305,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1305,Z1305⟩,⟨Z2306,Z6732,Z2306,Z2306⟩,Z3206⟩,⟨⟨Z665,(R Z4763 u78 78),Z665,Z665⟩,⟨Z1508,Z5815,Z1508,Z1508⟩,⟨Z2645,Z7134,Z2645,Z2645⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R (R Z5222 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1881 53),Z6218,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2833 117),(R Z7851 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z225,Z4154,Z225,Z225⟩,⟨Z1163,(R Z5534 u109 109),Z1163,Z1163⟩,⟨(R u106 Z2175 106),Z6494,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4520,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1373 91),(R Z5655 u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2412,Z6789,Z2412,Z2412⟩,Z3263⟩,⟨⟨(R u79 Z737 79),(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1553,Z5865,Z1553,Z1553⟩,⟨Z2690,Z7392,Z2690,Z2690⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5277 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 Z1954 104),Z6286,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2896⟩,⟨⟨Z281,Z4294,Z281,Z281⟩,⟨Z1209,(R Z5576 u114 114),Z1209,Z1209⟩,⟨Z2196,Z6557,Z2196,Z2196⟩,Z3072⟩,⟨⟨(R u68 Z574 68),Z4610,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5721,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z6883 u64 64),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3353⟩,⟨⟨(R u79 Z756 79),(R Z4855 u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u65 Z1694 65),Z5989,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2724 53),(R Z7566 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3610⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3878,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1087,(R (R Z5350 u32 32) u96 96),Z1087,Z1087⟩,⟨Z2014,Z6350,Z2014,Z2014⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5604 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2238,Z6642,Z2238,Z2238⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z625 u15 15),(R Z4682 u114 114),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1469,(R (R Z5790 u109 109) u114 114),Z1469,Z1469⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7048,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3415⟩,⟨⟨Z864,(R (R Z4891 u78 78) u114 114),Z864,Z864⟩,⟨Z1789,Z6054,Z1789,Z1789⟩,⟨(R u117 Z2747 117),Z7657,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z950,(R (R Z5125 u32 32) u96 96),Z950,Z950⟩,⟨(R u68 Z1853 68),Z6154,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2789 117),(R Z7765 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4031 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1129,(R (R Z5509 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6438,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2948 57)⟩,⟨⟨Z446,Z4478,Z446,Z446⟩,⟨Z1322,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1322,Z1322⟩,⟨Z2320,Z6740,Z2320,Z2320⟩,Z3211⟩,⟨⟨Z669,(R Z4780 u78 78),Z669,Z669⟩,⟨Z1518,(R (R Z5825 u109 109) u114 114),Z1518,Z1518⟩,⟨Z2661,(R Z7169 u64 64),Z2661,Z2661⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3803,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5238 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),Z6234,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2843 117)⟩,⟨⟨Z249,(R (R Z4204 u32 32) u96 96),Z249,Z249⟩,⟨Z1176,Z5541,Z1176,Z1176⟩,⟨(R u106 Z2180 106),Z6526,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4534,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1377 91),(R Z5683 u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6796,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,(R u112 Z3298 112)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5914,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2700,(R Z7433 u64 64),Z2700,Z2700⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3858,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1039 53),(R Z5291 u109 109),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u104 Z1965 104),Z6302,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u104 Z2904 104)⟩,⟨⟨(R Z307 u15 15),(R (R Z4370 u32 32) u96 96),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1224,(R (R Z5587 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2210,Z6564,Z2210,Z2210⟩,Z3095⟩,⟨⟨(R u68 Z583 68),(R (R Z4626 u109 109) u114 114),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1423 91),(R Z5727 u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2490 112),(R Z6970 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3372⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z4868 u78 78) u109 109),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1712,Z6010,Z1712,Z1712⟩,⟨(R u53 Z2732 53),(R Z7596 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3882,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1098,Z5369,Z1098,Z1098⟩,⟨(R u104 Z2060 104),Z6362,(R u104 Z2060 104),(R u104 Z2060 104)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2242,Z6674,Z2242,Z2242⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z653,Z4694,Z653,Z653⟩,⟨Z1476,(R Z5795 u109 109),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7064,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3422⟩,⟨⟨Z888,(R Z4898 u78 78),Z888,Z888⟩,⟨Z1803,Z6082,Z1803,Z1803⟩,⟨(R u117 Z2752 117),(R Z7672 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z961 91),(R Z5167 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1860 68),Z6170,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2809 53),(R Z7796 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4039 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1137,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1137,Z1137⟩,⟨(R u121 Z2125 121),Z6453,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z464 u42 42),Z4494,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1331,(R (R Z5645 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2357,(R Z6747 u64 64),Z2357,Z2357⟩,(R Z3233 u64 64)⟩,⟨⟨Z675,(R Z4795 u78 78),Z675,Z675⟩,⟨Z1533,(R Z5833 u109 109),Z1533,Z1533⟩,⟨Z2668,(R Z7256 u64 64),Z2668,Z2668⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5244 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1913 117),Z6250,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2847 117)⟩,⟨⟨Z254,Z4236,Z254,Z254⟩,⟨Z1180,Z5556,Z1180,Z1180⟩,⟨(R u106 Z2185 106),Z6541,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u4 Z554 4),Z4552,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1387 91),Z5698,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 Z2435 112),Z6845,(R u112 Z2435 112),(R u112 Z2435 112)⟩,(R Z3312 u96 96)⟩,⟨⟨(R u79 Z747 79),(R (R Z4841 u78 78) u109 109),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u79 Z1595 79),Z5962,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2713 u114 114),Z7484,(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3862,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1059 117),(R (R Z5340 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1995,Z6314,Z1995,Z1995⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z4425 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1232 u96 96),(R (R Z5594 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2224,(R Z6568 u64 64),Z2224,Z2224⟩,Z3099⟩,⟨⟨(R u68 Z590 68),(R Z4638 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1435,(R Z5731 u109 109),Z1435,Z1435⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6980,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3378⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4873 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u106 Z1743 106),Z6022,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2738 117),(R Z7631 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3886,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1113,(R Z5393 u109 109),Z1113,Z1113⟩,⟨(R u104 Z2066 104),Z6390,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u121 Z2936 121)⟩,⟨⟨Z387,(R (R Z4453 u32 32) u96 96),Z387,Z387⟩,⟨(R u121 Z1280 121),(R (R Z5622 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6688 u64 64),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R Z3180 u64 64)⟩,⟨⟨Z657,Z4704,Z657,Z657⟩,⟨Z1496,(R Z5806 u114 114),Z1496,Z1496⟩,⟨Z2582,Z7072,Z2582,Z2582⟩,Z3428⟩,⟨⟨Z901,(R (R Z5075 u32 32) u96 96),Z901,Z901⟩,⟨Z1815,(R Z6100 u64 64),Z1815,Z1815⟩,⟨(R u53 Z2756 53),(R Z7684 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z938 u27 27),(R (R Z5116 u32 32) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1827 4),Z6118,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2762 53),Z7728,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,Z5408,Z1119,Z1119⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6409,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4462 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1300,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1300,Z1300⟩,⟨(R u106 Z2284 106),(R Z6706 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3199⟩,⟨⟨Z662,Z4722,Z662,Z662⟩,⟨Z1505,Z5812,Z1505,Z1505⟩,⟨Z2634,Z7114,Z2634,Z2634⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),Z5192,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),Z6193,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),(R Z7845 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4140 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,(R (R Z5520 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u106 Z2171 106),Z6486,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4506,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1368 91),(R (R Z5650 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 Z2388 112),Z6776,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3259⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5859 u114 114),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2677,(R Z7342 u64 64),Z2677,Z2677⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3830,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),Z5263,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1944,Z6274,Z1944,Z1944⟩,(R Z2882 u40 40)⟩,⟨⟨Z277,Z4266,Z277,Z277⟩,⟨Z1198,(R Z5565 u109 109),Z1198,Z1198⟩,⟨Z2190,Z6552,Z2190,Z2190⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u4 Z563 4),Z4604,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1392 91),(R Z5717 u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u79 Z2447 79),Z6879,(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3341⟩,⟨⟨(R u79 Z753 79),(R (R Z4851 u78 78) u109 109),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1659,Z5981,Z1659,Z1659⟩,⟨(R Z2718 u114 114),(R Z7530 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3875,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R (R Z5347 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2010 104),Z6342,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z4435 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1245 57),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2235,(R Z6628 u64 64),Z2235,Z2235⟩,Z3104⟩,⟨⟨(R Z621 u15 15),(R Z4676 u114 114),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1450,Z5749,Z1450,Z1450⟩,⟨Z2507,(R Z7008 u64 64),Z2507,Z2507⟩,Z3388⟩,⟨⟨(R u65 Z840 65),(R (R Z4882 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z6042,Z1782,Z1782⟩,⟨(R u117 Z2743 117),Z7649,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z943 u27 27),(R (R Z5122 u32 32) u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1838 4),Z6130,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2783 117),(R Z7753 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z175,(R Z4014 u78 78),Z175,Z175⟩,⟨Z1126,Z5414,Z1126,Z1126⟩,⟨(R u57 Z2095 57),Z6422,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4467 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1314,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1314,Z1314⟩,⟨Z2316,Z6733,Z2316,Z2316⟩,Z3207⟩,⟨⟨Z666,(R (R (R Z4771 u32 32) u78 78) u96 96),Z666,Z666⟩,⟨Z1509,Z5816,Z1509,Z1509⟩,⟨Z2649,(R Z7136 u64 64),Z2649,Z2649⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),Z5224,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z6222,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2834 117),(R Z7852 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z228,Z4170,Z228,Z228⟩,⟨Z1165,Z5538,Z1165,Z1165⟩,⟨(R u106 Z2176 106),Z6514,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4522 u109 109),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1374 91),Z5661,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2413,Z6790,Z2413,Z2413⟩,(R u112 Z3293 112)⟩,⟨⟨(R u79 Z738 79),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1568,Z5867,Z1568,Z1568⟩,⟨Z2692,(R Z7396 u64 64),Z2692,Z2692⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),Z5284,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 Z1961 104),(R Z6290 u64 64),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u104 Z2899 104)⟩,⟨⟨(R Z302 u15 15),Z4298,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1211,Z5582,Z1211,Z1211⟩,⟨Z2198,Z6558,Z2198,Z2198⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z577 68),Z4614,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5722,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u112 Z2486 112),Z6896,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3355⟩,⟨⟨(R u79 Z757 79),(R Z4856 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u65 Z1698 65),Z5990,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),Z7574,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3611⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3879,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1088,(R (R Z5351 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2029,Z6354,Z2029,Z2029⟩,(R u57 Z2929 57)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u121 Z1268 121),(R (R Z5605 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z6646,Z2239,Z2239⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 Z637 79),(R Z4686 u114 114),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1470,(R Z5792 u109 109),Z1470,Z1470⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7049,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3417⟩,⟨⟨Z882,(R Z4894 u78 78),Z882,Z882⟩,⟨Z1796,Z6058,Z1796,Z1796⟩,⟨(R u117 Z2748 117),(R Z7659 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z952 91),(R (R Z5126 u32 32) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1854 68),Z6162,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2806,(R Z7767 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z192 1),(R Z4032 u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1130,(R (R Z5510 u32 32) u96 96),Z1130,Z1130⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6442,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2950 57)⟩,⟨⟨Z452,(R Z4482 u109 109),Z452,Z452⟩,⟨Z1325,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1325,Z1325⟩,⟨Z2321,Z6744,Z2321,Z2321⟩,Z3230⟩,⟨⟨Z670,(R (R (R Z4786 u32 32) u78 78) u96 96),Z670,Z670⟩,⟨Z1519,(R Z5828 u109 109),Z1519,Z1519⟩,⟨Z2665,(R Z7171 u64 64),Z2665,Z2665⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z6238,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2844 117)⟩,⟨⟨Z250,Z4206,Z250,Z250⟩,⟨Z1177,(R Z5551 u109 109),Z1177,Z1177⟩,⟨(R u106 Z2182 106),(R Z6530 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 Z3026 121)⟩,⟨⟨Z546,Z4538,Z546,Z546⟩,⟨(R u91 Z1381 91),(R Z5693 u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6825,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,(R u112 Z3302 112)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u91 Z1592 91),Z5947,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2701,Z7450,Z2701,Z2701⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3859,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),Z5303,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 Z1966 104),Z6306,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u104 Z2905 104)⟩,⟨⟨(R u79 Z327 79),(R (R Z4372 u32 32) u96 96),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1229 u96 96),(R (R Z5589 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2212,(R Z6565 u64 64),Z2212,Z2212⟩,Z3096⟩,⟨⟨(R u68 Z586 68),(R Z4630 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1424 91),(R Z5728 u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6971,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3373⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),(R (R Z4870 u78 78) u114 114),(R (R (R Z781 u15 15) u32 32) u48 48),(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨Z1724,Z6013,Z1724,Z1724⟩,⟨(R u53 Z2735 53),Z7601,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3883,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1100,Z5372,Z1100,Z1100⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6366,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z4449 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6678,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z654,Z4697,Z654,Z654⟩,⟨Z1479,(R Z5802 u114 114),Z1479,Z1479⟩,⟨Z2576,Z7065,Z2576,Z2576⟩,Z3424⟩,⟨⟨Z890,(R Z4902 u78 78),Z890,Z890⟩,⟨Z1808,Z6086,Z1808,Z1808⟩,⟨Z2753,(R Z7681 u64 64),Z2753,Z2753⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R Z5168 u109 109),Z966,Z966⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6174,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2810 53),(R Z7816 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4042 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1140,(R (R Z5516 u32 32) u96 96),Z1140,Z1140⟩,⟨(R u106 Z2163 106),Z6474,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z466 u42 42),Z4496,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1336,(R (R Z5646 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2358,Z6760,Z2358,Z2358⟩,(R Z3234 u64 64)⟩,⟨⟨Z676,(R Z4796 u78 78),Z676,Z676⟩,⟨Z1535,(R Z5834 u109 109),Z1535,Z1535⟩,⟨Z2671,(R Z7289 u64 64),Z2671,Z2671⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3826,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5245 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,Z6253,Z1924,Z1924⟩,(R u117 Z2848 117)⟩,⟨⟨Z257,Z4238,Z257,Z257⟩,⟨Z1181,Z5557,Z1181,Z1181⟩,⟨(R u106 Z2186 106),Z6542,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z555 4),(R Z4590 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1388 91),Z5699,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 (R u79 Z2436 79) 112),(R Z6847 u64 64),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,Z3317⟩,⟨⟨(R u79 Z748 79),(R Z4845 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5966,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R Z2714 u114 114),(R Z7485 u64 64),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3866,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1062 117),(R (R Z5341 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1998 u40 40),Z6322,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z339 4),(R (R Z4426 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1233 u96 96),(R (R Z5595 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2225,Z6594,Z2225,Z2225⟩,Z3100⟩,⟨⟨(R u68 Z592 68),(R Z4642 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1436,(R Z5740 u114 114),Z1436,Z1436⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6981 u64 64),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3382⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4874 u78 78),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u106 Z1749 106),(R Z6026 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2739 117),(R Z7632 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3911,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,(R Z5394 u109 109),Z1114,Z1114⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6394,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4454 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R (R Z5623 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u106 Z2271 106),Z6690,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3181 u64 64)⟩,⟨⟨Z658,Z4706,Z658,Z658⟩,⟨Z1497,Z5807,Z1497,Z1497⟩,⟨Z2583,Z7078,Z2583,Z2583⟩,Z3430⟩,⟨⟨(R Z913 u114 114),Z5087,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1816,Z6102,Z1816,Z1816⟩,⟨(R u53 Z2757 53),Z7685,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24720 ok24720)
