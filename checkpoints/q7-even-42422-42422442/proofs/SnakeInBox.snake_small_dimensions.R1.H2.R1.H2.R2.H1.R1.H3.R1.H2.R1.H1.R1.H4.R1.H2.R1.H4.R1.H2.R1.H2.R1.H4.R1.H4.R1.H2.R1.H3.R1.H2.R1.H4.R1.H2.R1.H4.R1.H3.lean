import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s34985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139548161054703836) (lf 8707908139066776682552) (lf 57349)) (node (lf 352291) (lf 1116987276527599660) (lf 352291) (lf 352291)) (node (lf 173726931304492) (lf 8265042159511796252716) (lf 173726931304492) (lf 173726931304492)) (node (lf 680011) (lf 747685508603494414) (lf 680011) (lf 680011))) (node (node (lf 110510650499207) (lf 3227943) (lf 110510650499207) (lf 110510650499207)) (node (lf 90068884532266470469812234) (lf 927853684363739212) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 869298094524989600) (lf 7527172404258653405242) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 8929278100447367282850) (lf 6936714443421567451156) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 88520417992841) (lf 3440975) (lf 88520417992841) (lf 88520417992841)) (node (lf 1450157) (lf 1135012668877832208) (lf 1450157) (lf 1450157)) (node (lf 59928551710789) (lf 116009215311886) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 846777895753318456) (lf 7449960491) (lf 7449960491))) (node (node (lf 7969822190145161576596) (lf 837759150552727568) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653869361651925142) (lf 8264916051025648255006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728595) (lf 1098994320172548156) (lf 1728595) (lf 1728595)) (node (lf 1675405039932162148) (lf 7231970444888118886438) (lf 1675405039932162148) (lf 1675405039932162148)))) (node (node (node (lf 1204363) (lf 3187075) (lf 9003074060844199149628) (lf 1204363)) (node (lf 15369347237) (lf 16912769070) (lf 15369347237) (lf 15369347237)) (node (lf 16980091053) (lf 864791188308672558) (lf 16980091053) (lf 16980091053)) (node (lf 1126020867216195738) (lf 8707601871202370748430) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 1663115) (lf 3309873) (lf 1663115) (lf 1663115)) (node (lf 59926672416805) (lf 138552693514324) (lf 59926672416805) (lf 59926672416805)) (node (lf 125908377247941) (lf 9150485886046581620800) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 801730904363253796) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013707411) (lf 3391835) (lf 12013707411) (lf 12013707411)) (node (lf 16308953267) (lf 7600770210677578252312) (lf 16308953267) (lf 16308953267)) (node (lf 44535523139655) (lf 116010423418930) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429720636300764741676) (lf 1098986071956291652) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1319067) (lf 138551552507920) (lf 1319067) (lf 1319067)) (node (lf 16711622839) (lf 1135009371282423838) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 792721504474628104) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549861) (lf 7674674290458467172394) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 13221568645) (lf 13221568645)) (node (lf 15637733541) (lf 927848738104918074) (lf 15637733541) (lf 15637733541)) (node (lf 106115691405495) (lf 1008916274136809518) (lf 106115691405495) (lf 106115691405495)) (node (lf 778271) (lf 7674638246268285353998) (lf 778271) (lf 778271))) (node (node (lf 1171471) (lf 3309881) (lf 1171471) (lf 1171471)) (node (lf 61026184060971) (lf 1134993977179881488) (lf 61026184060971) (lf 61026184060971)) (node (lf 1646665) (lf 1135020369217437768) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 882796797167697958) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876933) (lf 3342697) (lf 10268876933) (lf 10268876933)) (node (lf 16443220153) (lf 8264961083723387158552) (lf 16443220153) (lf 16443220153)) (node (lf 1071970524325265550) (lf 950357389318963242) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13503516619794991923246) (lf 8781415881189735350308) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10551960982613777399822) (lf 878296495940796446) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638710399027) (lf 1135043456143392798) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023635) (lf 7674593206973476683784) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 9003056036550084984874) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 11208351879) (lf 11208351879)) (node (lf 15637880969) (lf 1008911880586788928) (lf 15637880969) (lf 15637880969)) (node (lf 4362592305) (lf 7822284278442500816950) (lf 4362592305) (lf 4362592305)) (node (lf 106994141370981130044981282) (lf 9002857862773317533710) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 927828394321764486) (lf 3195205) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 61027123585039) (lf 1116971880478523408) (lf 61027123585039) (lf 61027123585039)) (node (lf 119311039013001) (lf 1135043459767271508) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915977) (lf 801737501433020464) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12282159251) (lf 3342709) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930791) (lf 7600977376260437671960) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027448525) (lf 1071972721602969648) (lf 14027448525) (lf 14027448525)) (node (lf 130857723298000) (lf 8560136017098110894116) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 15100813471) (lf 878301994438541356) (lf 15100813471) (lf 15100813471)) (node (lf 105015911276699) (lf 7379535393577343860780) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901657) (lf 7674692286165279014920) (lf 8120901657) (lf 8120901657)) (node (lf 1121531562716496056) (lf 8781496952580097933360) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 155659) (lf 9335178535360133824700) (lf 8781505966376422457404) (lf 155659)) (node (lf 1400995) (lf 102265520603182) (lf 1400995) (lf 1400995)) (node (lf 12953559227) (lf 7822338316140471222316) (lf 12953559227) (lf 12953559227)) (node (lf 1007643) (lf 846764700405825550) (lf 1007643) (lf 1007643))) (node (node (lf 9731907717) (lf 3162411) (lf 9731907717) (lf 9731907717)) (node (lf 1053944578930204834) (lf 954875284275494988) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1630403) (lf 1135017069742981178) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 8707628896098669903892) (lf 7047258181) (lf 7047258181))) (node (node (lf 10805715081) (lf 3211601) (lf 10805715081) (lf 10805715081)) (node (lf 12953460881) (lf 1135017066924408848) (lf 12953460881) (lf 12953460881)) (node (lf 12249124504285802504266) (lf 950362884998135822) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15906726091) (lf 1044936279357980728) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269787) (lf 900827137522073616) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 837756396002197534) (lf 1515577) (lf 1515577)) (node (lf 1745107) (lf 1062977069569114216) (lf 1745107) (lf 1745107)) (node (lf 139104933028083) (lf 8781496947082539794470) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 878307492667850806) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 35738356244535) (lf 138550679355438) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 6494019603950962294798) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476885643) (lf 3227955) (lf 11476885643) (lf 11476885643)) (node (lf 11879686315) (lf 138553499082848) (lf 11879686315) (lf 11879686315)) (node (lf 8412670170696942895236) (lf 1135019269168922688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 882795697656070180) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (node (lf 8929061901273685835922) (lf 7084324427007554584600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644900102929465358) (lf 129756533358700) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726093) (lf 1099005863165591656) (lf 15906726093) (lf 15906726093))) (node (node (lf 1319061) (lf 837759151089598488) (lf 1319061) (lf 1319061)) (node (lf 16711622839) (lf 7822284265248361283614) (lf 16711622839) (lf 16711622839)) (node (lf 729159) (lf 855771899257929736) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 7010609518202224869418) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 3490065) (lf 13221666949) (lf 13221666949)) (node (lf 12416508041) (lf 1116994973108994106) (lf 12416508041) (lf 12416508041)) (node (lf 12953575607) (lf 1117005965339246638) (lf 12953575607) (lf 12953575607)) (node (lf 123709890896033) (lf 7010564466812788293646) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 43432789794827) (lf 3195197) (lf 43432789794827) (lf 43432789794827)) (node (lf 34637904994319) (lf 7379472327789397770256) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535120437257) (lf 1135043458961965128) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1098969579281874982) (lf 1908841) (lf 1908841))) (node (node (lf 1745045) (lf 3260781) (lf 1745045) (lf 1745045)) (node (lf 12684927125) (lf 7822257240352062128152) (lf 12684927125) (lf 12684927125)) (node (lf 44535523155985) (lf 950373881993625642) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 7010555471708161441828) (lf 16040911055) (lf 16040911055))) (node (node (lf 105014166282391) (lf 878307491057238046) (lf 105014166282391) (lf 105014166282391)) (node (lf 67624059232307) (lf 927836086473179180) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023575) (lf 7674611221371986198536) (lf 2023575) (lf 2023575)) (node (lf 8121147497) (lf 6936804530807277813808) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279761125512) (lf 138551351337024) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 4362543153) (lf 1135017069474545718) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 8560226076996030562318) (lf 1876163) (lf 1876163))) (node (node (lf 44531361898505) (lf 3342661) (lf 44531361898505) (lf 44531361898505)) (node (lf 91277957943849737030778894) (lf 8264961079325340647440) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8560226109437932765320) (lf 950352988990685192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 882802294725836848) (lf 15638241481) (lf 15638241481))) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091763) (lf 1135020365996212248) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573265) (lf 1044951123972915250) (lf 123709085573265) (lf 123709085573265)) (node (lf 130857454665904) (lf 8707718976887310499876) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10805780625) (lf 864785690951942188) (lf 10805780625) (lf 10805780625)) (node (lf 102816351084699) (lf 9150422824656682041388) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368537) (lf 7674701293364533772296) (lf 14564368537) (lf 14564368537)) (node (lf 16980599027) (lf 9003056039848619868208) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1138821) (lf 16577847487) (lf 8781532987974186729532) (lf 1138821)) (node (lf 1315106069726666786) (lf 109964249595950) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 139100906021037) (lf 9150512896649229615148) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056413) (lf 1044923084010487822) (lf 2056413) (lf 2056413))) (node (node (lf 13490069641) (lf 3391789) (lf 13490069641) (lf 13490069641)) (node (lf 1417261) (lf 138552156905548) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 1135020368277913658) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 7674674278363839266836) (lf 7315693605) (lf 7315693605))) (node (node (lf 14027071633) (lf 3391829) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 8265069165716397735952) (lf 1466419) (lf 1466419)) (node (lf 15906480331) (lf 116009215361044) (lf 15906480331) (lf 15906480331)) (node (lf 16040943787) (lf 936852087324147772) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269907) (lf 927848735286345744) (lf 1269907) (lf 1269907)) (node (lf 66524816023577) (lf 138549068677150) (lf 66524816023577) (lf 66524816023577)) (node (lf 1744981) (lf 6272532570977943535624) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 7231916403891613597738) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 138550680248374) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356211743) (lf 1116994970222805038) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832804045) (lf 8560054940210190172174) (lf 14832804045) (lf 14832804045))) (node (node (lf 1679499) (lf 3359031) (lf 1679499) (lf 1679499)) (node (lf 11879686309) (lf 6715299469142098378768) (lf 11879686309) (lf 11879686309)) (node (lf 6912794631) (lf 1135020368680566848) (lf 6912794631) (lf 6912794631)) (node (lf 7986815079) (lf 1071946882005975076) (lf 7986815079) (lf 7986815079))) (node (node (lf 1243039678052057092) (lf 3539297) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16443187379) (lf 9150359763266782461976) (lf 16443187379) (lf 16443187379)) (node (lf 114912858300559) (lf 950362886474530852) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906676909) (lf 6494019616045590200356) (lf 15906676909) (lf 15906676909))) (node (node (lf 1810593) (lf 918841536568459288) (lf 1810593) (lf 1810593)) (node (lf 16711688377) (lf 1135017067863932958) (lf 16711688377) (lf 16711688377)) (node (lf 581655) (lf 1062937482117349384) (lf 581655) (lf 581655)) (node (lf 16712130803) (lf 8707709972986590625834) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 2617319431) (lf 2617319431)) (node (lf 11879620745) (lf 900825489529700416) (lf 11879620745) (lf 11879620745)) (node (lf 12819292319) (lf 138553498271790) (lf 12819292319) (lf 12819292319)) (node (lf 123709823844512) (lf 7674674275065304383502) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 87420906365063) (lf 3350935) (lf 87420906365063) (lf 87420906365063)) (node (lf 25841409253391) (lf 8264916043329066860560) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135164195684672269221896) (lf 1135023668020805708) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361843598311524) (lf 846770199171924010) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 3691192343) (lf 3244399) (lf 3691192343) (lf 3691192343)) (node (lf 846777896962130068) (lf 7527136356769936703512) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 53331750395977) (lf 1098994318964588586) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960177) (lf 6936804524210208047140) (lf 16040960177) (lf 16040960177))) (node (node (lf 720663361889681550) (lf 927848736225869854) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 94902964506261946789871642) (lf 6863008545114027376684) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973385289) (lf 6936768480020026228744) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077753) (lf 8707691961886615994416) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13745036271621) (lf 3178789) (lf 13745036271621) (lf 13745036271621)) (node (lf 25841543503883) (lf 927851487487967304) (lf 25841543503883) (lf 25841543503883)) (node (lf 106115691389089) (lf 1135020368009478198) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892547) (lf 792721505279934484) (lf 1892547) (lf 1892547))) (node (node (lf 1225023080250851336) (lf 3408201) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35737416622097) (lf 7600896307069098344464) (lf 35737416622097) (lf 35737416622097)) (node (lf 1663051) (lf 950362884595482632) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 1071953479075741744) (lf 15638241481) (lf 15638241481))) (node (node (lf 10330428896601853558792) (lf 734170311808974864) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135802505339063) (lf 1135043455740739608) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101206733) (lf 1044951124375568440) (lf 15101206733) (lf 15101206733)) (node (lf 7852679219) (lf 9003074047650059616292) (lf 7852679219) (lf 7852679219))) (node (node (lf 15100813457) (lf 918828892922937388) (lf 15100813457) (lf 15100813457)) (node (lf 9224227824150620029082) (lf 7600923344060025405484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885001) (lf 8707800026287440527368) (lf 16711885001) (lf 16711885001)) (node (lf 2056427) (lf 8560136028093227171896) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1138823) (lf 16510730430) (lf 8707908141265799938108) (lf 1138823)) (node (lf 1417381) (lf 123156241842222) (lf 1417381) (lf 1417381)) (node (lf 16980123837) (lf 1135023665873322028) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 6125057700878335901710) (lf 1728667) (lf 1728667))) (node (node (lf 2885804043) (lf 3506479) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898341) (lf 1117005970372755534) (lf 33538124898341) (lf 33538124898341)) (node (lf 125907840344261) (lf 1135043458022441018) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 9002947938064399990804) (lf 15906709733) (lf 15906709733))) (node (node (lf 3422724115) (lf 3424599) (lf 3422724115) (lf 3422724115)) (node (lf 11289920813158002606098) (lf 1135030261064138768) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15906480325) (lf 1062965520469164052) (lf 15906480325) (lf 15906480325)) (node (lf 1941613) (lf 1098981673909780540) (lf 1941613) (lf 1941613))) (node (node (lf 10671579275) (lf 1116971880478433296) (lf 10671579275) (lf 10671579275)) (node (lf 1405189058732695576) (lf 1135007172259135518) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 102762089264516544363790356) (lf 7674512142180183867400) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641205973) (lf 9002803834970951778346) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 900822190994817082) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 34638576082975) (lf 954868679756480558) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810637) (lf 6789194530728616263694) (lf 1810637) (lf 1810637))) (node (node (lf 1417349) (lf 3178809) (lf 1417349) (lf 1417349)) (node (lf 8707709976289488486564) (lf 1134990678644949008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512007) (lf 1135043458425094208) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 801732003874881574) (lf 16040927463) (lf 16040927463))) (node (node (lf 14295408787) (lf 3211625) (lf 14295408787) (lf 14295408787)) (node (lf 12013838485) (lf 1008889885857529880) (lf 12013838485) (lf 12013838485)) (node (lf 1071971074416656582) (lf 950362886608748582) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9298226494919463764140) (lf 7231889378995314442276) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 990895282853200020) (lf 1116999920173121560) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 16711688377) (lf 9150512888952648220702) (lf 16711688377) (lf 16711688377)) (node (lf 1777863) (lf 6936714436824497684488) (lf 1777863) (lf 1777863)) (node (lf 2023667) (lf 8560172049193664806954) (lf 2023667) (lf 2023667)))) (node (node (node (lf 9597689991) (lf 3375385) (lf 9597689991) (lf 9597689991)) (node (lf 15637717129) (lf 927847087293972544) (lf 15637717129) (lf 15637717129)) (node (lf 35738356260913) (lf 9150422830154240180278) (lf 35738356260913) (lf 35738356260913)) (node (lf 876645) (lf 7674692289463813898254) (lf 876645) (lf 876645))) (node (node (lf 711647915559436422) (lf 3473729) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61026049810447) (lf 837748699420803088) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311039013061) (lf 1135023668155023438) (lf 119311039013061) (lf 119311039013061)) (node (lf 1621361843598295112) (lf 1044928582776586282) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 10671562903) (lf 3178869) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675118133396) (lf 7600959361861928157208) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 12396576851988690042896) (lf 950367285326413872) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906709713) (lf 9002839860469435924516) (lf 15906709713) (lf 15906709713))) (node (node (lf 855771350710796430) (lf 138551552622622) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105016045559979) (lf 8264961094718503436332) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120967257) (lf 6936804508817045258248) (lf 8120967257) (lf 8120967257)) (node (lf 1121531563521933528) (lf 7231970450385677025328) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 9740205143286557491204) (lf 3309861) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 58827026554891) (lf 1117002671837872200) (lf 58827026554891) (lf 58827026554891)) (node (lf 869299194305118384) (lf 7379562422871689527354) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 882793497827508244) (lf 1925283) (lf 1925283))) (node (node (lf 9731956873) (lf 3391821) (lf 9731956873) (lf 9731956873)) (node (lf 1369121227842879504) (lf 7379562399781945344016) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15772278987) (lf 1044951121154342920) (lf 15772278987) (lf 15772278987)) (node (lf 16712016073) (lf 882803394237464626) (lf 16712016073) (lf 16712016073))) (node (node (lf 10330573028832560971784) (lf 878296495001272336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015642742935) (lf 7379472335485979164702) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085524113) (lf 950373883201585212) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880243) (lf 6936768496512700645414) (lf 16577880243) (lf 16577880243))) (node (node (lf 123708011454617) (lf 954857689941966892) (lf 123708011454617) (lf 123708011454617)) (node (lf 1548349) (lf 1135012670756880428) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 6272559595874242691086) (lf 761939) (lf 761939)) (node (lf 139105067245805) (lf 7674701319752812838968) (lf 139105067245805) (lf 139105067245805)))))) (node (node (node (node (node (lf 90119) (lf 1139548161054703804) (lf 9003074058645175894072) (lf 90119)) (node (lf 417827) (lf 1116999921515298860) (lf 417827) (lf 417827)) (node (lf 173727132655660) (lf 9150485875051465343020) (lf 173727132655660) (lf 173727132655660)) (node (lf 679963) (lf 765699907113009166) (lf 679963) (lf 679963))) (node (node (lf 10268778631) (lf 3260711) (lf 10268778631) (lf 10268778631)) (node (lf 90068884532267569981440010) (lf 927853678659469379) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 565315) (lf 7600959380553625829434) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 6494019607249497178132) (lf 1876069) (lf 1876069))) (node (node (lf 114908697059465) (lf 3457359) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751766673) (lf 7600959357463881646096) (lf 106114751766673) (lf 106114751766673)) (node (lf 59928820162629) (lf 950349690858405902) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 855785095008075832) (lf 7181262891) (lf 7181262891))) (node (node (lf 7969822186296669536392) (lf 878304191582781456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076626847213796245654) (lf 9150359766565317345310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696403) (lf 1044951125180874820) (lf 696403) (lf 696403)) (node (lf 13724918087124272316500) (lf 7674692302657953431590) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1335435) (lf 3195139) (lf 8707908145663846449220) (lf 1335435)) (node (lf 1368103) (lf 16913031214) (lf 1368103) (lf 1368103)) (node (lf 2072765) (lf 927841584031383598) (lf 2072765) (lf 2072765)) (node (lf 6510321749) (lf 6936723447322287325198) (lf 6510321749) (lf 6510321749))) (node (node (lf 10403045515) (lf 3326257) (lf 10403045515) (lf 10403045515)) (node (lf 59927477755949) (lf 138552693776468) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172896167502018) (lf 1135017070145634368) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 828752502127525924) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1134993977716752408) (lf 12550824083) (lf 12550824083)) (node (lf 61028331806735) (lf 101165807853624) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429720636300764741676) (lf 1044949473497514064) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12684894363) (lf 878288798956634136) (lf 12684894363) (lf 12684894363)) (node (lf 12953526455) (lf 7379562407478526738462) (lf 12953526455) (lf 12953526455)) (node (lf 8117540287063797563540) (lf 801728703729385480) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549845) (lf 8560118005998136262698) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1220741) (lf 3375377) (lf 1220741) (lf 1220741)) (node (lf 12416589991) (lf 954870335869190202) (lf 12416589991) (lf 12416589991)) (node (lf 106115691405471) (lf 1117002666804314158) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 8781442890692871716878) (lf 1843297) (lf 1843297))) (node (node (lf 25840603766799) (lf 3359035) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637904994343) (lf 774698303832293392) (lf 34637904994343) (lf 34637904994343)) (node (lf 40136939708425) (lf 9150539933640156676168) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 936839992696242214) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295441557) (lf 3178861) (lf 14295441557) (lf 14295441557)) (node (lf 12416491669) (lf 1135007171856482328) (lf 12416491669) (lf 12416491669)) (node (lf 1712209) (lf 950360687853895722) (lf 1712209) (lf 1712209)) (node (lf 1958123) (lf 9002776810074652622884) (lf 1958123) (lf 1958123))) (node (node (lf 10551960982613777367054) (lf 107212987285534) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638710399019) (lf 819749693805674540) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728663) (lf 6494019600652427411464) (lf 1728663) (lf 1728663)) (node (lf 2039929) (lf 8781713122063677227050) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 13355835527) (lf 13355835527)) (node (lf 828759099600830600) (lf 1008913531800387648) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 35738222010417) (lf 9150449851752004452406) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892581) (lf 7674701296663068655630) (lf 1892581) (lf 1892581))) (node (node (lf 927828394254614662) (lf 3227973) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 91276186993368266130636814) (lf 138548129153040) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035209) (lf 1135043460572577888) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016103) (lf 828759099197292592) (lf 16712016103) (lf 16712016103))) (node (node (lf 10671546503) (lf 3252619) (lf 10671546503) (lf 10671546503)) (node (lf 34638441930775) (lf 9150503878454858579992) (lf 34638441930775) (lf 34638441930775)) (node (lf 14027448521) (lf 1098994319367241776) (lf 14027448521) (lf 14027448521)) (node (lf 130857723297968) (lf 8707709969688055742500) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 106113677910169) (lf 878304193461829676) (lf 106113677910169) (lf 106113677910169)) (node (lf 138001528610995) (lf 7600896322462261133356) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272277) (lf 8560136001704948105224) (lf 15101272277) (lf 15101272277)) (node (lf 1121530463204868280) (lf 9002857881465015205936) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 548875) (lf 1139544861982818492) (lf 7674728343549600366652) (lf 548875)) (node (lf 1466531) (lf 107214866432046) (lf 1466531) (lf 1466531)) (node (lf 12685107373) (lf 8265060173910305767468) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608356753915930) (lf 855771899660582926) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10268778629) (lf 3195179) (lf 10268778629) (lf 10268778629)) (node (lf 1053936882281627786) (lf 1008918479804039244) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663171) (lf 7600977394952135344186) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 6789194534027151147028) (lf 7047258149) (lf 7047258149))) (node (node (lf 11879456905) (lf 3244369) (lf 11879456905) (lf 11879456905)) (node (lf 1581233) (lf 7600977371862391160848) (lf 1581233) (lf 1581233)) (node (lf 12249124504285802504260) (lf 1062965520066510862) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15906726059) (lf 1062950677867495480) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080595979) (lf 918823943845543952) (lf 2080595979) (lf 2080595979)) (node (lf 35737953558553) (lf 864777994169073694) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728707) (lf 1099008065611399276) (lf 1728707) (lf 1728707)) (node (lf 16712114419) (lf 6789194546121779052586) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 927848737836482614) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 35738356244527) (lf 864793387331960878) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 6789167509130851991566) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624500363) (lf 3277107) (lf 13624500363) (lf 13624500363)) (node (lf 103915460059301) (lf 138555109433464) (lf 103915460059301) (lf 103915460059301)) (node (lf 8412670172895966150788) (lf 7822347334334842257472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 936838893184614436) (lf 15369543845) (lf 15369543845))) (node (node (lf 46730922074131) (lf 3473761) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685090995) (lf 7527046284777389129752) (lf 12685090995) (lf 12685090995)) (node (lf 100949364644900102929432590) (lf 134154579869812) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726061) (lf 1099008062188847212) (lf 15906726061) (lf 15906726061))) (node (node (lf 12684894357) (lf 878304192119652376) (lf 12684894357) (lf 12684894357)) (node (lf 136901614297241) (lf 9150449838557864919070) (lf 136901614297241) (lf 136901614297241)) (node (lf 729111) (lf 882793497022201864) (lf 729111) (lf 729111)) (node (lf 8121147447) (lf 7231970447087142141994) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221798021) (lf 3522833) (lf 13221798021) (lf 13221798021)) (node (lf 15637880999) (lf 1116999922454822970) (lf 15637880999) (lf 15637880999)) (node (lf 12953575583) (lf 138552290164782) (lf 12953575583) (lf 12953575583)) (node (lf 123709622460577) (lf 8781451897892126474254) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 43432789794823) (lf 3244349) (lf 43432789794823) (lf 43432789794823)) (node (lf 61027123601455) (lf 7527046280379342618640) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729259970569) (lf 7822347340931912024140) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 792727003643379754) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1237015) (lf 3309933) (lf 1237015) (lf 1237015)) (node (lf 16443220133) (lf 8264979098121896673304) (lf 16443220133) (lf 16443220133)) (node (lf 53331750412361) (lf 1044951123436044330) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958095) (lf 7674638258362913259556) (lf 1958095) (lf 1958095))) (node (node (lf 105014166282383) (lf 900809546275553310) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064422427) (lf 954857684640055340) (lf 33539064422427) (lf 33539064422427)) (node (lf 1108004269683425430) (lf 8560054936911655288840) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 8121147449) (lf 7010591507102250238000) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1122313) (lf 3473695) (lf 1122313) (lf 1122313)) (node (lf 1044936280432230536) (lf 138551552901184) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 11806208975238779568176) (lf 7600977392753112088630) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 738678309751390228) (lf 1876131) (lf 1876131))) (node (node (lf 44533509398543) (lf 3293511) (lf 44533509398543) (lf 44533509398543)) (node (lf 1450033) (lf 1135007171319611408) (lf 1450033) (lf 1450033)) (node (lf 8560262138234951729288) (lf 950356287525617672) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908965) (lf 936845490254381104) (lf 1908965) (lf 1908965))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 9150539907251877609496) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027448465) (lf 1062965522482430002) (lf 14027448465) (lf 14027448465)) (node (lf 129757943038128) (lf 8707800041680603316260) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 12953329817) (lf 878307491996762156) (lf 12953329817) (lf 12953329817)) (node (lf 138001260109995) (lf 1135009372221947948) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 7674728314962298044424) (lf 15101272265) (lf 15101272265)) (node (lf 16980599019) (lf 9003074054247129382960) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1204357) (lf 16779231470) (lf 8560226102284798001212) (lf 1204357)) (node (lf 10773348923200854310916) (lf 112163272884270) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16980091067) (lf 1135020367338389548) (lf 16980091067) (lf 16980091067)) (node (lf 1810587) (lf 1062937482520002574) (lf 1810587) (lf 1810587))) (node (node (lf 13490135177) (lf 3359023) (lf 13490135177) (lf 13490135177)) (node (lf 26941055131685) (lf 954876381639639118) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115941660810297348) (lf 9150539925943575281722) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 7231970434992514236436) (lf 7852564549) (lf 7852564549))) (node (node (lf 14027202705) (lf 3424597) (lf 14027202705) (lf 14027202705)) (node (lf 63225610002451) (lf 9150512881256066826256) (lf 63225610002451) (lf 63225610002451)) (node (lf 14027432133) (lf 950352989795991572) (lf 14027432133) (lf 14027432133)) (node (lf 16846250155) (lf 1044938478381236284) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269899) (lf 954852740864573456) (lf 1269899) (lf 1269899)) (node (lf 1405158271937331224) (lf 6863008537417445982238) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 64327672045589) (lf 6936615357632695353352) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028069) (lf 7674638261661448142890) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 12282290311) (lf 138551552819254) (lf 12282290311) (lf 12282290311)) (node (lf 35738356146207) (lf 138550947823662) (lf 35738356146207) (lf 35738356146207)) (node (lf 16980353237) (lf 8707628892800135020558) (lf 16980353237) (lf 16980353237))) (node (node (lf 1187973) (lf 3408183) (lf 1187973) (lf 1187973)) (node (lf 12685025453) (lf 6862873421732043227152) (lf 12685025453) (lf 12685025453)) (node (lf 98531217785703672605851654) (lf 9150539929242110165056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 1098968479770247204) (lf 7047274567) (lf 7047274567))) (node (node (lf 1243039678253408260) (lf 3162467) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12685041829) (lf 1135001674298261528) (lf 12685041829) (lf 12685041829)) (node (lf 114912858267791) (lf 1062965521542905892) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484301) (lf 6789167521225479897124) (lf 16980484301) (lf 16980484301))) (node (node (lf 1548437) (lf 927848735823216664) (lf 1548437) (lf 1548437)) (node (lf 1515673) (lf 7600977379558972555294) (lf 1515673) (lf 1515673)) (node (lf 974871) (lf 1098966279136378888) (lf 974871) (lf 974871)) (node (lf 2040055) (lf 8781496949281563050026) (lf 2040055) (lf 2040055)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 4764803079) (lf 4764803079)) (node (lf 15637815461) (lf 900827140743299136) (lf 15637815461) (lf 15637815461)) (node (lf 864796144299327646) (lf 138555109081134) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123709823778976) (lf 8781478919489890746382) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 113810124972175) (lf 3375425) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049810471) (lf 9150359758868735950864) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135754527527676485877768) (lf 1135030265090670668) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621353597059760200) (lf 855777398426681386) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3691241495) (lf 3285391) (lf 3691241495) (lf 3691241495)) (node (lf 1098981675520901284) (lf 7822284261949826400280) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 44535388905489) (lf 950357389721616432) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040927441) (lf 7674674287159932289060) (lf 16040927441) (lf 16040927441))) (node (node (lf 855771900802187414) (lf 1008913529518686238) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 94905178124558541550665770) (lf 7084369473998944649260) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901717) (lf 7674638242969750470664) (lf 8120901717) (lf 8120901717)) (node (lf 8121032761) (lf 8781478938181588418608) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 40133852274697) (lf 3195173) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827831877675) (lf 954873085252239432) (lf 58827831877675) (lf 58827831877675)) (node (lf 106115691323553) (lf 1135023666544410678) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892515) (lf 801728704534691860) (lf 1892515) (lf 1892515))) (node (node (lf 1225023082331250702) (lf 3424585) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 35737416605713) (lf 8264979093723850162192) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302231115) (lf 936823494854443016) (lf 5302231115) (lf 5302231115)) (node (lf 16712016073) (lf 1098975076840013872) (lf 16712016073) (lf 16712016073))) (node (node (lf 10330573011789929414664) (lf 878285499884830736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642841255) (lf 774706000413687838) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556881) (lf 1062965522885083192) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577896691) (lf 6494019617145101828134) (lf 16577896691) (lf 16577896691))) (node (node (lf 15101075617) (lf 918841537910636588) (lf 15101075617) (lf 15101075617)) (node (lf 9224227824150619963546) (lf 7822284272944942678060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564270233) (lf 8781587002582412951560) (lf 14564270233) (lf 14564270233)) (node (lf 2056379) (lf 8707709980683172020280) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1204359) (lf 137455464202430) (lf 8781695117560772362300) (lf 1204359)) (node (lf 15369347237) (lf 123158389325870) (lf 15369347237) (lf 15369347237)) (node (lf 12953559213) (lf 1135030262943186988) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 6272631653468280750094) (lf 2056395) (lf 2056395))) (node (node (lf 1171595) (lf 3178801) (lf 1171595) (lf 1171595)) (node (lf 59926403964965) (lf 138552290861134) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713432342661) (lf 7600959383852160712768) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 747687708834709540) (lf 16443580645) (lf 16443580645))) (node (node (lf 82814444134824463330082835) (lf 3473751) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11289920815357025861650) (lf 1135043455203868688) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15906611405) (lf 116009483894820) (lf 15906611405) (lf 15906611405)) (node (lf 59930162339885) (lf 936856485370658884) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12550660251) (lf 1116971880478695440) (lf 12550660251) (lf 12550660251)) (node (lf 12953526455) (lf 7084387480700872769566) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400632852) (lf 738678308946083848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114405) (lf 6936777505910978658346) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1122437) (lf 3227913) (lf 1122437) (lf 1122437)) (node (lf 11879637157) (lf 900827140340645946) (lf 11879637157) (lf 11879637157)) (node (lf 34638307647519) (lf 1116998268757737518) (lf 34638307647519) (lf 34638307647519)) (node (lf 2072797) (lf 6936768483318561112078) (lf 2072797) (lf 2072797))) (node (node (lf 1679493) (lf 3211577) (lf 1679493) (lf 1679493)) (node (lf 26941189349415) (lf 6346391609265000529936) (lf 26941189349415) (lf 26941189349415)) (node (lf 15503843527) (lf 9150503904843137646664) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 828753601639153702) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268876933) (lf 3228009) (lf 10268876933) (lf 10268876933)) (node (lf 16443138213) (lf 138548666023960) (lf 16443138213) (lf 16443138213)) (node (lf 936862535504150670) (lf 950367284655325222) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1957999) (lf 7674611236765148987428) (lf 1957999) (lf 1957999))) (node (node (lf 1302559) (lf 138549405089816) (lf 1302559) (lf 1302559)) (node (lf 136902151184537) (lf 1135020366398865438) (lf 136902151184537) (lf 136902151184537)) (node (lf 2023641) (lf 7674584199774221926408) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 8707800044979138199594) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134560903) (lf 3408153) (lf 10134560903) (lf 10134560903)) (node (lf 12416589961) (lf 927848738507571264) (lf 12416589961) (lf 12416589961)) (node (lf 4362592317) (lf 1135009372893036598) (lf 4362592317) (lf 4362592317)) (node (lf 876647) (lf 8560136005003482988558) (lf 876647) (lf 876647))) (node (node (lf 7600770206283894702214) (lf 3506497) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637770711055) (lf 864770297587679248) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035269) (lf 1135030265224888398) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016103) (lf 1062942981286101034) (lf 16712016103) (lf 16712016103))) (node (node (lf 10268893319) (lf 3195253) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675520786580) (lf 7822320290746845429784) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 12396644407632502259728) (lf 936845485086998576) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906709681) (lf 7010609514903689986084) (lf 15906709681) (lf 15906709681))) (node (node (lf 10805829785) (lf 94568939110444) (lf 10805829785) (lf 10805829785)) (node (lf 103916399648939) (lf 9150404810258172526636) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288921) (lf 7674674271766769500168) (lf 6510288921) (lf 6510288921)) (node (lf 1121531563521933496) (lf 7674692308155511570480) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9740205143287027277830) (lf 3326245) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90067113590792198824411146) (lf 138551888207944) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 869299194305118368) (lf 7822284280641524072506) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990851) (lf 936836693356052500) (lf 1990851) (lf 1990851))) (node (node (lf 10805715087) (lf 3440973) (lf 10805715087) (lf 10805715087)) (node (lf 1369129474381430800) (lf 7527136352371890192400) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 13893197963) (lf 1062965519663857672) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 936846589766008882) (lf 1925227) (lf 1925227))) (node (node (lf 101715631349897) (lf 89619861717008) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802505322663) (lf 7527046288075924013086) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027399313) (lf 1044951124644003900) (lf 14027399313) (lf 14027399313)) (node (lf 16846315699) (lf 7010555472807673069606) (lf 16846315699) (lf 16846315699))) (node (node (lf 8265006124671624741008) (lf 954870334929666092) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738222026797) (lf 7527172396562072010796) (lf 35738222026797) (lf 35738222026797)) (node (lf 761931) (lf 6493920524759159963662) (lf 761931) (lf 761931)) (node (lf 139105067245757) (lf 7674728341350577111096) (lf 139105067245757) (lf 139105067245757)))))) (node (node (node (node (node (lf 155655) (lf 1139548161054572732) (lf 7674701321951836094524) (lf 155655)) (node (lf 1351843) (lf 138550009159724) (lf 1351843) (lf 1351843)) (node (lf 12953559227) (lf 1135017068803457068) (lf 12953559227) (lf 12953559227)) (node (lf 1007691) (lf 792721504877281294) (lf 1007691) (lf 1007691))) (node (node (lf 110511187370119) (lf 3309863) (lf 110511187370119) (lf 110511187370119)) (node (lf 129205167038635) (lf 927853686511222860) (lf 129205167038635) (lf 129205167038635)) (node (lf 581699) (lf 8265042167208377647162) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 6789167512429386874900) (lf 7315726437) (lf 7315726437))) (node (node (lf 97317584773263) (lf 3490127) (lf 97317584773263) (lf 97317584773263)) (node (lf 12953460909) (lf 8265042144118633463824) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939109294114947140) (lf 950352989393338382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 882806692772347960) (lf 16040960235) (lf 16040960235))) (node (node (lf 7969822190145161576584) (lf 864780748316999696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076653869361651826838) (lf 1135001674700914718) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942163) (lf 1062965523690389572) (lf 942163) (lf 942163)) (node (lf 1675403390463279188) (lf 8560136018197622521894) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 1597579) (lf 3219847) (lf 9003074085033454960744) (lf 1597579)) (node (lf 56628540203047) (lf 878304194132918326) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980091053) (lf 1008906378532012078) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 7010510423617259749390) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476787339) (lf 3162419) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723173) (lf 1117015865977405536) (lf 59927477723173) (lf 59927477723173)) (node (lf 7822338331541218279556) (lf 7600977398250670227520) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 846766900637040676) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013756563) (lf 3375457) (lf 12013756563) (lf 12013756563)) (node (lf 16308986035) (lf 6715389545532692463640) (lf 16308986035) (lf 16308986035)) (node (lf 100949364644900102929465414) (lf 116011094507580) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1639370194458083372) (lf 1098992669026058320) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1269909) (lf 878296495538143256) (lf 1269909) (lf 1269909)) (node (lf 136902151184567) (lf 7527136360068471586846) (lf 136902151184567) (lf 136902151184567)) (node (lf 9003002018649834406036) (lf 828750301493657608) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 8707691958588081111082) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1351813) (lf 3440913) (lf 1351813) (lf 1351813)) (node (lf 11879637129) (lf 1008908582051905594) (lf 11879637129) (lf 11879637129)) (node (lf 12953575611) (lf 138551887462446) (lf 12953575611) (lf 12953575611)) (node (lf 6510321745) (lf 9002803819577788989454) (lf 6510321745) (lf 6510321745))) (node (node (lf 43432789811215) (lf 3391803) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189316623) (lf 6862963493724590800912) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259986953) (lf 1135023667752370248) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1044926383753330726) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220741) (lf 3195245) (lf 1220741) (lf 1220741)) (node (lf 16443187365) (lf 7084387477402337886232) (lf 16443187365) (lf 16443187365)) (node (lf 44535523156041) (lf 950362886877184042) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943823) (lf 6789194542823244169252) (lf 16040943823) (lf 16040943823))) (node (node (lf 86441664369572064459407374) (lf 878304192522305566) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064487979) (lf 837764092583591980) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023623) (lf 6936741458422261956616) (lf 2023623) (lf 2023623)) (node (lf 66528440393833) (lf 9003074050948594499626) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 11208417415) (lf 11208417415)) (node (lf 1044936280432230564) (lf 1116998271643877440) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 4362575929) (lf 1135012671427969078) (lf 4362575929) (lf 4362575929)) (node (lf 1925349) (lf 8781505941087655018510) (lf 1925349) (lf 1925349))) (node (node (lf 1187857) (lf 3260741) (lf 1187857) (lf 1187857)) (node (lf 91277957880799342247591950) (lf 7084369458605781860368) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8560262142083443769540) (lf 116009886015530) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 846773497706807344) (lf 15638257865) (lf 15638257865))) (node (node (lf 12282224791) (lf 3424633) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407855638) (lf 1135019266484568088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858284177) (lf 950362887414054962) (lf 114912858284177) (lf 114912858284177)) (node (lf 1071986469257216176) (lf 8781496945983028166692) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 123705863954585) (lf 864785690750451747) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911211163) (lf 7822257251347178405932) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 8707709954294892953608) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 8707718983484380266544) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16846348479) (lf 8560172059089269456956) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 105564055535662) (lf 1351717) (lf 1351717)) (node (lf 1548475) (lf 1135019267826745388) (lf 1548475) (lf 1548475)) (node (lf 1810643) (lf 882793497424855054) (lf 1810643) (lf 1810643))) (node (node (lf 10268844169) (lf 3244331) (lf 10268844169) (lf 10268844169)) (node (lf 8633913990596238000266) (lf 1117004870861127756) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1613893) (lf 1135019268766269498) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 6936768486617095995412) (lf 7852630117) (lf 7852630117))) (node (node (lf 14026940553) (lf 3293521) (lf 14026940553) (lf 14026940553)) (node (lf 1450129) (lf 9150503874056812068880) (lf 1450129) (lf 1450129)) (node (lf 14027432139) (lf 1071972719321268238) (lf 14027432139) (lf 14027432139)) (node (lf 16846282987) (lf 1098979474886524984) (lf 16846282987) (lf 16846282987))) (node (node (lf 3959676955) (lf 918841536031588368) (lf 3959676955) (lf 3959676955)) (node (lf 66524816023607) (lf 1008893184392413214) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990867) (lf 1099009165123027054) (lf 1990867) (lf 1990867)) (node (lf 139104664576213) (lf 6936768498711723900970) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1008913531129298998) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738356244511) (lf 927843783054671918) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980386013) (lf 6936741461720796839950) (lf 16980386013) (lf 16980386013))) (node (node (lf 1187979) (lf 3309875) (lf 1187979) (lf 1187979)) (node (lf 11611234469) (lf 138555109695608) (lf 11611234469) (lf 11611234469)) (node (lf 1630279) (lf 8265069192104676802624) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1044925284241702948) (lf 1892455) (lf 1892455))) (node (node (lf 1243006692703223812) (lf 3490145) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416606373) (lf 7822194189957278826520) (lf 12416606373) (lf 12416606373)) (node (lf 100949364644899552838074382) (lf 950352990869733412) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484325) (lf 6272640672762163413028) (lf 16980484325) (lf 16980484325))) (node (node (lf 14832378005) (lf 878307490654584856) (lf 14832378005) (lf 14832378005)) (node (lf 1581241) (lf 1135012669817356318) (lf 1581241) (lf 1581241)) (node (lf 680007) (lf 936836692550746120) (lf 680007) (lf 680007)) (node (lf 7986896951) (lf 7674692304856976687146) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1105927) (lf 3358995) (lf 1105927) (lf 1105927)) (node (lf 15637733513) (lf 138550948683834) (lf 15637733513) (lf 15637733513)) (node (lf 12819325111) (lf 1117009263874179118) (lf 12819325111) (lf 12819325111)) (node (lf 123709823844560) (lf 6936804512115580141582) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 43433863667727) (lf 3277117) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026184060943) (lf 7600833256674315042832) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874249) (lf 8265069198701746569292) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 801734202898137130) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2080579607) (lf 3342701) (lf 2080579607) (lf 2080579607)) (node (lf 16443220117) (lf 9150422813661565763608) (lf 16443220117) (lf 16443220117)) (node (lf 44535523123217) (lf 1062965521945559082) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040960233) (lf 8560081973902582349860) (lf 16040960233) (lf 16040960233))) (node (node (lf 105014032031887) (lf 900827138461597726) (lf 105014032031887) (lf 105014032031887)) (node (lf 67624059232299) (lf 1116987273641312300) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777753) (lf 8707628889501600137224) (lf 1777753) (lf 1777753)) (node (lf 8121131113) (lf 7231952435987167510576) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13745036271623) (lf 3490079) (lf 13745036271623) (lf 13745036271623)) (node (lf 1044936280432214152) (lf 918844288233209928) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 106115691421873) (lf 1135019268497834038) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925351) (lf 747685509006147604) (lf 1925351) (lf 1925351))) (node (node (lf 44533509398537) (lf 3342663) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416622125) (lf 7084387473004291375120) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262142083443769480) (lf 950357387037261832) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 1044931881311469616) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13745439023113) (lf 3416479) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091751) (lf 1135023664531144728) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 950362887816708152) (lf 123709085556937) (lf 123709085556937)) (node (lf 1990771) (lf 8707908128071660404772) (lf 1990771) (lf 1990771))) (node (node (lf 15100813465) (lf 900814494413422636) (lf 15100813465) (lf 15100813465)) (node (lf 7010609527555859234970) (lf 7379562415175108132908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711950553) (lf 8707745983091911983112) (lf 16711950553) (lf 16711950553)) (node (lf 16980598971) (lf 7231970454783723536440) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1335429) (lf 16779231422) (lf 8707800054874742849596) (lf 1335429)) (node (lf 1315106069256880132) (lf 113260637044782) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12953559213) (lf 8265096202707324796972) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 1071944681774759950) (lf 1728715) (lf 1728715))) (node (node (lf 7379382255801213173892) (lf 3408175) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538393350187) (lf 954876383787122766) (lf 33538393350187) (lf 33538393350187)) (node (lf 97926681115943859833552900) (lf 1135023666812846138) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 7674692292762348781588) (lf 7852564517) (lf 7852564517))) (node (node (lf 7674638256168252850312) (lf 3473749) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11289668611578869858322) (lf 1135020365459341328) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15906513101) (lf 950356288330924052) (lf 15906513101) (lf 15906513101)) (node (lf 15772246187) (lf 1062952876890751036) (lf 15772246187) (lf 15772246187))) (node (node (lf 1532059) (lf 954870333050617872) (lf 1532059) (lf 1532059)) (node (lf 1405189058732695606) (lf 7084369466302363254814) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 64327135043605) (lf 7674485120582419595272) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 8560081977201117233194) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 864793393975787578) (lf 15503646887) (lf 15503646887)) (node (lf 34638576148527) (lf 900825483422728238) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810645) (lf 8781415869095107444750) (lf 1810645) (lf 1810645))) (node (node (lf 1417361) (lf 3424567) (lf 1417361) (lf 1417361)) (node (lf 15906250925) (lf 7526956208386795044880) (lf 15906250925) (lf 15906250925)) (node (lf 13893181639) (lf 1135023667215499328) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 765703206855852070) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268876947) (lf 3260771) (lf 10268876947) (lf 10268876947)) (node (lf 12685041813) (lf 819738698689396760) (lf 12685041813) (lf 12685041813)) (node (lf 131405666967695) (lf 950352991003951142) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484269) (lf 6936741473815424745508) (lf 16980484269) (lf 16980484269))) (node (node (lf 1810581) (lf 954870333587488792) (lf 1810581) (lf 1810581)) (node (lf 2039993) (lf 1135019266887221278) (lf 2039993) (lf 2039993)) (node (lf 103367511432038938879508502) (lf 6272631650169745866760) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130791) (lf 9002857878166480322602) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2617368583) (lf 3293461) (lf 2617368583) (lf 2617368583)) (node (lf 12416491657) (lf 918839888039215168) (lf 12416491657) (lf 12416491657)) (node (lf 1581121) (lf 7084387493895012302902) (lf 1581121) (lf 1581121)) (node (lf 123709555343520) (lf 7010609502809062080526) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 113810124955787) (lf 3408193) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637770743823) (lf 1135001673761390608) (lf 34637770743823) (lf 34637770743823)) (node (lf 99135754527527676485861384) (lf 1135043459230400588) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196222757368004680) (lf 882798996190953514) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 3691175943) (lf 3342703) (lf 3691175943) (lf 3691175943)) (node (lf 1098981675520901268) (lf 9150449835259330035736) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 53331750395921) (lf 950360688256548912) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040927409) (lf 8560118002699601379364) (lf 16040927409) (lf 16040927409))) (node (node (lf 855771900802187406) (lf 1116999920575774750) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 94905178124558541550600218) (lf 7379517379178834346028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 8707655911099364409352) (lf 5973385241) (lf 5973385241)) (node (lf 113643491687329514818043960) (lf 9002839867066505691184) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 9739988966106397196292) (lf 3227941) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747488267) (lf 1008916278633300040) (lf 32438747488267) (lf 32438747488267)) (node (lf 106115288670369) (lf 1135030263614275638) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990891) (lf 828750302298963988) (lf 1990891) (lf 1990891))) (node (node (lf 10035389090457605750792) (lf 3457353) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11215908654132681342992) (lf 9150422809263519252496) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893214411) (lf 950373879711924232) (lf 13893214411) (lf 13893214411)) (node (lf 2040041) (lf 828760198708920370) (lf 2040041) (lf 2040041))) (node (node (lf 10330573028832560988180) (lf 878288798419763216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015642841239) (lf 6715389548831227346974) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027432081) (lf 1071972722139840568) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 6936741474914936373286) (lf 16846332147) (lf 16846332147))) (node (node (lf 106113677861009) (lf 927836092177694764) (lf 106113677861009) (lf 106113677861009)) (node (lf 9224218816401005428890) (lf 8265006130714777223212) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711884953) (lf 9002947931467330224136) (lf 16711884953) (lf 16711884953)) (node (lf 16846315707) (lf 8781496956978144444472) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1335431) (lf 8120967233) (lf 9003056046445689634876) (lf 1335431)) (node (lf 1351813) (lf 136350381572142) (lf 1351813) (lf 1351813)) (node (lf 16980123837) (lf 1135043457082916908) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 6936714440123032567822) (lf 1663131) (lf 1663131))) (node (node (lf 1269899) (lf 3211569) (lf 1269899) (lf 1269899)) (node (lf 59927477723179) (lf 138552291123278) (lf 59927477723179) (lf 59927477723179)) (node (lf 125908377215173) (lf 7822320312737077985344) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 765702107344224292) (lf 15638241477) (lf 15638241477))) (node (node (lf 10134659219) (lf 3539287) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 6346391613663047041048) (lf 12550856883) (lf 12550856883)) (node (lf 8707854109071898132676) (lf 116009886548010) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639370194860933196) (lf 1044942876427747396) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 12550627475) (lf 1116999919636250640) (lf 12550627475) (lf 12550627475)) (node (lf 1515703) (lf 8264979101420431556638) (lf 1515703) (lf 1515703)) (node (lf 134704738771141) (lf 747685508200841224) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712114389) (lf 6936804527508742930474) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 10000343173) (lf 3260681) (lf 10000343173) (lf 10000343173)) (node (lf 12416508069) (lf 918841538850160698) (lf 12416508069) (lf 12416508069)) (node (lf 11732417495893935570990) (lf 138551350525998) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 794719) (lf 7010555459613533536270) (lf 794719) (lf 794719))) (node (node (lf 1679533) (lf 3227961) (lf 1679533) (lf 1679533)) (node (lf 34637904994347) (lf 7084261372214724771856) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893165191) (lf 1135019269705793608) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 846768000148668454) (lf 15638257863) (lf 15638257863))) (node (node (lf 1253525) (lf 3260777) (lf 1253525) (lf 1253525)) (node (lf 12685090981) (lf 6863008534118911098904) (lf 12685090981) (lf 12685090981)) (node (lf 1071971074416656526) (lf 1044951123167608870) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1648378493627318350) (lf 8560054952304818077732) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10551960965571011592206) (lf 138551552573464) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16711622809) (lf 1135023664933797918) (lf 16711622809) (lf 16711622809)) (node (lf 1777815) (lf 8707601867903835865096) (lf 1777815) (lf 1777815)) (node (lf 2023655) (lf 9002947950159027896362) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11208302727) (lf 3424537) (lf 11208302727) (lf 11208302727)) (node (lf 15637881009) (lf 954868685058244672) (lf 15637881009) (lf 15637881009)) (node (lf 35738356228145) (lf 7379562420672666271798) (lf 35738356228145) (lf 35738356228145)) (node (lf 942183) (lf 8707709957593427836942) (lf 942183) (lf 942183))) (node (node (lf 927820697673220230) (lf 3547567) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 61027123585063) (lf 918813493921431568) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455598217) (lf 1135043459364618318) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 1071950180540858410) (lf 15638257865) (lf 15638257865))) (node (node (lf 12282175639) (lf 3277173) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 9150485864056349065240) (lf 1499191) (lf 1499191)) (node (lf 12396644407632368042000) (lf 1044951123838697520) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906513073) (lf 7231970443788607258660) (lf 15906513073) (lf 15906513073))) (node (node (lf 10805829777) (lf 107213926809644) (lf 10805829777) (lf 10805829777)) (node (lf 103916399648923) (lf 1135007173198659628) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901705) (lf 9002839845076273135624) (lf 8120901705) (lf 8120901705)) (node (lf 1121531563521802424) (lf 8560136023695180660784) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 9740205143287027277828) (lf 3162407) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 90068884532267570048622626) (lf 138551888470088) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 869299194305052832) (lf 9150449853951027707962) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990819) (lf 1044923084413141012) (lf 1990819) (lf 1990819))) (node (node (lf 11879456911) (lf 3457357) (lf 11879456911) (lf 11879456911)) (node (lf 1369129474381414416) (lf 7600923328666862616592) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8634004080183119200394) (lf 1098994316682887176) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 1044932980823097394) (lf 7449976939) (lf 7449976939))) (node (node (lf 6789122479188201341064) (lf 107212047761424) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7010591510958326464662) (lf 7600833264370896437278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206673) (lf 1062965523153518652) (lf 15101206673) (lf 15101206673)) (node (lf 9224480056519836713138) (lf 6936804525309719674918) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 303139) (lf 1008900885470511148) (lf 303139) (lf 303139)) (node (lf 1423172670715281452) (lf 7600959372857044434988) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 761883) (lf 6936642382528994508814) (lf 761883) (lf 761883)) (node (lf 139104664527069) (lf 8560226100085774745656) (lf 139104664527069) (lf 139104664527069)))))) (node (node (node (node (node (lf 548871) (lf 1139548160517701820) (lf 8707718990081450033212) (lf 548871)) (node (lf 1368227) (lf 138551552737324) (lf 1368227) (lf 1368227)) (node (lf 106115557187757) (lf 7600977387255553949740) (lf 106115557187757) (lf 106115557187757)) (node (lf 614427) (lf 828750301896310798) (lf 614427) (lf 614427))) (node (node (lf 13490004103) (lf 3326247) (lf 13490004103) (lf 13490004103)) (node (lf 837764100167843978) (lf 954875282128011340) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1614019) (lf 9150485882748046737466) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 6936741465019331723284) (lf 7852597349) (lf 7852597349))) (node (node (lf 114909770817679) (lf 3539279) (lf 114909770817679) (lf 114909770817679)) (node (lf 11879686289) (lf 9150485859658302554128) (lf 11879686289) (lf 11879686289)) (node (lf 12249052440094493458500) (lf 950356287928270862) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846266603) (lf 936849888300892216) (lf 16846266603) (lf 16846266603))) (node (node (lf 7969822190145161560200) (lf 878307490117713936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9076653868811560468630) (lf 819741997224280094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679955) (lf 1098994320709419076) (lf 679955) (lf 679955)) (node (lf 1675405039932047444) (lf 8707709970787567370278) (lf 1675405039932047444) (lf 1675405039932047444)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 56628540137479) (lf 864791194952532022) (lf 56628540137479) (lf 56628540137479)) (node (lf 1564735) (lf 1116992771199516718) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 8781397854696597929998) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624270987) (lf 3195187) (lf 13624270987) (lf 13624270987)) (node (lf 11068532865974057410602) (lf 138553498820704) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8412634141899923931268) (lf 9150503900445091135552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 855774099891798052) (lf 16443547845) (lf 16443547845))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 6862963498122637312024) (lf 16308920467) (lf 16308920467)) (node (lf 100948774286038799349235726) (lf 116011631378500) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484331) (lf 1062977066146562152) (lf 16980484331) (lf 16980484331))) (node (node (lf 1548443) (lf 107212584632344) (lf 1548443) (lf 1548443)) (node (lf 12416639129) (lf 7600923336363444011038) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 846764700003172360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513108) (lf 9002839863767970807850) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1613957) (lf 3457297) (lf 1613957) (lf 1613957)) (node (lf 15637815463) (lf 1008913531397734458) (lf 15637815463) (lf 15637815463)) (node (lf 106115691372703) (lf 927853678659469358) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738600517712) (lf 6936777490517815869454) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43433863553039) (lf 3178813) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060967) (lf 7084324422609508073488) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 1135030264822235208) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 1071947981517602854) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295408773) (lf 3244397) (lf 14295408773) (lf 14295408773)) (node (lf 16443187349) (lf 7379535382582227583000) (lf 16443187349) (lf 16443187349)) (node (lf 53331750412365) (lf 950367284923760682) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958119) (lf 6936768495413189017636) (lf 1958119) (lf 1958119))) (node (node (lf 105014166282395) (lf 864780749256523806) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064487963) (lf 864785690750468140) (lf 33539064487963) (lf 33539064487963)) (node (lf 1630359) (lf 7231889363602151653384) (lf 1630359) (lf 1630359)) (node (lf 66528440393785) (lf 6936777509209513541680) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13356032135) (lf 3408159) (lf 13356032135) (lf 13356032135)) (node (lf 1044931881714614408) (lf 1116999922857476160) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 4362575921) (lf 8265042165009354391606) (lf 4362575921) (lf 4362575921)) (node (lf 1990885) (lf 7674728318260832927758) (lf 1990885) (lf 1990885))) (node (node (lf 26939175854089) (lf 3293509) (lf 26939175854089) (lf 26939175854089)) (node (lf 91277957943850287122169870) (lf 7527091316375616405520) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7969930299079227113608) (lf 950350789967396872) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712016101) (lf 855780696961564720) (lf 16712016101) (lf 16712016101))) (node (node (lf 12282159239) (lf 3449251) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 9150512885654113337368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206735) (lf 950367285460631602) (lf 15101206735) (lf 15101206735)) (node (lf 130857723101360) (lf 9002857874867945439268) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 123708011454623) (lf 864785697394393132) (lf 123708011454623) (lf 123708011454623)) (node (lf 138001528610987) (lf 8264979109117012951084) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885013) (lf 8781496930589865377800) (lf 16711885013) (lf 16711885013)) (node (lf 2072827) (lf 8707908134668730171440) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1106053) (lf 16846282943) (lf 8707746011679214305340) (lf 1106053)) (node (lf 1315075282931302404) (lf 107215269134382) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 16980091067) (lf 7822347323339725979692) (lf 16980091067) (lf 16980091067)) (node (lf 1810635) (lf 936836692953399310) (lf 1810635) (lf 1810635))) (node (node (lf 110511187435657) (lf 3326251) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944578863022218) (lf 138552156643404) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 46734412161093) (lf 9150512904345811009594) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 8707655917696434176020) (lf 7315693637) (lf 7315693637))) (node (node (lf 11879587985) (lf 3375445) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 1135019265947697168) (lf 12953460881) (lf 12953460881)) (node (lf 13758980293) (lf 1098994317085540366) (lf 13758980293) (lf 13758980293)) (node (lf 16040943819) (lf 882808891795603516) (lf 16040943819) (lf 16040943819))) (node (node (lf 1302683) (lf 927831143100301328) (lf 1302683) (lf 1302683)) (node (lf 66524279136281) (lf 1116979577059917854) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728659) (lf 720654014831771656) (lf 1728659) (lf 1728659)) (node (lf 16980549875) (lf 7010555475006696325162) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 1116999922186387510) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356211759) (lf 1008908577555300398) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843421) (lf 7231889366900686536718) (lf 1843421) (lf 1843421))) (node (node (lf 1417355) (lf 3326259) (lf 1417355) (lf 1417355)) (node (lf 15906218155) (lf 6346364587667236257808) (lf 15906218155) (lf 15906218155)) (node (lf 5302198343) (lf 9150512907644345892928) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 1062939682751217700) (lf 7449944167) (lf 7449944167))) (node (node (lf 10182981044251920580612) (lf 3514795) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416606357) (lf 8264916047727113371672) (lf 12416606357) (lf 12416606357)) (node (lf 131405666967755) (lf 950356289404665892) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906676941) (lf 6936723459416915230756) (lf 15906676941) (lf 15906676941))) (node (node (lf 1548449) (lf 900827138058944536) (lf 1548449) (lf 1548449)) (node (lf 12953526425) (lf 9150485867354883948574) (lf 12953526425) (lf 12953526425)) (node (lf 974919) (lf 1044923083607834632) (lf 974919) (lf 974919)) (node (lf 7986798647) (lf 8560136020396645777450) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 1006706695) (lf 1006706695)) (node (lf 12416589989) (lf 138551552852026) (lf 12416589989) (lf 12416589989)) (node (lf 12819325087) (lf 138552692867118) (lf 12819325087) (lf 12819325087)) (node (lf 1013430876934635680) (lf 7010591488410552565774) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 87420906365067) (lf 3162431) (lf 87420906365067) (lf 87420906365067)) (node (lf 34637770743847) (lf 7822194185559232315408) (lf 34637770743847) (lf 34637770743847)) (node (lf 99135754527527676485877828) (lf 1135020369485873228) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196222757368004680) (lf 828755800662409258) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1677910023) (lf 3162479) (lf 1677910023) (lf 1677910023)) (node (lf 16443023509) (lf 1135009370879770648) (lf 16443023509) (lf 16443023509)) (node (lf 53331750412305) (lf 1071972721200316458) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040960209) (lf 8707655926492527198244) (lf 16040960209) (lf 16040960209))) (node (node (lf 105014031999119) (lf 918841536971112478) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576115755) (lf 138550008201260) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 6789194527430081380360) (lf 6510288981) (lf 6510288981)) (node (lf 8121131065) (lf 8560118009296671146032) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 40133315338247) (lf 3522847) (lf 40133315338247) (lf 40133315338247)) (node (lf 32438747504683) (lf 927851485340483656) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115691389105) (lf 8265069186607118663734) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 765699907515662356) (lf 1990887) (lf 1990887))) (node (node (lf 1225005488064806920) (lf 3375433) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 26941189365777) (lf 7527109330774125920272) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560262142083443753096) (lf 950360685572194312) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712016101) (lf 1062946279820984368) (lf 16712016101) (lf 16712016101))) (node (node (lf 31337759285257) (lf 3383707) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015777091735) (lf 1135030261601009688) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027432137) (lf 950367285863284792) (lf 14027432137) (lf 14027432137)) (node (lf 7986913395) (lf 8781713118765142343716) (lf 7986913395) (lf 7986913395))) (node (node (lf 12953329809) (lf 900827139401121836) (lf 12953329809) (lf 12953329809)) (node (lf 9224227824150620029098) (lf 7527136367765052981292) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272217) (lf 8560226073697495678984) (lf 15101272217) (lf 15101272217)) (node (lf 2056435) (lf 7674692312553558081592) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1597573) (lf 16779165886) (lf 8781587031169715273788) (lf 1597573)) (node (lf 10773348923200854310916) (lf 113262784528430) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581245) (lf 9150539918246993887276) (lf 1581245) (lf 1581245)) (node (lf 2056403) (lf 1098966279539032078) (lf 2056403) (lf 2056403))) (node (node (lf 1138699) (lf 3457327) (lf 1138699) (lf 1138699)) (node (lf 59926672416811) (lf 1008919579315667022) (lf 59926672416811) (lf 59926672416811)) (node (lf 117111747322053) (lf 1135030263882711098) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 8781496937186935144468) (lf 6778560549) (lf 6778560549))) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (node (lf 11289920815357227327522) (lf 1135023663994273808) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14832738501) (lf 950362885400789012) (lf 14832738501) (lf 14832738501)) (node (lf 9224444023324234301610) (lf 1071960076145508412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671579283) (lf 1008913528579162128) (lf 10671579283) (lf 10671579283)) (node (lf 1405189058262908952) (lf 8264961087021922041886) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 102762974726248130400632900) (lf 720657313366704136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980582645) (lf 8707655929791062081578) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 4630683653) (lf 4630683653)) (node (lf 15503515783) (lf 878307492936286266) (lf 15503515783) (lf 15503515783)) (node (lf 34638576148511) (lf 927847081589604398) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980353229) (lf 9002776797980024717326) (lf 16980353229) (lf 16980353229))) (node (node (lf 1679505) (lf 3506487) (lf 1679505) (lf 1679505)) (node (lf 15906218149) (lf 9150269686876188377104) (lf 15906218149) (lf 15906218149)) (node (lf 15503794375) (lf 1135030264285364288) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 792724804620124198) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220755) (lf 3178857) (lf 1220755) (lf 1220755)) (node (lf 16443220147) (lf 927825091356901400) (lf 16443220147) (lf 16443220147)) (node (lf 131405532717199) (lf 950356289538883622) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906480301) (lf 7010528450110397169700) (lf 15906480301) (lf 15906480301))) (node (node (lf 1810621) (lf 1008913529116033048) (lf 1810621) (lf 1810621)) (node (lf 16711622809) (lf 8265069173412979130398) (lf 16711622809) (lf 16711622809)) (node (lf 1777875) (lf 6493992579054663139336) (lf 1777875) (lf 1777875)) (node (lf 16712130743) (lf 8707718980185845383210) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2617434119) (lf 3326229) (lf 2617434119) (lf 2617434119)) (node (lf 15637880997) (lf 918841539252813888) (lf 15637880997) (lf 15637880997)) (node (lf 35738356260921) (lf 8264979114614571089974) (lf 35738356260921) (lf 35738356260921)) (node (lf 843877) (lf 7231970431693979353102) (lf 843877) (lf 843877))) (node (node (lf 113810124955783) (lf 3440961) (lf 113810124955783) (lf 113810124955783)) (node (lf 61027123585067) (lf 819734300642885648) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912455614601) (lf 9150539936938691559502) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361843598311496) (lf 936842191719497770) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 10268893331) (lf 3482023) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476094877844) (lf 1135012669414703128) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 53331750363153) (lf 950362887279837232) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040730801) (lf 8707691955289546227748) (lf 16040730801) (lf 16040730801))) (node (node (lf 855771900802154638) (lf 138549405138974) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 105016045559987) (lf 7600878308063751618604) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288969) (lf 7674647250169005228040) (lf 6510288969) (lf 6510288969)) (node (lf 136905641238745) (lf 7010609521500759752752) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 9740205138888510980100) (lf 3260709) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 1008916280780783688) (lf 58827831894059) (lf 58827831894059)) (node (lf 7121298999747529801888) (lf 1135043457754005558) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925315) (lf 846764700808478740) (lf 1925315) (lf 1925315))) (node (node (lf 1225023082331250696) (lf 3375437) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 1369129474381430828) (lf 1135009370342899728) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15772262603) (lf 936823495659749384) (lf 15772262603) (lf 15772262603)) (node (lf 1908937) (lf 846774597218435122) (lf 1908937) (lf 1908937))) (node (node (lf 10330573028832560988168) (lf 774708755769425936) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 100617327796375) (lf 7084324430306089467934) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101206729) (lf 950367286131720252) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 8707628905994274553894) (lf 16443662515) (lf 16443662515))) (node (node (lf 123705863905425) (lf 927848737165393964) (lf 123705863905425) (lf 123705863905425)) (node (lf 9224227823600260169882) (lf 9150449846254446313516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9150593986187708924056) (lf 8707908112678497615880) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16846250171) (lf 9002857885863061717048) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 8781713131959281877052) (lf 1597575)) (node (lf 1876133) (lf 136352529055790) (lf 1876133) (lf 1876133)) (node (lf 1548461) (lf 837769590141796398) (lf 1548461) (lf 1548461)) (node (lf 2056347) (lf 7674584203072756809742) (lf 2056347) (lf 2056347))) (node (node (lf 1400971) (lf 3244337) (lf 1400971) (lf 1400971)) (node (lf 33538393350181) (lf 1117009268907638868) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111478853765) (lf 8265042170506912530496) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 792723705108496420) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403094675) (lf 3359067) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 711652307095502872) (lf 12282388627) (lf 12282388627)) (node (lf 1695823) (lf 116010289201200) (lf 1695823) (lf 1695823)) (node (lf 1639370194860933164) (lf 1062957274937262148) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 12550627467) (lf 138549405024272) (lf 12550627467) (lf 12550627467)) (node (lf 12416639129) (lf 9150422816960100646942) (lf 12416639129) (lf 12416639129)) (node (lf 134704470204565) (lf 765699906710355976) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 7231952432688632627242) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 927843788759089210) (lf 11208532105) (lf 11208532105)) (node (lf 11732412989545260630046) (lf 918844280247222318) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 778319) (lf 7231916388498450808846) (lf 778319) (lf 778319))) (node (node (lf 918828891648376964) (lf 3277113) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 26941189349391) (lf 9150296708473952649232) (lf 26941189349391) (lf 26941189349391)) (node (lf 8486430125394151096454) (lf 8265069196502723313736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 855775199403425830) (lf 15638257831) (lf 15638257831))) (node (node (lf 14295441557) (lf 3309929) (lf 14295441557) (lf 14295441557)) (node (lf 12685090965) (lf 7379517368183718068248) (lf 12685090965) (lf 12685090965)) (node (lf 1071971074416623758) (lf 950356289807319082) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1648378493627318318) (lf 8707628904894762926116) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10551960982613777399830) (lf 774708756708950046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1531963) (lf 1135030262003662878) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 6936723444023752441864) (lf 1728711) (lf 1728711)) (node (lf 2023607) (lf 8707908131370195288106) (lf 2023607) (lf 2023607)))) (node (node (node (lf 13355786375) (lf 3473689) (lf 13355786375) (lf 13355786375)) (node (lf 15637815433) (lf 954870336271843392) (lf 15637815433) (lf 15637815433)) (node (lf 4362592313) (lf 7600923349557583544374) (lf 4362592313) (lf 4362592313)) (node (lf 942187) (lf 8781496933888400261134) (lf 942187) (lf 942187))) (node (node (lf 927828394321764490) (lf 3178821) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 61026049777679) (lf 1008885487811018768) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 1135030265627541588) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908967) (lf 1098971778305130538) (lf 1908967) (lf 1908967))) (node (node (lf 10671546515) (lf 3309941) (lf 10671546515) (lf 10671546515)) (node (lf 31339772796967) (lf 1135017067461279768) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858317001) (lf 1062965522348212272) (lf 114912858317001) (lf 114912858317001)) (node (lf 15638077617) (lf 7674692301558441803812) (lf 15638077617) (lf 15638077617))) (node (node (lf 12953329823) (lf 819749701120606252) (lf 12953329823) (lf 12953329823)) (node (lf 105015911276715) (lf 7084387488397454164012) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973286937) (lf 7231970428395444469768) (lf 5973286937) (lf 5973286937)) (node (lf 9187586568371679461560) (lf 8707709976285125509168) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 9731907719) (lf 3211559) (lf 9731907719) (lf 9731907719)) (node (lf 90068884478223274941366282) (lf 927853678659469347) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 869299194036617376) (lf 1135012671696404538) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1597603) (lf 1062937482922655764) (lf 1597603) (lf 1597603))) (node (node (lf 14026940559) (lf 3359055) (lf 14026940559) (lf 14026940559)) (node (lf 12953460909) (lf 9150449830861283524624) (lf 12953460909) (lf 12953460909)) (node (lf 1679437) (lf 950340894765252622) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 1062947379332612146) (lf 7315742763) (lf 7315742763))) (node (node (lf 7969714099905612644488) (lf 819744752043212816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653869361651925158) (lf 7822194193255813709854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8265082710607389065360) (lf 1071972722408276028) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007157) (lf 7010609516003201613862) (lf 2007157) (lf 2007157))) (node (node (lf 319523) (lf 1008913530458210348) (lf 319523) (lf 319523)) (node (lf 1423172670715281452) (lf 7822320301741961707564) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 778267) (lf 738678309348737038) (lf 778267) (lf 778267)) (node (lf 139104664395965) (lf 9002947957855609290808) (lf 139104664395965) (lf 139104664395965)))))))
set_option maxRecDepth 524288 in
private def p34985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x375c19d8df50f9e1bd45e64765903e00321ecc0071b92073c6e9833d065a37848328dd6800f001c6ed81cf1ba61d9422e8de908c637841ec8219040a218e04f82868ecb027c4318dc1048208640e7820505161c2c388876490c7218c6f48219000e376c102908d06be375c1ef828710c637a40038ddb211a0d7c6eb83df06ba08641028021065219d4144508d813e218c6f4821921ea073c6e98205050e0a2c3888df3058e2f1c2208bc2926b0f046f848ab80c20a2c336823890c7027c431882110fa22ac10c90f09157001c6ed81cf1ba61c2c3888df30eca0b2c1208dc103fe0d8435b822a90c7086487a81cf1ba6081444d809f05ee0b2c85c431783fe0d7c18b400790c61c44003486384ae073c003870b0ec9001e0038219077e0814144482390460032003c863000e0aaa414c1cb1b590aae11e8dc103fe0d141a18df51b321dc408c831a800f08f46e081cf1ba6081400382c5058e36546f980a50e2208641454007a11a08f46e088a7104a21fc0ff82571bde1ad411680551b2a029400388ab105224d44528821118e43d410286870ee2198437d828b055610046f050f58522073c6e9820521d2378414a82a31b9237c4879c09f078143c6102828aa1df1c4c31050ed92b625ac49c50eb813a028421181b70c421c1c39c50e9835e36b2873c5910b2a37ac872c48721c7146425550e189061a4c2ca8494a1bf0d2c6fa50dd9042229418c50db92d22292431c32d1bad20d641a8862a1b31e1409890d7905a257a86ac6fd0d5e1c7c330894312d224ca401c8030c22202a869c4870955434603385caa19f1fbc3be50cd8f9e1e02865c8e52193254c4ae50c78e3e0bdc8608944a18b1a7c352876aa18704643b8820311be23944108829114a214c4ae83190f060e3c09750c192d6227285fcdf31b2a0294820494d9062253285ec96910f922064138880a10b42146e450bb8e0e1c2431050b79b92374c83182bd06e637a2855c2f710fa25a444d50a782ce0e1284cc3db214d420e23382f68ffb25ac44541cf8476073a277c3c3079e42946eb43c18e160a2a0e7d0ab1bea073c85b431582320c5213cc2cf210637220e7c1cf1bd242ac6fa827907820cec6eb42798562073c3fe8dc9215637d485d8dc1049e376c0e78de906c242ac6fa81ff213236640528d9504a60cec02a8def1bae13bc08c8278a17708141fc828720b60cec0ca83f0a1070b7416d9082a1730a2c3888df28ffb093c6ed81cf1bd237041b090ab1bea07fc84c8d99059e0f0c129833b1bde375c35a8119045609e684f8314839f42ac6fa87fd069637846f881cf1b920a7437f8dc103fe42646cc824f1bb6094c19d8def1bae1ad4342811906be0f1418a88a711522094413887f111a08ac13c8280839f42ac6fa8dc121320ac41278ddb040a0114129833b1bde375c1af809f1b32375c08c86b503fe33d414582870cee1c5438883bf07ca37cc18a88a7104a21fc11584ef05be01346ca802b024e171c0e7853901c51ff68558df50ffa42de1a58de08ffb0fe48558df50d520ac41278ddb040a33d43ad8def20f21f4c85b8dc90e160a2414583e507ce02ac31087fd0c721ce285bd0ab1bea37040ff90991b32093c6ed833b1bae04641af83c5062a0e5485ac8a512d222e2859c30b178d42ae6e090ab04a637ba855c24f1bb61f4434386b521561b42858c48700961aac25350af8b2216546f590ad890e012c35584a8a157093c6ed87d10d0e42646cc8939104a25144ad87870f0216442ca865f1bd6121c02586ab095613fc28c871d1be142a61ef9040a14f1c2c14650a586663782851c87d1042215649b86d0905b20b442a50a192d2222284fc87f213b25ac453509784060d7c84b509b821e36b284cc1a91b59425e2779095800a0c62849c019051542462f2908f8c6a1692471c96311c509e604c8d9501fa0ac404b8045017e13fc35a82d304f237cc3a88df10e42251441289390da21f4c3e68ddb211b0d146fa508b928e42264b18874a10f1c54055828ca10b0f6c6f050839b2a37cc05290818e220a2a83fc6290bc6193a83ec20100aa0b44116506b8b7616e4835507b908603864b7886481bf037c00c80e0a0f337842328ddaa0ef014435a822ca0eb16dc0c9907381561882838c7770d361e9a6eec7d30f9a3772837c7490d0141b6052870b051d41ae325881320d3186c29c50678b6e1882832c295078a2f1247ac95711e9418e6e08dd305763722830c5eb0af2193a068c0d120b9417e2f68650a0bb063c0e8505b8e260a2a82cc3f50fef1fdc3fa8680a07340e40ec8199005513be35a822e89d313bc2dc84e8a0af121c28986ab029212aa590c0c316414156387870d0c41414e2f9818296432c7c0638b20a0a306440c9802a8db325b448846d78db2195c36b504f89e6141a826c4fb0a81412e102820704d124162e5880d0c4120ce4198904a09312d427a855f0a75411e25a853ea08b1fcc40b504389ea1472820c711051d40fe32085e1029a0e440e1903d82ee2426432896f10b1061e143828b032a1c4c38a862082fb061c2de817c87df1324248855d11c225ac48443ed87de187c1f6503b8dfe1c7a81cc15f032e076281bc19b03a540d604984eaa0670ecc0c15031831e074a817c153037d40b631285550a0d40ae04e80a10c4140a610082d7078609f2813c1fd0425) (ReplayFast.packedGroup 6 0x9dc194832b0036378411c85930d5a1b044388df312d21c044a7873e92c3082c33686750472006c194493b8e0240a222cc59308b222ce43990c105ed229e1b588278416209a13bc20b04ee209e00c8021047219bc19442778416209c11c801b00c20ca46ca8675057e09da413c66d0d820a3c6f982c11b91015e6e9820b1b82015c1629063058e0b0c6ca8df31bd2029485440579ba6015c4b488710b261c0e1958de08cbf082c0038dbb05220a4c1508dc91be2027c84c4593800e36ec14f83cb066237d21e6c6a1000e36ec0168039006a37ac6cc84870b3e438a1e5c1fd0d2a084202bcdc11ba60e24188820b000e36ec0fe887d11120cbc19583311b3237846fa8035053e083c43a8963128e209c4538dc9104a0f341e183cb1276001c6dd81fd006a083c43b895312ba1a5467b8cf312c209fc32d865f0e0608ac11687810f0a015c3d5859306ca182c459896d124125860038dbb0d2a07f4001822d0cba1ad43c28def0b2a1a646f5804721cd24ee0038dbb0d2a374c14f88a9a07637c2453c0071b7607f46e98de1053e00d4107887512c6251c34a88a70e221c2c45248a7813e0a3a452cdf11be620c637e871e904f001c6dd81fd1ba60a7c6cc8035041e21d44b188cb1b820efc41287e31b912096444887d04fa09ec32d800304591f8e1df83df1bd211641fe44ef800e36ec1488293051a37221ecc87512c6232c1fe432783fa0a4c13d4277851e37220e7c5e50b95002e3958680801307f43458216800f0864005865b001208f46ed80071b92073c6e984ef04ee0af41938de906ba42dc6eb909f1bc2118c1ec44ef801209046f7823d1bb643d42778de1069637d43e887e2904320c44b044ef839e374c004823d1bb6118c004800b0cb619641208def047a376c87a81cf1ba60bdc44f88270fa624ec368400b801209046f7800b0d5e37cc4108de1114e13bc19d8de911520dcc1df832710492086005865d0cae00241208def047a376c0038dc904020ccc1a4834b1bae36646fa81190fa22f34193835d06322294410893712b2425436b4bcd801208f46ed82411bde0d2c6fa87d121ea1f8e5e687db8fb616ec3f1400ba11a37841998dd700160c9c1ae909f800e37241008349069636646fa81190ee2437484f400ba11a37841998dd7001209046f780071b92080487a8349069636646fa87710d0e427c4108889126609fc0058660a13f002411e8ddb048237bc3e88687126e256436a90958f061304857508d801209046f7823d1bb643d40e78dd308c6229c19d8df50d0e1f442778de906e60c9c5f4c2f70da2227c463c963127522a60048373064e08f46ed82411bde37d43e890f5040a1b045e6823900360ca43bc87da864f00240038dc9039e374c102832689df001c6e481cf1ba60af42778824914f073c6e98009047a376c23183f9000e37246eb83c5104a0af41ec8de8904b073c6e98009047a42e46ed481f84fa423444443d9843e08740048241000e372487a81cf1ba6081416082bf1be63654360806104720dec1ec876b21ea278c00486c1043e09046f7823d1bb6081438286810fa62fa43c587da87b311044f59059033b067c0ce802a864f0b0415f8df3062f365436082ab80c208e2004c317065a375c10c8009111a209c4548317000e073c83182ab07b100266e0831704ae37bc35a8007039e418c6e490f500120f1419e8de08013080413e827b0cbe000c004822d213e0c6a18bc007039e418c6e08dc9040243d46ed8327103e375c1af822b10fe209444588a7118e37841e283170cbe09f2463c0071b9208041a48d9902320c643b890de903f073c6ed8dd3103e118c852481f864e001c0e790631b82372487a83331bc2207c6f886ff20ca20844638402903f073c135874d1be6073c6e9800720c6376c40f90f51b923704193870120ca4236410889b05ed4196100887d111208b4001827e903f073c2348dd2864f086410e865d039e001c8318dc11b920804193881f1bc20ccc1a48dd71b32423408c800320c9207e19381cf0cb6376c00390631b92080487a8dd308c6207c13e84ef1bd22f1c2248bc2903f073c6e98ddb08c60c9c6e0800720c6372410088891116208441288b910fe0e541148003211a375c19d87cf1be90c9e10281cf04d61a7c6e086b71be61ab432d86571bb6001c83190f51ba60d7c6eb83331bc2118c40f8029064e1a0438290c71be1207e00381cf20c6376c32d8dc1040a0d7c6eb83331bc20cec87883bf1ba6118c1ae881f1b92080487a83290ef64254410888904fe02646ca8bc7090203ec5e780bf0c6e201284acddb1b820d7c6eb83331bc2231c84a50f1839e374c85cc463000e372410090f504fa222441088c707fd42560e78dd308c643d420142ab877e0aaa846c007039e418c6e08dc9040243d432d865d0d6a09fc6f7888b111a095c41288271bb621fc454835f212a08a240fc219012e001c0e790631b82372410090f51ba6207c1df827b111222344108827118e22a4846865d0d6a37bc12b8ddb062e375c1998de108c60ffa846c097000e372410090f5039e418c40f83bf04f6222c412887f1b8241f404d8d94903f073c003906307b209ac6ed8dc11b92080404d8d9500aa207c6f0834906960ccc6cc8df51bae04643b8835f20cb0c6484f8228903f0f646ed80071b9243d40e78dd320ca)) (q (ReplayFast.packedGroup 6 0x36ec10b8dd31b920a4c1e5887312d624e4438896911120a041b5c6590cb61bfc6f880091bb61d346f783178fa61b42140c2171ba6001c6dd8dc90526082c0fe828104fa026483190b7062d09e60548620842f082c13c821706d6421210bc20b127609e44318dc9042e4212197c3370fb5085e1ec8df1079621c44b4821704160f7407e87511be61c048148dc106e6018419743dd87b237c41e5887112d222240038dbb03fa3654445870287b30f2c43889691112085c10580071b7607f437f83d90032025c04d83dd04fd0f6649d83d9042e0fac37f8279079621c44b4888907f2085c10580071b7607f404c83cd04fe370416c8373048e37cc6f786c10472006c27743d98dfe001c6dd8691079621d44b1894707c109e610b893b000e36ec0fe83bf07be0f5c6e48de105320f2c438887512d2258c444894704f237c434886ff0502025c04c8d9507b20f8627f872284f3085c1ef8dc9000e36ec1eb8de105320efc1e5887112d222241f083e3127607f467a851b04f209ec04b809907d70f646ca427999ea085c1f183e10a360f7c6e4893b041609e400c809b07bb365416c82d11be637043608373047109e61ec82791b290f6607e8829017d09e616c8702842f09e40038dbb21d2378414c8dc9042e09e449d820b000e36ec1ed809f1bc20a9449a427984f2115410b83bf080a3784170c3d9079509e610b83bf1bd224ec10580071b7607f41708dc907ba370413c908310490f7612380071b7637bc34582e11b92085c49d831d077e37a410580071b7607f41ee82390d8237cc38082d70b250f766f480091bb601840328d9505aa2f1c5e18457086237845b983dd03b10b8610b8de9127600246ed820b07b60fac6f08457063a2f4c1b08dc1178e0ddc6f9881b05c21b0c83243778d821c448498238842f37a449d80091bb6082c003821704d243a46f0845706d60c2c5ef89eb078637241448287178e258400c8011014a10e41bb903916ed37d6383851a8caf1c2c1444217927600246ed820b000e36ec1238dc106c209e432b82171bc2117c6fa8394842f082c49d82790012376c1b080071b7607f41b583cb10e225a443e82170456372435b8df30e220a22842d0e91bc1420e4b48871079541961558d9486d7001c1b58dba9beb1f3c19b8df48caf07f445c88bf12d2254c43e8877045608a432b8001042937761ae87d1072d24ee159893a86eb05641ba8452927700241488de1079641e443a896311960a44201488b8e020b6404c827e89df0024003820b06521ddc1ad8ddd09dd0cbe11c8061079621c44b488890cde08d43608df30e0224ec6f4888b00420cba445c20b000e36ec0fe8329077e0a0404b832e8e071d446f943cb800e36ec0fe83ca879b015416881fd079a08b432b865b04221c0c83243cd83fa21f443f896912d621c444582110cb241921e5c2110796083c3488df5079a37c2466c953119913be090820b000e36ec194876d0eee37d434a84ef0795419604c82d104fd40a616986b720c933de35b873e92bb18a42d248e7814a0a2a118c6331009085e43e8889046104960db902a801304940038dbb001237c410b82a505364212414c00f065f20a406c4217800e36ec19780071b760cc46fa8695024a0efc0fe821710ea258c46588e71b920f6c1ef8de11bd2116c1ff48e790ea258c4a380091be2001c6dd83311bea1a5481d4703a14221c2004c1250e06065400447038fe60492004ccf50a36002202bc92311cd002602b82b5041643cc004402da17a21c2004c0071b76372400482990e05002667b802d1b9204941df8057000e36ec0fe875b0ea237bc6f980090e0221c44b4888904fa0b4c4ae4cf7865633dc04b8dc9024a0efc02b80071b7607f46f082990eb61d446f78df30e020a04446896310ea0024197c035065e3662004c007001236ea67bc057213602fa679c63b0c41146e288851b0c412f3625b84ec92bb090c6e048a78a1e188222cc6b50da9049602b820b000e36ec1958de1024a0dae14c82a51b9237c404f870b0fc504960038dbb066237d434a832f1b3200d41958de100ae082c0fe821710e225a443e888908b20494194835d06d20dac6f48dc104623724255c2a910c508c616783c304fa09ec32d8003046104960038dbb03fa1a5401a821710ee254c429820b022e049409880290026008467a85910b2a37ac25588a71b9112ae15487e3210e199438984ab1153145c31048a78b2a37ac0038dbb03fa1a5401a821710ea258c4a388a70d4622a2453c5951bd616440148013000e36ec34a84ab21ce13fc6f886ff0e451f8e154828c88b3015c1978d99066237d43f180071b7607f434a8035042e21d44b1894708b21f346f748a5897200aa3f1c76d000e36ec0fe8695006a085c277c87712a625743c04459800e36ec34a87550eb62292193c4830b2a124a02bcdd300ae13bc1df836b0416001c6dd83270472092c3608def1be61a2c3f18dc907b60f7c6f08de9053e0b2c22c47e3800e36ec0fe829305821c042c9c8a704f90c9e1df80071b7601846ca832b1bc2164c438887512d2258c44488cb0fc6372415f8099064d1f8e0038dbb053e1f8a453c88d12c621d410844ef80ae0dac6e9820b000e36ec0fe8277114e25842778bcd0eee37d434a832b04223784439896b113a420a5e6c8a704160dac4b0828f1b92) (ReplayFast.packedGroup 6 0x108c405880523271e3c6f451918c6a06e40a38139231544c631a8589029244c28c7c7272239202e39687a11015463688a8137028a462e056802aa3131f9c44451878b2a358a8c2c15117a5460e3bf87daa30312bc82784d1103f207c47c517f8f660edc8bec7dd0fc21e2c277517b904a133a8bcc57b011e05fc2e384eca2ef19040a681bea2eb438c0bb51738fd61fa434048f392ce23ca49dc72d22e521b6436893b08d545ce3938680a2e3234c235516f8c5a446a605c545181545b63db83ab0fc145ae3a591699026205c8b3c7bf08a5459638c8806a20717a4881516388a209ea8b0c74b01a6204c2e290fca2bf160c2cc515d8e662fba8adc4f30a11456625784d2a2af23fc4215155818a2fc28a9c5e721e145463d987dca29f41245f8482b801a248c41551038f46440a8a6c14d02e9442e2a1854f0aaa2fc48858beea05f2f1c320843b205d452e25a90ce91bb03dc425c8dd109545260b89147a1c6211247fc96f11fd0f063f6840f0f2e20120bcc209078105c60bc85ab02e1079631681e52249451687188d6a1e31624878509b8b12426a1ecc58907b1450e3998800a1eb188440090f50e6613f28a0c7b50db61f6224ec49d0b4144fe3d98814a1e31e54878513d8e66410a881c5890c66440a3d8c72d0e4e1ec2823c563208d225e4ab8896a277162488151398336076289bc4d70b950dfe278862086fb0df42e4837ea26b17a40c051338c22184c1f851318f461692897c16508a240c2896c15d073e04f40c0512b8a6a037a894c30f0901449e3f387bf08922052848c589212123164b688c4916325bc45851258bde194243ac63510e9448e3f3880722431d3c409511f895e245e4b789170b6944763dc87bd0d0137260ef8dc90896172440a508f8b12423a88dc577223317ac3265117827a445631d84230371240e4ab8902a2271f9c40a511180e605da118c7a30461443e20c8888a21b0ebc0be510b8e9612d4884c4f50a71441e20c83af090144162be86528887112c3f98443102940de2279036a207050c2d251018b1a188287fc6db0dce1fa440250fd8ad614fa87dc62b0ae21932373c6e721ea1a0287cc5b102e543de2478f1aa1eb1c9c3f58800a1e7175c2ab8646888717242219036a1e318cc2d2495d8b122572437c8dd10dd43a64348365116b259c45a50e79252438e4b3885c8f631ed43d88680a1bf18ec3f684131009437627a90cf8e9614e2863c44b03a6187c40a50bf82a210dc85f50c183be37226e0c63d031a191c492896f029a10e46e04dc9889640c2432cdc910c942fe2ed863d031a41940df50b98fe21fbc34050b78b1a433a857c2d91fc142a63f9844f103542962c486310b49427e2c485a4a137125c2d050999de23b2c1698eb6a073059481c50958b121682849c63b210124b6497892ca11b18ec400508583e21942841c7e72103108c4025065921205d2831c14d10c140e60ee9030a0531f9c316880489df1b9c2774df3818203d23c9c78b0f361a023c4c7b30f121e4c3f38dee9be318ec4034def902637a63a187470d01374e2fa81809b9325bc4924dc190ca06fa67bc44702ca074a068c16301a133d6496893b925e236a49ac5f112271bcc3f048cf8bda0af2459c7ed111318dc3998806819f033c059802a90fb04f40dc4875827e06e215ec1f3105104ee22682bc826b04ec09a802a90c718bc82f48618c8210b40c681be905318bc32848259222207e4b688f08e47259c48947038fe61ecc32fc4451029196e2f6843c8b2705640c044ef8f661b6c34087f10e86204a22ec15d0301115e3c487930d0110fe497886c887b18b432843eb90ca25bc46943e38f661e741f0c5e70fb90f762ed8646842700e410943db8bca18d42d143d98c62125c2d143c3872217840bb436b813e4202170c6c50d86172a15ec7f304f71efc40a42778d0e1f343684217925e2182004c27705c20f2c0048ddb042e374c13d906304fb21cc4b5889d08d20bda13dc27b1b2a09dc6e0827d05c20f2c4388969129e085c6e9820b014a0a3c82086fb1be60a061638cf684f709dc6e0827d05c20f2c438896910fa001c6dd82171ba6082c0fe82c5079a01546e4822d0d6e37cc04f904084ef09f417083cb10e625ac49c887112d2222410b8dd30012082c0038dbb03fa09ec6f4837304ee25844138281051e36546e48099111609fc1b58df285030aac136427ba10a0a046e482171ba609f415e835d04ee0b841e5887112d22224004820b000e36ec0fe83c304f609b404c82ab1b290b8610b8dd3000e36ec14f865f1bc10b2e385809f055e0a3215ec2171ba60a046e482bd0012376c22e80071b760a4c1e5887112d2233c21e83c321090a060048ddb042e374c22e8281013e09f410b8dd304160a1c14888b307950b268608872850309f410b8dd304160b2c16490be84fb00246ed80071b76085c6e983bf04fa37a422e82811b920f6c6f0829f05c10aae35f82aa850300246ed82171ba609f46f4845d077e001c6dd820b03fa0a4c15e8281079621c4439896912d622244678825113a09ec6e082f5012e026436080e51b2a018411c80d906ba06ec21f428184fa37a410b8dd3057a001c6dd82930012376c22e83bf03fa37cc380881e84fb0efc0038dbb042e374c0fe83df1b920a4c1e5887112d222241408df305821c0413e4281800e))) (q (q (ReplayFast.packedGroup 6 0x166a064c945178d001e0f88bf5165203245fb85e1000e13143e28e91205e24a44798d5b029218d45fb909f0b4e17942468bed0fa61352748c1091bb51f160038b2901921f140b78d5b02922fdc3e78e988f8b13140038b2903ba2ddc0a6864103e22fd40648bf70bc2052481787c51ab71e8c5fc47c5925223cc74886350b22427c7ff85a70b7617942468bed1ab616bc3e284ce898b2ca40ee8b77029a07c45fa80c917ee17841c489e502ee13140ba49e59652438c494902e898b001c09489e517da0e2431a8591165207745bb814d0c8207c45fa80c917ee17841ce8bd30f5640bc4928929098a23e43ea877f213e169c2dd848d1ab540be8db862517f22fbc74ac4232311356e492892911e6131426784af17e22fe44f4c74b11431f9c40944c5805e03942628917061a161c6ad813105fa20b445049e58bca130a464d19f102514962798524898744c45fc4007965207745bb814d0c8207c45fa80c917ee17840728bf3000e160c311806b0c8e249449389290db2438c4f289e922be166c0ba848d00661f1c1c78bf9122e2f4c21184ad00a6130c03b8bed107213a42738873119216ec2de820f08063d7c74a833904820e0a4f4c06b17e6188c2c18b290bc205bc4f4877f0b2e12348178bed0986245c3d5914b97f246545e9502f8dee13a24f4c12917e63ffc2ca8bf91ff6108c1ad80b712d5279659480c917ee17840f88bf517e6188c323892921c6249c36c892501c2160c00381dd16ee0534320838902ea0e745e987ab122e014c0c584c3095e165c5f8877f17f2437c411c7e712a5062e59480e513d22794411818b205d0df618e837ca1e717143ef50e796520e241d49184a0df17143f05057a35a134a6e0c48d091e2fb437c84e881930444064496f876a25ac13686f912db1a74251496b843e087486940c981921694003cb2903e22fd42ed81dd16ee05345f98623236e0f74494838921c605cc09481090012001c1a88bc7081a25145ef40c983e22fd40ee8b770dea0c3406480cb8b4a2fca064c06b1652176c31191b7124a249c07088ff0db2032405b8bed17de123c8af816f076a3fec858826c819301ac594814d01ca27a44f284c10be21be42b284ed09d22fc4256848d10ba457c06480cb104700bc0958077104620e24b4c4b509c9259e314865092cb128484a496382c200aa373c6db0dcd217631f885c92b71c1483743ef89060fba4abc1dd21cd25562fa917e92a745848b541878412061a4a7c5f322f125162ed8dc092831abc39f4933808a415a497c5632295248e31e90f284271a5c10948ab841222aa3f1c6851061195e104865686ef08243f1431584120dda101c2030629070632081c0845307fc114431984060c6218dc203063508b60ff822c845707fc115427f840209fa141c2010505124624184908927120c249449589061252108c1fd0421149e31f85268b37160c2cd45978b06165a0e2c641038906f632081bc838719040e1452d8c7e14b2295c63f0a55149631f85248a5318fc294421583fa0852107c1fd041d212649788489077258c41d48bd92c622f2411c96b104524864b5895a91c325ac47048c992d62322428c96b10a121ce4b58872923f25ac4a248fd92ae23f2423c957108d21364b3884c91f3259c4b248ed92da23b2468c96d11f122464b688908c1725bc305411b92de046a461c96f1185224e4b78892905f2344417491d91a2255248dc8d1128123a646888e88967248c259490d9246243241fc923107d22fe4a988be90a7254c429466192d219823b2c9690ec924664b4894e8cc324cc330460b923e182a476c9210c1516d648d85b491d724742da484d923216d2259c8eb096520be47684b28237213408d400d905e00328ddc6b5045f07fc11751b982a606fe32081bea36f176c323c63d0c8d426e2f2863121351276319849ca2db17d48b643db8b120f6a870c03721c10aae10382aa9117080444548e78412239a1b5c20906d541b6104906ca0b7082482d504184124102251c487094512a624384a88efb16343be41278b1e049a11cc20704710a1e10482868b4f16242d345a38b12168a27ec48b09f9129624384a4894f121c25344bf891212fa147c209051d0a261048288851b0824146428b84120a2a6ddc0071b75375e0048dd68653082c19451b58fce44fa85bc7b9216d0b2e10482caa10f082484351b383d202cc05691b1805604d40ab817ea35f18bc0f89104a35b1b243ed51ab902a20643f887ef0e8e13bc3c987da8b33179c2cc50ff8c761e5c21190ff0fb546a62f886f3234f1ecc3f045a58bce16928c2d18502e9169631a8589029216928a1c6110371450605b8beea27b05340a88b7720722f4a878c56b0aea2fc45f784af091e1342873c0d1015a03e4488c02b02be417242ec1bd0c0e149a2b2c4b50aca13b22d2c79d0b49216e5e985a182a20f762ed863d02ee439c1ee45998c7616243ca90f10b421f648a081470d3a45cc8a184a682e3188c2c185db0c7a05c442d885d12da259c48889290b320f74246848f0a86152c5f7913d17e1420e31d87972105469637987d8a34718ec3cb8423228220144059172a32b279c4f587e70f7e465281cc451207146860a88366893b16243cf849ca33f1e7c3c68de8a33b1f9c8b1519b8fce18ec21191999016463c40351978fce465640987e70c76) (ReplayFast.packedGroup 6 0x2fb403983cb0a86216c4058bf4a3b705943df8451070145ee2d8817690171bd42c18b2923b22fb42ef83cb0a86001c563864b0ace07844058bf116ee1ea431f84af018a05348bd47c1846a1f0436351d9879615dc5fc863b17ea2ca42ed85430ade2fbc3128647124e23442b18bf109e6108c284871923af1f9c40351d580d613aa8c1c64b2261439e59485d521c61c8c87391830b35474e02c8094a3a305348e7c0c510b9473622791cb8fe620528e4c7b31015471e40a8813084e1cec0e18529238b240c43551c38a2a02fa8e0c6d911a218ec2cb877f0846202438c850aa35b41bc275480b876a1f821e5c3cb17f22f1c8e0916f000e46b43168bed17e62fbc2478b29000e2b1c03984231016128c6eb8deaa3830f2c5fc8bc70c5a45bc8dfc7330846222440591bd8c36147402384a8a35b18b45e3916f17da2b1c2a9854d17de2fc439984f50a3a011c25486a7035e200a190c7bb06421df28d1d02b017d46562da88f509a5453e06080c5229d461627c87450a7145fe317911a863f19bc3d3416182c20c7a8bdc84d205b21a4480885c922b18bc2b243cb800e2b1c5948bf517f224545f680730aae40b45f7917b1bae0f2a8bdc007158e1894491892921c623cc49386d90aae2ca403985db091e216c26a84d10b2e2fdc2d887d102ed40b65fa8007122a2fb45fc863b03f6063c4f389eb0e6640b45f9858922f31f9c310880109ee1e7c8cf90b3a23a204a824d1530f2a06ac401502d800e2b1c2ab8b2900e6063c2ed8623124624a449890e31096216c5e98bf690b7188c4f389eb10b643fa6ebc03b017e006404a491597ea24545f786251652176c0038ac70aaa191c498884b1252438c49388d10dee45e45fb81fb031e40b4274806b17a736645e98dd7018203c26ebc16508a2076248ac6f717f2001c5fa8ac70e66375c5f98915018241245f880c721661daa48ac6231652176c88586471262212c37b8007158e245417580f2a217001c8858ac68a6f415429b84fca05b2fbc3128007158e1234023902d209e02fc2788bf1013612d429d517997f2279c4f585f12345452e8b98804a28302c40154d5b895a12d46ad513d8aae442c5f64dd78bca44f26ccc151071e05da1e5cbf31bae36ec1e5814910ee36644298119006a04c242dcb2907120ea442d513d83520f62879c07301e143c62578526a10b0bac07b4d5b93ca2fc24b1c4f70c41001e8d7800682cf059c4b145658bda1932003c0070a862fd418680b717de15442a38bed17e2024437b856509d2179402390d30d461daa48acbf90e661daa488c48f22be141440fc8fd1229014e06880ff015a02cc488400780a615f400347c58c4e123c8bd915e8d9b05243d340cb899e207c28240898c5e4212003c053000e2ca45fa87c5124a23fc044814b0b6205440a68bd316ee11443df81d703a60304069861f17e243c440d40899652032c5fa85db00a61f1449490e3011205d41c7914a81132ca489e80888317057c015408982522ca45fa80530f8a2494070800701122f4c0c5903916ed062e594800717ea014c3e2892501c204a40448bd3073a279c4f58bf9222a06240df80b3084e41443df8d5a811302240c540cb97ea2fdc36680caa1e31cec29550578b7a4172065c053021a032c1da8b290bb6188c32389270db2166c8af877f091a415c5f6848f2281415e2f886f921e613aa366cbf517ee032c5948bf70d9a05bc2ed80530c46191c49488f30af643c45f646cd8196014c0038b290c460ed43668da507ba040c7ffc14b029a41745bb46cd876a1644366496f832a063c5ef80c916ed1b360358053000e02dc37a857b061a3c245f6896f09963c12044c189032a063c5ef8b77086e06fa029c053011218b45fc44c58bd61952044c0070ca6014e02980071cf613143664053898a2fcc5948053000e279c4f5812902de36b403f80890122415c1c78bd320a23ffc2de80ad00560c7e18f8126a0af001c594805302de04a46d68091011213145f98bf70bce3ffe31a85a3213e02dc6e0c6a7094d13165fa8b290bb63ffc6e080530c46191c49386d9098937065fa8bf71b823ffc3118b290bb6014c1c480071b5a191c048892712522fb436c88f321c6166c0b9877f0b62415a6e0cbf717ea188c59485db0c8e01ac6e08fff8b22014c0038b2902de36b4044809117da02dc7ff50f78c5a194a7ffcbef094a43da029c00700a63c6e317865280a7001c5fa80531cf63c6c366c14917e5014e0298fff17ee001c0728f071b5a098412a825b01223c8c7558eeb17da1b3401a916ba04e0b2417e49e589e6149a029c00713ca014c5f981491cf54586303852693cb001c09489e516ee2fe40c7911493cb04a40298bf317ea2fe4003863522c22f7c4f28625228145860ca8413037127960648b2880a72fd4003805316ee063c4f28f1b8c462ca42ed8f070c8e24a4871817502a20e745e949e58252062e88a8bf880a72fd431185910b063ffc5fb8b290bb618f4003814d1e0e191c4f28925125205d4070839d17a61eac42680b70166014c5f7818b091e13042528f1aa14f057c0934825904a1342817c6c10471370649386d922be37048a04fff800e0ed4783460b8a0a1c6440143c98792182a74cc7e7102d3a4634e84a69ab708cc8534bc78c52178c32647c5a36e18942ba8bee800f044400344c58f9e)) (q (ReplayFast.packedGroup 6 0x306c60c81ef15aa2dcc5f58bdd0c16038449291ff0aaa153c6068c1316f713d44974b79884e11e25b9c409088a2aee1d68829861611e21d2cb33000e077c56787b316f60e9422488190e762f0c4148b8116fe2aec5bc86230aae248c3a5892516fa2dcc47f8bd1895e2b16063852a905330643d988150fde206438181ef10522f4456285570a9e2b22562cac523fd2f464ff89fd1bd213bc3cd87da958b053440c8925126203844258ac5031a06f40628ac900e6105c8424ac98e962ff2562c8ff01c22f84873874b17c520a64148ac9158a188c3a58acd1586152c4a24bc38f660e9449a4b7b800e077c56791f917862e045bf8abb137e27045bc862312460ee4493830b0dea1b643ed877f0f161e6c2cb8de9091e1da43b1851516f52f0e60c80070e0607bc56a91fd17b22f545e886230aae2f0a900c41708f147fe3118646a3fb001c3818beb0c1603844928c051836188c49151fb8e9620628fcc7b3076224d28fbc79723d91bbe37787da978b45dc0e1818d01862f12842d08508f12f0e4a28bc2a3eb17240ec51f38c4625128f8c43b0186070a8f7d0b910251bc621c81c08dcb1b943788680a3db1f9c31d841d100947ae35091e98e0a1a028f3cbeb128a2f3a8f2c7f307e116ce06285b30a51478e0c681bca3c303140de4df58c72188260ac44921722052557c1ef155d2b4627b86390a3a06846fa4abb83de077c55d4acf959e2cb42ed8c14959f17542e78b2e905307bc568437f83de2b3a003c37f000e17bc414800703da0dfa8eac6a3094d463e40988150e76109c8c7852a8333066406a81d0a39f12fc2e5481f818a43c2285c597103e142a8e0c627209e207c2cb518f920e21bc0e0496792ce06f2881c0e103812fe635384a297eb2494323437f800e0dfc8818bf897e71fcc40d4bf18b8a13b25f7c4b50a712fb62e289eb8e96204a4f3c72d231d0dfe1bf8bf517f22fb45f986230b9e279c4f58e9517de154424787e72382165c48788ff17e2466c40951c18c7647928d8c047094945f62e48180a2cb011c8aec6a709514556399914f8fce42325f8c73b0e962fc4292c4af0a4944f62fa86f522170ef43f050f580c208e2873c4af239d410e2b09042a0e31ecc8be4fff90ca191a6adc08d02f92fde3f38bdf8f66204a5bbc5b90b8e060a594c6ef0d012b1e35590d2929f15543234825818a03c21bfcbf5000e024c1bf47c786a241c41ad437f97e6001c37b8bf9027a001c2f9837f02fe253c2e38159158e13b45bb856f10490dfe31d80070be6188c2e789e713d6076c0f48b77158e1f1c5f7856f229e13b427484b5096e12645f891730a9e191c1bf896f920624aa4b3c5b10a4d23c62a3852490b7011c869482597de1f1e2aa85cf0c46191c49288ff124e2344070863b0f8e158c5f884f3018a149c2d881bd031a2f7c20987ed22ca14223e3c5550b9e188c323892511fe1f1c49380070be6279c4f584e709da123434e86dd22e647023e3c4b522aa356a305c437031a46e224dc15b23610dfe27484ed093612b42df84b920a20dfc29345b38c0e06f22cdc5e312cd130e02e8264879717142a0417188a2074a064c6f50fb5001e1e58007158e2ca45fc863b23ce03248b78bed0ca2194c03985e30a8615c42b38bf317de2fc4313848f095e13cc41284d10efe23c446884230c1503265fc863b000e2b1c59489e713d62fd40b884c30b7617945f685570b36187c0c7819516ee2f7c40980c9233e18948ae88008b372fd40038ac702e2130c2f28bed0aae2ca403985bb17f20f2c4f389eb0b1218ec3f38813233e1d2c84690f50e9e006400880951b59130e261817197ea2fcc0b885b30bee442c3118b2917f2479c32389270db225bc0b885b70c46001c5fc91e70c760f2c8f1859b22be1dfc246842323d21f9c8f045b382e2001c5638b2917f217c45f680730aae216a0b8c623000e2b1c5948171031e06545bb8bdf227a03220b8c007158e05c42ab910b17d905c68f186230b062ca45fc91e70796191c492892712521b64871859b22be1dfc24690e717ee108c88a814502e22fb47ff85b30f8e05d20b8c007158e2ca43118bf923ce191c49490e717ee249c36c859b21c623cc31d807302e21f4426a4fff800e2ca431e8bf923ce18ec1e586f723d202fc04d8fff122e05cc25691d4a3d31ccc2b7851d0c362022873c6f521cd479e1e58b290bb617845fa865b17ed47963bf9080a3c72fe41e581292229478631d91150086468a8efc047094d47760a680c502e64766871902ca307026c05f48258ae2159c5f78bf1091e12bc4128596a2f317240e950f98be2469a824c6f5076a1f6a262c57709892f4e25780c5205a23cc26944d589aa134c2ca90f8901717ac3284599868e0d040dc43cb97f20f2c4058bf30b32460c5fa47b1a2ea40b22ccc80b17e616245fc863b23b22fb40038ac713ce27ac32181fb031e1664491862517de1ccc8bc45998b322fdc003864303f6063c59491d917da177c56380730796150c49487b11261202e59491d917da177c0038ac700e60f2c2a1880b17ea15c42b381e117de2fc45bb848f095e03140a684d111e640b2405c59917ee2ca48ec8bed0bbe001c56380730796150c32186230c8e07ec4948931031e1ec6871884b17a516665fc91d913ce27ac4058bf320921ec42cc480b97f22ca40038ac723b2) (q (ReplayFast.packedGroup 6 0x139a978c56b25df122c24490cea327121c2449192a5db06348f352eb8c6a168a974c5f50b1612243db92e782ba172a972c3bb0bea45428f3d1e7037d4b8e0c789c8a5c318ec96e52df82ca0e1296ec7ed032a188296dd20307e94b663cb85f5076e4542594c41708f50dde150829b1f923e7404f837692d3158c4b446098c52168a1e9c59f09510f461e9860907a11b8e3718b2897931ae43868680959b18bc8924ac395862f240618acc958703340628ac290cb21940e052d7801e006405f50e5808e1a8c8724a219442288c34052d58e22239a969c0c717754b4609b802aa407027c90152cf841608241fa50778e2e1a020ffc1ff20ed4b364288938a597027c14352c9a1b60c6a963c10501bd4b163b8831aa58706348bb44cf8bba133a91dc0350da248ec10a52c190f220fc03a52bf90a220e295ec83f10f12ea65d4848f17454aee37f827ea2b323cc8ac4403919a100a95cc32d07e14ade61b80c515b54ad60a187a6a567013c03b43c9805a4a821e3c3c707914ac634a92af8ee21e02956c05125394aae028822ea553039406f52a783520d4265fc5550a92154c65f52a58d161abc91e8210a5471abc36952a180aa0b7c94e529f875a099294ec6b704594a6e04d80daa533029482051ff8b9e47fa94bc6d3252b246c44352938bea1f82948c031204d4a3e8458720808342c4253804104d94a3626e90b0a51712bc2a585268f2b179c319879521294a263a484bb0a71137e26f869d008212a2412c5491049142e2e8850a823f1a6435087d88147047c051802aa1ab1a1486a52878b5216c43238865037d126e09f86350bd2168c84f86a7016602dc05684a7011e126c0bf5285813e0a3a941c0410d3a137c2535281827e168a887c7e7221d48be187922e899f15442674f4d9e9a3ebc7b082931fb93d367a68295053e3cf27a6cf4d05323e5293fc74b0afe1daa93ec35b24f7048419452798fce37c27a4cf8f1e920a647eb5277875a11e293ac84b1261074e0f181d2a3cf173c8f341f983f210f2939c291234549c63888288a4df0a6c73f526d802a005c88e50f58d8243d2935c6330e5a1e7c40052698a52499e2fd86468c03205c40c87bd2171127e37b849e81af180442640d581ae03540155265927e1b4a931c76b0a6a1d8a930c207040a099a92fc74b0ad61da292ec4270e764112922c5612489232640388c9100914262848926a37318d48dc525b90d6240c4348641018a12bc42686010a4d496637b84eca4af0b8411c525589f600aa1ecc5e507b1494e38484fca4a31794276524f858a3b1a926c44b08f9492e02180470b4523263f389e71191492634c8266a32341448c85247a23a2062919c09b01b9033e0c780d12466033c0ea52458e9613d43b485390dbe1bac2e291ee8d7b155c35e52438ac649063a587688cbf1fcc32f4957822a02cc4ab523f8122045291ec6d32477246c43d5239831e18e40dc44cf891e12bc31184cea46f1bdc3b452358336075290bc5bd0b8e13aa8c5c091242d429e059918a832f065c853523382be40c2918c18f037148be0f7847ca45b1b4c03b922b907e24fa914c4f30a51489e39a8806a44b186c40b418b82c6062a2b9c62b0ae5488e8bc8651244316ec2de90c6a2f3184c308844b22f2487e2258814a23f18fc88f44cfa09e470447d88f30f9a133a8f2c62b23c915e62f585790ca9465631f84af232915ce2b98652a43b17840398d98a43717840358d98a43301ac273443f887e22da1d2c3a5038946e60ca84090371142e313848f0a1541960a990652371485e37b857b09d1485614982a1053e3ec2909c29905363f7a908c14d20ca45da907c04921a51af603983dc8d771af435d85ca8a1323442844be18d362f82906c7cd0dad482e3998735017d48260a88174a2bf123c8af5207891e4702902c5670ca5480e1578178a3cb15c432947fd8ffa227224fc4b50ac613b21edc19523c9051e24f814707b547f62a38944a37b45bc31685710e6646f444451e790ca47fa8d5c54709e603348e3519b8c6e1ccc28e51938be21bcc27250e78f6646aa842c4990e5e14725fec6bf04712f960088094922317444884be387624542455c0a511552f8634c88029797112c8da4bc58e220a2a1bfc00703e60dfa1d2d1c50a550dfe00383a5224e0dfa592c09f05152b3e4588858955f158429e43c18c760f021bfc41d03be2b3c3f38bd506fe2cb45978aaf163a2c9459388890c162cac0708555124a47fa1bfd1ed083a18ec3f388070d420dfc4ff89fd13ce464c409437f97aa1f9c20e81df178a0dfc5bf8be5111230245e586250aaa25125e2cacf17aa47b420e863b0fce201c35081ef03be1e3c5ec8427178a26fc4e089e71bdd2f163f3888917c2204c5f18bc501c224948ff855513e227cc8cd4bc5829a2f125f1c97712f2466a5f0c74b17c22f8c070892523fe15542a78c0697c705348bb81c3031a03145f14be192ee25e46f44bd9883a18ec3f38807102e0eb43a8847897ab47b420e863b0fce201c3508195088a41141f991130e0a08242e0911d1787122c3104b818d521e9a5b9c3ad04d50e961d2800716e62ccc0038c1b1832077c5c286230f7e11240f78ad5027620643a58c130a9e479a5bec3a310512dce59981df170a306c5b98c19029a07bc3118ad5180a2f7460e855700e60e3c1ee4b73959e) (ReplayFast.packedGroup 6 0x8241f6542586da2052996c813265a37a2a11c6a30d424252a10c90710de06f29dbc5c50b761bdc9db541f8a8e0334914503d829a40f40de541d8f220c82a0dc05900554d0e433886b118a225c1e882e30622088c1c15141827a0ecc0be808b010641449a19140a83305340a98b42a82f00c410a53cb99124f2c646414185da0bcc571408b811605040be54158a2646c2a09c0c518e1504683d80f4a81f312c0628ae2a7934f240e0487d8c7221f2a06c2f101e9502e31a9222a81310cc60f445d873e1172a03c62f280b10340ca81b8a80740ac27e540180c203629ffd06b0e96159c30786110a72171440945258a8a14929fec49725014fee2df8620a4230e4490853f9886610c46145103a206234a9fbc62120aa13f29fac0e127e723fc2d953f1819a382a9f7c57b0ed54fb62a389e4a7d3123c9f453eb89e64f529f4c5d30c4e165a9f3c7e727894f963d2911ca7b74f6c31053e3855a4e0a9f0c6a309450e9e0ae83a70305126e94084870935109621293bca7bf1f9c9eec45310292cde0618b368f431e843c78680966f031459b53db8fe64d6c1f993d98e2a13f29ebc2f101e54f562a48526903f154c279881ea7a71704409495d8bc62572452c48911494f4642180f4a73f210c079524b8bc6492c9cf4ad9819a2b629e7c7e714b2296c9e253cd8fce26144c393c4a797123c64a4167815e059a9e4d07b01e541ae3a58567240a41ac32645ad8c8216b29e3c7bf102516b627980c50a924d2c0de85ad11da219a3d8c4af0f6141ce8398186a78b108c31d88072787279c8cb53c182921e929dfc35b0d424ca23d2c7a5211d20ae4158884a77b1f9c91353bb80ae124a9dcd0412736064c31053b7812213b29dac433085a30ba9d9c23909761b042a053b184c60aac13653af875e4c5a9d6c09b01b24eae00780bea753026c9cac05901b10c261d6830927514d1e1d6939489b7137426d9346a75307cc20e8480a74f451c07a527da4fa0d4a9d2c09b01b14e8e31a85a721224e1c8ef53a18986021c136539f8bc625746e08608a73b0694310539b81560a3a9ccc4f90c413a4626d8e90a72f06543f983f2a72b0c1424053938b7616f41c052658b7a16ec1c1934124c94e3e06285269e174e3c78553918cca19d43d3538f9cfe05bc6d8538d85524e0a42dc6a710b54e2e0a691e0a6af18d41a29356a7131efc40c53878d421a8c2d344b9897213b29c2c409088a48ba9c1c09f017d4e06187847ea6ff18d49abd09126ad4df635087a6a1671d2c859537b897a15029bcc11906354dde31a8620a6eb211c0775265846600aa259c4b324c94dce31a85a6a16724bc921861b09f21ba48595371888a4112976c43725d9130e261826ca6df10e4961536d998a01cc58b536b98d201cc5755369889211e2261c4c3012949fe93f876282c306440b05367888a11ea9b2c44908f54d8e06182ef01e546663a587e72332204a9b0c44508f104760c7903103aa026c08e535fa1ca13a2886c1eb027a44321c2c477048a0e129aec9310aaa2372874c82f087643a29adc7f320e60fca9acc38f22994d5e85885a6a6ab08141a853338bd24cca9a9c0c303814636828918ca6a312e499e534f84de0f529a6c00f002203629a5c4f3018a06f4484d1c50a4d0f0e216814d258624241e153238c5e178c9914f978dbe1bac85c4f719e9e36647cb4e339f8a408414c8f709c43397471082991c654d26244858b0b954d1e4b5826ca68b4a042f48dc126654d0e0ab8126a2fb16ec8be53418416081c1c1533f9fb23f8c2ca8e8ca67b13b4273869d21a54cee0c8820b065219ec828407d8b06189c476407b80f6000403e4d5b8766356a99cc35b06a21ddc194415b8372107c05f408582b602140bf487d832a103443e533781264cd61d9817ca66704fc8475331827a0ecc0c0530d8846201a91fc635032a1034911c1490371457e2bd923e82c7189c8af411d82c6047401552138dee02441ce826a893707a424d40538222014a3e2c5d10f891f562f087d4a3e30ee498650618d1608426ccc293242520be0a991f08b0f17846cc411b8b0e046a242c485105d12ce24284b287a71a9c1e941d382b2074a109c0a5050d05c60b2817083fb07f410944ab841212aa566c62f20c118262f1860883db07b456641f98bde07e20f3c1e724454cbe3168564893b179424e40d183ba0342996c325216d495629f853d097a4952995c18f03b606e229bc7bd0f7242e46f48816839f16240e740a78c42029c29b506183e241822c9c1db0b254ca61ad83510eee1e9a3eac7ab071e1f52993c19b0fda18dc3105325890e18d4991c1490b454c86279928aa63f29ac40e8aaca63b162c24485f50f66172a98dc79710054c660f7841d22514c5e0f78417027a05f40858480a50318d4940531586520d52989c5e30c52425220ac41509014c462e885dd153d4c3e240875d0ca54bce2bd92f2a61b0c2c37a826aa61715d48cd5309875a4c1e1858480a60b054c516530387ca1882980d285057140d62f9848709121bdc81a52ff8b161224973c7bf25cd4b7631d848b0b164b7297ecfd91cae0afc7d552fb8a86464c8cd92f9a5f2151c2a88a70a5f32a142a58a6ca337121c245919aa50317a494052f78fce122c2c5863b25eb063c31045098c4a151c279850923fd23f647e892aa5e7121c244808f0be6))))) (q (q (q (ReplayFast.packedGroup 6 0x438c47c8437071e161c85f836700d604a411190a50efe0c2c1d6826b0d921f523d8c1ab039e07aca0c81bb11fa28c45bc80c50bb221943d88c691686316c039818d037a40f43e5925a8f63031443281cf03d617645bd8b4f071e322403987b096f71eac06281bb035623f40f585d90c1610dc434886b01c2496c45a8903124a49a439d881908e211cc06f8b7b071e41964328b5e96f70d9c71c8e51058e15bc6224b798bb2190457b8aeb0c161eac0a480e110de0f644928b090c8e12bc2fc88ea946328c45bc48fda19e171447e4b798bb22c546488b690aae063466083d918e210dc1c7812920c923f647e89ea9463153c2a58b0910cb05241ec4521839e07ac0d585d90a421efc22488190e761d2c4328645161e153c667486590ca324466c8b6923e6312a432ca31029a2d3c55c8b6d1676063406291ff08722192518ca3115ee32548ff93f5124928c60c686e9018a06f4476c86b01c2240c49292688dd3063458b8ae30872479a322c4490f7e20643a58747102a186c30885430c8a2c5454e8a9b0aae30548428cc08c8b150c22487bf10321d1c40a861b0c22153c2a5899f13422c248428c148a43073c0f581ab283214845878c8d18da2a445478cd1031a10dc8f3854f0aae333c65e830b216514860e781eb283206ac2908aeb146228cc62d8c73031a19148ff8925061603849229413037919162a7855718e22dec6344521839e07aca0c81ab0dd21f945bc85c5219e23b43d585d90c8a14848848b6896f3073c0f581ab0376437447e88eda4d6105c47648fd8ac24bb2476c51f11fa23b457b8c95018a47fc49280e106160eb45bc81c291db0e3c3d585d9031a182c21b91e710d22c5c87188b524b6161c1b388ed198943763f287ab0bb206ec2a186450a424bb486e8b68a5db186c3a5853d219e4bbc40c806308e603643b480231f2d43761c787ab162a32442ab860b086e330443490e3116a161c1b388ed80d6088c3d2c6f706162dca290c6410a9e2bdc58b818d0c16160c4338869109a148447646e9839e07aca0c81ab0f4a171486786e911fb2d3c21b88fc8dd3171486781ab0dd2437493550cf89ea1584867526b99224bb466c50dd871e17142dd85d924d62c5c64a80c5031a40f403590dd26d949ae1c785c50b761eac2ec86410b06188c8ff83dd124a01ac07089170c1612bc64490dd8dee15bc27646e98b8a06ac2a186e921ba4422374c5430356153c2a5899f161226842e285c10b7618e40d0862109ee143c88e86e909c944262a185c50b762c5464885570c16330443490e30b0e01ac92c47a5839e07aca0c81ab13d6205421387a511fb2d3c55c8b6d16d206342a791e68f4b073c4f581eb283206ac3d28b17192a3364627854f018a25142fd91c68f4b0e3c0dd81cf13d606ac40980df102a11cc238842703d6506440e80bd06d60dfc47e87a523ce181c0c691c715ee031c61948fd8376037c58a8c4b01860bbc71c47a58a9e2bdc57186f1819a09bc71541cf835620742ec864303762c040fd8c7f031a073c65485550c4a191c49280e1187a141e06186f0839f063440e85d9039e31940ae87bf187a030c21c81c110d203844798925093a32d42c485e9250204fc1ec85cb091a328c256855709a201ac1d3449d8c4647fc491854f19462dec65841cf831a207453487c3263e176432081530f56182c21b886901c204f449281cf196a17a499983d90f4a1e446518de91246155c2fc925b109a32c425685612211073e320858323ce21342a1854f095a437465841ab903a07bc24e93a3035607a424e941903de20746328a690f862d5c98f85070b1218d40e781950fe64f0c31087b90b7605243d2911d1bd2044408787090ecd073e3128c7f0c16038449281cf236d141e0f781ab103a127463287ab03d250642ec8641196a160c93581950fe64f0c2dd85c10b8a141c30794391962151c8ff8925122e12bc651857b276d141e0f78cb50c4a13fc31084f102120444059933d1946154424791ff11fa141aa1cc56b219d4f3e088810f0ed54f0e3f988130e9630f48d58cb0a4d731fc0c68437039e479a284c4f72239127624e81ef2261127627f849d03de1f9c31d881d084650eca1c8807279e1c6428441ab83de20740d5926b274702dc6544231884608c2935c1ef035644c640e878d8fce18ec2118889100e295c52a93c2893b108c3d181492746200a0d5c62503de07a440e813b03562d5c63f8c3d128a073e2a88547194632c44a9861b125d06ae09d81ab08461f9c31d81ef104620744038719287614249e741ab8f7e04ec40e85d9035616f489841ab8fce204c39d863b03de16240e7943f0356068c310905524d612743c69090a87f1f9c40388050e0a1a843c6c78d287d073e31285470c8e249447f944111e212b40e7526b89fe122c3f3882324d613f40088023094e467c2d3543f90461d1ca1f5441a45214940668c34a87f296452d868081170ecc04550b7a16e37a2a1ec537102950ee3f38a5f14ba4f12a1cc7e70c764bc44a99199286f0654967543585363b42a19c0310d2208525a0c69104210f4e1c683911681012602483d2a81310c4a0454318d5612a2a17c91d110d427e2d18dc1213d356e09e8d5aa85b054c21881c2a857082c1038386a54b0a7c95251058c5a4412a14c39d21e9457e186915ea31b02cc8c654278416) (ReplayFast.packedGroup 6 0x1fcc0ca83f320e60dac2e08bf2950716ec99293e4950310cc17880c31c7929fe2c58bc294631d2c3784a2785e603ca504cb8106a1263e2a78c9a931b40847da82971fc5262e399856f0a3925fe0ca81af017a0dac1f94967895a433a4a7c20b26a924be12c876a91f30e4459e47d590a623923e5c6230b2d1ec62c7858d06511e9631c8589114e4a023cfc09320a51e3637b84e48de313d455746e988921b2620b8aba8c8b0c149b045fb819a2c522d9c5150a2214e2290c8e1127114260d886208a0f031426d4161826e058226dc5b30b6214aa24ec18d0a0d10fe27a855f17dd089603980f4837f21ac0708903124a499c29341a3861648da038c4390c8900360df87e7001a065420992dd259e4f12006c1bf0fce20740068071146a28dc9e24071801a089403881bf0fce20742ec818d0f1a18942aa8647124a249c07086d90c16068c40988150e96109c9a98c3683471f9c31d85c10b8a1efc3dc87bd1452289c62f89e70e964664846881703461dfc2138621038213e406086810a7e1e7c2b18c6127d231720d5c1c105ce225c435400d844a01c40df87e70c7606ac2ec81eb083a449c8f68bd91112109c239800d087e18942aa8647124a038424e80c3105e070c0a68b3c893b30b45048a0b233110fe3f38807191610fc4f5400d97b2109c89385d909b60384492806d0fce22244039127087e12744f5881316c2311c6358a7f15062a14540873b233e030c0068cca89b7063430592c30382030c59a449da77a1f9c4448807037610fc4f5881301be311c603874f01860bbc720443f8e4e1cb49de87e70b8210fa112c071037e1f9c31d81ab0bb2153c06284850b82089420e880711124ef43968727087f49b48d142258bb206fc3f380710a9e031424287bf103a089421f44859026205439d842711da07042fe86070c8e25bc294443f946e28d43f3863b03764f744f381af100d089603885d9031a089413ac54f0c4a191c49280e111fe1ba2112d131037d01c60df87e70c7606ac40e8071032a104c09d8bd525ba4b3c444880715b62b944f3919915f6054c8d58afc80e306fc3f3863b0356207403893cd03d61074893880723da2f643bf842708e610fc13a822513d625cc4b889e6887f260c4c0919915e1089631d82250c4a1764961886901c223e449286470a8609d43a592ef0ed2466436487d512fd09d63f38991131e4f12112c7e7111226344c59199161501c60df87e70c7606ac2ec807103d61074893880717b222249de8727084e11c414482250c4a151c323892501c209d4559860b156109d60a692c315b2070a112c1bb0a3e037c5778ae7156a2b2c56e838f0de101c60df81ab103a4f32036c625129d00360a6818d037a21ac44b8869116a438c21c85830aae176432087ab071e161c42690bf06ce01b403880ed02560894173848504ea00320e7c6810fee44020dfc1bf0356176409d849d03d6102432f844526e250641ed87a90e761d2c188843f039e31c45b48c4b071e43a20e7c54f018a073c4768925037a13562fe8646887f506455c8aeb15c62c541c7843b019a0d9421f81c2893b06fc09d81ab103a17643e1864303762c040fd931f18ca127465486250aaa191c49280e1105e30f224ec7f3032a18e424e8cb1094313d49fd90ce893b18e409d8c6502a629a43f981950a9e03140e78925093a191c65a85fb0b124a048e38621094214220e7c0c501c223fc0e1925d0b6506fe0d581cf03d6148426a86350c4a17640df8af7169e293c5268555029a191c49289290616038447f90e309b632443a587b1191201cc2c38c5b0a6f1efc224881889b72934527881f018a16cc64481c30e76179437b842710321d8ca118536837f18940c684db0aaa191c49280e111fe182c0df86e989e603144b344db8c4a267c4d08ab909b615442a38b090f622c5226dc94515c5135629081cf03d606ac31284ff0bb21ba457b8b4f149e293464a85550c8e2494493892906160eb407088ff0db223cc87184db19221ec49e58c890b2e01cc3e684d489b7053427f881f018a47442d98c89038612b439d86f7084e20643b485bb0f7e136c275921b18b51ba6312818d0f4a1ba42aa8647124a038430581bf837e0534a0c8b690f7e11248fd41bf837a06fc061842718521efc8fd8c4a8dd3267c4d08b150f622c242a886e88f631d2c859892f08e648923d2c18d0c4a13cc2a38647124a038447f86e9018a4f542d881bc8dd32ae40a686e88c8b0bbc13782e68a43073c0f581ab0bb214843d287bf0892206439d874b0c8a2c3c6468ccf018a153c47687ca8c8b06ec0d587bf039e112440c874b01be1cec0f586450f622c546488b69189606340a680c3087206f4731886b0ade211c8798cc08f63073c0f581ab0bb21ec406288ed0f962d3c0a681bd0b6617f4432c8ff124a46da3e5c18d038206f421c814d16751ec657b8ab915c606340a68439019a0e9443284af16111e9629081cf03d606aca0c87b1161e32345b28c6d0c1610dc1c787ab10d2438c45a858706ce01ac03982230f4a32f23d8c1cf03d606ac0dd88fd0f6231c458a8c9116d2182c0a4886907b2438c90e8cc08f6306ac0e781eb037623f451894190bb22de406287b10b761ea443287cb18d2316c92d91e28f9703143e58b4f191201cc25791d90b0d1f2e2ec860b24b641943058869116a)) (q (ReplayFast.packedGroup 6 0x112c5ec51d180b248ca8e7c18f03b146fe27f8591091e46c46d54909819a10cc0e09287121146e609f81eb2371435e08c85950ee204bc86b8784a3570464096519f804a005c05f51918046005405f51818d4e477a8b0c4f90a81454e00d802101b944ee95e81fca26302941475117a4ea03ca885c26d04ca017411c5109889e066c8e590450b924b540ec40a3a17a436c955865d063100f60c2818100b200f40515101918a0f42879c18d02a610dc0e2411d83520472874c6850d6a133436950dd9d4a0a4c76850a580b2025400880dca11b1fcc9ed5085814e47d2837c5e92275419620e81eb0c761e5c402861f222d40c62a191e69cc7063c53f4c9d831e460c0e84c938e962fda645c62f0c9912f629c853d097a03623eec5f50fb9320e02a82c5045907560c781d498bf3acc73585951d5130de17091ce98631c4c1444b598c761fb420988068843108498d42258aae0892550c5551ffe20ba54dc7bf10352a4e09d87bf051e1c4c4094a3f8b8e0742504c603038927760f084c48f33153c62a879913b7249426a49a983c240c24b2c7f31025218626584908f130f7c82046ed87724c1a2fec715051516ae4ee89db27ce2f3a25bca0906a90eae0c6842d0381068e3d281bb034617f40f585ab0a86153c2ab92d90f6617d454d8a9d198224d4379817b075613b427493dd096e25922d5c5fd03461bb42d591ff0f12398c54a8a9311d91e2654d8a9d12a916ae4d485ab0dda068c2fe81eb0f4a06ec49280e1093a21840a58c4b263a1ecc8aa93df0f120eac9a045ab93521bb42fe81eb034628fc49291ff0b5528fe070849d186d26a63d286ed147e29040d18c9111db1e248aa46ed83461ecc2fe80c50dda23b40c6842d03822cd44528799124a1cec8ff88130fce26a49fe8aa3154225524d4c7b310261f9c2d28cc491db03140d187b30bfa1e944d48b35124a47fc26a88a50f321cec40987e711d926a637681a30f4a109c21991b5186523b664493fd19291bb606281a30f6617f42fa81eb11da06343768b3503822494452879923fe1cec40985a514be297464e86e122151bb60d185fd03d6109c8da86ed23fe169465a48ed8bfa07ac0d187a50dda47fc63d8e6318fd1bb60d187b309b62492370c6ed0dc242e22d5ccab1cc632c226ac1c3038216ac26a450791fe038428345fd834604e40728643037607ec2fe854f0aae23b22fec643037603940fd910f0272068c2fe8b6891db47e45ac45fd8f6617f43f38c8b17bd17f632181bb01ca07ec3d984db124a47fc06281390f4a18e42fe8b4f031a070445285a523f22d6a2fec7b3084e205440c87ef0bfa10e459d479990d623b448185a90a5517f68ff89ab13522d243cc8de889b7031407088ff166a109c40c873b09b5068e0d181af2311068e00681a30a9e33720d1c00d19ba17f40c681a3001a03146188b350382249445291ff18bd30c62fe81a303d600342168cb88bfb068c0f587a5001a31f4647854f018a30c459a892523fe324c9fe8c87124622942fe81c0986310cc61841a381ca190c0dd81fb221e04e40068b708273039432181bb02d607ec887813882e7007401180d8827305ac32181bb01ca07ec09c81a302e5259624c90b880e3030c03848dd91ba24c23ccc7990bce259209cc643037603940b581fb221e04e262ec19526751f2e2e787ca82c717440b140858be60212624c7152735308e1b983df104e25841474c158c7646fa067c1dd019d2de62a6925a93d702cc8c848fd8f7e30521f7c545230106f601983ee83471ecc8678a310e9627ac2dc8489097a20643f780d908e2008c27787e082e7176c07281bb0c8607ec09c91f9034616940b941a381ca06ec32181fb027247e43d9814d0f4a068c0c6849d0c1606f406286e91845068e6418c91029a03140de81c30bfa109c8db8819124a1cec9f941398376190c07281fb11fa0034832906f01c22494435889710d2438c62e85db029a06ec32180e503f615bc09c86470a9e312481081a306161bdc39d876b00e21cdc60841398bb62de45558138a0df05348374c5da0ca06ec32180e503f6003447e814d20de33742ed8c5d199141be0c69021037941963d2800d19310f2e1e5881882e7038449281730aae31748ff8cd882e733040b98cc4914b175c62e41738a9e47fa09cc497028e0f642f280b1025204e4452921902e531762ab80c518b913de27b8716a07b16e48374c838a9e155c64147a58f4a104c8c45021818a030c6244c27886210cc6134e63827e454a665c0c5284214a2645c73b18c12dee3f98bde8f4b2dec0f581e9001a1e94635c7b322791e9631c81950fe6128466e8b1b1972153c6358c55124a47fc3d28ce098d710cc6294c61902a109c062854f090a16ac2d491c70c0e0e9262fcce127fa332262ec4af037d31562a78b34988f0334242485d8a9e03142eb8923095e24940df88ff10b930b637a87e097e71bd41364ab5819a2ad25bdc0b716f52f0e4b7852696f7190c0dd8b7b03f52e0627a937a96f71fcc222897f102d2de63118ce096c3179c8524b3d8d4e147259ac8ff01c203140e181c10b624582585c14d03851e7e1d9879e95e3030c9eb4aef8766024c37b8aca95cf17cc97f4add8fce108c31d93c5100e008c00a920a95b301149f14acb8be6485c0c14ab58866070a559c39d04d92ac621c8c54955f) (q (ReplayFast.packedGroup 6 0x1a9414880450ee2025c39c87070c4206d445640979a3a064c352863b222a40ac1a191731d9e1ab436f90cd1db2432449e827680df0a4402280bf06361a948cf919100de06cc0a481b506720d3c1a1920f044e025c14a8d1f1de63b84771902b078a1c1c39c87ed21fe12043e7846518f9025e24182010d4a0a447728d251e023bdc78c902b0ee21a4c38387390fda43fc8b984810d5a11a43e790cd18fa2564139866080df08041488045017e026c0c9809706361a9488a87390df61c1c382806f06960cec0dc863510b64e443e186f5044e120c14181551c123c5c77b8f13006e046434486af0da224dc85e87652542013c75e823f1b4d0a0e14a8e051de23b8477682d9078a1a2435782830da2231c44642279dd20a54787406f86360a443528045017e064c88a87390e0a1c1c37d937f158e01bc7748d27052a40ac0db8f0e80df064c88a809b00de089c14a815509a6382477b832d1e023c642ca899305e6039c25844d3836e0ccc690902a8963369c12c901d09021f6c65942279c0a39c47788ef305b21654627406f80de39c477981258d2648da037c097052a05540378d2b024a3c620aac0a10326344473b81b70c4101be3b886930906080401b81190b2a04c44c9884f10ae0bbc85090db0eca1984474882105060c640aa82270f5e12c487083270f060f3c2ee806f0aa61b2c26988ef11621f3c1b3431b85221c6ca228edb04020a541498f151d5e06cc0228e7f017e0d2c04d8f2b26fe0ccc7098ac71dfe3c7c08c877109061a4c2ca8037132604c4073884f10ae36c486d88e91042096418d83270f063c9c13986cb0cc1511615182a1052e3a74768804503660d2c76f868d06663b34456ce6f26fe3b7c91b8ac71da91c6e7658eef05360a7474f8ee5008a06cc73888ad0e360ccc1a58ee11de64dfca2292378b2a00dc86c48ad83660114211841706660cf44568ca91dc23b8c1af838b1d6e2d9411f817c915b39c4199834b1dc23bcc9bf8119246e22b402b90e1288b2b1c774465b83e2196aa21c0d1214d45168a2846aa69f0fec9a75441a68a12928d6c5f12359244e2f887b70752244aa1fc03b012948969128162a87701cc2a680f090db10b41c6886d0c15508604d920a884b18ec21254199aaa354c1af8d36810302048535225921e23fc2924be38f66472a3cec5e70f3a2f8a1e5d22507954ff637c93fca6a71ecc8e64655818e50320fbc1f70ca941ee9a9907b15e13ffe24e85551ffd4d4e219935287d711ac1f59062a82f01cc888846901e90ede0ed83b684631f9c11849958c761f9c0538995100d504e0a4908e8e1f1c3c27e528783e64a1aa04c5bd27754ff62f884ec90c31a2443053fb83361fcc22783f2a7eb3ebc7c282d11cb54fce0ed905ca147428c1164d959b2a132c73344779d963b9414c8e9e88231cd4208437d9ba61d8206bc86b120621a432084af019a035c296431d863a11041be8353047611da1c2c1eb070930ae00e802301b9164e105820907ed05fe0ac859304b605fa5c9c13d26692e2633a8328970f30ac5c48b9308562e1a5c4c429085e2e224e3c18f1392271c8284c2b885a502234ac695282d30866158b8b086e30829f4c15d02b2114a9f2d0550a5e13f29edc74b17bd4f5e0ca83e720e54f5603983c2a79b04ec618927110252c5e29285d70c4a2c5a896c10f01fa07426ccd12d242a36647c6512d9e8e3d8c14b8f34870b05741d7912d221a16ec1c253cb827a44341288350a03b1f4c3e7901c97df185c40a47458e8a2fba1d2c4af0a9a03141d252c78ea6374a8cac1cb258d42d61cb90b5246d448e23186d1073222fc49e50c7805e1a1c2658595092623ae29086d4906b0b1c3a0443d895e17848ca88eb0fa620d488840a78fce18ec0c781e1087a16dc2dd85bd1026029c82e41e383be11ea0ebc4190c5a448a0e9c44b082e077c0c79179037204760a2811c807b112c0f1815903a6075c86385bb00794f0e4f3875111412c5e4b7864688431cd421045658ace1592504c6411202241c426886f1411258e4b186809327264c58b53bb8c5e4eea9dbc451276d4ef631785ed277707843284dd389de1fbc5ef43b782b204f41db8dd2a76f05944d44995831e146a4c9c7e7132a264c9e251f58fce18ec45088170b821efc97a8452a37b47d440d4b3d8ae21ccc3168807100646f430d8b3c88231fb42088806a74717b43d987d8a067170c2db9032a7371cbc340537b8f361a643ed536d85ee227c44092a0a6ab1ecc40c53419402280c300533b903a2f7c60e50778b16163430a861720ed432e34990caa6371a7425452ed8a06132424852d986563b3232ac5ef0ca949b601a926ca197165419390cb0f0d4af62ca832721961e0a2acc5230ab143663b8811921b122be45788210f0149b6348926ca50f105c23e527590f216549dd526d854a20c48459026a4d74c7c554526798a6314440e8c3c87930f2410a524fa4ce3bc49278e14a4cf499c16682df1d6d499e70282c71c01497664f854d19593a4e92e803500723a4a92ece81006e3d723bcc7730ef20d6292dc119025d48de3b88318a43b1a5401a8214a27700cc89d807684ff1a2c10a40a386be028a001c887111e08b4001827e9537059454d921b8c3e0762904c38b2411485e0668153038547ee3a5911d23dd44462ef9110a3e718942aa91b6a3c7) (ReplayFast.packedGroup 6 0x1eb428085d5025603cc421884711fe046c29485ff096616d2318c68f0da5134e3478049052e0a7402d8719052234ac7728045049e0944129823b1e02369c7898ebd0066132c02886b508da0b44704809b01fa02fc27f886111be015c47490bd127e210495586d5071e01e2236c6b509961a3c94b81fe88b300dc3478273257a015c32e893f0d9d0dd649c89210f010c9e3e8868f0f0243b436b4273806e0c9a024c0490982016c74e83751d9e09cc6cf825904a208fc76c8ecb1d6a1a1435a82a30da63b4449b834b066642f486d8edf1d9a1dc484b427386ea3b3c02d8e9d009213041398edf069e0d2c19d8e6f1da23b34017816f05460464765823b1d6a0144236437580b63a74127833d1d960a8c768427380b63a7402484c104e63ad411d82411d963b6415187d11da21b5c1a48939127e39bc428883f005e05bc77842738d1a016c74e8049098201441398e6f005e05bc03c88371082246c1b08ecd06663b441518ecb04a63b643e8845886c3046405142738d1a016c74e804909820d2419c8ed11d9a0a8c1af8ecb04a63b643e886b509a646ea024c05b1d3a0d846cf827304a608ec1278ed91d6a3b3c34286b506ea3b54355804b095216440248edf0fa218c419c8ecd06be1e1c955871ba17a2562318c04b0d56012476f87d1095242c4318906f1cde2d840b7871b16b9012602586ab09521644024833b1cde3b34017816f0232496c051884e86eb09cc02d8e9d04a63b6411d8eb50d6a0d846cf8051049e3b3c01984cb06ea3b7c1a7833b1cde3b340b7811908db01e4051883686eb132c34287d1218e1b547378939067224849578ecc84e73b2c1518ed10366016c74e80451d960a8c768834b1dbe1a341b08d9f1cde00bc1ba8ed528621644199833d1d9a3b3c08c877102de04bc42788570146208475a8783048209ca1bac02f00b63a7476582a31da20d2c76f868d0b2a0dd402b893f08da3b3c86183331d9911b611e82571d6a3b6435a84cb0da50dd6017805b1d3a3b2c1518ed106963b7c346832709963b6412b8ecf066605bc86b8ecc86c3016c74e8719007e096476c868506c23b2c1518ed106963b7c11f82551d6a3b3c35a87d10da224dc49c90bd11c2320c70180f900b20c6c04a9333036613fca188e6f21c23b521b0c05b04a23a7219fd0e1006e1654141405b85420a6c765833f1b3e096c14d8719111a016c01a87ae80b70a6c38c888d0f5e083473f829b067e367c1508ecb0d221c64446821510e221dc43d90bd10a6246c78f8c4d00b6130469086d280b7042c01d82451d6a0dd404a804d00b2016c8dd905d081a105c1ae836108a63b4a1bac2451d6a00ec0b580831e56027404d8e0300aa46ec1ae835f06c23b3476983d708da0dd40e884529e5710348d5812d1d9a045c002820b005646ec33d835d06513c7e14d82a11d960cfc12f8d9e9a4f13fc2484d218d6a091475a4d1189ba510404a433f841a0cfc73f87191e3e3484018829b05423b2c348943310ee21e44298057107e4bb476b8d1110c21d7c76c4d11806222340d98d1102de04b40998005091e01e219fc719041a3c7c690829b0d2222341a0833f0656349c6888ecd243a16543b8887721921e1278fc29b0e32223478f81b31a2205bc7678f2b06823b7a795c29b0e32223478f81b31a2205bc76792d90e3222340d98d11243a21dc86492b10e322234150829b036634447658f1f02de3b3c12e87cd18993c9e08c92c49e3f0a6c38c888d0f5e0a6c3488719008e00c410a887710f2214c41f8ef1098204cc2c8931b094a313438dc5130e353bfe0d386209de301e4002812c9a4334847544e7f9d460a6c7674d2b9d3a3abc14e8ea49a4f3b7c14d8f2a9a433c7c14d8ed49a2349bc7374c4d9db20a6c79348c78d3a22b602384a72122434a446c88d054a50d2446cedb05323c523eac6b521451ebe0d98e6e8e37133476b46cb8daa48ac03c44d3a52a1b52258c14926fd11de23b8f0d0fa63ca223bc7cf0f9a3c22139c7d11db1064e29086d6812f19d439c406f86360a44037809704e611dc0db81a7032642ec211873888ef11dc14a90dc832706dc0c942739a3e0a4c68d4193836609cc35181931d520a4c77442739ce20a4c73541938d421a643418291006e064c7798e9f1dda09cc6d08695099649d2139c03b017e0064139921c85071f5409942738b2a00dc43b887910a6015c099832702d6089e260809483271a8434c868305263ab475982271b3600ec0c94227806e132c1938057127e48320c9c29103664e1c35186a10526317c4c982ef1d661a647568683017e026c6ff80eb1d561d3c75887cd0e021abc368893702ab246439f409780de0a4418d8d1d1d963a7414f8ed1036606dc0d38e6f006a42ec04b87390d061a6435086a31db23b7c76a8595042a21dc43c885300ae04cc193816b0982132c6eb8d9e812f0a7c2118ed080df0a4418d80450d4a02fc0c9806f1a3a43ac04b8ed52816434a04bc06f05220c6c02286a5017e34748758ed10136380c7658193012e0d3c1a28e6f222a06e476787390c6a1c149c88edd0f861bd476c86890d5e1b44891893702de42f46cf92a1047e3ad204bc06f1dbe0a4402280bf0136380c765831b233e464404b8ecd06720cb4737937f1d9e16544c982ef01ce367c12c8ed90fb61f4c62640979dbe1a4c68e80a10326)))) (q (q (ReplayFast.packedGroup 6 0x366c0b7802f009e01e441c883d10a222fc09991ab0b223a8442d877b1d663774194412f84e2046c0248297050604bc7748f0506963c841298f1d0fa206cc73c83331df204643b8868d069222bc18c434986be08ec760412f850609c4024829700b6012c1a4834b06660dd47718ef31ce23b8434687710232103c77585851dda09641208da11d6e05bc017836100a220dc4278079025e13042c894308b0b04643b8868d0fa216146d0823f1d6e1ad41af86d10632427449c45858fa20464266816f005e1b5c49c88510259103e02585131d2242c4563928d00de3bb426085911b4203943e8878302de01ec41f895e86eb1aac199834b06920944129823b06ea103c7918f071df63c946dd8e7b1d860d7c3e8816f023242d2207c51311590dd611d825304a20ccc1a583490dfe0dd473e8f291dfa36bc7848ec502de00bc346836100a2250c41b807500f2154c38e437584760944199834b06921a1420785010b0a3b2475c84cd0dae1dc41ba440f8d0a1ad42078da51b2e36cc6d187d10407080c42a440f8d6a133402890e9126e24fc85e90db107e07fc117826f081e0d7c73a8f271e19103e77a83131ce50a0e138811b00920a5c14e82911e1e3b94780825104a608ec6d38f131d7a1ad402882831e2213348748937127e42f441f822f06be3bdc19c8e77062705bc0178078850701140898513158e02fc4998635013a06e2138c11b00920a5c14e805b0e320a441388d2b049e3b92138c33d06261a1474f8ea9008e103c1388eab0a2602fc0db81b30142026c6ff828304863a6c35a82d103fe221c48d84d309821b4a269c4a51b82257484f857f0b721d5c2a0427184e2103c68d8685099a06dc0d3812b04863a6c24a90e91d6224dc85e81ff059e203c75344958d5e1b4c49b90bd05a607fa207c685021603f40898eab1b3637fc266831b04863a6a18dc6b50da64a5483e4313867a3a7c12e8eac8257011c45391a28237012414b805b09a6046c0958313067a00cc34786ff1d3e3ab43af85fe862704ac035811b09a6012402d83131cfe3ab424a817d1cd605bc14b8e9f00660c6c19b8ea10232028e051884f0259028e12380a31d350c6e14b8e9f00661a3c18d92ed0ebe3aaa18dc48d18be3acc735816f0d1e0c6c14b8e9f16da239486488df217a106420787870f0a2d4c5a4865d071a09bc11584b3848e3a6a24ac1b309a511661008099009e1d92189c12b0236134c18981b306963ca478480331cfa05bc22c83331df9116634790d6862704ac2698049052e0d24019868f0696094c1998ee31ce23bcc770816f21ad04ae08d84d300920a5c09583131b42094c6d7431384b20d2c7948349066639f41898efc8257016c024829702363a7c6cd825f1d59046e2698049052e016c08d84cb036604ac141c33d1d3e09c612d8d9a8257046c2658049052e016c0958e6b1b2e0944738412b8236131c26584c109a612342418049052e016c01b812b1d3e39fc13884591d420cdc7598c5f0fa2366c01d82971d3e00dc1488501092a37fc259805909fe0254870816b0505125635a868f05a2015485144599b3600ec100811908b246ac0b580950a02013402c86b51bfe41f404c882a88b3213c101d0db217a140435a835f045609bc10143278ff61ffc8d1850d1dfd0c6e0db85a68257046c26584d300920a5c1a5812b1de609446d9412b8236132c0248297025636941288ee28257134c199811b099604ac18982511b450c4e347923684e3042c0898dac8257165401b811b098e132c3478049052e1c646d08eeb1dc20434861831b09fe125208dc4d30092016c08d8033006e1984095829704a21162095c29704e2368208dc4d300920a5c02d811b0cba1ad4095811b0d6a1974269832700b6012414b86ff09a6046c18986b50a02013c357868f1d363ac41218e7f0b6a4bb43ab8eaa8b6b23a4420807902de1982189c6af0d6a1a3c18985010b6a37fc74d8eb101fa018491985350bff3aac28192ed00ae252c38e45b58d6a1974193c24f04763aec1a583271d910c4e35a865d02573a7c75b823d06963b8c1938ef28237134c024829700b604ac08d83131d3e09c475b8459047a0d2c7718ef30fa2431c0d98e70862704ac08d84d30d1e0a44189823b0b0a380436a8045013603f449c80bf11c2349a189c05b0256046c34780490dfe37fc74d80fd00c2090c73f92330626124402b893f0fa61b52189c51f1bfe1a3c2818eab0da614d449b8eb112321cf2095c31309a61a3c24180490402016c04c907d0c6224dc49c893f11c220fc249849109fe16d4280804f00f21d9409585ff047619860d98e6a8bff06cc73645b580920a5c02d8e9f1d6e01bc11f80e5256636822c2c24f04763aec3e8834b1d9114062808d9d0476366a280c24504a23a6a189c68f252d046e08d846d09a61a3c024829700b60a4422c827104a2096c2598e7f09fe12440d988df11ca015c73590bd10a624fc116822b0daa00141c7812c84e33a7c12a834b1dc606cc77983131ce1046e269868f00921bfc14b820100b60a4413882d105a6046c22c86d31272238424884ff0a0612cc037810d1dd512ce1288dff0076042c8c144599b3636841278da5069606cc6d98d9706271f4422c411b8d1e120c0288631126e24e449f90bd0cc21d94470883f255616149768861092601e403b81510626) (ReplayFast.packedGroup 6 0xf40038357007a001c13887b30fc216e43bf8935180a2814503878b0f3637a499d861b2872304c2a591ff124e1b643e580b7091e303201ec4550c461644138847f17ba035c01e8b3306fe12445c2844b088648845f58bcf22a210d460e838f1e05124601e8b330cc22b542c8862308fe2f740a8827109221ea43d5865f183a2fac49a8437031a30142ab91e68cc311542c8871d007b1644311847f01ae2f745028a0704e200f49728b85183a1eac248931715a91246072849117d64dc439d874b179e2b0c609843b0f3112460a985cf0b0618f421b818d0c16479c434854f0aaa21346098967181911fe5028a0704e204ec3df844917d6206440a8bcf0e761d2c30f8c1308fe2b542a780c7092200f45c284390f31124622a8b3306fe251467b8b8488ff11549c0866106fd035e13880d7080a111441440d797ba28145038beb08fe1e6c350869b183a1eac06b81d31709035e2e78153086e063424880d7179d1246818876081af10dc0a9873b0e96304c06690f30f32035c56a8c05061e4fba23fcbeb17ba1644311877f140a281c2e7847f183a1e9c9c887ab0cde1dd43dc91fb243e20544098c13170a109c5e7873b019a054c879879910ce035c56a86d9180a1f2c246918a88ff2fac5028a0704e2439c4aa90710f16112c59987d7179e37a45c2894506161242199c333183211fc2d28c1c88ff0ccc101881d000e09c43d1847f17091e8e101881d000e105c006881d0693001c13893068667080c13887e706660d243d18c1713f627e440e800723c62dfc3d6c63b083a003440393c309010f863128aa086931f9c1a4863321010d261998203182e20743d64333840609c43d98bf70e761e5c1f087dd22a227ec4fc8b2d0be22ffc47689e918120d241998c0e8ff7241c43783aa8f5f00cc43047ada3da001a101c20318351e163a1871683c7112c0f1478388924e243a388fc88ff112c18581df08fd1e0600f802902d24d2207ac073095e031c2a680f522ae14aa3b8d14522211b863d985f10dc21f8238ec37f04e20c3c367c417090119860fa93808c6310ec90b45ff8c7214722dac7b31ba64a4a2cccf791c760b447c64501891e0fba199c62506650d261a48ac90aa2301a259c9e113be4f9a22fc18f193a010c0dc41d78b76075c329443da20611aa207c571178d09c61ce840f03da0ed4207838908be09c43178bdd16661eac0a885e1235e446c8358ad5180a304c03991110c7e12bc2a6843d10be160c47a8c1909a21234991427188be2f6c59881510966305c2c185d5081e09c41c4862f235e446c8358ad318063044888863f095e153442c891711fe1ea440c873b158a2f3a259ca031402103c13885e328264f043c88de92681117e207862d04e2444c3f385bb102e19343a7880706822002207c45f0fce103c4ff89fd2789103e138845f236a0eb420780068923150c3b4445f876a0d5c1d6800684e30eb41da85ab04e20ecc1ce8007092212cc22987f30c5e10340ca92cf14fe117c8d7850115a9117e20687f320522d64198845e8a0318bc88d906b278a14045ee8b85180a304c2f087ab02a22de441745858c7e1534039843c89670e2431781e12776063c2dd85bd0b9a16640e891af240a30ac2598979232e2b52259c2f10965134e211899489670394060862f0ca6150c405920518564294269850100e612cc07a8db302a221143e6915917ad14064d293e71665134e4f79197180912ce03993a722211246003838917b62cc40a8862f235e2b4c178911b180601cc888885910be0384423882f170607849dd818f0ca616f40e885431be5117e0ca92da84e30ed4003827106ad103e1ab8283903a0a0a1e7c54f072f11ac67a91fe86eb18cc3f388c886af306c40e8c1c86930d242a58c0a869330042a38bfa866b1894323433390ca1492138c2710507280450193e684e32074101c9ff13fa4f9a0dbc9bf13824f9a0d3d3bb170904be02784cb00ee48ac36b411b8d12131c4758490814712f406f405b8a263a42024c05b009204bc08d8ea904e239fc14b8e9f0e3234ac14882831d56028c08580fd1b3637fc02780e5036602dc735816f005e01d40d98e6b005e05bc41c884110a2246c8d58ea1066e3acc4638ead0fa2133436b40a380b60124097811b1d5209c473f82971d3e1c64695829101460a0c68d81b7034e06cc20b842302561f4c756869d066a0cdc10187551d61080e1018332866b1f3c75943338f860d5c3ba87a720fe499a101c2d30965028e097805b05221c646958049052e3a7c1388e7f02363aa41418eab090e346c1998ea101463ab434281b7034e06cc20b840d025639ac19a8eb10d5e080c266816f005e1b3c96691aa866b203c753845f079e31f451a90e684071abc10140a380b60124138812f0e3234ac73f811b1d520a4414b8e9f06663a840d980a304be366a051ce6b02320a5c74f816f005e028a199c047066a39ac20683331d5a097c2118d9b02fa05bc5b885a50de64c6a199c2831d560cdc759868d066a39ac0238d1b0dfe06dc0d3812b0ef60ccc1ba8937127205bc85e891f1b36091474d86b520fa37fc04d834886eb1a341998939127a247c45f839706ba0ca40108349817e13fc38e43338dae1b4426686b50a010a0e0238d1b0226144c74880bf1d5a06dc0d9840d0042028404d902b1cd6134c6ff84c109ba)) (q (ReplayFast.packedGroup 6 0x121c3ca8a5f0c4e0534279818d0b5a332c3f2873b17bd21664678a6a8b5b05342d641c5811221544678a568113216c2f68861110e02240f1888d038a12de3d98780838b063421684b70296215442c89b1135e269c27984af0a8a033429391c5038922360f6885b8112216c63589b6910f216c4e9808903da268a42dc861110e0efc42d89d90bea11542c584890f664b9c9ef485b90c2221c216818d10b622348f388a782964c72446c4890b1617d497387b308aa0efc24393df25022a8a443c08910c2268c0f18487137a216c3ca89b50b9e1ecc3f38c47134d218604492f7137a20860ac931c8113221c3388089003e1ecc97b885b104208e4519815107161694551862307ba01ac4308a7d0d7a268437a830d0809221e04493bd10df4bdc554486581ba4172430c3b51269216e0f1854b0a864bec8c98a7c90b315dc8c94275819a286a044c85920c60384492818d085a1154044908304e9215e0f18025003e03942a780c50666068c06d91ff1c1e15bc539427582d6078c012801f1552176c19a8a91016e036c4d080c504e90cd62a3833484eb2aa4072854f04ea0ccc0fd8a9114fa15bc707408990b2418c435884710d2438c0f185ed0c5e245404485432106268442b911b14f9216684189d890af0534062941690ab17b487d483d8af6464a2ffc487091617fa410c451004a007c0b2903901ba473a3dbc62f032a29fa25bc7b710a910663f6841883c7078c52d84b7152e207441e8a98896f18bc25b89b303c6296c4108a99153a4b7497b91af223629044e8899127aa29c2410c4b70052007c2f687b326924eec1cd8168901715c48cd44b790ae078c52d881d15322a743d992f70fce4ba496e93dc8833066c53f41e383c62f5454e41e383c62a72184c417090e19ec1d79281027a12da0f1c1e3153221645158a4108322a5c0fc862d13660e3c0a881e717b2274421392c303e621a440590e3061229c48888990883310640f18a9906160eb4410848090b3449c54e485783da2a5a42ac5ed2691211606e93f2907b420c54e41e383c620f23cec88d1a55078e20b83b10f3a078c4e8479d877e233c54b841707621e7454a867b005206343d9884514560ca421b885503d64f2c24048559456054c0dd87810be2479c53892f90aae02dc4c84845919e2a5c3ce8a950c46173c20b83b1089211ec0f7899103462a147ff8a16907b1c0c5204821801a077c4e845cb8c2e172a400c6fd0d221c7c84592908fff1c2c47347dda22e191a3ecce310fa638aa3ebcfcf0f9e3fa23d6c7d31fa9002e398800a8f4711e4240810103964e5238ec5bd057919561a287d88c97026c9d592328287050c89a46038dea1d8a2d5c26317fa09b2269c6210a1a468a1cdc7b707520e6a251c7b70dea0ea43f0449186221eac1b2448d83d2356a202c3b504d50e6e2f68c2c870b105c1c2431d82b24fca138c39b080a0c720dbc0730bba05345e987d30cc1069e5bc884d0c06478201ec4910b56001c0db803d27fe304c3d6911b034e194c32685bb0bde1f5c32a871d04e2300c2a6807303c22e14062866109b611a49e84271807a06dc2d580070f5a446c60281a70c9a17bc3eb83910ca64ffc60986610945069e01e81b70b56001c3d6911b27fe304c2a1857d0ae21c743d182710c96123460284d30fae0e4433081a68a5711449c4448d892200f42958491036e00f49ff8c132236300c25785df00e61f74246848f182e168c09491dd034d1f7603985df036e00f49ff8c13095e134447788ff103e128e0f08b8484e312440db803d0ae21eb488d91250fae307401e859b0f4616ac00381b704e20e4425147d7836e2cca3d6c62f0079128e2518c19091e30123d1c1b718191c760db8ad48cc303142a684af029a47648884655a35e00f2251cf0517f2128c34e84768b570c2c01e81f304e21b3a295c1ed1661134e0f6803c89671f4c70841b7807a06dc00381d78c5a0af40f981d6836f00f48d7803d036e110e9dd85b709a506de01e81ed092206dc5988ad31706110c60880c50b56300c2ef852b096516ae8b7803c888700f4316906a836f06dc01e862d20d627d44fb93e6836f06dc01e916f13de27b49f341b78b56110c06281b68b5716ac22145918f561644a1645ab8a5617740db84b38a9a12bc01e81ed0fce12cc4358903103e149c303918f0b761ea487d8b79029a2caa259d42d096514ae2a684af007a07b43f3813b278e16ac39d852b120e21bc425940d00e62c741d58b268b6b081c10282648b23054c5bc4491807a17b413887b3185911fe71d837f8396037a1a4d0d1186d0cce06288a518aa276a141c7b50db61f82101c30f03eb07bc240403d807a0a0c003841d05060ccc2c881f506fe0d220fac03d0506001c8f191270fce080c138906503ea2f6c4ef89e10f5a2dd20fac03d0506001c8f18203066616ac0db8271083207d43f388890c46173c2218aa113e227cc9f3444392f225dc9f341f583ea44a2141c203007a0a0c841803c86af422c0fe40d78a8e479a01ec2030666188c1388a07140a00f400383570f6624d460284430efe035c56a89230aae2494493893111fe1b6442587cb091e303423f85b51ba62ccc3f080730b72433c6098655179d11fe39d874b18262f445e7444384e2032206bc203066600f4003835704e2281450380d70fae41c206bc2030666) (q (ReplayFast.packedGroup 6 0x7e60fc8aa5114a22b48938a2e915b07e4552818d090e10dc0a991e725022a7a193c08903ae2ab20e2c0d703e618bc0eb808903c607148d7911b23ca0c9c53c48a58a9e152c4ce92f314f1215e7008e0305a638523c6c025003e1e320ebc0d703ae07cc8d791e5002e009442b888d860a02fa42bc1f30c17105c1c2c3ad09010c2631781f30ca216ec32988190eae4a1a0ebc1d7070a2aa20ebc80b01ae0e1418481bb077e078c33b8025003e449c212828f01c600f40eb89b7145a286c1c780cd04de0eb471543858612202c0dd83bf03c619dc012801f0bb200341c28425051a00f442b80e30c16269a42bc0d7077e19dc01281e3084a0a340c681bb003e2f64887842701c645dc0708925066a284c305c0cd04de380a1c2c385101600342ec83090376035c0f186770cfe26f45198437071e182c85f80e10252249420b8335152218e405b81b91342187c06288570a9e2a0c2424385901600340dd80d703c619dc33d80250ce219a400f844901c6288421c93f08613035c04481eb077e19ec01483850652105c09e910d0612441c12883af2671221e0628e16870b11241c2486f8092384a405c80b01ae005c2c5886f13b218ec88787e7084a468a437c9d910cb0eb498c480b81ae0f4e012801f03be0f4c187878d81ba075622581d487a7105c0fbc1df2499079e7d68f93053e3cea0e2c1e701ad062606389c281af071406b881d0312035c0fb81c507a60e044db878d090e15ec3df903913a60f0c0358aa909d2228431d87e70e9a4c323c6c1f707a60e040c4878d233a2aa23c6c1c5136e265c06b839103c6009400f89d303f6036c062839d1c0d0f4e0c48ae703ed062606b81f7038a078c0c49035070228b44db83d30f1a265c2bd83bf090e122455492f713a64f7c1e185bb24311e362148aa925ee10944e989ff031a03141fd82f30879191e4d192f71379062606b881d0389035e04481c51016078c0fb8aa50c8e26e43c68a9f090e122c98f863b0fce4bdc4c58a7f13aa2a340c4842d029a035a323c78d153e2a9431185cf0be64bcc4ce854f0c8e2494070931f25fe4bdc517860b13a9202e8bf81f68f1b1e34552862922351fee216818d018a10f23c6c78d090e4a023c6c487091626e42ed931f0c66262c546833525ee24944ea80e120c50e961c5911083ef071404481e3002e009400f81f70f1a46bc43280db074a202c21280be874b07b44de83a52622005c00f81ed012a121c3fd899d13aa0c9c2a68073029a03142b88d9517a51fee1c887fa90cb009400f81e1277616f443247fb802e007c0f68095090e2684551885b0cc227640f091e51b56123c5484327895e2a344ce89d50a8a0c9a3d4c73500791e360fb878d235e26223c6c1f7038a078c53e880b014e109453689cd007a1524216818d018a0bcc9e4478182924dca13ac42b269d07de0e2808904ea07dc40e886e84eb071404481e30f1a1e040f18089038a1e3440e8997155229dc4e9930b095e2a2c279854504ea274c0f187fb0a4d1e363c6881d155229dc4e987e70bba12bc2a6842d031a03140e0918f0f521efc9828b788f1b2a944ea8a790a9e10b41994781954a27544ce8a79263e06342a5930b151a13cc3128909143d07de3c08aa4838b022453381e3090e07144c3878d135a07dc53185d92316294c2a5931f2616295c3128bf52616295c3f384872316294c257830d077e23fc47893210e764f1c33b80250ce2007c507828f04720b7c16682d91ee507de2be81f68f1b07144c3808903c61e348d78a628f1b121c8c58a530a9602dc52b86250f0227244a28a0e8f034bdc98f452988a22a6a1d2c5e326490e062438489074907160e2838114c50e962f585770f190e061c08a6a864f0634193438183c6005c245858b003e18b48b787e7101618845298a57031212bc2a681ed138e26b4193c14d269507160f181c5206a294c53587e7095e153c245858b0c764bdc31089c903120314452918f21e61efc51441c581ca0c9c0f1854f0112121c24489ad236e0714492806b00e623fc52986f709d613a42dd856f14ae13cc98f87e71026283c39d80c70a510c9e00b858b0c4a29ac52b84252312466c1939154838b26b40f1854f0112299c8db89251252438c2c38a290f7e03940f18025003e136c4e480dd037f11448b181652435022604481c514d631ac0df91f9074a039400b801f012a19c41c0823923e10e061dc87b308920e045be833701910e963d983b10b7a30b20e2c7b3037e31ac0e2808903c646d45fb84270e76221c53189b7224e2f2c51689d30f0205440c685f1074a29da443c7b3037e0394635808903c6005c338801f110e22348938bcb04721e042f8809523e122362a78bf70e7626b48f9892511fe48a40638a0e910f078c5fb873b0fce1ecc4438a570c6e31849718a7e910f078c2a787e70f66449c5e587810b9a443c4e78861988e284a42dc9bd00e629f242cc83d14e506fe42c83b110b2216c0e28c6b12e6078c012801f037e25d422581df01ba07520dfc9970f66176c49a897d13124dbc06684af0a9606fa42dc85903de105c1d8912890b3420c0448a6a908b249419a465b9cca38d432d8e2708de0aec721465b9c96394c1af8e268b5b0564012801f108907160f68089038a233c9de89c8838b02240f181c510b24cbc2a188cf135a16b432d89868b5b) (ReplayFast.packedGroup 6 0x23bc3248bc124ce0dc466a8ce1163631dc2e783e086e31924671436f86de0dc42e54911993e32840068ba291e31714408853891df04140e58473232a24440fd88f10c36203c47748f1876623c2490c7bd0f72002a478c13d0e96204c2dd85c911e124469ff91949217026ca0048fd891e3382478d3a9030513ee0e58105232a1d7c3aa88f1269a23f427d8301017d2426006881d175923f60e581050ebe1d54477919491eb184440948f189ea23be04d84bc91db328c2478cb491d7063483d48e7a78e114a471c1fd03f2403a464c3e72605156643e84c911c6242c2ac45fba81e030c2fd48c79446231c50f88af1436232440e8a0e9193478c06cc02910b215ac2458489004a007c06c874b0a81231e0148c93144522be9ff80288927132c24948ad813603fc29a806101b9229e01b90ca914b2e1c610417f83b605fa3c2c7f10f09221e3df93cc90fb1a3c9764799818a1e620f1c29703c5218607c93a88e8b13e43a242738d2609ca42ec62d240902ae05593d88bfb02ac2fe4859a5de00a2422d2f1005120f617882ef000d202e3f9932c8f6f1c449dc47b58bc248423cac00f27411e360ee895686ef0a941bb465b861a484a319c231182918a60cf935a8b5b189c48845a38bb64532292c62d244d136e314924a896f05249ab44319c0a084c765441d84ca05ec13340658472019486844198f6a1afc94944098cda08e21e9c843108e038449584d487771a2c01a923d041d0ebe0b78078870318e431a90d284e3011c872851924a247520fcc691204d078e15f80992575075e7aa87cd1eb1071634892908383070476382c11d69070616382bb1db9062681b85c92151040606684330381022610c87c68053071401481f9005204040c481d7001a48fc0149385011219ec0c487c30cd21e9c08081d7001a06ec0f18025003e036c1388887134109c60808381003e06ec01280db011219ec0c487c30cd21e9c0eb800d0bb200a40f1848704e22a4419a892921c6268455189bd146603149ac85951c190e069d78381005202240c487c30cd246e40f58409002e009409e83af017e4ca41588480870300a40f5887c838b07140ebc0891552075c01441c5811206243e1931e81134b74014c101031202240f18029148e293c8b791af038900a60448029146e20740c440298202062404481e30702291c1dd89830a9e00341858028877702241c08a4702020624006830f01120e0452381e3016e28f42a38029831202241c08a470bb204040dd81e30cee19ec01480250ce2007c52780e314160a3c5ec91270fce03346238e03084e2044512832904723814160865a870346bc1c08101031202240f181c583da28ec4c1854d036e26aa080c0890776040452381c50c5e398c3f38a4e87770eec08092dd15510eee0e2940907750f06304834726250ef62e491cc8777071422789a8820304040e2439b8f56054448b4333a12a0d3c2d1410183121f0c04481e3090e122c2c58489004a007c40e83d3146e4c7c0cd93270fda106422791cd102e295c31985bb0b921cec2a3903703b2037408083c1020e139a0e2c089138a4b744ec4189877602240c48333138906260c481d7073607140c48089119e28da1cdc189038a0e6c0c48089077a075c51244118c5a10421dec3bd01120ccc50543bd803e19c411c80250776038c2188455038a06242f681e30cf600a406683330652114c7248e2506be393c1de84b68667075c0c4c3bb0312071404481e3148e0ccc2268a1b13a628b40a980cd0fe61ecc0fc8a8b09e6471c2a18545232629da199c1890112291c5f181c4834701247774189838a068c0c48333083a4d4c04481e309b620f451d44db8a8e2c5c39d8bf7149d1076044935314790cce0c481a3038a0224199841d03c602240e281a303120ccc5bd883d147a28ec2eb8335124a23fc99080cd14150cce41e92f90112078c39d833309b6273c58b89cc89b720f426d8a6d0bae4be40f187b30fe6218226dc83d25f2078c2d284db11fe249419a91ff0bae216226dc73b107a1494a0f8a108783294c52f852512de47fa199ca3d14760c9e2eb852511fe21120c4c1a3038a02240f1833307760f040c484db0b5a0c9c4e245ad8e76078c3d991cb084e1e644ec44db96f6293a20ecb7b13890c9e2a787b309b6249419343c1803e009406d83330c8602240f18487091210742bf85f10de613ac03585ad078227122d6c4870f2a0f042a78a3d148647fc498884b1049107624387950a9e464c20e80c51cce4b7451e8a43091e28ea20ed2dd13890eee0e2935301124bdc52743638be213aa199c0891306268400b802524162d620c4c0c50311068e0e281f9016e02244c181e3002e007c3db8a3b083a28dc19989ab012a01cc0d181df0f19068e044898303c6009400f80db138a03140d18d8e8667078c04489830a9e121c012801f077616b494081eb01b6271452180c50666188c9748e0710ba0d8c512441d817a278c3db8a3b05e60c9c20e8a430c46202c4d588a510422712452c8a710b91076243841c864f153c24391ff064d202e498884b044a031c50547b78ade464a20ec795149d0c9e5278795148507e63f9848b0b1606546fa41d78fe61eda0e2c08914964b7455640d783361fcc22791bc8113075c04481e301ae0c9c40581f9137210740e28aa523122a3450f862523f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xadc28a82591bae352c26087d1114d00066898d4100020eb46a1845502f634fc03d8d2d040a05bc6748929047e09646828d351a960d7c15a8883117e1f4c1ca40019a26350408c83ad1a86115418b8d3506be0e4c45c88bb217a436c428831923561974000822e862f350468983ad1a8605ec69f807b1a5a08fc1208ce91a9600bc8d5882d11820c5a17ec589024a351c05e896a85eb086401e42b38b8616dc0c1818583520612106c5890b7e16dc27584ed0a2625aa0bdc17b19d201ec696820d069e344c017823b049e094c69a8d431a96014435a82b31a8e132c1d78837217a08bc1af833b1a810ace028807b1a5a0d3c689802f0b1242b4260833b075e0dc46a0420d82f601ec69685890b7e16dc6a8820d0476093c1298d351a86352c34387d1056625ac856851309d90ace6a586b519d2014403d8d2d1a8e132c36a8937217a08bc1af83391a81083603d8d2d041a093c6a1420d82f633a4689802f00f634b42c4816f0476094c69a8d4b00a21ad434387d1218e351c85684c10d9505ee03d82511a5901ee49e807b041a350c12d820d1a8601ec0bd8d05006a0acc6a58d3f0bd221c485e82f5056b1ad4641417b806a0acc6a5807b041a350c07c8d1d02f617a443d891b007624a48e9820709820ad469a42f5849234d215ac68b0d610ace03d820d04c2350a114d0e10aa609ca03dc07b1a7e08346a1825d19d2352c17a8d4b19d200c42f4887b12361a2c1148d4905664a8c6a7422999d200c42f4887b123601ec69f8229041a350c15a8d4d21d20bf2159c07b05650bf61218d3480f733a4018820d1a8617a4438887b217a246c2ad8d4900f6353c0a78d350496352c34584cd254501ee674855b1a9203b401885e910e6227443d891b10f2243441f8229052233942c084a91a96133403d86d7103a0bf2254cce90ab6352407680310bd221e441f85890d7212a44b38207002a34d402880770982132498d8d46895333a42ad8d49006217a443c8057045216242df85b71a9a21f46a3869d008e12a405e933c8ab733a42ae82f50ab51576674855d0ab7352c3a98d4b19d2156c6a7455d806217a443c883f07fa341443d891b0d161572358c6b50da5157636986b50d5e34d44568d4e8ab700c42f48871217a08346a1814f049634d20a7c2c7255901ee07680310d1613341fe86d30dae156c03b807b0aba1abc35986b10bc213cc0a7884d120214b22f4c2290522083a17ac5890bd108a630b82f5045223ae2e083d78ea2204a17ac03d11d608ac6a242299a7e08ac6a2829f0079083610682291a6a081c1158d45121234fc231829f12b21afc4a1887710e622fc44e83d705ea24ac68282cd1a9e257c4b3c58d0b161a648f4492b9a8a34fc23182ab06ba09341c9892b19d10f5e68e8d3f12ce34140308d4508c60f5a4b3c0e7049a33a21ebc6bf047209341ae8ce9072605bc1eb4959921234fc1158d45053e08344ac895f857200f24accd1d0b1243944ac8ce91a96351c1148d3500ba242469f822b1a8a0a7c345821110ee22fc01d81090352344c4af84c1012a05ac18b495f921234fc1158d45053e1a2c108887900ae08a469a82070b1a162c95282731a9e354436091ea92b324241c4820d00d609b2484c9091a9e08ac6a2875111d6255e180803c925705bc49e49098e761b4630b93d28bd3130426584cd1a8e50546a443fd809e039c03b43d78352344a1ccc41f00790c5e3e98469073108ae0d78d1c845316244ab892b045608a40828d1c8453250c114835f1a8224ac2c6835d0b1e0ca41eb8d45077e21dc46683168457250c495822906be35042c6835d0b1e0ca41eb8d45077e21dc466822b062f34fc231829f07f908ae11589430da2351c01c83168457250c3688d47007234141e48d4f00aa33a411580e901ce3524159c7571a7d08ae2f4893c8453250c43890db217a24ac1118389041a24246a282b3045233a495586b71a9e256417582628453097c69f895f045608a432e800500aa0c646828d41041624a24afc2c51a0a21840e58d1c8567088c30c86170c1a352c35a91bb2556013402a8ce91a0a026c49480f901ba099415984a1232124264848d1c8d371a6c366490987f2250c3688d47007221dc45f8871217a11941c981a91a2624240b78ce91252341402a83c9237608a46a78d4b058a25663aa8d3e8da321ec48d8879107e162402386d11a96137c98d8ce9098200c402883af12791b462c480470d6a1b4c36884c10fa245746a84943928616244abc6970d22351c8728d4c9287085401a893d9a2624ce0d48d1c925717045f749298076162c2c7809b28350c5e12f8d4b0d161ad413f887b12360c5a484c389129d23be4758d33053a34b2475c2a505323532406cd1702de33c2324cd1502de33aa2f4c03102de4b0410a455981d2140c2ac4533a85e1d021b8c361106d04160e5847306e20414477912b08a625942e087f3232a14c40ca8508889b16249bb4371889a072c2398105232a23bc2b383710a6244ac2a191f50f8624245df9267196e2c644758c9689f7087c85c4371a32a23bc29981cb020a44ac2a184fb08e603041b8881312ca228422985670c2e07ec8b692e70bd22f0465c8ce30c92249407083ab19310dc68ca88ef0a62072c23985c10f66459c3df880d032a188431c863b0c6a0dc2324d1ff19c10dc60e58473020a) (ReplayFast.packedGroup 6 0x276e62490ee93ab2ea45d249d380923c524e8c03b0985025e3338096939f0b3c7c6497d9e2e0b4c768432b82ca11443df832a92cf0864180826691f3086c4ce44778f4211da39fc70100a21adc169868d845a1076a17873e8817123c669433d84321072153c719054d066e1c688f881bb1fcc8e6898712fa04ec227819b0d1a102c3dc874321ea259c06e833c86570cac4cb4101820203344e2c9c510d520d63128ffe8c2b1adc41a439b8c2a0e6a4e6d2dd27cd26a643e925490470c344d4455980661562249c68909251fd6432882287ef1fcc1fb469d8fea1a7202dc04700b51d162b1874493931d1c3a1874b00521a024e3cbf70e861d1c649802908ad117e0ef845e8f4713048df40a5814a1e8a1bec87d06f9183e162936c8737183c9f243418bc20e6a0a1d06f0682050a1ecc3d9069a426a4e2c9031361270e50489b093831ee49ee49bfa0422e3c0638bb8937326c48ab943a887b030c21e44f989f247ea490c74b0ad625944908766936313cc4d8482ba7861d7442c459396e20e2c63b433d8b260cf4375882a936f1224245892a936b3fd47ce82d91c9926ce014856b10f926c62a290f0935f1e4c82449638fee258a29dc53b005126b639b803c86f7153c1bd49698aa6334a170c2e104c91bce37985f112d126ae257854511fe27924d4c6f727dd269e3a59046934b030417149a398ee10bc629499d8cc61bac88547c5895e15143e249678602259a195c32b070d265e3df845125bd26561628ebc93231fc4898498b8d66204a205c40b27f5262671d90af1f19261e22790449307206440b85c9243525f68e6844f0b9244e21fbc44f03360fda4bcc11109cd25d64ba8f00909f0ae44274977a06221624bac4691dc9046e357811a802b00741038015040a412c132830d012925ce942837092df42e45ef49678e621bac3b54411882200f24afd14901e1256638c915a8b5b21ac42380f08a3b1dac2d6851c89bf137ca1e494998622f7a4a3c3bf007a02a44a1c26f0da924f622884df22c524ce394939a9257150401446e78dce1f6a19ec26b04ce0cf495c490da2124fea484cce1103a32d2479ccd115122a1c9f343bd877a40da293c7f30a4d160631781e10ca506de2a681b68a4f066c22791cd0b0241121bdc0c70a4d0de605588c886930de41bd8348919b07cc8f248b9802a00742fa85f1012922b67ce82d11c99034e3a581dd01a517ce40e8a4881a7034c2b5853d21fa187451f449b85263ed20f3c1e709360a64456449b91723d7a047c0b3011e17cc8d9849b26a123061d681f48d0f00c402886b52459118e34387cd08c522fe2dc85bb0d8d22f67d982cd1c5904be019812e8e37122c38d48bb83de095c24048b983ce0a547a548ad9f5a0a4c7ed48a59106229414c829f1d95229674f82951d39220e7528ed105263b9243ec489091614e4014484f807a21366cc884d109e0a541518f3e909f3d3c14e8f30909b366490a82a51ee120b612a848090571b7c34047fd8cae30c4403479780720f2634b83c88d731d9c35c876a8e37122438d80288f0f1b7c8b9477d858a3dd2392c69f0d4a498a38dc56b0a751b560248eda81530a1c10980a903a116b6023931a863f13cc2d641818cc60c7a0abc18102ae4ce2365c351267206e400d8c5c8d67186c40785408d3b0c943be468d8fe650f20cfc28b0bfa0a240cf86208bd32e1c45285e9086a10ec5cd45e995622e522c5cfa70f9a3e8a2c0c5c1210914d62f887b3234913463d091732125040e2ef88f321c645ec26840dd80b214d408180a501b9157607e92328ab70a5c07382bf03c61ff417c4521886a2e3226fc7ef0fe237a492344a98b8a2062032c2e100c9118e02a86b5058a428a1ffc6a921710ebe219842b17410e5616882d91f110e4e352924886e30ae46cc803c86c3207464c435d859a0be218cc05510550bf617e8d88862f34646c585951b090bf66c587d11ae508ae104858d0b161c2c352868082f700b46414125844200f2000c22b000101ee29086d2800324cc0008d4502f634fc03d8d2d024a353415182fd1a86118c10c800685fb344c0928d4d02f634fc6a282a300f634b41968d41068a354401e807b05fa34b2092cd1300f634b42c490e51a8e0c5c19683451a8204946a8431780f634b40008d4502f634fc2e085c31a86118c18b833b1a820c6412c823f1a9634d41c1835f18ca1e5c3e98c628633344c03d8d2d062e0cec6a08119000235140bd8d3f1a86118c2c490e51a8e00dc2e185b719d2060c0b78b570f2e04b45aa884f0fa60d846a582411a690c5e6a2817b1a7e350c231858921ca351c0008d130b8616dc6a883170b2a1a4c5a9835d03050006689807b1a5a185c2c485c30c1a16dc22a83ad1a86000419d8d51062e0c646a385950d260d740c1880516d90d760bd8d3f00f634b4102892904b208fc6828d4b1a6a1f4415a871b0f0d0c6603d8d2d067635446a2817b1a7e16342c4858f12d6439427f8d4d05461a343928947129222f446683ff077e0ca41ae8392862f35446a1817b1a7e01ec69682050c2e16242e0860d0b6e05bc6748d1d1252042468283171a8e42b487284df09ba20246a587df1a921f440758b1a862f354403d8d2d1a8a05ec69f83171a9a0a8c17a431782f634fc03d8d2d040a05bc67489291a0a347408485890b2a264c0758d4902d6)) (q (ReplayFast.packedGroup 6 0x16ec1abc6c723dd0b3625b896a858f175431380730a0107e63b181f904b200b20fcc76303f200b434f820504ae09043b3857b136615ac2be86df022203fc2408975042a1bd44d98f97102617242e2806913d632dc65c8cb5194632c42678ca883f307e401642c18b2a43620fcc7630d3e07e44db82050dbe085434f804527c6081436f90770ece07e412b811708d226dc01c82c113c630f2160c6f50dbe1bdc933857f090206840d88f97273247ea140c1cb03f509f66c08d770b2a345a0fcc0450136086405f41c581ce369a0aacb1b103a2c62096c19520b1045e6ec8e4d1fe6156c7ce4039917a0b0415f8e5e80633ebc6f190190ab6396a016c371013e00c401c8d571ba200b414884a700760dc49c181091dc900b63b38031007237447ef8fe10dfa3d1c09681171c761d8c02d824d1fb200b47bc412d8d2213fc289872106ae3f6208bc0310072374402c810d00763f7c7a386911a223f640fe887b129a14c201cc0390ecd02963e98ff4807300e41b8809f014a0a4408b8d31094d045e1488696814b200401cc03102aa3d942998de70072397c3b1805b049a40447c481fd058a21cc44e82f708d209847fa4039806205546f38059021a0dc404f803b0a663d94104876300b6138c80891d30dbe1bd43758261007207f40b581ed014a21dc42981c50cee00ac09a8117025a3a5a0e2c209051e2d644f9415580620554088810d1b4d0556018837102aa00f49c1803b1b720a846f2415580620a440aa8f631b72071470e82cd04fa3d8434281f91ea2092479792a110fe247c3f1427d849a3cbc307846904c23d420e2c03102aa36e47b186fd01720a441b88763038a138c79791d304c21adc16381ed1ea215fc234851f05ee1d0448e88a282ab0a44018827d02aa1d8a0fcc6af0fa611a45f4415580b60a0434481551cba403c016d2a1005a07f20aac2c70d6e016c0aa81fd03f23a4c0d48f0e8d1336fc7c08e2303fa0b34439889d05ee11a41308f7c8503016c1268ddf1b2607f41668873113a0bdc234824b1bb109f614080311bca0a441b88763038a016c7c3900f04c20b1c0fe827d1fe50a0601883710ec60714140868882ab1bf40aa88708503016c37e82910c7618d40da8e9311c621c448c82811b7e098437a80888d13016c05c8371013e08243448ddf1f024e542718059058e474c463813526551a2634886fd052207f443d8615929a1c7a0e2c9ef0ec500c6018861509fe3d1c7ef8fe10dfa07141488d570d11200605e803c8c2b20046988371006202f430a4801806202f401e8697854235f4344c3710c2b027c253c639030d0b26244892a838b1a4494781c48587130425342b989961a22018c76300621d9a0e3c0ed01ce3962018c1c700620ae46ab869706e100c60e3805b05860b240184533a03e0a847b242c980b60b0c1b880ff013e0b2428f864a883b0d7477243c98d6e14cc956435d83620684310403186ba397480f8f63201e00c41e4435d807a0a8420e42c9807a0dc4164901f0c2a1bec14542c985423d9437e86148573014402d837105220b0c7a38d571fc200c44718871217a4a8494e8e3b05ba3f5c15c8ee485870a4441882c306ba397c7b282c5100200c416488e286bb053c43f90bd10e6226c0e2835d1c3920c680f8f63029e00c401688e285870b0c20ecf650dfa1adc0a782c708390b0e14883710062238c4388873217a22740a78d7f0586402415c8f168587118416182f6888305bc8d54215a2e637c20e3c1c7042a3cbc02d8f5d00663d947a383711062092c70e8f51009e039c166846908820bea10ac1c7007a20ec01e805b06e2092c41888ab042a355c34bc09f1dca06c40c34215806200f407382a11fe6407c8078469059a1a5c17d889f21120852455ce3b0542397241dcf7905423e1a418c09f152622aa400c0e705f11db604f8a928a633f7c4188fe0857303fc1bf85310362068446482b8838f0a440e38f2f1f0e20047c441c78dd61bd437b86df0522016c12589f1038e3d1c7ae8f651ea23874073803306ba013c220c89f107601d40b78e8103523a920e3c2910882071c07281111c1227dc77241c7852207f443d894d0d2e0dc40e3876d13ea1bec38f8fdf01ce27da4facb5925091106018900f1fda3f6472b869108d227ea0e3c03105221a5c22081c708aa27d44fd82911fbe20047f041c786e21c4c1428677052207f443c883f006208244fa804f09be239c0e3807513ee3f240b78ee503523a324fbc1fd10e6227434b803106ba45ac2348ff4838f0dc414280e71aae3b940e381b1057127d6148876d9cbe200472e444183fa21c486d869700620dc41049285077e27d422a848108f2308c2208239003e1a040d4876d13ee27e44fdc0e722d527e67e393791d1927de72393791bf927d610489f30ace00a4340858d248e18bc1bc49f38afe49ac8fd49f186e227be04f8a930555111e223847893db1c444f4407b80f61eba24ac4cd092927a61548b2492374a6409d90f48d1300cc34483fd24564a8a3fec63b16b21ff2001c2bb0d6a1b4c48d80028c2b053ca17861486bb039c1ae49e58d46477a4f1c1f30709278614880be93172c442a28b04911b1d2c4c541d5831e07548bc844b037211f4021809b111918b631691d693bf277c95b80c3019a2bf24efcabd174e031c5c5408f8af6023a15cc2b92602) (q (ReplayFast.packedGroup 6 0xf2390c6390432067a23fd27902aa1cec3a58715083a0c9c7f18fdd24ce1adc93f847f0e423f243e98cdd018e14cc71d4721847a14cc2cc447f8d521d0c28f863512d63b9410c834f15de0a2448681fa864f3f7493387cd19ba338c65c832708fe3f5c4d1842b02763262193c76b27de15d4664832719a911fe9338155018e11fa20ec74b1aae0dc434b836b0fe602f4055841c8e2b49e4935874b0e863f7c35b86eb0ea61bdc88e84df1fb6152c38a82591ba21c7c05b815501d211fe23f8ee48e3f42c47ec8503099232f238ad27924ce3f7c1b8869706d6473405c80b5017a037c6e081551c763f6406180c70a062eca2a5c7531fb61bdc375874b0d6e3f8c85b871504ae3f243e78cdd1992152c671471586e20f7c34b46fd821a099a35bc20504120dc234bc3710e2225ca001d27900051a460668547090914261488288800700b40018509017a00f41b5869710991a260fd89d28ab70d744e94509805a000c28486f50ed514263a580290e8e1d0c34482050d221a240fc87530e9600a43a387430ab64e8c2844697840a1d2c01487470e8626ba284c50924fd1a263a580290e8e1d0c1b882090d121a463c985348d131d0c3a5836b016a08243a980290e8e49fc307c7932745156e10287928a1302d408889d300790ab60c5905c83f30ab41b54031858245b41fe4003805a000c3a580290e8e1d0c05e80b7007a0dac4268205006214243b5869f04b2447485c8241243e037c0e381f88a1302f401e836b0ab61d2c018817b109907e62ea8ae282f70eb405b8639090211e440781f8806302f401e884d016e00c42b8876b0b02095c12c80df0482183a018c15505de499a001c031118200b40bd80030061118e3a580290e86081488e865f0a11000e3a580450d12000c10d86a90c9602fc00c80a115760eb4224880f090240bc231835c8007278c344927f09821d2c01487470e8608144e4911d2172163490f80df038a02bc001870f04aa1a361ae8480838b01148d183ad03621202001cad9052202bc387835d090208f42ea8003038a2b8a344c74b00521d0c102869f04ae3e5c4e484810b1a19760d8868c806300b4018817a89f702d401e432186424f7208bc32d068a42da018c4fb00620434497403189f646bc93380b5007a0bb41b58823216219742ea92fd0ae6090411e8031022e132c3e98ca08cbb02d41b5803d01f6274a28fc74b00521d1c28f415582aa2c0228fc9c92172137c2c6851e862b221c18a451f86f21eda27dc74b15b213ec11f91d10baa499c31781ed2236147a27dcad90cba1d1c3a1874b0a6600c43448117047a17541a28ae3045e2b642ea92670c5e00a4102846309f61a36a01835c8d1300a410284690fa62bfc61d8caf107a031c704821b015e34240d881a121724fda299c74b0a6519763a5875304b2095c1208ad90a66183e0e381170baa11a456d45d58baa38b415d8e228007396c7168e5d1c461bfc34280028bab0afc3be45739b260afc6e2455b9afa0a5c00045338432192a28fc2191bad142610c927082f700b41b88711013e05ec3a5836b26021c3c222865f0fe6065423e85c10a11071e0e38de101d6364a1fec2650d82442a117c1c51c1108462cd81cf8352136a0bdc2110c5e446c8d78371013e1c44104874b0e8e0dac98080290e1e0a443f981950a4e08bc22690670c42073c06f91b10ca234c40d48d091aee1bac28f8e931af621e40bd883f049233c426583fc82f734c46bd8d391a12238c35a817a8a3f07f45a0900e88c735ec69c8d0908c63602160c9d104d908461b8809f0e221d2c1b593010e1e1fcc1088d7d06ba3c52108c3710e220dac980809f0e961c3c1df80b50522499c9358209045e0b0493f84c10a3e0ecc1a3833101ba07ec7528f131cee3bdc348821107760464438865d2591147e1b8871106d64c0410483b30ed61d2c93580dd225607ec78c8f131c121f3458d902117810b060ca836b016a1d1c3a5871104121bac12584df039e113c0d880df132a3822117c19502761d1c04f87110412267426f81cf0f1206d41a841f9808a02f40d084d2805b180c3b382c1045e00b43b181f904ae12042b080291aae08142868f9706b90b06117802d0ece07e47ef851f0aee07cc85884811fb20d0c1608e8c8a3f00b40fc8fe10ece1d8c1178fdf0dfa095c37b8259048212040fa8dd11ef2077c2bf851f07920b4c16f8f8d1c764d349f1422f8ec61d9c0fc8fdf1fc21bf4016822f0ac215d401486390d3e3f846ab820504b209046e88f7900a2137c7cb85310e7e204c16f8f8d0b7617242e2911d1c761c5406f818f120908be016876303f2095c11742c18d1e00dc1a2832d1fc60b047e3422f845e46bc3b18259048237447f08f79008a4f8c39f8f8c845f1d8c3b38fdf24f209646e882411ef2014437b869f1fc21bf4102926b09be3e5c39f88131f1a171488e8715045e15fc29882df1c76041c77245318d6e1a32117cfe104823de412c8dd10e7e3e3435b80511f92147c2a0873d12a22204117835f1f8e0cec1ef833926fe022410944e383e215ca267c7f30fe242e4923823508a508560c7845283f31d9c0fc8561005200b43b186390a26143412b82148667204c2e0835c842b081434f86df042a1bd426f8f9710264f1c2dd85c90b8217143dc911d066624149c881950322069498a44b78b72) (ReplayFast.packedGroup 6 0x2ec03d8095214a096c02683770da2129c1e581bd06e21a0e32f868286ef02f401e888911661ff43f58377079606f41b887d30cbe1f5203dc0030d2e1d8428980bd007a02c431c84ff0d1201ec96584f90da24f5a03dc3cb037a035c32f86b5099601ea35bc9110d67332440e8cc68d2f000c05e803d016218e40968253048e1bd434b92670da2061c16b8371020a1e7234bc12d00061d7c319468999e2129c32c455d9eca0a6c7d943279116387216dc0610ab9035e193900e8007000c18580d685ab0b5480684cd1bbd0b5626384c91bc5035e16d800304760b6c00182b101ae27b41029279049e0c3416a80c90d521a1e3c589c88c5b22b47be42d5808a02fc04d803d24ce1d0c3a582d485b7000c18582da843706f41e5865f03ae183c10d42db8006035c93c875513da0c04186803d25ae0f2c16d86c1048608e43a1874b02760ddc3e9864b03ae06fc3448c6b178240840aa42db8eaa27b4180803d0796197c1869279037a1d0c3a5864b03ae015434182d585aa0b6c316880f0cba274a341d2670f861f5232fc6850d163d8a1e5c3cb2031183e0de81d727ea183c168868b1b8a03a4266868685b7000468482d11a710b5616a8e23059e38b216ac2db05aa3dd232ccdb91bca0a6c6e2462d9caa3dfc1688fa88c1f3cd479782d11c39035e93c80d686370c6c80a454b97c21e1a1bbcf5106ee3fca299cfa91eb60a6c803453186e20b7616b810505b9035e001830b01ae011400182b104a61d8408980bf0136467c9c6800304a6081411d824f06e2499c1ffc7b317be1f6c81e86c707fd14a65bd899117bd140e4098965186113e68228c31102d11fe5bd8948837b06f47c343cb9ec20a6c7d740d780060c2c06b43958bf62e42154c1b922fa23d20ebc3a71cb9035e00183950ec2044c23f92d72322467c01e82a901ae075c6358bdf26aa1a2422883cb04b61b846eb43cb8f664d545ef87c30ec2140c2bf8935048613e41b883a7037a0f2c02a86590d0a14c480d45038c361acc9d984bb21721a0c1e584f9a03e3ec46f2873f1f0d0f2e1b883a7037a01543ea901b1bc61cfc7d74283850608e20ebc3950ec2044c96b809b274a02fc0c7804317be13e49aa4185820a06e206bc47f0552000c933850301ae407c7d882d91cb9035e154800308fe140c93383950ec2044c1b882450486055496b803d074e031c4e981a9030a011c1e5857f19ba051c56586890a52035c11c866d030240741bb81d687970f2c28f852b278e1a245bb86b28a3f4ecc11c861b0d86204a0c2c47f007a0aa400183950ec2044c0aa850324ce0dc412289d3018e030c12186d125ae02fc0508785030a337432e851f13be20745db451f8fe614a441392a6874f387414d8e2c830b028482693b30b72171c2958689030a0e9a281d267072a1d8408992d72322467c01e809b274a02fc0c7852b0086140c16b810513a5140e11c86630d86180440984f9820a450a23fc3010005118e6e28de705b2364a1f3c2d31b7d0b764be8ebc85af0b7416b8f89059e3eca16ecfa920120b4c7bf42d785ba0b5c7ba43638a820d8c2bf42a980060e543b089e902260aa496b938d008600ec231804707ce0e6c3368243047246b4251857f0b724582231d2cb032a027c82d85fd208a11341ef939106b10f9e15492cb02264b5c4c393a487370ed41344395861a0e5480f839b06163ec412386f51f0e0b4c933439ba71a010c154809f20b60e6a1cac39507ce118c182803d102e11cc4e9446387ce0e543af887d060200f48c8831b0dea1bac37b86df02aa0a24409881709f223c220ecf831b7e03a471143e7a71a010c1ca839b85524b2c2fe819504ba1bd422687c686e30dc47c48f7505b2388a1cac395060246421cac75f10fa3e5a1b8c371072a0b4c72f43719f660b7c71643279eba0a6c7d5431b9f5a0a6c7af4289997e32f40fcc5570a9a33320decf2f05363dd2001c0030c5a04b2016c1a120aa1972001c12d005a06f400186b70e861dac2b380290e8e183a001c02d025a06f43b585670ae215dc0018fdd0e8e1d0c0148d570d6e18bc19390b105123f6418d8fe30d5207e2193c3710d2e06541bc908c86371f3418d88fd19a90c6e3e68cc8851342c499141bd825a000c016874b0ea62f1c32191af0c5e160488d80df1c761d4c42c8fdb1aae3f7c35b8f970dd60a2485682591fb23744347850301d206f2144c7430d6e0dc40cf80bd0a3d04b6016812d0e9600a43a387430d6e26ba10dc0550fa900c6018891307f907e685c865d1dc905ee0748e3a825b000c016812d064e1dac0bd88c1043505ee0fc8d5702f5086e193876b03f23f7c7ee86850e961d0c6ab927f0982086c7c685331c760c6c7bc823d08f21204407865c84371d0c231821b05120eb49b043278e9600a493c87431aae3f7c35b86eb0ea61bdc7cb89c90f06447426f8fdb1b92197c2a586970eee095c12082591f8e3f240fa8f791ba20d7c06f871f1c7618e407487b70b322b5a0fccd5706e21a5c04f836b032a02f41cd81f907ce49da0fcc35d268d04b60018d570d6e00b439d874324f21d2c3a3926b0e2a1dac20e83271fc61aa419d911d2172137c23f93ef03f204b402280ad00a604349ee834504d60584932834888ff1adc93c926b0e8e1c5420e873b0e960c9c7f186a921721d0c3b58d5708fe1c8405e850d0ab6)))) (q (q (ReplayFast.packedGroup 6 0xa441bb4529a0263784265900a86ef3c4c7048ee506ee3af2225c03f0ea21d3494f42c98d4a081426842698912122c29d41d58212220a0bcc69907fd00fe001803f055e05e20e2c1c503aa14a493541d58e16082488e896520d905e6001803f013e05e20e2c2090c661cd4012817880f703ac704405f80322f92026c01f00be0a2201fc04d04d2071400186a5040a1ecc01f89b31ba6075201fcbdf0c3600fc12c825518d601ec87c91d30591101615b809b238509a613481c5080a0714001804d0d4a08143ac86db10fa25ba134c1c5009a000c35282050f661d6c3ae887d03ab12dc32a807a838f042441641c584d207140ea81c7083907560ea826916e6071e0e281d504d222ec02641c584d207543688003009a1a9410282b71576112c06c8633038e09643b485150e721c1c0e241c780060134102826903aa2aec22580d90c660eb415b86a504d61d641ff81c70e524eb229ac6a5040a098e39384d083ab0134001853f1366075413480fb01f214d413181c124cd098e1318f788a7f07541348003009a1a941028045056e14c404d926b017e1ca428a83ff0ed1075613489b703a914d639386a5040a03fc31687688a630114a1043858a7223c425d91ee86e318ec8d1426980060c2c29882dc809b09a402683710dea1bf43b44371809a0dc40f78269070a0dc220ec10d0ed10dc60268269136607541abc0fb05af02d40fbc8830079075600182cf0bfe499a026c269009a000c2a581d50e521cbc39b85110a2a00f43b4887d03ce0ffc00e802303ee4e9425e82cf142a2b8c2a78a1883ab09a402681d5253d0a2688e835683ab0754134804d0006152c37b875904c24a0c41482d708962b8c4308371051214f429f861b17d90756134804d0006152c13383930eb221f40e3809b0d061cac1ff817303be07520e3c2cf15c610740e382639f1a3f8439f8dd0809b09a4001804d0dea2f7c635876904ce145401d826323a6490c8e842638c361ecc3688003059e26dc2e382630be244da131c0950afe017c2a040839bae1ce43508534809b09a4001804d0e661cdc9338155107a1752026c2690006183c9338155059e098c02682610076474402c92430d1101362ea826701061d64076804c8d130ecc04a43ffa23a0ffa307c735114246448cf89e685af0b5c34482ce84c709a42ea82d704c6183c430468988962184131454b8e661cd4344803d2322467c008865f0c76468c2a5929e8d071a0c05f4689a4161a0e01d83ad04c518b636f84d084d30c3413445e7a0a242ea1b8cf831ebe405c72c87972015060e2e1818285bb499c2f3882a84d3000c3ae887d0eb609a41b8830100060c2c16e862c86e3000c3ae887d0eb60c0418583710c5a09a61da87b304d24dec3f088b9096d171e3d98bf70b7a171c08f86c7041a42e2316c62d24cd197e6988d5705260002319c9e7114118b639991911055183e0e581c08bff22844f385e79432283440e8a1c8bab3de47c682d31fc1166622b914a8ae703ec2b94039807226222b9c06103964e922adc7cd197113de7a38dd11fb213dc89d412f9ba238ec7e48fd91fba1f4c09744f79fb2132c7ee44ab8ae637420bdc1c702f6374220cd16d083208e224fce5d052e38b21ffcf9710250f9e0398da68737204c27b911c82f705ec7ed422f845e3b920c9c4cb03261eba02ac68500aa1f4c16f87d486ef0b1485582b4859f17542cc420d8cfa19e451041d7812a09a2096c9ed26e212aa06bc80d1ad902f67ce8ff305363d42031c4750f3901367c18fad05a6405a001c12d0616000c05e803d016202dc096804d0eaa1d5c4f680d700c6091493c823b04860c6c344821b02aa1d2c07482db03ad018e06b8003025a01343ab85ff13da1d5405e803d00c608143a3825109d2083428784992172156a10dd03d27f9018e06b812d009a27b43ab8755000602f401e80b7043617c4031825b234d086e00180bd025a02dc026874b13da00f43aa83cb24f2035c3ab815524ce086c12d91d103ae18b406387d319b9086e05e803d063617fc05b84e90c1e126406f8c2b0f3a072c26f40638be21f0c18d93fd0436127c031923281af000c096804d0eae27b43aa80bd007a02c405b80bb059e08ec122824306360f2c34492790e960b6c0de81d70f861f6c8d380e90bce04bc8ae80d6859f04b4001804d0eae17fc4f68755017a00f405b8377040a093c319874b0e861d1c4d79267037a3e0c8098fad1fde0b3c13782d10fa6401472c881101be473464c4377825a000c02687570bfe27b43aa80bd007a02dc18d92790e961d0c3a381bd18d60ddc12d87db002a1e4a1bbc0b7073606f60aa80a5814a155c2a68cda814b1acc64d854f193d0136001804d0ade1bdc3b0404d800602f401e80b10c7213fc09686970ec2144c026823b0486091434483770796035c32f84cb0f5e015c49f86d30dae1abc052404d80061a5c3b08561016202f431c804d037a0dde3688186837b02f493c812d049e00a401e80b700f6499c1b882d701be072c4e940839b8a0f9c6f3407b840a0ffa026c12d00061a5c3b08561005202f401e80b1016e02ec31c804d00f64744041825b06ee06f4104828b2596414401586650cda19d42c78962837b075c1e581bd06e201543414377817a00f43fe837703ae01540de404d825a000c34b87610ac202f401e80b1016e) (ReplayFast.packedGroup 6 0x934124804101f200ec04d853f10c2023493592430e9600ac8e9819103b604d41544065807200fc0188061040e000c049806501364e94919808d24d61d2c922852b055608e43b486630cda1b0c3008739224215cc0e6861101724b440dc408d80c248cc10387330e6a467c31d919880cb024c032803f00620184046409380ca00c401f800301260d5c3ff873112360712049c0ff01f6120412583a321ea1da2046d3a5075a111c9d84065807e00c40308003048201140328405248248ca032c09b00c203fc07d876921ea44bc3a580e2807300fc01880610dea00e411f8249083202342f880f9058100e61da86f50062000c136809300ca00e43b440658126420c06486f504da00fc0188061011a0cec20c806500061c1487a81fd27264e9431c8281069e48c2049c6f50192000c9bd8031007e081c07f86870ed10236251828280f70b542944065807e00c41dc804188f215cc2404039808a1012018c03f00ca091403d8031011a010493380392406000a020c03f00ca09340188769049208fc03d805d0082000c22a84812406145401c93692216147c4ce866d0d5a15fc39c84c109ba0a4405a81a905ee3a347ee83bb1e8d0236032803f049208fc12680410f660752018c065007e092411f824d00f6010400183fd0e9e00c408a815524ce1d2c0df92030a76024c052808d1fb5045601f8065049a08fc124936907f902367d682bf1cb100c601f8065049a08fc1248041006101ee01f8065048a00fc103800303ee000c39a872d00ca00fc11f8041040e1b043a7826922e60c5401d820c80cf198c08f40658592010401f8207000601941238243011a26dc08d83010eba0c2c16e815500ce1b449018463136a1f4c08a92d7025e118c274807b09961acc650411b811a26dc01f8065048608ec12382c90082081c00187c326f640f4180875d0616086c08b8bdf234e19b430f84cf0b7a1ce40e884ff04e206a41318e9305aa2c2403386d7127221cc13f8f6502363d72046c0650ea2000a033ce5b1bc603a480940658592010401f80032406019c01c806515c6499c0bd85370eb214541d6826d056e07f496b840880cb000c9018067007226dc1648041007e081c3d98bdf26aa2594368861b0e0e1fbc37187690a2a07f413683b907522b8c229822f039201942dc85f113ca0d8a033c00324060b24020803f0d820be43a6874f02f6055457184ab011a0bec1d1823900ce09c427492fd09962c2217dc74d0e0a081c23c848104da203c35281fd1392144415c42f9807e1b040018705040e1d3c13489ae859300fc10380031056010400187350e66467c01f82070c66010400187330e6a4b5c8cf872d007e081c360874d127645cc29a823904da1eeca1242b98b1a0d72046c08d1fb9098e8058de10326404a106c735241600f4050809d0cbe33ca0fec6a5056e1ce20fbc9b70c65075689e8935058104be35180470702179c39c411f8cda1ce2020c30d0081045627f8519032601ee8088e5705b23eaa020c003240600fc03d804104961da40888115007a08f4441411580f600fc020824b0ed215ec2ba8249047a03940018291055e279401c80b503a9010603d803f03ee000c90180030e3601ec08f811504da1da42ba857b022203943528041025e25d401c82fb113624640fe87390df6083478b8e091e260ae46d3420da022250480641fd807e081c3198002822b047c03d871b007e081c00186bf04821a643ac8115041a07f438584d10e71083634c872907fd07f601e80030cbe1a6401f86bf040e07f439c90b90e120d720fec03f040e098c001411f80f600fc08f81f7849a107208fc0030e561cc403d871b007e081c15b83ff04d902d644f889b2112428405a81fd2022395c4458faa816b3d941938f3480f71c6c01f820700061c14360874d0e9e01ec11e8249022a480c05a803d03ce07bc0fb811f0d46462c16a878d135e1ada08fc0030e0a047a0fbc71b0d821c14103872d09a1075617c8e3b1ba2013c27b41c78066124a03dc0030e9a00fc03d826d016a00f418a81d480f7000c01f807b0e0a1a9410c811f816e1ce2046ce5b057e3eba03dc74b0e9a1b04382871b040e1cb41ba893b00f6137c2c6811f21ca0ff4136918b069202342fb411f8d821c141644117a6f625ba041c5b90b8a047a03dc4570fb500fe01f874b00f614fc08b800280f7000c01f875124060b3c1bb81c70e9e21643a3874b0e9a1c14133803b041a00f432f81e708960e4c0fb807b0e5a1cbc9338c6b010501ee3a5844b0e9e21643a387510e0a42e41b887390a36068403d43718e660dc20fbcae30e5a07da225c97b1432153c50a439380060ddc225420d807e000c3a89203059e071c3a788590e8e1d2c38287350e621cdc571820d001642e42c6865d00f50dde01f800324061d3c42c87470e961d4438282050d4a0adc29a89c921721ce408b89af0b1a144429f8255059e1a3493342d78a92155465641f795c62b7c56d863b103a166457041c7807e000c3a89203022e042416b8003007e1d44901811701f20b3c08481c70e9e21643a3874d0e0a081412a89af12ea499c23b8c3a822f1d3c42c874d0ea2099c1c99261022e09aa0e3c03f00061d343a881c704ce042407c8003007e1d443a681c7240611541bb81f6838f071c5b9453f81f2474229dc1fb00f73c4403d8ee486ef)) (q (ReplayFast.packedGroup 6 0xf44b784b7046e050c186824500621d7439c9289016202ec0d79233055900c63d98935006209bc0d786d480632b8c61a8073035e00c20a1c015214e0b0208fc08b0731014e3e18053073102a620f840d17cd022e0298417081a326404580a918a609bc65c82ed03ba050a054c053082e103464c8bc118a609bc65c82ed085a022c14883f9015204f40f4811f08a60e7c443817d02163b2a054cc9918a609bc65c82ed178210b40c6829116e2418c1f5886710d6164c4628897110e09d418687e51f1e239c4a9873b19ba0334173408b80a6105c2068c9900b232e41488b1b05e6022c09e815b02b2076c18e80a918a60304137843102fe1e7c2dc85bb0379056e20b805319722c6c179840d19322f040c6842d18a609bc061849d0356219c39d88c504ea1f948b4408b80a6105c2068c9919722c6c0458c53085609bc0c78b7105e601646718aad15560fe40ad859318ee11ac02f88db0d6624b48f98cd50c7209c41ec8cdd079e33820adc3f90512066444a83112201022e5b88cb91636016464c8291178207ec831818d10ce21ac462889718a6064413a80710fca1cec473405380a61234045405380a6207402c8b6f00a6022c1fc839118a20bb42068c9708560fac5df81dd04de050e14882830551022e029881d00a605040ad829100b22c64628840d192e09bc0ae8bbf02b2076c054912f028631d41c6805919be31442068c9704de04f45548aa70766022c99b8b931f16331c12f858b066e45748a0840b1f3d057602c840d192e10ac1fc886d0186127463a87bf02ba0b52144c45102ca0cac8e782231349056e029815b081a105c02c83f924d620740aa926716de325c55382f3085609bc1c8846b11a6235446b88d9112622c4461889121c6211c1e88311033231d402f858701261acc03582230dee0a9c66d874b0e8a158c25a84e90ec21a8c14442a780b2325c137842b05e60fe406382e70e76289c2a182a70ec10666195852b037e50a48ed415b80a6105c02c83f9081a20740aa8b6f192e2efc1798c51276a0e440c6843c80a7105c164815b081a31fc61e826f03ba29ac5348059196e0a440698283016e32c4654854703ba014c76b415b8592063c15f813d03b6056418e83b301162e4c998917d0b7214fc3a58199219e204c308815a857f016420b8b010592063c2068c7f196e17645358a6905222d5c61e826f107a0b74632838f02a20ba465882bf195218e413842bf8c4a155417286bd01820afa174c41700b232dc1648b0116ae30f42068c7f0bb209bc148883d05ba319421a8151071e153c06382e519520ba465182690bf21af2174c151071e016465b863d14d629a41ec856f0dee32d42c1862323fe0f74492806b11260d0427482e305ce12b424c82230e7612dc27642e58c4a1f7216ec059196e0cac0df852b0446030439d874b05ca32c444c854f125a20cc93442c9882e016465b8bad001a0b246ad840d18fe2eb40c68059196e003414883f916ae30f4137936f08720644433886b22ce114c4628903112e0f5430287e512a6204c658873b019a4a2c1748ca30446196a164c059082e32dc5d68b01001a103463f829107f20b245ab8c3d04de10e441e80c3093a06448b3845327d20b561cf934285932eb463f818d052230f4137936f087220f4061819110ce06ac8b388c50e76204c3f283d4857f269c65142ab8d1648ea0ded267128e3b2c3ae87511dae204c83481bc85530c3476541438c6a050a141d27101521724281427f88a250ac49e427185221d2c08a86f1219e1284109828109761fbc499894284d305443d58584849b1d2c08a88f112c906461378439023f098c76941158e9612a486741018b6e061c618907481c7038c6514059a35e107c02c803c81f301cc1f74059849a06bc2cd8423082e07b402c8b0103222d5a02cc24d035e3c6c2a1862f20be166c88d93ff081a108c20b81ed023e0fe4138805927fe03e45848101162903e69ff80f904d20452138c62f035e19442de93ff083e047c325905c81c72c040718b5684d3040440f80c522ae289a080caf7031a040457140f981f22d7a02ccb2315822ec45e0807300b104566588b69162a01cc08a4263a4e213e2126c11f035e105c211840d1e36098c2be862f20be13140f68b0f049a32f2131cf1b0846047c131856900522a3c0298bb484c71314206841f0846105c0f6811f07f232a45878bb5191a00f45b28cbd225e0bcc02f8c6c849b33546548c8d27aa2d9210dc9ab11ed08365fc896d0fb507de27984af0a8a245c47b8504839b00bc22040418ba201020e2c0c5166a210c51341918c5e446c65185df00e606420d3c1e1277616f482e80ff0b01064665a862f008232c40d79204826b12bc2ee864102a61eac0d3902c825f17740628590823f06bc8f2411b899e12da08accdd0786324207cc2f327fe33246608c8907221fea071ccb9196206dc5d640b58ae2160202fc38b02a210a43b84059977a2ec45da8bbb0ba60102007c00f003e50fa007d43f00be003c00e80590559029696a923481271eac8d0408d885210bc61940418c4e140201fc62f03c2415c3274039886640fa018c0491b61000e00180390ea20104018803f00c20c3418093a50a5608e433186c500cb1d743a882db0b66461439c4041800600e401f8207105500e601f803100c2081c001803900ca) (q (ReplayFast.packedGroup 6 0x50e486780be84f7109c13d85e881b34bdc06c406d908a00a424490cf00da0b9c00b80251552108405f42e785fe00a2036c02900da324c4d0406d860a0c042ed864306060bec176867b0cfe19a41838a6b10b62a4417389c900da26dc49880c1109650344634307992600a2182c0290912433a181c029090e1bca180c2ed0052324c4de42ff8c5e159217dc089002e009417d80be8347068c4e942fb8c72121c17d904300510bee8fb8089005219dc2448669219e1ce217cc46700050bde14c8ed285db208406c42e99f1e3dec1688e3c85cf2aa42aa8a9085cb1fcc0ca83db27ae0fd2171c63500be488a16ed37510bd0b568248b7b02361a1a164c05903c2113c05241598ac2056213ac2750e960e5213ac2c91582031c13a42c98e9617ea09fc13f26550afe15f8f2d05b2386215fc2df05a6386a155c29d1c35068e0d182950da90aa69658f4c84e309c414f82a51ddd09c674f82a31d5d08667f18f672596126a044c08906060eb420d81f48113109404441918fae1f343d64167881e0642091d4111615022e05c81668113106c04483ad04e1021604288748113022438183ad2352022c20d83ad05fe4d1c10c8123035206f2091c01b002602542d5408b88360eb40f585f5027a1054158808a81130eb420d8089057e0c149b081490432050c0de801b0026048c2d582ab012906060068b9881130eb420d82ff04324d1c1548181221606a404442bf83d6106c9a342ab8b121bdc2f282650f2a495a147c9db051d055e04384b88243056c09081568553101c154428985122e741448c2f0876315a154c3ad0c890a9e02c847a828f2b3c0494085827e051c042905085130a245cb843918490a2621b8520826b031409a4283a23a472a13fc05f000509d63a58bba84e30c149b4424d841608140ab41c1838242620c0c66f03020752122c16502761efc110827e847308640bb422180be07a633282210e624c020c4c55505c902960c480a527f5075e8848282838b15240e241d580be49f20dec05f2671024e1c7809283571a14951419980be1de20c8c059167905fe02c852482ef017c1ac416b80be0d520adc05f06b5055e02f83528287017c1a841418a32279208fc05f129d02a6a0286ca811b0c1c490408b88ba055a044c05f0111019602f93be800f001c994405f8846001a029c88708a6098a00fc7e711ce3a62003c11f0116001c22a801f081a014c02c840d148e29144aa8b4b011a315c1c58151185e10bc02f82ed0f660fe41da90490dea046c49a90710f160d3419b8c851392065c4b784b7046e429c3b88af280bf0164054401f823e001c22a801f077e014e63580d90285007e02c80070116047c04683bf083e056c63587b300a60ed482486f5023624d48d3903d0f160d3419b834b002a007c4e484df12de16f425b81970d5a08dc853805f16722cbc17681af20ba09bc4a180651d95017e3d989350dea0efc0ad8059007a050402f8c2515d2319c137807302d6072c0078d9e82d7309428f8c6f018e36441228e2880bf01641fc838b02fe09bc56f805f1881050637a82eb03a9046e1da879b0ddd022e0038455023e1034045811b149a293c018411b800e047c045840d023631ac22a89bb137a00c208dc11b031a001c216811f01161694206845502d605340a081438f660ed437a8031126a00520a0c9771545046e003811f0116103422a89d713b200c64aa87b3076a00c482486f527ba1e6c8d384df101e046a045c11f0b4a103420f800707f20edc046803d01162d3c64a8c3318b6176c21782ed02a20e2c235839711aa235c36c90e302ee1ecc1da9049126a1dfc64484c90f95022e20f8007023e00f41db814116760bb413785a516da188c4dd81bb0c8e1034046808b0f660ed482486f5126a40f48d390e70f161e6c1a6833716be272425b896f032e088c11b90a71572248c492889305c60304063888d16d10506003811f081a107c046803d011605040a1826f0286001c08f808d081a107c0ad83b70b4a1ecc02983b520921bd449a91a70f161e6c1a683370696007c00a89c9096e065c4b782230d5a08dc0bf838b18e631a431190a715d6248c492889305c60304063851f18e105fe7d18e8505563cca0a1c5db000e047c04685a507f2313c614862302a20e2c235839711aa235c36c90e302ee1ecc1da9049126a1dfc62284c90b2d050620f8007023e00f4206815b08d205041da904903ba3b3c1a582931d4502361d091db066e4122045c08d085630a2018c6f50285001e20b8031083e001c635808a82bb082c10483f71469056e938847e82b313d41264031882e00c40ad815902ba050e1ce87bf209224d400a91a70f161e6c06c814282bb05640ad8031073a0cbc8ed415b8dea05660298cb88063105c01841439392046c5ef403180b232dc20b811f076a1ecc01881430dea412449a91a70f161e6c00a89c912ca2f7c51b811a828700c408f83b507c61ecc8e68c7b168a28d451b86230dea412449a90710f161e6c1a68337069631e44e4819712de12dc11b814305d60c34576855700e623748db4031823e0ed43d983bf006241243c5879b0dea24d400a89c908a62062018cb57083e047c1da87b320921e2c3cd834d066e0d2c0cb86f5126a00544e48031003f007c3388017108a08e40eb403197be1fc430d847f0dea1ecc49a8015234e) (ReplayFast.packedGroup 6 0x4ffc0f68627091e32c407c8b5682cf029c65141378116029c58040d5826e03520b0c001025f04bc14a829d1abd04be6ab82971af9048e03982dd222103865c88c4b188a06dc59d40b581ca0c841ca408b8c5621542b8816727fe446c87d85b70b7617bc27184c5025e058405a88010246022c5c88c45036e312a045c05906420cc40458039176215345dd408b87220bcc22a8073176205342198b0b10d2038445a88d308d612e409d808b09224daa198c39101be0bcc22a80591ca2390472c824f04ba12e470f8e692396022c21882990f9a0cc47de43218bf64b4a091c4c502c218ac88d80b510020bcc9ff812f10aa059c4df8bc11992314c66e843300e615340914161a3ca0784271885502ce2c6c0b093ff21f616ec27185ef23ca1314315911b100204bc2db885502ce0c84409873b06ba2c245608b1515c609d4278814d095e2ad48e2852c86430bac22a87f309720c841d78ae286430e4423588d301c22b042fd8b0a82c315c487d85bb23ca18ac88d8bc7100216dc42a8167099e204c3a1819f09a2431402c816710aa18ac87d8571178e131422a91e52236200426785b70b76204c3a1819f09a202c40b084dd06420e020b0c5bb0b6e0cec045821d068a4f740b0837086430e1c19044d182ce21548f28571178e137402c90fb0b6e213c0d084d089bb082c33582050cfa06a426e44cf8c361fbc28e872f0f4e133c1058205035205da097c4e321f617bc0b38ab923ca078440084ed098a115427190fb0bde18ac88d93ff10aa15c40b3805901be13bc5918b5f16d204bc2a68b431cb204ec25c44ef96422cdc58f44eda1f617bc42a816716e113162b88167098a23342c08bac898b47940f984c489bf19f426ec7a702ed134e034802a89a31cbc28d84cf87520d8c4078768898b43ec2f781bb09c6059c42a862b22364ffc0714109821209c225dd153094d02f605e84bb1e660a947d244bb85320a747ab44b981c60fec5d08af719322d3c64881b719110a861508d2f1a660a8c69842a185420a7c1528d5e854335f41508d56896f23bc0008d7d053634c225acca90aa6328a256c3490d3905160a28137005512ae25684b5095636da25ac2a1054636e2256cdd51b7a0a7c6f244ab854a3742254c4bb0dbe1f02253c09b00c200aa0cec19d07e9060e2db8182814b113c05244a38a5e1c3a250c0e1124a21ac48183350b524fb224ec85705a20b7c76e449ba0822a4a249c33712c9122e26584c71bb505e63a68178891315442a38b02890f1a1435843f9890e0fe47f282951f6d0fe615183f8890f401c7d482971fad11fe1a7833b032d11de1b1876288573e340d78eca85cb10ac9fd42918c76017c8eb40258522009204bc291012d022e14882e4807b022c01e42c985220b22154c29105510866148821883d307a401e446391f200f2044c089007908e611c803c80cf0a44033445f8522460a110c2210079014e1488052848b091401e40a585220292080c2910201098e148826283af0a440eb445d852213e222bc29125ad112e14884a6867b0cf401e444792ce00f206ec0dd00790236046803c833f0a440cf444185224b2a005c00b007910f614884d282570a4409544378522117a212c425007910c614893d6885f0a44443442b85224422214c2911861084e148821288470a442fe44218522464220fc291155d05fe0bf803c883b0a44839441b8522195a20cc2912705105e1489270882b0a445e244138522375a1b5c29106d5103e1489086881b0a4482d42b7856e00f2158c2b100790abe157803c817302e401e4285850a00f2143c291050d102e395803c88130a4439c428d85220a32145c2910515101e398803c830f0a440c3416d8a8a123c31385830082413c47b88fb223e1c8c0b68162880b07741de43ff80020ffc14a82931a610ffe6ab82991a5d0fe614e8f8e87ef0fe41fb8fe687f30a541518fbe87ef0a747ca41b5836a4e72138c2711e2a3a941508ee4802f005ca214085802e0212045c0170115035600b80d48507005c1414031802e00c2122c0170489023e00b808e82f3005c0bc4117802e045a1c2c01707090fbe00b86328737005c1cd43eb802e133a1eec017096d0f6e00b8600855b005c15643d9802e25ba1eac017135d0f4600b896281bb005c06e408d802e02321e7c017216d0eee00b89328773005c37343b7802e24f21d4c01709bd002e00b800a8747005c49d439f802e1e82040c0170101062e00b818a8733005c6e94397802e4b1a0e9c01703a50e4e00b8adc871b005c8c64387802e202a1c0c0171bdd0dde00b93e686eb005c8594371802e499208ec01702390d8e00b8f9686b7005c5e4419d802e0672067c017019d0d6600b86e486af005c8734355802e279a1a9c01712a90d4600b9172869b005c8384349802e1e4a1a0c01709dd0cde00b911c865f005c85c432b802e256a193c01720a10c5600b87f6860f005c82c4305802e1a02015c01700550c0e1818f6d05323efa181c2a5053a3cf2180cd59230e345217fc05f0dd90bee02f8fae85db10941fd803c81b3104c06c41658f7e081c105845102ca0e1a173c7f3286d00fe07e8113007d03663f69436815f02bc01e40bf818a16b49c5406d829a2c2c091886908d245d2014c62f00b2078491840258fda30c200bc8af01b201b493580890052005c2458489004a))))) (q (q (q (ReplayFast.packedGroup 6 0x355a088c005067603fc08882511aa6017c6ab83450d52081430c85bf0b82170c2db8259047e139469b838328321d3c6b086c704560c1c00083c505a6307a088c05f05ea0944040816081ff001419d805f05d603fc0408001022204bc17a41919ae20d7c69e4131815e00aa088c2051252080415b829504b208fc68b8d771af635946848d39006e120c08c809906320ad207fc0810b6e16fc27384eb05d6017c17a875902c103ae30c860d037100160758005010200046b1805f1b020a5415b8125040a16fc2db83ef01d6001404080011ac6017c6c08295056e0814494833081d716fc2db809184a609442754005810200040db84c101d60c0468a8d5904e600dc46f88e511d242f44298841022200140728191012203fc67592b31a0d001668a8001008a117c68381330262001408c8d53065a35543248259047e357469b86b505a208b2088cd1504e6015c4a58693056e40ec6af40eb8102000402f80eb086e35da075c05f098212b468b827d04e6237c85080eb0322044469240eb80be08142c485bf0b6e264c0f184e71af224a40758d0883c716244c9808100be06dc0f1816105e60bbc0168c3883c7000402f82050b7e16dc15b81251afa078c1998d09125213aa256c081000210de14a82f48103017c0db82050c32163c2df860d0b6e2b640dc808112f10fbe27584e706671d4c36e90768663361c6c5868f1b16343c37f81e30c2a223a0dbc56f032316fc2db84e704b213920b6ccd5091e332208bc05f114900b61d6805f0406480c01681f30c5e4c3a016c117005a07f438487070e0a0ccc1f3402d8112045c04b802d00be056c0d4936526ce075208bc02d00be045c0ad81a9260d045e31d802d00be20143f48331049a05b486f808908ae011429884b112d627841858abb260e1b7c01081eb03be06a40b5832906e606dc13580950982000c08b8295032204dc2c587d306571f3c7e041919c6e37e43ec88a71c5d045e0c881371c8a37ec4538e3e805b017c04486a1086e07d41f7802d084216344e4402d87de022402f86a1022e1fe421b81f509021084016878f06550fbe08b805f086e02240fa842107dd10de08b8751086e11cc74c44378ea2045c21b811f07dd10de044834f0086017c08b92030ff218ec432875d24e643dc21b8002822f1a840448409022e4e442c487070e120d741f341178e0a19e40448067022d0dc61b88eb48953102431a90ba894f34a468d82a51a49127605a85fb158112466fb8de3053a372a245c4cd09163fea235c0491e15019609e806488c7170c2df858f09a50e9e1d78532855738841d382a505550c6e18d8463053a0a9479d44639f760a647b544559b6a0a746de42ab85563882221c79d011110de00082991a3510567e1901f05323dba014c11d00510f9622e8263102a10542e08628857b108c46482788203022402c81f30c5e0af4080847a879738cc14e82a51e850c0e18183ca82030df41f2810083ef07cc02c93088197032c3e481f688631c2c352840887d740747f887cd1fed09e6211842904f20a1a1f3c05f26110f6e010801313c10ee64e78fd6876f0a7c79b43af875e0a7414c8f68875f3cdc1528fb6804b18ec012880682db20140b68802815702ac929884e87471f9c31d89c710090df60dc80430831020e9ed861b0e960df4041853884d34f6c30d874b0ad650e41be8083810609a21cac4f30a8e10cc06684a1038613542d88bc2870f119400143858cfa12b21c0c20709750dc6111849c83d3255c0f4435192ae118a09ac54d02690cc612683b886434a14427431f82ca0eda16ec207094d04fe31a813e81b303644e641f78c7e07da016c1b100590b1e10383ea81bb255c06e40a980be02a2018c2d5006109a61c283da84371524247804101ce086c82741e5819a07864e28b0a836f1d24254416d8fd20e8a0b1c3a306a2201a09bc9bf16262afc0668ae081f31aec5e640f18cd6081433c84091099003e09b80f9005204a40f0862f0b36194432991250b7a150c82e80c101e2003c4c9816302da01cc1c8895e82db022c0538b6c82c707842cd800f1326022c01480430c5e19442de905d08be2774892813701f2058c5ad400f83c218bc32885bd011600a4021905d08be04dc07c89dd001e05b42218b0882db18bc0f0912513ba022c0b180a716bd058e0f0862f0ca216f482e80c10ca6150c2e680290252277421293b7188a31a41789209228e03ca007c0f103c218bc32885bd011600a4021905d08be03044ee9125001e4814094816d036e058c48788ff136207942128b68836f160c31781e1224a48140458425276e2d94667826918d905b6045816d014e2c3a0b6c1e10c5e19442de905d018200a4902812902c6243c47f89b108862c52078c08b0052010c0f0862f0ca216f482e845f01822774892800f0ca6150c2e692050b3604dc07c812920be01640db82dd01e22c3455b8b131332266c247816d0f8a0c7c91291c10ede4352078c2c716c601cc1f380f108ca452216ec08b13ba18bc0f0905f014e3322163c163121e23fc4d88b6703cb01cc3d141b793262dac66188f31372335a09bc62f01160164044871d086d03e631781e120be277409b80f9194232e40458ca703ca21742cd8b55195e0b1c659416780e637aa07cc0f903c2022c053859b196903e609b89dd0116174c0b384431952) (ReplayFast.packedGroup 6 0x17c12d825f017a0c0c23287d302ad03a602f8003079603a43ce82ab035204140ad83a704ba09cc18187cd02ad010e02f808b229e003c22b80430a863c6c0d4815b03ae4e9412e876113da09d41554043a29e075c02f862f00860c6c326809f0b6e061a021c05f001e022c22b93a50c5e159c3ab849d0556027c20c8187008633fc6848d0b1a1a49b468141d780be18bc42782a10655062e36881d7035a1072096c2870a1200845c4412192d2331a031c05f00c6027c18582a10242112c20c412180be0c2c1508063008605dc0ad805f013e004c146832108f9018e02f884f025a0484031824c825b017c21b884e8243017c096884f0ebe1d5440181f70006091c4f08121054a062c86042a580be0a941558b8109390a9605184f501bd048602f812d109e1d7c3aa880303ee000c123802b00c60482123c05f03260c6c42780110042008c04d824713520aac2918c4b057e0b7c16c82a51eed04b602f812d0616213a1e5c05f079510de021806302b504b6096843688b332dc5808557194511563098619032a09e221bc36b0ec509c602f827086d3017c3ce428d86d20f7c1948675051910560c381b104e10aee70282bb1c050fc614790410da10fbe28684a285071c4414143d58b762fc21e2c513008e10621d8c75d178d0d261dd802c824b012c1788b3a8237017c9aa834917c6046c092895700b1049610281250751046e1a483b102360ea4354904887630d24102805f02350d2689f93550e1a1d441a443a18e5e0ea21abc7470015046e9aa8be3082e009c00191b5074e116c1ab8a6902360ea21abc3b108f606a408f8356872f0824078438390a246aa1b7ccfb054633c21afc2a3053a3a0a1a5c35f06950d8674482951d1d0d2e4c6834b1fd50d7e4c682a3052a3f121a5c29d1f310ad61a5835f052a0ad21afce451c7e16546fd434b9c5e38dc2ca8df885770aec7004017832e005a1a4c3b50dea1d1c2da83d482fb14fc0be43399f9a3f3c2658dce86672f0440e8bbe8663017c91c432b813e061a190c40d08460d72083c10705010c661ce8328862f0814104884e833305dc0cc8328860f12843184085a6664a04042918085fb1c24226419180be0642168c3fb056f0d8464b42b59cc2395c2ca8dfc8567011422f4193882a064c14e82a51e810ac60d890bb0a36197214cc65908aa0a9414c8dcc854f32940628ba484e7116c001423f86921f6a116c1b1087908ae5d68cb9001a32da0c0c18118ed084e30d9289065d078e0db8183160106de1fd8af71922153c64b41b3a72205da0d7c20b09bd06ae1fd8a4c833702f43ae8fef1ea60a647d041938aba10520c8c08b0005061602f8386830749742ab898e82d3017c18141619b7206bc6cd4157861632e2097c02703da12e2088c3eb01220a74195858a81d700b40f985151e35035e277804a8123024480187cd200102463e987cf204902060f982a680b30164190406f9fa6119c7fa40598e221c144274057821e15e2013c7b30bda01649ff81ed0c5e4eec48a905f2236015c00e8673004e12fc03787570ebe2f7c40c91a70b960dbc0b4406f84120814013801d0f66213c0d49121023e172c1d0816880af01bc2f688cf122a4eec02b839727461e6c22983a880df01643f994370f662dec3a3874306920e141a093a280af0e841a6404b957225c41bb404984a201240d7824f056601241588253008a081430b85c10352015c025829d000208ec04f89ed08c6041440d404b809206a4129806f0096093c2c48005215a36146b98d8919f63464265816f16b5015e025824f0b1200148568d7719e2035c6bd84cb16b50126158806f010206cc1a7833900ae04bc08880488103017c075404b809601be30b88ea8097012c19c805f0b120014856804b067609f430b806f0b820ac414e800113da04441ef881a80df012c2c48005215a0ce419d83168097081430c86170c1a0114025805704a2017c1fa83f10476027c0c2846280af0ac41298045049e001410286190c2e163c2df85c30c1a06cc1a7880907ea0fc411d809f13da00ac128806901fa117c082813d09fe020469485c10b6e1f7c2c48005215a015c03740818b82170c1c186170c1a202467c8d6903224dac5a140578102024426587af00ae24fc0d58d8d0fa235d2048ccef0fa233f2040c5c10b860e0c0c98cef19da0244673404b85620444000804b03660d3c097829d03660202097c5c10b6e093c12987df0c2e18344048111000235ac17e8d7d078a3262025c1110002094c1278589000a42b41288183025e36146b98d191ad60c5c6c48cfb0696132c0b7804b078a2d1a097c2b100be0a74025411185620114102823b013e084c12884628097094c1278589000a42b42e085c31ada35dc6b28d7b04a208ec8198cf101ae0e0c69c84cb06be2cfa01bc483006e071c22c88de800b1bdc002804b0b1225ac102858f0b6e02c42898157005503fe632838f16ad02461af8c76800b001417a408183523492037c5c10b860e0c2db87df1b0e35bc6b38d3b1b060d7c3e88c76800b16fc2db8091000a06dc2df85b70dee13ac27281a9021a2b64037400580be06dc30c86170b7e17042e185b7000a0cec1a280ff022213ac82982f5025e0204129800107ea05846aa8d5304821be40168649078a0e0c5a6819b168904be08885b70b7e13ac07f805f04a6)) (q (ReplayFast.packedGroup 6 0x3f1a1c3c05f1bc50db602f8fdc86c3017c7f8435f80be3f8a1a5c05f1ef10d2602f8fda868f017c7af431980be36fa187c05f1dc90c2e02f8da68607017c6e842ff80be396a16bc05f1c390ae602f83f4852b017c1f6428980be3eca101c05f1f5907d602f8f9a83d7017c7ba41df80be37120e9c05f1b25060602f8fc88273017c6ec40f180be11043ce40038616017c93b800301e2182c3528205005a1454288872902f21da44e4880f057103c6001830b02720604044802d1d2a045c23880f10741060602f813906160224001802d0a2214641ff82a50d9e11e40d48ad106ba047c40781790ed104e6044841b00070c2c001402580be009410c8e87052e3a32064c05f1f3a0a5c7e4402586be0d82001c0890882017c1d6848108f207d418b8291004a022400181d3027203243cd82028273077c0f58449030204e4006838f164504e65b88c5316362f042ed813907c233520e6d35d23e506b60e692bf06250096185805f0dd20094102808906ee0eb424081eb043e080c6718289082e04b4214845505ca1b4420e81ad02d50a2602f800316de31d41c781d2840741243c589c90c05074e16b829d052a3f42012c05f0dd202240128203109e0c3c23a846f00860e9c1a38289247210840e9420388820222012c6e901120094220820305fd009602f80890dd200943ce820380be213c044847303be0a241d3402580be02241018043004a0b9620784290a12115407142d980be110a16bcf8b05463e9215fc4b31c0d0ad602f863723ad0aa602f8f10854b017c28a884e83cb0db41b981428197017c21383ed0bd1008e0fb8022809710cc0f24023804607b4065804a851b1fbc4e041e1a6fa1dd43b993dc81974ffc317911b001e022c24e828c8097009c9ff81e10e32008c317911b03da012c007808b130a2bec57f8afd157a2be42f0814d0196264c2f194230752109c15241e1804618bc88d81ed0096003c04593ff05522bec57e8abd15f2127456d81e1087210ec576813b15c90aa6011808b161e008c0078ac127fe008c58a81ed009618bc88d8023001e4ffc0368b0908b60a9624e81e08047017c317802323ad032e2a284f3095e160c313848f0195008e06c800f00450a7e02f83b91ef109de02f884f00b21db2092c7a70d9a4baa07ac05f062e11da071c44d2721038602f800300db017c0fb93ff001e07b4317911b00da49e401380e280db017c317911b24f207b400793ff011603d4036827701be12741468d9301c20a4c5b48b65024a2c8a149c0731762330465e8125886607144ab406d80be01b4317911b24f207b400793ff0116037c24e82931c760a346c982f1024a01cc62240f580be01b4317911b24f207b400793ff004e022c07a41378d36136c3d340f580be037c09b80f50526364c664807316e10a4e02f82771c761d8c23482611c9909de209895681eb04dc13b406d80be18bc88d927903da003c9ff80270e7601b407a427780962c1c5868abf162609dc57040f59636314c66e8b7119920bc407a406d80be4ffc06f808b04ea0a340368b2316762da40928b65086607144ab8e3a80db0e442f0806d176a333c3308cbc80db1cec0368c451762330417884330a92141c8b8406d80be154c0398e590eae38ec23082f100da2e42146c04b15c62c3c5608b15161209de21981e08433017c10c827f0c5e003c9ff91d701be127472e42638a26097e023845e80eb0b4c9568885107e1c04028807900ea15341e4425980761bdc04a421980be08640f88002848f017c5e380028433017c78a41d780be46bc00141a380be0b920cdc05f0fe60f920ccc34f240604ba0abc05f1e920a541db402380be0b2c39987a90e4e18ec3f3801f100a1d443a3839f00be1d2c3f38023040a1c3c1ff835d022d04be0d4811680cb017c9fd866b025e04741a98064825f017c42783ff0fe6065434c925f0562045a032c05f27f6213c35186a10f0204741d98064823b07ec08b411180be0ea4333866302361a94354869f0d56200c1a587630e9604740fb847908fa000c917834303be06c41fb85a702221f3424e82b519c1047602f83a90d4a1a7c3b1874b0ed61aa41a5880307f2046c08e8157011615dc1598029025e12740c9c05f093e38ea0abc05f000609cc2ad83f6823b017c9e781a2819f1fbc3f3826301e20d241dd805f04c61f9c07883a90d4a1a8c350811d235e1e040ab8f49019e017c001845b04c603c41d486a5023608ac08b415780be000c14a829f05f23ce4654918b11d9047602f82630fce03c41d486a50d320aa435086110236115c08e802903da446c9ff929b097208643e681371c7638b41498e1c823b017c13180f107521a941ed86990d42046c001926702aa0bbc7a4845b1952055c3a79389103217a408e819882af017c0f387690e960b5a078c05f040a03c404581150a2a000c0f386c914d202dc0db411180be05cc06f83a906921c94427409180be044404887d3053a162a085c09b0289042602f81a281d3017c08584fb04b2042205ec713272206d40ad406382ee056c3bd83188087017c021884f013e0a8420a40438086027c2068423088227b4368845d036a0f7c0bb404380be018c40180432092499c0aa8003079602f414c80e906361d5c3af819306061abc3e68277197224e41c3827310e61e740cd83a70d2a090c08282be817b) (q (ReplayFast.packedGroup 6 0x23240cd410f8086187c30c8613021e1cbc355819f0791043e00180430c3e0cdc08783a9102627240a685130a321dac1e486f7215a507410a414d832a010a087c61f0c32184c0cf4087800606ac5344043816e010c10280870a32144c08783630ed5043e02186ab010e146428982530ec21d1c102832e8087021c28c80430d4e1dd4087859d056a45942f887a6821f000c28c8043010e185c28785130a2e022c19582b50636043c2cf8497016206e413f87f303c604543a5853d039612f2087c5190086459437b80870d4e1dd415a91c90f4d021e28c850f0a26011c28b9067029a16fc2c7858902fe11bc0878209013e010c0159165010e4962087c14d021e05fe2c480052159043e28c82a1021e11c20a6c50f115104de3ba877b02d5029e3358205035d01f67838ff9020a3942038c0590e9a0ff200ac66b0cfa0054126811f18d64ad2005c95705ea002c1e4401f8506007c13481f6803f007c4e583771761007e14181f7235e4ffc0f9808b014e008c062801f147232040f684f30a922d1c0a682731911007e011801f05064ffc0f980c5075621ac4818869116a219c0c6842d004e022c3208cbd199207b40e284f30a9248a49f58b5f0e7616c42d787b5025201c43f2807d09b63312038c00312ae0a0c216818d004e33240f68b5f0f6a04a41c88a7b011606ec05393c7102631a414687bd06ca002c188876304721bac09b401f80060a0c01193ff03e603141d5886b112e10b404581bb014e1f9c00f817f0e7607140388c3e814f0a0c0fb808b014e4ffc8d780d902760b240f9802317620a0c65e93f90389029e14181f7014e009c17440a789f6008c04582dd014e0b64317819505060e445d88cbd27fe1fcc09d814d03e6037c2fd8c4527f231a40e184f30a9200e43d58869238e0a4c45a85c115020d941bc831105710ba627d80230116029c1418baf19764ffc09d81f3137e310c613854905e22cd49cf42d985b207b42128b5e814f113c1418443005207da01fc0b7007e13ec053839685bb0a0c20881f685b307dc141c00305050af60638188850729441bb8ca284e70a443f38355238d09a60d3800e83ef07dc13f8273030a0af41349353050509a640e82d9191233241fd811b08a231a41348801197909a62d28cc50c46160c53d835316be311464482dd03e609a43a583990172255c17a83b509850b760a885db0c7a0cd42798925116223fc1e3836509f616bc1bd8b08857b07dc40e827304fe0af416c8c8919922ec453d83fb06a606342d28b5f198a05348f385431002020c65e854703e50b6621283fb14720e8c64342bd81b22ec40fb881d0fe603646648c4517be4f6c3d9873b03e631841ca8b09016e32f2141c0d90d6507de6638a7506ed04c605c813083e73304537837682ef32fc2448cbf131503fe00180fe825f05441d240cb86920c0c2648412812f025c35084a926f9021604b8329025e06649be81f30006187c30e861302860ffc103835d031e0214065804701660f0408e40cb80060ffc16e927322be032c22984db03ed04be04b8329025e05da0fbc15704fd07ce350937d08121c1c17e41ef8a120f22018c0030061056e0f89104820305bc18781a9077503ae1dd845d02320cec1c7407787920c0c02780c100ee08bc0d483bb08ba0c4c1a2818081c707b40458b64817b053488840898da2204c85d83368103261c2278283089901ee17c81851f95012617c82e8805b114c001c00303de0f9a001c1f7000600b4044844506d64112016c02d00f6012404483c908ea0da203dc07b0102000c222845e80f7020404480eb00f6027c20680e280f70224024802d01020c2421180eb00f627a4080860d0c6a02f2080c049005a0204001830908e60654044815b06f903ae0408bd5000502060f9802d00920b64080802d009218ac0758081011211cc15e85b70ca103ae044920105420af2016c0eb005a056e00186390601038e59481a9000606541cf8049240201ec044815b13d2108c0714309813e022415083210d9d0c060448445083d0a5667187a51781024604883ea809301240fb84450005066e21c819b05290126180820501120c241e8809f032a18e41d6828b009248021e8c45f06010c260448301008a106422f40498cca19b433a804907a10c06184800284fb0c04151827c80f71c0c001405f80be01ea1b7c05f06dd0e5e02f839684e7017c139431780be0c5a02cc05f00b10a8602f82a080df017c037408580be0212238c05f094d11be02f84b68747017c1d1446380be124214cc05f053102ae02f80aa82f7017c0bd446180be12aa18dc05f06350df602f837c833b017c0ce416380be058a1ffc05f07fd0be602f82f885cf017c173413f80be04fa22fc05f272d07a602f81e887d7017c1f540a580be0292117c05f045d117602f933e84fb017c13e41e780be079a167c05f059d113602f93fa8893017c4c6441f80be107a221c05f284d0aae02f82aa8873017c899443780be41e2219c05f1af5109e02f8f848843017c72b441d80be3fb220dc05f1bbd105602f8faa8827017c7ec440f80be3e021fcc05f1aed0fde02f901087eb017c7f043f380be379a1f6c05f20350f9602f8f648797017c7ae43c980be213a1ddc05f1d190ee602f8d56876f017c6bc43a780be34921d0c05f19e106e602f81b8873f017c1f9438f80be) (ReplayFast.packedGroup 6 0x15dc13f400583ae01d40768005005e0904028805b01fa007c019802501962b62019c05101da0014017824100b603f400f807503ae032c159402580a210ac0c980990606013c0eb8023045e080402d80ed000a00bc12081a9004a02b40288303009e10ac02d8413006603b4002802f048203f41b6807700f200dc0808119065a0e3a056c303082600cc241836d106e20e43b288e101d6071a02dc051060603b403a81d70046098c28983c5045e064c858896b059a06a402784c109b2423c19d819880a303b4002802f048201d40eb802302e2098c28983c50326039c0c8400581da075c0118219062e16dc30685890b1a0ee41b7800502fe0bcc0b8801f015a1a7c0d480732066085437a86df02c6049413e402f8256042409580ed008a01d40eb81a90362068421e814f005e014428982cd04d501461b6834b0432074c076807503ae104c07e846d003e0b3c14f82b30abe0dfa017c21903a6053c1a580510856009401780ed00ea0c5c02d82570d3e032409b835b07ea0b4c069414f8432074c012802f01da01d40eb8023062e0a5c07381eb0326098c159841502e213fc12b869f019204dc1ad833f051211240a7833b10fe0e0c0fa412b81da075c04f844b15b103b61e4809f05420c8413840cb8ada09fa03ac1d7004605ec04d816f040606c403a82a1030e0f2203ac1d7004605bc10181a1036206a406584c104320c5c00281df03a60094076802f085607fc12b8241030203241a5805100ea066418983f5067620e482a835f11c20d6411481370256104a0ffc1d7004605bc10181b102f60acc0ef821903a603b421581a9004a032c00281a109820c5c02f84990256084482a81ff047a1b0409b830483ff0db41a5826b090e0d14196893706be0e3c85e90db1e4e09bc0ff42118432075c011816f008a05ec15981df03a603b41b686850856032c21f83f5092a0e041a54203861603b418741df8196075c011817b056618e4002809b030d05be0eb802302f6026c10c8349076e0aa414b81de8197075c011817b0136086400f80cb052e05bc1db82a903bf0c84101416f8432075c0658297004605ec04d80ed0742064422581de8197008c0bd80cb0086097a064c21903a600940b780c883fb2b3413f41d386060a5c0ef4101820206020e7c4150992080a0d6c3a107f2132c21941a783e209fa0cfc4e304fd06661dd838f035a06020c8c21908c20a5c56c81de82e30bcc072805f02e209fc20d808b27fe15dc0078457003e4a6c11781d3039e0a9c1aa848f018a08e20b8c0e705e6039402f819108ae09fc9ff857703da003c00f8211253601cc0cf8421091e085207ec30301fa0db206bc2fb09961052068c27f01a2022c06b805f048e129206bc04700bd03468bf827e816717ac645405584fe46bc9ff81ed0c5e003c88d801f00aa01b404583b127c1015606f8023028a017c059875d0eae0864068805500e6035c17f84cb084101561c3805503a5051613f875b235e01b2099c6250d7a007a07ec4cb0825034e1a583f5253a21fc42891ab02660e3c19d845c81a30fcc1fb84cb07d902ce18c840f0996109a02fc4e900be007a056cd1f074e0a8c694403f8af6007a00bc017007e19e427d80a5031e02b405b827f01a6021c27e863b222a1f9c14890810c4206642e1912c802f13ec0528441015a02cc15680fd022e02b427d821d014a02cc15680fd088202dc00b81fd0211005e06880ad09f608740d380a5028a005c05982ad01fa11040c781710cca19b43a1896107b2070418d421d81a20e320aac4cb003d008e01180d902a900ae015821d0379008e011827f02aa0ad41768292856b05541788376852705544c0829307460ad2149c293004620745794279832a18e43d281b882ab267c13c802304fe055463582d50dea0ed457b90f907f60bd44ab82c086fb0ed45f94369a232007a15ac023056a10940aa42b582aa09fc15a83fb01b22bd2141c48b1ff9067e1418073033d059e8bf801e820f007c0d58369033a0d740b340038006041a146c0030519078600181e086f7000c22c40658006019208ec00302390a9e00182a68307000c0c1422b800608aa1b4c003096909ee001827a82bb000c0ae40538006014a1aec00311d90b1e00182c682ab000c0aa428180060a021aac00313a90d4e0018908866b000c2f4432b8006239a18dc00324cd0c2600189528603000c53442fd80062962178c00313090ba60018a6485bb000c53041fb800607ea16cc00318c90b260018a54856b000c57f429380062bb2141c00315f509e60018b0084e7000c6574239800632aa10ac00316a507de0018a5c83e7000c65841e3800632da0e1c003196906be0018cb88357000c654419f80062d420cec00316ad066e0018a34831b000c5d5414d80062eb2087c00318c503860018c7e81470c940ce404381463a54021808b04fe065404340a3821e010c30f80a30d461ca419b83d681470534051874b0006010c289810f1d2a187c30e86190c26022c18692f501be06540d281a1031a0c6c07082ab036e277a0c6c0df0319028e0a68043013a144c087861f0c3a1864309830d25ea06940d080a3097a0da40c6c24f04a24cd423580d710dd053622a8042821f043c28c8316821f010c30f861d0c32184c08787290e861c5c13c810f0e521d0c021861f0c3a1c5c30c861307d2)))) (q (q (ReplayFast.packedGroup 6 0x2dc40a885db0d7a062400f80c706ea3372030c00104fe017c1fd83b300060be400480230182200400e8061103a06242ed8b7080c309fc000805f07f6255c05c80c107660e7417c8009004600541c48c75154e2dbc0a8812300c100060f183010012008c1c48003073a0ecc16c819d02a200044ab82f5100200742aa862523e61af4493801f11a21bdc1ba805912b207ca000c3b3033a00241ce80e10602008c00a80030002018c1d4831b08820bbc1378ecb1b860a040398e29003e031c1ba81f280c7199410f86eb0a1207bc133872f07b60212000c3b3033a0e7416c80e10012008c00a800304fe093c12e831b088210d4000806500c60eba032c75d0e5e1a84351878109d2041a000c0e100060c6c137844104ba090c004824f05d60ecc0ce839d05b20544029818f0602008c00a83890752018c3a8875d07ba0004060810502460b8c9af801e800300041b883010752063c0d881c921760224204832f146203e40f9801f018e048a031c02301e20a6414080730556007c06389a703e5018600f86f706ea0e04223405f80060ada029c009073a014c1d981fa80a700b419a80030636002401180151b52014c77382ef01ce382c0b981e90751014e016833504fe093c7538957005a0cd402982f680b707043a580df093a0aea004c39d0011014640e805a801313ec02f805105b20384028827f061a0024001831b086a003c01680530222055a02fc05104fe000c16884fa80a309fc00480030636101402480510666017c66d8003016e007418d827f061a0024202804900a20ccc02f845b032a1fcc00a8389019a018463a87ab02a618c4434886b116a240c1b2836713620c44111801f05721bdc41182670862111a030c003080a0144199831b04fe00240248ce300bf207405b8cd500b70e5466e4051800609fc004840500920c6c0f181f3009a043c0c68631016e0334250801c809b000c202827f001201240f9831b0bb20b640a680b70f56054c21d80cd003a013400f808f033a1284585404d895e270a024c30d0e96497c2b580170ece17148c2817880630c343a5925f061215ac3b38699042500561ce8014803b06ac669881d19a9005600e830d021a0054074876a802b007408680310e8e1d0c01d830d04fe480c024807f001200540284049803a003c13f825505960c3419a802d02ae13ea018c30d04c21da200ec38904c2096c12a8249073a0ecc01881fb00ae01640d081a90076000c02486d10ed2145400e822d012e0f6c031401d8a2a06840d886d1217607ec01d80af080e016c2b18095003a013202dc6d10a7e15fc27e898309ae13840e489048093015c16581a10352000c3a5853f0092203c15885890b1a0ffc053835680931d1c3a580030636015c16581a104fe07642e182b10fde033c1ab830108b6012202bc1b10fe6261c293844f12fd00c6001827f00ae016c1de831b10c200c492784670e9612747088dff20c2100c43b405b80ae0164157805b00060c6c4308335005a00c415d82c51d7d016602c876280b7015c00182af135a016c17c8e9f1d6e3b2c1e6831b057607043a5853e80b7008c03581ab00b61554312819d0b420b6202dc03b05ba02bc156853f06ea474a02bc0ed00ae0b2c08b4057814a480c08e40319c0a09d49274003876a000a00ac1950fe613ec1b58065065a0ae2004c2e7010e13ea001c009030a31ac02b87b3126a007c1f1827f002a0d342dc86f50fb6016c3cd8747117e2f7c16387c1001e008c00190cf10020fec02a81b7192a2d3c62d862300e61682001c05b0e8e2f7c1a688bf046e1ecc49a87db0f360b1c007943f0b72061417c8057003e0f8c08d820d00620ce4041888d12ae08ec3ae800301e100c6011801f0afe00c40bb81f880630a0c21b402b803e155c09040158dea1ecc49a801480131ecc49a80090dea0052004c6f500b61d1c1a688bf046e046c1a685b90f6600c42de805b0e8e22fc5ef86110c3e017c0e5888d0352003c3ed879b063e015c49a8009004202bc05881bd0afe019c11d86b88013016c3a38bdf0c220d342de8031001e187c3d9893518d650fc3ed879b063e22fc011811b0b72017c0e5888d030606a42db8057003e0a3c015801308fe065c1be8957033a278403980090a2a0a6202fc1d103720184085405b8fb61e6c11f874307b1015e1738b7b0e8e1ecc3a18385068208fa02ac3fb192d014618283150145013e21184550882103414582e325c206d40d940339bee13248114025899a131c6f6829d1b8d005e4b2802d1031003e0ee8016800b0014007802504a6017c11d824f04fe01542bb8139083a05541b0402f81420fba007c005001e1d54002800f004a1d5c02f400f805e003c012805f013e09fc3178577030e06b400f402f828a0012007c033001e0094002821905320a6c13f802f039e02cc00f402f84fe00bc01bc577003d00be3af80d6801f0094002816107960f94019802f04321d7c1a38559099209fc16b801f00ae003a017c025079600cc0b0805f02d2132c017402584fe00dc012806c806f011c01b81fd033e129201bc0050226069c83f827e806700143ae875b01a100968728005076209fa002c0050066050401281fd006d00960028033004a0502019c1d7006600de011817b04fe003e04d808b27fe003c22b80da806700143ac802302e203f4017c01f004b) (ReplayFast.packedGroup 6 0x8c0f9854f0042067418d80c705d60b6407f8151002a0074015801f0ade01f421a805701c100ae888914704490056004881d0006002c007830d004607cc18d80c70bb2005200dc009103a000c000800b0026003c186802303e6153c010819d0636031c89782d901fe1eac0a88d231e0e161400f801b0ade0072010c1db063a04f40be400f80122074009874b0a560b642ec800b0006003c0ed819d01fe008400e86f1020a0452010c15100160c3401182eb0012189435e801f134e03040c4400f80261d2c2958009103a000c000800f00160c340118021003a189400d80c1063a269c82e819d01fe007c0a586bc80430cc405d80d50de1006e00485d900160c34011801585d60622009c0090bb22074001800b06360c3401180010456053406180130e9600d400e883507c2038409d82d880270c3401180df03e60afc2a7875f1c1d003e335867d049a1b3408f400d84fe0fec02f400b802a000c18d8009001e004c0a6800b001a0ba401080230186006c09d8801021e00741f0882f0bae128400f837504e5006e0058013002a000c0a68009001a0ba401081fb0046003c0f4801b0752203c1b182c7067900860a68003063600c4004401b83d209ec1d4832b0e761d2c3cc81f280170054009814d001e000c18d8009100213ec05780b9003a008c0618555001604ec24d81e900b6081c119823512160ea401e832702620cbc6808e0f06e6049c9e3802f0369002e00a8013001e13ec001831b00020d4401682e700360c8c1d483df064a04c402d82370015006e3f9819505720a14001814d0012200400e82e70926014c19b874b13921e441a985cf00361a44139401b8012013401183e105b1004e00780010056004c8ed801b0fde1ee402488128037000400991db001e00ac001835105ea050c36681d48027003c01580030002082c01c84510f62010c93d832900360084009815f09f608840c782f5000e16ac31a813f051e025400582590bca0b82024c2f500e1010e3f787b910260004007802b00721144038800f05e900e610582210751003e00a800306360024000827f009e00e40d181af01c209bc007802305de010c024837b00a2063c0d1842f085204b420b82e5031605aa028cf8b1f261f4c3e782a51f2a3e6435487530eb203d41cd404986ea15bc0f980b10a9e0a1c7c9404380060c6c007802305de005401c81a3001209fc0d780e104de1764027801d00860dd415e81f28087007c021813f033a01cc0e64043a3620d742208f90801f003c01cc27f009e0054001831b0012053401c8031816e0074312803103e6151c02180e1128a12340ce4043829a0334004800302760134183810e806300c409d8048807309fc02780390085013e1738086808700540a6802300060c6c17780c301be08ac7024039802a0534004802300060c6c17780c30e960dd400f85d70312007401ac4f50ac202c425e401580060c6c004800104fe116c17c8185103a01ec7718aab002a0fec02f813b089e31dc1998295003a01441ba8049003e008c2eb83e0802b000c004881d15560c6c00a8333006a02dc00e8051011a00c201ac003002a0ccc004881d1556000417c81851dc60c6c01181fb018638e406f934d10020dd49a284a506a605b47e640158006002440e8aab00020be40c28ee304fe116c03d831b048a072c0ee81db18ee38e40118b71018e054466e880106ea04cc00e40098002000c13f8009002a00d44ab81e308b60be40c2807b048a3b8c6718aa718ea072c0ee81db063638e40118b6f018e054466d874b06ea01bc00f82df028e444201ac05503c5005600a81e2805b02e414682f503aa00b4054863506a2001a016c28d02921a6c0f08058802b000c1998015000600245538ce304fe015402f818505f2116c000895705ea3f2c13b840b02f22acc132806b03ca0f0c09e8b6e802b0024553827f00aa00040168351075100260048003002a0ccc015c2e700c10056004813b00020b740a681a306a20202004c1e3030a0be41df800104fe0024200895705ea232c7718f452112083c01a81a91d15002600181e3030a04ec63a8ce3037600040048159016e010c06f849d19b6008c703813503f6007c09e8aee8013000c0f1818505f22a9c0dd831b027600040048023061a01247718cdb019a03ec71c4009800600740f182f904fe116c09d8c7503760c6c061882f038a21ac66d88470e962bc407780170a8600ac03586f707a90006001827f07120054004802300021fcc09d831b00c6078c63a8ce3154e116c3d583b3032a2dbc2f0815100c20ccc0fd80c3105e00e4434807321c622d400f817506ce0d9437b812904460c44a0284470572183431c809f15b2013a031c0010006018c40e8aab00ca01845e0406580c6207400183b316e2176c000813b18ee0c6c0048023071220bc1f08869003a438c13c81290b45018e0018001063604ec3f980090046005403181af05b2030c2ec83e1003a05640f981350a9e007c24286f70ade0f52031c001077e05340ae806183460372029c7f305720f3c142849280030184001831b000209fc02f83fb05ea255c1d9839d00a6063c17c845b0012008c00a8389100202bc05c801d00c631d46718aa716de0ab40d883f10792102c0bc84470446024c45b8217109204bc00f837519b6152406380f280c720743128aab18ee)) (q (ReplayFast.packedGroup 5 0x43178021002a0024071800b0355004600280010c5e00840f682690022005c0048bb4802f0054020807300122c8a008c003035200043178021001a18241348009177900360028047001a0b0c353895c801701cc2a680bf095e002c303938e801701cc480890721c6212c05e846901ed001e40f91571049000e004800500024ffc00580030c5e02bc32885b705ea02ac0038023004a1882003c00305ea002c05c80010c5e02bc32885b710c6166c78d802103da005401780170022001c3ac81a500620f2200bc00305ea00049ff8269002a4aa400580b90c5e02bc32885bd0b7616e42db8f1b073a00641e4874f002d0066104802b005200c43b1832704c2092c034401184da099402e801e8017255c001c005000218bc32885b71e3600840f6826927fe0054005875d0006004402281870031000e002800103da218c2cd862f001a007404e809f037200641a780028017000431780210b36218c78d85430ca21734004800b000a00049ff8015003606ac0e181af03e61f3c903400b800a000431786510b6e4ffc00a82f3061e0fec22d8465005a3b9c77183430016045a018c3bf051d00be1df822080170de4005402da80e002a015c3bf059500a61df9040804b1fcc0054023832a002a00dd3ff03e607b4134819d0cc20532009c13b0015000e127825300120bac0488003137e004c079884311fe26c466a401980424ffc95482ab09de01cc14c803b003e006400e4015802a0002005c001004e008c000862f0036002c004801500424ffc09a8c908047008c0048c5a803700041348028801700040058269173d002e00d800b004631641c5800127fe323c0b386610029008e0008009000a008c00d93ff02ce0094014c009174100960058c8d1922012c619402388a2059401480008037002407040158036005478d4021806e0da2005c00b00122d3a00fc0e5044d007607289e0803715f4011401583e2008a009c00919b9003e313821a801b1304252400b83da0002004c39302b60002002c08b0001000e1298251000a0094231803309920a747dc40018006420c000400380020364000839300021fd4001800906ee29142f9819a801300043f3863b21021dfc1488719061a08c474a827f07f60ddc102820905ba0b240fb82fd0a8e079c285803e80071094000c00b12ae00043a5827f0006003c0d7845b00160c6c1868023001200344c3815917820074061855500250006001800f035e061413f845b00160c6c18680230012000466e80c70a9e01f43ab8957001a261c5e0801387a64d8a007c00b0002004c0078015132e0b6c0df40158036002440e80030002002c009800f061a) (q (ReplayFast.packedGroup 2 0x2eea002c005000e00049ff8009199d000e0038003035200043178021001a18240f6826927fe00542a9800916d233640f98073091e009c66e83910786040c0098869016a4fe45854007800606a4000862f0042003430481ed002a153400880c50016001c40f8073120e212c079800f00122db2005c0050022) (ReplayFast.packedGroup 0 0x826927fe001c00280030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34985 : (runProg 6 (evenMask 217) (s34985,get4 s34985 0) p34985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h70 h78 h84 h87 h90 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3205 u128 128),Z7759,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4358,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z5476,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u45 Z2306 45),(R Z7054 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z174,Z3501,Z174,Z174⟩,⟨Z1067,Z4622,Z1067,Z1067⟩,⟨(R Z1677 u128 128),Z5717,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2521 113),Z7193,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z384,Z3683,Z384,Z384⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z4866 u62 62),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z1949,(R Z6106 u16 16),Z1949,Z1949⟩,⟨(R u49 Z2694 49),(R Z7353 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z614,Z4006,Z614,Z614⟩,⟨Z1409,Z5217,Z1409,Z1409⟩,⟨Z2102,Z6594,Z2102,Z2102⟩,⟨(R (R Z2968 u26 26) u62 62),Z7532,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3318,Z7792,(R u65 Z28 65)⟩,⟨(R u90 Z927 90),(R (R Z4414 u62 62) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u90 Z1563 90),(R Z5522 u87 87),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R (R u109 Z2328 109) u111 111),Z7078,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3550,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1108,(R Z4686 u62 62),Z1108,Z1108⟩,⟨Z1774,Z5758,Z1774,Z1774⟩,⟨(R u113 Z2553 113),(R Z7296 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3735,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1284 90),Z4930,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1997,(R Z6250 u16 16),Z1997,Z1997⟩,⟨(R Z2757 u56 56),(R Z7381 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4044 u62 62),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u90 Z1443 90),(R Z5266 u62 62),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2202,(R Z6767 u16 16),Z2202,Z2202⟩,⟨(R u90 Z2990 90),Z7591,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1019 84),Z4528,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1599,(R Z5554 u87 87),Z1599,Z1599⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7112,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z300,Z3586,Z300,Z300⟩,⟨Z1152,(R Z4782 u62 62),Z1152,Z1152⟩,⟨Z1837,(R Z5800 u62 62),Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R Z7313 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3800,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1346 90),Z4997,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R Z2048 u111 111),Z6406,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2810 u56 56),Z7420,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z748 u16 16),Z4196,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1467,(R Z5310 u62 62),Z1467,Z1467⟩,⟨(R u107 Z2233 107),Z6800,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),Z7625,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1035 84),Z4570,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u64 Z1634 64),Z5666,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2505 49),Z7143,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3633,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1168,(R Z4823 u87 87),Z1168,Z1168⟩,⟨Z1881,(R Z5860 u62 62),Z1881,Z1881⟩,⟨Z2662,(R Z7332 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R u107 Z554 107),Z3849,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1365,Z5029,Z1365,Z1365⟩,⟨(R u120 Z2078 120),Z6482,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R u120 Z2887 120) u128 128),Z7456,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u78 Z807 78),Z4324,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1504,Z5455,Z1504,Z1504⟩,⟨(R u43 Z2252 43),Z6850,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3103 u128 128),Z7657,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3209,Z7773,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4378 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u78 Z1548 78),Z5482,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2311 45),(R Z7059 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3517,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1090 u87 87),Z4628,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5723 u62 62),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),Z7223,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 Z390 70),Z3690,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u84 Z1244 84),(R Z4874 u62 62),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z1967 u6 6),Z6134,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2713 113),(R Z7357 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z618,Z4016,Z618,Z618⟩,⟨Z1413,(R Z5224 u87 87),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6674,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2973,Z7536,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z957 u20 20),Z4476,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1573,(R (R Z5530 u62 62) u87 87),Z1573,Z1573⟩,⟨(R u109 Z2356 109),Z7095,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3557,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u70 Z1124 70),(R Z4704 u62 62),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1781,(R Z5766 u62 62),Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R Z7300 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,Z3760,Z459,Z459⟩,⟨Z1306,Z4956,Z1306,Z1306⟩,⟨Z2020,(R Z6278 u16 16),Z2020,Z2020⟩,⟨(R u120 Z2763 120),(R Z7390 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4078,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u84 Z1448 84),Z5271,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2212 43),(R Z6771 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,Z7597,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3397,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1023 84),Z4542,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u127 Z1605 127),(R Z5569 u87 87),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨Z2476,Z7120,Z2476,Z2476⟩⟩,⟨⟨Z315,Z3599,Z315,Z315⟩,⟨Z1156,Z4804,Z1156,Z1156⟩,⟨Z1850,(R Z5814 u62 62),Z1850,Z1850⟩,⟨Z2628,(R Z7318 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3814,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1350 90),Z5006,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2053,Z6426,Z2053,Z2053⟩,⟨(R u120 Z2819 120),Z7426,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z756,Z4216,Z756,Z756⟩,⟨Z1473,(R Z5424 u87 87),Z1473,Z1473⟩,⟨(R u107 Z2240 107),Z6812,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3057 64),Z7643,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨Z139,Z3463,Z139,Z139⟩,⟨(R u84 Z1039 84),(R Z4582 u62 62),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u64 Z1643 64),(R Z5678 u62 62),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2509 113),Z7158,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z360,Z3641,Z360,Z360⟩,⟨Z1174,Z4844,Z1174,Z1174⟩,⟨Z1886,Z5978,Z1886,Z1886⟩,⟨(R u120 Z2666 120),(R Z7336 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z559,Z3866,Z559,Z559⟩,⟨Z1387,(R Z5040 u62 62),Z1387,Z1387⟩,⟨Z2084,Z6514,Z2084,Z2084⟩,⟨(R (R u120 Z2891 120) u128 128),Z7464,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u78 Z814 78),Z4331,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1509,Z5461,Z1509,Z1509⟩,⟨(R u107 Z2272 107),Z6857,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3137 109),Z7680,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3255 127),Z7779,(R u65 Z20 65)⟩,⟨(R (R Z905 u20 20) u26 26),(R Z4388 u87 87),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1554,Z5491,Z1554,Z1554⟩,⟨(R u109 Z2316 109),(R Z7063 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3528,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1095,(R Z4644 u62 62),Z1095,Z1095⟩,⟨Z1754,(R Z5736 u62 62),Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z7251,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u70 Z394 70),Z3708,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1254,Z4884,Z1254,Z1254⟩,⟨(R u70 Z1979 70),(R Z6170 u16 16),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2720 113),(R Z7364 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4024,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1432,(R (R Z5233 u62 62) u87 87),Z1432,Z1432⟩,⟨Z2155,Z6735,Z2155,Z2155⟩,⟨(R u90 Z2982 90),Z7571,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z962,(R Z4506 u62 62),Z962,Z962⟩,⟨Z1578,(R Z5539 u87 87),Z1578,Z1578⟩,⟨(R u109 Z2360 109),Z7102,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3572,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u70 Z1133 70),Z4739,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u43 Z1804 43),(R Z5772 u62 62),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2577 49),(R Z7304 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3764,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1337 90),Z4963,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2026,Z6314,Z2026,Z2026⟩,⟨(R u120 Z2773 120),Z7411,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4092,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u90 Z1452 90),(R Z5283 u62 62),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2223 43),(R Z6775 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3028 107),Z7601,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1027 84),Z4554,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u127 Z1617 127),(R (R Z5579 u62 62) u87 87),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R (R Z2484 u111 111) u128 128),Z7131,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨Z331,Z3613,Z331,Z331⟩,⟨Z1160,Z4808,Z1160,Z1160⟩,⟨Z1859,(R Z5826 u62 62),Z1859,Z1859⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z7323 u16 16),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u43 Z522 43),Z3821,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1354 90),Z5013,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2060,Z6442,Z2060,Z2060⟩,⟨(R u120 Z2870 120),Z7444,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z772 u111 111),Z4228,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1487,Z5443,Z1487,Z1487⟩,⟨(R u43 Z2244 43),Z6820,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3067,Z7648,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z152,Z3488,Z152,Z152⟩,⟨Z1045,Z4596,Z1045,Z1045⟩,⟨Z1657,(R Z5691 u62 62),Z1657,Z1657⟩,⟨(R u113 Z2513 113),(R Z7176 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3653,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1209,Z4852,Z1209,Z1209⟩,⟨Z1890,Z5994,Z1890,Z1890⟩,⟨(R u84 Z2670 84),(R Z7340 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z586 u16 16),Z3974,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1393,(R Z5054 u62 62),Z1393,Z1393⟩,⟨(R u120 Z2089 120),Z6550,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u49 Z2902 49),Z7484,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z818 78),Z4338,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1515,Z5466,Z1515,Z1515⟩,⟨(R u107 Z2276 107),Z6870,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7736,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u127 (R Z3262 u111 111) 127) u128 128),Z7787,(R u65 Z24 65)⟩,⟨(R u90 (R u84 Z920 84) 90),(R Z4402 u87 87),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u90 Z1558 90),(R Z5497 u62 62),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2324 109),Z7068,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3542,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1100,Z4664,Z1100,Z1100⟩,⟨Z1769,(R Z5750 u62 62),Z1769,Z1769⟩,⟨(R u113 Z2549 113),Z7281,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3719,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1278 u26 26),(R Z4896 u62 62),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u70 Z1988 70),Z6218,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2734,(R Z7368 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u109 Z659 109),Z4037,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z5256 u62 62),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨Z2177,Z6758,Z2177,Z2177⟩,⟨Z2986,Z7576,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z988 u87 87),Z4518,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1586,(R Z5545 u87 87),Z1586,Z1586⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7108,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3581,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1143,(R Z4749 u62 62),Z1143,Z1143⟩,⟨(R u107 Z1819 107),(R Z5786 u62 62),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R Z7309 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3794,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1341 90),(R Z4974 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2043 u111 111),Z6366,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2785,Z7416,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z720 78),Z4112,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u84 Z1457 84),Z5295,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u107 Z2228 107),Z6784,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7613,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1031 84),Z4562,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1627,Z5660,Z1627,Z1627⟩,⟨(R u49 Z2491 49),Z7139,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3617,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1164,(R Z4815 u87 87),Z1164,Z1164⟩,⟨Z1874,(R Z5841 u62 62),Z1874,Z1874⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z7327 u16 16),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R u107 Z545 107),Z3842,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1358 90),Z5022,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R Z2072 u56 56),Z6466,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2878 120),Z7451,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4248 u62 62),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1494,Z5449,Z1494,Z1494⟩,⟨(R u43 Z2248 43),Z6839,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3099 u128 128),Z7653,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3495,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1058,Z4612,Z1058,Z1058⟩,⟨(R Z1673 u128 128),Z5708,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2517 113),(R Z7181 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3672,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R Z1224 u20 20) u56 56),Z4859,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 Z1930 109),Z6010,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2674 84),(R Z7346 u16 16),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z591 u16 16),Z3992,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1403,Z5213,Z1403,Z1403⟩,⟨Z2093,Z6578,Z2093,Z2093⟩,⟨(R u113 Z2934 113),Z7503,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z822,Z4346,Z822,Z822⟩,⟨Z1519,(R Z5471 u62 62),Z1519,Z1519⟩,⟨(R u45 Z2298 45),Z7040,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3189,Z7742,Z3189,Z3189⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3206 u128 128),Z7764,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4360,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z5478,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u45 Z2308 45),(R Z7055 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3503,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1068,Z4623,Z1068,Z1068⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5718,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,Z7215,Z2522,Z2522⟩⟩,⟨⟨Z386,Z3684,Z386,Z386⟩,⟨Z1241,Z4869,Z1241,Z1241⟩,⟨Z1955,Z6110,Z1955,Z1955⟩,⟨(R u49 Z2700 49),(R Z7354 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z615,Z4008,Z615,Z615⟩,⟨Z1410,Z5219,Z1410,Z1410⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6634,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2970 u26 26),Z7533,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3319,Z7823,(R u65 Z29 65)⟩,⟨Z936,(R (R Z4416 u62 62) u87 87),Z936,Z936⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5525 u87 87),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 Z2330 45),Z7086,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3551,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1110,(R Z4688 u62 62),Z1110,Z1110⟩,⟨Z1778,(R Z5759 u62 62),Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R Z7297 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3756,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1286 90),(R Z4935 u62 62),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2006,(R Z6253 u16 16),Z2006,Z2006⟩,⟨(R Z2759 u62 62),(R Z7383 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u78 Z700 78),Z4056,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u84 Z1444 84),Z5268,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2203,(R Z6768 u16 16),Z2203,Z2203⟩,⟨(R u90 Z2991 90),Z7592,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3392,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z1020 84),Z4532,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1601,(R Z5556 u87 87),Z1601,Z1601⟩,⟨Z2435,Z7115,Z2435,Z2435⟩⟩,⟨⟨Z308,Z3589,Z308,Z308⟩,⟨Z1153,(R Z4799 u87 87),Z1153,Z1153⟩,⟨Z1841,Z5804,Z1841,Z1841⟩,⟨(R u113 Z2616 113),(R Z7314 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3810,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1347 90),(R Z5000 u62 62),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2049,Z6410,Z2049,Z2049⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7421,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4200 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1468,(R Z5419 u87 87),Z1468,Z1468⟩,⟨(R u107 Z2234 107),Z6806,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3052,Z7627,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1036 84),Z4572,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1636,Z5669,Z1636,Z1636⟩,⟨(R u113 Z2506 113),Z7146,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3635,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1169,(R (R Z4824 u62 62) u87 87),Z1169,Z1169⟩,⟨Z1882,(R Z5866 u62 62),Z1882,Z1882⟩,⟨(R u84 Z2663 84),(R Z7333 u16 16),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u107 Z556 107),Z3854,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1366,Z5033,Z1366,Z1366⟩,⟨(R u120 Z2081 120),Z6486,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R u120 Z2888 120) u128 128),Z7457,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z809,Z4328,Z809,Z809⟩,⟨Z1505,Z5457,Z1505,Z1505⟩,⟨(R u107 Z2269 107),Z6851,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3104 u128 128),Z7658,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3210 u128 128),Z7776,(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4380 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u90 Z1550 90),Z5483,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 Z2312 45),(R Z7060 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3519,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1091 u87 87),Z4632,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5725,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),Z7228,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 Z391 70),Z3691,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z4876,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R Z1969 u6 6),Z6154,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2714 113),(R Z7358 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4018,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1419,(R Z5225 u87 87),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6694,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2976 90),Z7568,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z958 u20 20),Z4488,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1574,(R Z5532 u87 87),Z1574,Z1574⟩,⟨(R u109 Z2357 109),Z7097,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3559,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1126,(R Z4722 u62 62),Z1126,Z1126⟩,⟨Z1782,Z5768,Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R Z7301 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z463,Z3761,Z463,Z463⟩,⟨(R u90 Z1334 90),Z4958,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2021,(R Z6286 u16 16),Z2021,Z2021⟩,⟨(R u120 Z2764 120),(R Z7393 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u78 Z709 78),Z4080,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1449,Z5274,Z1449,Z1449⟩,⟨(R u43 Z2214 43),(R Z6772 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3009 43),Z7598,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1024 84),Z4544,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u127 Z1608 127),(R (R Z5570 u62 62) u87 87),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2479,Z7125,Z2479,Z2479⟩⟩,⟨⟨Z318,Z3601,Z318,Z318⟩,⟨Z1157,Z4805,Z1157,Z1157⟩,⟨Z1853,Z5817,Z1853,Z1853⟩,⟨Z2636,(R Z7320 u16 16),Z2636,Z2636⟩⟩,⟨⟨Z512,Z3816,Z512,Z512⟩,⟨(R u90 Z1351 90),Z5007,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2054,Z6430,Z2054,Z2054⟩,⟨(R u127 (R u120 Z2821 120) 127),Z7428,(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨Z758,Z4218,Z758,Z758⟩,⟨Z1474,(R Z5425 u87 87),Z1474,Z1474⟩,⟨(R (R u107 Z2241 107) u111 111),Z6813,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u64 Z3059 64),Z7644,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨Z141,Z3464,Z141,Z141⟩,⟨(R u84 Z1040 84),(R Z4584 u62 62),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1646 u16 16),Z5680,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2510 113),(R Z7173 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z363,Z3649,Z363,Z363⟩,⟨Z1201,(R Z4847 u62 62),Z1201,Z1201⟩,⟨Z1887,Z5982,Z1887,Z1887⟩,⟨(R u120 (R u84 Z2667 84) 120),(R Z7337 u16 16),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨Z1388,Z5044,Z1388,Z1388⟩,⟨(R u120 Z2085 120),Z6518,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R (R u120 Z2892 120) u128 128),Z7475,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u78 Z815 78),Z4332,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1510,(R Z5462 u62 62),Z1510,Z1510⟩,⟨(R u107 Z2273 107),Z6863,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3139 109),Z7683,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u127 (R Z3258 u111 111) 127) u128 128),Z7782,(R u65 Z21 65)⟩,⟨(R Z906 u20 20),(R Z4392 u87 87),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u78 Z1555 78),(R Z5492 u62 62),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2317 109),(R Z7064 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3536,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1096,Z4650,Z1096,Z1096⟩,⟨Z1755,Z5740,Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z7258,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u70 Z395 70),Z3710,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1270,Z4886,Z1270,Z1270⟩,⟨(R u70 Z1982 70),Z6182,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2725 113),(R Z7365 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4026,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5247,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2174,Z6739,Z2174,Z2174⟩,⟨Z2983,Z7572,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z970 84),(R Z4508 u62 62),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1580,(R (R Z5540 u62 62) u87 87),Z1580,Z1580⟩,⟨(R u109 Z2361 109),Z7103,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3574,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u70 Z1135 70),Z4740,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1807,Z5776,Z1807,Z1807⟩,⟨(R u49 Z2578 49),(R Z7305 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3765,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1338 90),(R Z4964 u62 62),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2029,Z6334,Z2029,Z2029⟩,⟨(R u120 Z2774 120),Z7413,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4096,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5285,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2224 43),(R Z6777 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7602,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1028 84),Z4556,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1619 u87 87),(R (R Z5584 u62 62) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R Z2485 u111 111) u128 128),Z7134,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨Z335,Z3614,Z335,Z335⟩,⟨Z1161,Z4810,Z1161,Z1161⟩,⟨Z1862,(R Z5830 u62 62),Z1862,Z1862⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7324 u16 16),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u43 Z531 43),Z3823,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1355 90),Z5015,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2062,Z6450,Z2062,Z2062⟩,⟨(R u120 Z2872 120),Z7447,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z773 u111 111),Z4236,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1488,Z5444,Z1488,Z1488⟩,⟨(R u43 Z2245 43),Z6823,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3070 64),Z7649,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨Z159,Z3489,Z159,Z159⟩,⟨Z1051,Z4600,Z1051,Z1051⟩,⟨Z1659,(R Z5696 u62 62),Z1659,Z1659⟩,⟨(R u113 Z2514 113),(R Z7177 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3654,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1215,Z4854,Z1215,Z1215⟩,⟨(R u45 Z1892 45),Z6005,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2671 120),(R Z7341 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z587 u16 16),Z3976,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1397,(R Z5208 u87 87),Z1397,Z1397⟩,⟨Z2090,Z6554,Z2090,Z2090⟩,⟨(R u113 Z2921 113),Z7489,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z819 78),Z4340,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1516,Z5467,Z1516,Z1516⟩,⟨(R u107 Z2277 107),Z6871,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7737,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R Z3263 u111 111) 127),Z7788,(R u65 Z25 65)⟩,⟨(R u84 Z922 84),(R Z4404 u87 87),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u78 Z1559 78),(R Z5501 u62 62),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2325 109),Z7069,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3545,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1102,(R Z4666 u62 62),Z1102,Z1102⟩,⟨Z1770,Z5754,Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R Z7293 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z429,Z3721,Z429,Z429⟩,⟨(R Z1279 u26 26),(R Z4901 u62 62),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u70 Z1989 70),(R Z6234 u16 16),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2753,(R Z7377 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u109 Z660 109),Z4039,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u90 Z1440 90),Z5258,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2178,(R Z6764 u16 16),Z2178,Z2178⟩,⟨(R u90 Z2987 90),Z7579,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3353,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z1016 84),Z4520,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1589,(R Z5548 u87 87),Z1589,Z1589⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7109,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3582,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1149,Z4769,Z1149,Z1149⟩,⟨(R u107 Z1827 107),Z5793,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R Z7310 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3795,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1342 90),(R (R Z4977 u62 62) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2044 u111 111),Z6374,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2787,Z7417,Z2787,Z2787⟩⟩,⟨⟨Z724,(R Z4114 u62 62),Z724,Z724⟩,⟨Z1458,(R Z5296 u62 62),Z1458,Z1458⟩,⟨(R u107 Z2229 107),Z6787,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),Z7619,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3433,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1032 84),Z4564,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u64 Z1629 64),(R Z5661 u62 62),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2495 49),Z7140,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z348,Z3618,Z348,Z348⟩,⟨Z1165,(R Z4816 u87 87),Z1165,Z1165⟩,⟨Z1875,(R Z5845 u62 62),Z1875,Z1875⟩,⟨(R u120 Z2659 120),(R Z7328 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u107 Z547 107),Z3843,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1359 90),Z5023,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R Z2074 u56 56),Z6469,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u120 Z2879 120),Z7453,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4314 u87 87),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1497,Z5451,Z1497,Z1497⟩,⟨(R u43 Z2249 43),Z6842,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3100 u128 128),Z7654,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3496,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1063,(R Z4614 u62 62),Z1063,Z1063⟩,⟨(R Z1674 u128 128),Z5711,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2518 113),(R Z7182 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u70 Z381 70),Z3674,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R (R Z1226 u20 20) u56 56),Z4860,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u109 Z1931 109),Z6014,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R Z7347 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z608,(R Z3994 u87 87),Z608,Z608⟩,⟨Z1404,Z5214,Z1404,Z1404⟩,⟨(R u120 Z2094 120),Z6582,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u113 Z2937 113),Z7504,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z828,Z4348,Z828,Z828⟩,⟨Z1521,Z5473,Z1521,Z1521⟩,⟨(R u45 Z2299 45),Z7041,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3191,Z7748,Z3191,Z3191⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3207 u128 128),Z7770,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4362 u62 62),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u90 Z1546 90),(R Z5479 u62 62),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2309 45),(R Z7056 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z176,Z3505,Z176,Z176⟩,⟨Z1077,Z4624,Z1077,Z1077⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5720,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2523 49),Z7217,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z387,Z3686,Z387,Z387⟩,⟨(R u120 Z1242 120),Z4871,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1964,Z6118,Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R Z7355 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z616,Z4010,Z616,Z616⟩,⟨Z1411,(R Z5220 u62 62),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6638,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2971 u26 26) u62 62),Z7534,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3320,Z7844,(R u65 Z30 65)⟩,⟨Z954,Z4472,Z954,Z954⟩,⟨(R u78 Z1565 78),(R Z5527 u87 87),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2331 45),Z7087,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3553,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1113,Z4700,Z1113,Z1113⟩,⟨Z1779,Z5761,Z1779,Z1779⟩,⟨(R u113 Z2555 113),(R Z7298 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3758,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1287 90),Z4954,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2017,(R Z6258 u16 16),Z2017,Z2017⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7386 u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4064,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1446,Z5269,Z1446,Z1446⟩,⟨Z2204,(R Z6769 u16 16),Z2204,Z2204⟩,⟨(R u90 Z2992 90),Z7593,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3394,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z1021 84),Z4534,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u127 Z1602 127),(R (R Z5557 u62 62) u87 87),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u64 Z2449 64),Z7116,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z309,Z3591,Z309,Z309⟩,⟨Z1154,Z4802,Z1154,Z1154⟩,⟨Z1847,(R Z5805 u62 62),Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R Z7315 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3811,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1348 90),Z5002,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2050,Z6414,Z2050,Z2050⟩,⟨(R u120 Z2816 120),Z7424,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z750,Z4212,Z750,Z750⟩,⟨Z1471,(R Z5420 u87 87),Z1471,Z1471⟩,⟨(R u107 Z2238 107),Z6809,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3054,Z7628,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1037 84),Z4578,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u64 Z1638 64),(R Z5670 u62 62),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2507 113),Z7149,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z353,Z3637,Z353,Z353⟩,⟨Z1171,Z4839,Z1171,Z1171⟩,⟨Z1884,Z5903,Z1884,Z1884⟩,⟨(R u84 Z2664 84),(R Z7334 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u107 Z557 107),Z3860,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1383,(R Z5034 u62 62),Z1383,Z1383⟩,⟨Z2082,Z6498,Z2082,Z2082⟩,⟨(R u120 Z2889 120),Z7458,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z810,Z4329,Z810,Z810⟩,⟨Z1506,Z5458,Z1506,Z1506⟩,⟨(R u107 Z2270 107),Z6852,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3105,Z7663,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3250 127),Z7777,(R u1 Z18 1)⟩,⟨Z883,(R Z4382 u87 87),Z883,Z883⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z5486 u62 62),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u109 Z2314 109),(R Z7061 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3521,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1093,Z4640,Z1093,Z1093⟩,⟨Z1731,(R Z5730 u62 62),Z1731,Z1731⟩,⟨(R u49 Z2527 49),Z7229,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u70 Z392 70),Z3694,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u120 (R u84 Z1246 84) 120),Z4880,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u70 Z1973 70),Z6158,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2718 113),(R Z7360 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4020,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1420,(R Z5230 u87 87),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6702,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2978,Z7569,Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z35,Z3326,Z35,Z35⟩,⟨(R Z959 u20 20),Z4496,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1575,(R Z5535 u87 87),Z1575,Z1575⟩,⟨(R u109 Z2358 109),Z7098,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3560,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u70 Z1127 70),(R Z4724 u62 62),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1784,Z5769,Z1784,Z1784⟩,⟨Z2575,(R Z7302 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3762,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1335 90),Z4960,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2022,Z6298,Z2022,Z2022⟩,⟨(R u120 Z2771 120),Z7398,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u78 Z710 78),Z4084,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5275 u62 62),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2216 43),(R Z6773 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3015 43),Z7599,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z88,Z3401,Z88,Z88⟩,⟨(R u84 Z1025 84),(R Z4546 u62 62),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u127 Z1611 127),(R Z5574 u87 87),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R Z2482 u111 111) u128 128),Z7128,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z320,Z3602,Z320,Z320⟩,⟨Z1158,Z4806,Z1158,Z1158⟩,⟨Z1856,Z5818,Z1856,Z1856⟩,⟨Z2642,(R Z7321 u16 16),Z2642,Z2642⟩⟩,⟨⟨(R u43 Z519 43),Z3817,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1352 90),Z5009,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2056,Z6434,Z2056,Z2056⟩,⟨(R u120 Z2867 120),Z7429,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z764,Z4220,Z764,Z764⟩,⟨Z1475,(R Z5428 u87 87),Z1475,Z1475⟩,⟨Z2242,Z6814,Z2242,Z2242⟩,⟨(R u64 Z3063 64),Z7645,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨Z146,Z3465,Z146,Z146⟩,⟨(R u84 Z1041 84),Z4592,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1653,(R Z5685 u62 62),Z1653,Z1653⟩,⟨(R u113 Z2511 113),(R Z7174 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z372,Z3651,Z372,Z372⟩,⟨Z1203,Z4849,Z1203,Z1203⟩,⟨Z1888,Z5986,Z1888,Z1888⟩,⟨Z2668,(R Z7338 u16 16),Z2668,Z2668⟩⟩,⟨⟨Z567,Z3875,Z567,Z567⟩,⟨Z1391,(R Z5045 u62 62),Z1391,Z1391⟩,⟨Z2086,Z6534,Z2086,Z2086⟩,⟨Z2893,Z7479,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z816 78),Z4334,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1513,Z5464,Z1513,Z1513⟩,⟨(R u107 Z2274 107),Z6865,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3141 109),Z7734,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u127 (R Z3260 u111 111) 127) u128 128),Z7783,(R u65 Z22 65)⟩,⟨(R (R Z907 u20 20) u26 26),(R Z4394 u87 87),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u90 Z1556 90),Z5494,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2322 109),(R Z7065 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z189,Z3538,Z189,Z189⟩,⟨Z1097,Z4652,Z1097,Z1097⟩,⟨Z1756,(R Z5741 u62 62),Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z7259,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z404,Z3712,Z404,Z404⟩,⟨(R Z1275 u26 26),(R Z4887 u62 62),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u70 Z1985 70),Z6186,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2726 113),(R Z7366 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4028,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5248,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨Z2175,Z6742,Z2175,Z2175⟩,⟨Z2984,Z7573,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3339,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z971 84),Z4514,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1583,(R Z5542 u87 87),Z1583,Z1583⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7104,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3575,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u70 Z1137 70),Z4743,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u107 Z1815 107),(R Z5777 u62 62),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R Z7307 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3771,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1339 90),(R Z4967 u87 87),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2032,Z6350,Z2032,Z2032⟩,⟨(R u120 Z2775 120),Z7414,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4100,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z5290 u62 62),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u43 Z2225 43),Z6780,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3033 107),Z7603,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3418,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1029 84),Z4558,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1625,Z5653,Z1625,Z1625⟩,⟨(R (R Z2486 u111 111) u128 128),Z7137,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z341,Z3615,Z341,Z341⟩,⟨Z1162,(R Z4811 u62 62),Z1162,Z1162⟩,⟨Z1863,(R Z5835 u62 62),Z1863,Z1863⟩,⟨(R Z2652 u20 20),(R Z7325 u16 16),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u43 Z532 43),Z3825,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u90 Z1356 90),Z5018,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2064,Z6454,Z2064,Z2064⟩,⟨(R u120 Z2873 120),Z7448,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z774 u111 111),Z4244,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1490,Z5445,Z1490,Z1490⟩,⟨(R u43 Z2246 43),Z6825,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3076,Z7650,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3491,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1056,Z4602,Z1056,Z1056⟩,⟨Z1668,(R Z5700 u62 62),Z1668,Z1668⟩,⟨(R u113 Z2515 113),(R Z7178 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3656,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1222 u20 20),Z4856,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 Z1918 109),Z6006,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 (R u84 Z2672 84) 120),(R Z7343 u16 16),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨(R Z588 u16 16),Z3984,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1398,Z5210,Z1398,Z1398⟩,⟨(R u120 Z2091 120),Z6558,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u113 Z2924 113),Z7492,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z820,Z4342,Z820,Z820⟩,⟨Z1517,Z5468,Z1517,Z1517⟩,⟨(R u107 Z2278 107),Z6872,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u109 Z3150 109),Z7738,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3283 64),Z7789,(R u65 Z26 65)⟩,⟨(R u90 (R u84 Z923 84) 90),(R Z4410 u87 87),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u78 Z1561 78),(R Z5506 u62 62),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2326 109),Z7073,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3546,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1104,(R Z4668 u62 62),Z1104,Z1104⟩,⟨Z1771,Z5755,Z1771,Z1771⟩,⟨(R u113 Z2551 113),(R Z7294 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3724,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1281 90),Z4922,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1990,(R Z6242 u16 16),Z1990,Z1990⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z7378 u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u109 Z663 109),Z4040,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5263,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2195,(R Z6765 u16 16),Z2195,Z2195⟩,⟨(R u90 Z2988 90),Z7588,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3355,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),Z4524,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1594 u63 63),(R (R Z5549 u62 62) u87 87),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7110,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3583,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1150,Z4774,Z1150,Z1150⟩,⟨(R u107 Z1828 107),(R Z5794 u62 62),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),(R Z7311 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3797,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1344 90),Z4991,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R Z2046 u111 111),Z6382,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R (R Z2808 u56 56) u63 63),Z7418,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4116 u62 62),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u84 Z1459 84),(R Z5301 u62 62),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2230 107),Z6789,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7621,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1033 84),Z4566,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1630,Z5663,Z1630,Z1630⟩,⟨(R u49 Z2496 49),Z7141,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3620,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1166,(R Z4818 u87 87),Z1166,Z1166⟩,⟨Z1876,(R Z5850 u62 62),Z1876,Z1876⟩,⟨(R u120 Z2660 120),(R Z7329 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u107 Z548 107),Z3847,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1360,Z5026,Z1360,Z1360⟩,⟨(R Z2075 u56 56),Z6474,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 Z2882 120),Z7454,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4316 u87 87),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1498,(R Z5452 u62 62),Z1498,Z1498⟩,⟨(R u43 Z2250 43),Z6846,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3101 u128 128),Z7655,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3498,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1064,(R Z4616 u62 62),Z1064,Z1064⟩,⟨(R Z1675 u128 128),Z5714,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2519 113),(R Z7183 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u70 Z382 70),Z3675,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R (R Z1227 u20 20) u56 56),Z4861,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1939,Z6022,Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R Z7348 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z612,(R Z3996 u87 87),Z612,Z612⟩,⟨Z1407,Z5215,Z1407,Z1407⟩,⟨(R u120 Z2095 120),Z6586,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2942,Z7522,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4350,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5474,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2301 45),Z7044,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3201,Z7754,Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3208 u128 128),Z7772,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4364 u62 62),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1547,Z5481,Z1547,Z1547⟩,⟨(R u45 Z2310 45),(R Z7058 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3506,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1089 u87 87),Z4626,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5722,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),Z7218,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z388,Z3688,Z388,Z388⟩,⟨(R u120 Z1243 120),Z4873,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R Z1965 u6 6),Z6122,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2712 113),(R Z7356 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z617,Z4012,Z617,Z617⟩,⟨Z1412,(R Z5223 u87 87),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6646,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2972 u26 26) u62 62),Z7535,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,Z4474,Z956,Z956⟩,⟨Z1572,(R Z5529 u87 87),Z1572,Z1572⟩,⟨(R u45 Z2334 45),Z7092,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3555,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1119 u6 6),(R Z4702 u62 62),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1780,Z5765,Z1780,Z1780⟩,⟨(R u113 Z2556 113),(R Z7299 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z455,Z3759,Z455,Z455⟩,⟨(R u90 Z1290 90),Z4955,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2018,(R Z6266 u16 16),Z2018,Z2018⟩,⟨(R u120 Z2762 120),(R Z7388 u16 16),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z4068 u87 87),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u84 Z1447 84),Z5270,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2206,(R Z6770 u16 16),Z2206,Z2206⟩,⟨Z2993,Z7595,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3395,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z1022 84),Z4536,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1604,(R Z5559 u87 87),Z1604,Z1604⟩,⟨(R Z2457 u16 16),Z7119,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z310,Z3598,Z310,Z310⟩,⟨Z1155,Z4803,Z1155,Z1155⟩,⟨Z1849,(R Z5809 u62 62),Z1849,Z1849⟩,⟨Z2626,(R Z7317 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z503 78),Z3813,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1349 90),Z5003,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2051,Z6422,Z2051,Z2051⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7425,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z753,Z4214,Z753,Z753⟩,⟨Z1472,(R Z5421 u87 87),Z1472,Z1472⟩,⟨(R u107 Z2239 107),Z6811,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3056,Z7634,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3462,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1038 84),Z4580,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u64 Z1640 64),Z5675,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2508 113),Z7152,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z359,Z3639,Z359,Z359⟩,⟨Z1172,Z4841,Z1172,Z1172⟩,⟨Z1885,Z5974,Z1885,Z1885⟩,⟨(R u120 Z2665 120),(R Z7335 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u107 Z558 107),Z3861,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1385,Z5039,Z1385,Z1385⟩,⟨(R u120 Z2083 120),Z6506,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R u120 Z2890 120) u128 128),Z7459,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z813,Z4330,Z813,Z813⟩,⟨Z1507,Z5459,Z1507,Z1507⟩,⟨(R u107 Z2271 107),Z6853,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7678,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3252 127),Z7778,(R u65 Z19 65)⟩,⟨(R (R Z904 u20 20) u26 26),(R Z4384 u87 87),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R u90 Z1552 90),Z5488,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u109 Z2315 109),(R Z7062 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z185,Z3525,Z185,Z185⟩,⟨(R Z1094 u87 87),(R Z4642 u62 62),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1742,Z5735,Z1742,Z1742⟩,⟨(R u49 Z2528 49),Z7234,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 Z393 70),Z3707,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u120 Z1247 120),(R Z4881 u62 62),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u70 Z1976 70),Z6162,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2719 113),(R Z7363 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4022,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1423,(R Z5232 u87 87),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u90 Z2979 90),Z7570,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z960 u20 20),Z4504,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1577,(R Z5537 u87 87),Z1577,Z1577⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7100,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3561,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u70 Z1131 70),Z4736,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u43 Z1789 43),Z5771,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R Z7303 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3763,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1336 90),Z4961,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2025,Z6302,Z2025,Z2025⟩,⟨(R u120 Z2772 120),Z7402,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z4088,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨(R u90 Z1451 90),Z5282,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2222 43),(R Z6774 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3019 43),Z7600,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1026 84),(R Z4548 u62 62),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u127 Z1614 127),(R (R Z5575 u62 62) u87 87),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R Z2483 u111 111),Z7129,(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z328,Z3606,Z328,Z328⟩,⟨Z1159,Z4807,Z1159,Z1159⟩,⟨Z1858,(R Z5821 u62 62),Z1858,Z1858⟩,⟨(R Z2649 u56 56),(R Z7322 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u43 Z521 43),Z3818,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1353 90),(R Z5010 u62 62),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2058,Z6438,Z2058,Z2058⟩,⟨(R u120 Z2869 120),Z7430,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z767,Z4224,Z767,Z767⟩,⟨Z1477,(R (R Z5429 u62 62) u87 87),Z1477,Z1477⟩,⟨(R u43 Z2243 43),Z6819,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3065 64),Z7647,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨Z148,Z3467,Z148,Z148⟩,⟨Z1044,Z4594,Z1044,Z1044⟩,⟨Z1656,Z5688,Z1656,Z1656⟩,⟨(R u113 Z2512 113),(R Z7175 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z3652,(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1204,Z4851,Z1204,Z1204⟩,⟨Z1889,Z5990,Z1889,Z1889⟩,⟨(R u84 Z2669 84),(R Z7339 u16 16),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z579,Z3881,Z579,Z579⟩,⟨Z1392,(R Z5049 u62 62),Z1392,Z1392⟩,⟨(R u120 Z2087 120),Z6542,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u49 Z2895 49),Z7483,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z817 78),Z4336,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1514,Z5465,Z1514,Z1514⟩,⟨(R u107 Z2275 107),Z6869,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7735,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u127 (R Z3261 u111 111) 127) u128 128),Z7784,(R u65 Z23 65)⟩,⟨(R Z908 u26 26),(R Z4396 u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5496,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 Z2323 109),(R Z7066 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z194,Z3540,Z194,Z194⟩,⟨Z1099,Z4656,Z1099,Z1099⟩,⟨Z1768,(R Z5745 u62 62),Z1768,Z1768⟩,⟨(R u49 Z2532 49),Z7262,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z406,Z3716,Z406,Z406⟩,⟨(R Z1276 u26 26),(R Z4892 u62 62),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u70 Z1987 70),Z6198,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2731,(R Z7367 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u109 Z657 109),Z4032,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1437 u20 20) u26 26),Z5253,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨Z2176,(R Z6748 u16 16),Z2176,Z2176⟩,⟨(R u90 Z2985 90),Z7574,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z972 84),Z4516,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1584,(R Z5544 u87 87),Z1584,Z1584⟩,⟨(R u109 Z2363 109),Z7105,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3578,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u70 Z1140 70),Z4748,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u107 Z1818 107),(R Z5781 u62 62),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),(R Z7308 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3793,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1340 90),(R Z4972 u87 87),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2038,Z6354,Z2038,Z2038⟩,⟨(R u120 Z2776 120),Z7415,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4104,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u90 Z1455 90),Z5293,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2226 107),Z6781,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3035 107),Z7608,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3420,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1030 84),Z4560,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1626,Z5658,Z1626,Z1626⟩,⟨(R u49 Z2490 49),Z7138,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z344,Z3616,Z344,Z344⟩,⟨Z1163,(R Z4814 u87 87),Z1163,Z1163⟩,⟨Z1870,Z5840,Z1870,Z1870⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z7326 u16 16),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R u107 Z542 107),Z3830,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1357 90),(R Z5019 u62 62),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2067,Z6458,Z2067,Z2067⟩,⟨(R u120 Z2876 120),Z7449,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z775 u111 111),(R Z4246 u62 62),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1493,Z5447,Z1493,Z1493⟩,⟨(R u43 Z2247 43),Z6833,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3092,Z7652,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3493,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1057,Z4604,Z1057,Z1057⟩,⟨Z1672,(R Z5705 u62 62),Z1672,Z1672⟩,⟨(R u113 Z2516 113),(R Z7179 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3671,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4857 u62 62),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z1924 109),Z6007,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 (R u84 Z2673 84) 120),(R Z7344 u16 16),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R Z590 u16 16),Z3990,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1400,Z5212,Z1400,Z1400⟩,⟨(R u120 Z2092 120),Z6574,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u113 Z2928 113),Z7497,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z821,Z4344,Z821,Z821⟩,⟨Z1518,Z5470,Z1518,Z1518⟩,⟨Z2294,Z6874,Z2294,Z2294⟩,⟨(R u109 Z3151 109),Z7739,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,Z7791,(R u65 Z27 65)⟩,⟨(R u90 (R u84 Z924 84) 90),(R Z4412 u87 87),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5521 u87 87),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2327 109),Z7076,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3547,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1106,Z4684,Z1106,Z1106⟩,⟨Z1772,Z5756,Z1772,Z1772⟩,⟨(R u113 Z2552 113),(R Z7295 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3733,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1283 90),(R Z4923 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1996,(R Z6246 u16 16),Z1996,Z1996⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7379 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4042 u62 62),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u90 Z1442 90),Z5265,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2201,(R Z6766 u16 16),Z2201,Z2201⟩,⟨Z2989,Z7590,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1018 84),Z4526,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1598 u63 63),(R Z5551 u87 87),(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7111,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u70 Z296 70),Z3585,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1151,Z4781,Z1151,Z1151⟩,⟨Z1833,Z5797,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R Z7312 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3799,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1345 90),Z4993,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R Z2047 u111 111),Z6402,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R Z2809 u56 56) u63 63),Z7419,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z747 u16 16),Z4194,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1466,(R Z5305 u62 62),Z1466,Z1466⟩,⟨(R u107 Z2232 107),Z6797,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7623,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3436,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1034 84),Z4568,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u64 Z1632 64),Z5665,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2499 49),Z7142,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3632,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1167,(R Z4821 u87 87),Z1167,Z1167⟩,⟨Z1879,(R Z5855 u62 62),Z1879,Z1879⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z7330 u16 16),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R u107 Z551 107),Z3848,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1362,(R Z5027 u62 62),Z1362,Z1362⟩,⟨Z2076,Z6478,Z2076,Z2076⟩,⟨(R u120 Z2885 120),Z7455,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u78 Z806 78),Z4322,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1503,Z5454,Z1503,Z1503⟩,⟨(R u43 Z2251 43),Z6849,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3102,Z7656,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3500,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1065,Z4621,Z1065,Z1065⟩,⟨(R Z1676 u128 128),(R Z5715 u62 62),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2520 113),(R Z7184 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3680,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u84 Z1238 84),Z4865,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1943,Z6102,Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R Z7349 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z613,Z4002,Z613,Z613⟩,⟨Z1408,Z5216,Z1408,Z1408⟩,⟨Z2097,Z6590,Z2097,Z2097⟩,⟨Z2946,Z7531,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4352,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1541 u26 26) u62 62),Z5475,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 Z2305 45),(R Z7053 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3203,Z7757,Z3203,Z3203⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34985 ok34985)
