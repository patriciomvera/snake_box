import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s14532 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1008906378532012076) (lf 1106053) (lf 1106053)) (node (lf 8412670172895966150788) (lf 1098969576328626214) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1007675) (lf 900818886352863248)) (node (node (lf 927828394254614662) (lf 9371783759039157452854) (lf 927828394254614662) (lf 927828394254614662)) (lf 12396576851988690042896) (lf 3457353) (lf 1008889885857529880)) (node (node (lf 86441664369572064459407374) (lf 738665109706276872) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 679963) (lf 107214597963804) (lf 1144013269854748700)) (node (node (lf 33538661720085) (lf 9002776801278559600660) (lf 33538661720085) (lf 33538661720085)) (lf 16443547845) (lf 1144027568137027662) (lf 819742001653530654))) (node (node (node (lf 4630683653) (lf 1144037459110920236) (lf 4630683653) (lf 4630683653)) (node (lf 8560262142083443753096) (lf 1071964470836232252) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1148555360443678942) (lf 112158239719440)) (node (node (lf 46731190542357) (lf 7822338331533634011208) (lf 46731190542357) (lf 46731190542357)) (lf 64327135043605) (lf 3359063) (lf 9371846792941266337816)) (node (node (lf 100066766635142) (lf 93467883945996) (lf 100066766635142) (lf 100066766635142)) (lf 794717) (lf 1008913529518686238) (lf 1008918473160097820)) (node (node (lf 1499317) (lf 11140562982) (lf 1499317) (lf 1499317)) (lf 16846250155) (lf 1143997876691730448) (lf 954849990474891294))) (node (node (node (lf 22541666230281) (lf 1144016568389681198) (lf 22541666230281) (lf 22541666230281)) (lf 130306155323533) (lf 3424537) (lf 900803493189877784)) (node (node (lf 10671562903) (lf 122605076447246) (lf 10671562903) (lf 10671562903)) (lf 1827033) (lf 3252619) (lf 900806791724777500)) (node (node (lf 59926403964965) (lf 76969975185420) (lf 59926403964965) (lf 59926403964965)) (lf 1827023) (lf 13087211566) (lf 927828389891735582)) (node (node (lf 33539064438813) (lf 15838576702) (lf 33539064438813) (lf 33539064438813)) (lf 1958121) (lf 819741997224149008) (lf 8053440552))) (node (node (node (lf 24740957921293) (lf 7600896326860307644468) (lf 24740957921293) (lf 24740957921293)) (lf 131405532717199) (lf 3375413) (lf 83565971046424)) (node (node (lf 3959676955) (lf 122609505796158) (lf 3959676955) (lf 3959676955)) (lf 5973385241) (lf 123158389325840) (lf 8053424156)) (node (node (lf 11142328850567594852390) (lf 738668408241160206) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1990887) (lf 927848738104918074) (lf 819741997224280094)) (node (node (lf 69823216607263) (lf 936838887815741476) (lf 69823216607263) (lf 69823216607263)) (lf 134706416615636) (lf 102258474057744) (lf 100059182383148)))) (node (node (node (node (lf 1597573) (lf 1008908577555300396) (lf 1597573) (lf 1597573)) (node (lf 15503843527) (lf 1062942977796046890) (lf 15503843527) (lf 15503843527)) (lf 17114816699) (lf 98964099989520)) (node (node (lf 9346855575561) (lf 954863184614424630) (lf 9346855575561) (lf 9346855575561)) (lf 14027448521) (lf 3359055) (lf 7600869289869380583448)) (node (node (lf 999886538786652302) (lf 765686707470549000) (lf 999886538786652302) (lf 999886538786652302)) (lf 1810635) (lf 113262784528412) (lf 100063611633692)) (node (node (lf 11363716799950764785684) (lf 1071938082557100052) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 16040911015) (lf 1144030866671910996) (lf 7822257243650597011486))) (node (node (node (lf 10000375941) (lf 900818886352863278) (lf 10000375941) (lf 10000375941)) (node (lf 8634004080183119200394) (lf 1099008059235991612) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1040505) (lf 1008922871206674448)) (node (node (lf 117110136316053) (lf 954875279242330188) (lf 117110136316053) (lf 117110136316053)) (lf 134704470204565) (lf 3391835) (lf 8265069170114444247064)) (node (node (lf 22542605918217) (lf 114358605185036) (lf 22542605918217) (lf 22542605918217)) (lf 6241820701) (lf 98966985670696) (lf 1008919572671741980)) (node (node (lf 1531963) (lf 11409014826) (lf 1531963) (lf 1531963)) (lf 15906726093) (lf 98959536390160) (lf 100059182366760))) (node (node (node (lf 83572078723204) (lf 113257751363630) (lf 83572078723204) (lf 83572078723204)) (lf 8117504253868195217548) (lf 3391773) (lf 1008889885857382424)) (node (node (lf 10671546503) (lf 14161313828) (lf 10671546503) (lf 10671546503)) (lf 2023635) (lf 3416479) (lf 1008893184392282140)) (node (node (lf 33538124849165) (lf 1062926485121630220) (lf 33538124849165) (lf 33538124849165)) (lf 12986944728738600517712) (lf 900827139937992756) (lf 86864505962526)) (node (node (lf 4094074925) (lf 127557308317776) (lf 4094074925) (lf 4094074925)) (lf 1908945) (lf 86869471903760) (lf 98964099989544))) (node (node (node (lf 9463480452) (lf 8265042163909842763828) (lf 9463480452) (lf 9463480452)) (lf 8781650092566125265038) (lf 3424567) (lf 1143997876691861528)) (node (node (lf 12550627467) (lf 76974940848136) (lf 12550627467) (lf 12550627467)) (lf 8120901705) (lf 878288798956634136) (lf 102258474074140)) (node (node (lf 102816619602099) (lf 882783596854083598) (lf 102816619602099) (lf 102816619602099)) (lf 1990851) (lf 918844288233209928) (lf 86869472034846)) (node (node (lf 1663171) (lf 1098968476816998436) (lf 1663171) (lf 1663171)) (lf 1103514964915290292) (lf 116553870049296) (lf 113254932529196)))) (node (node (node (node (lf 1597575) (lf 109959216431148) (lf 1597575) (lf 1597575)) (node (lf 57729259970569) (lf 97860696113202) (lf 57729259970569) (lf 57729259970569)) (lf 958573) (lf 918836583665713168)) (node (node (lf 1225023080250851336) (lf 9371846811632964010042) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 15101206733) (lf 3539279) (lf 7527109335172172431384)) (node (node (lf 1466531) (lf 1098953083654225928) (lf 1466531) (lf 1466531)) (lf 1826971) (lf 13087211548) (lf 927843783054671900)) (node (node (lf 12148056213) (lf 11006345252) (lf 12148056213) (lf 12148056213)) (lf 13282196222757368004680) (lf 83564762955792) (lf 7822320294045380313118))) (node (node (node (lf 13221666949) (lf 1008905279020367918) (lf 13221666949) (lf 13221666949)) (lf 59928820162573) (lf 3318163) (lf 1144037459110920208)) (node (node (lf 954862087250813074) (lf 9371954912317672259668) (lf 954862087250813074) (lf 954862087250813074)) (lf 9002984002601856041108) (lf 3440993) (lf 1008889887468552216)) (node (node (lf 1400875) (lf 134149814779916) (lf 1400875) (lf 1400875)) (lf 15101305045) (lf 13087211560) (lf 1144030862041055260)) (node (node (lf 94905178124558541550600218) (lf 134151828045866) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 69826438094895) (lf 112155286536208) (lf 116553870049320))) (node (node (node (lf 109961364447364) (lf 1144030862041055278) (lf 109961364447364) (lf 109961364447364)) (lf 8707854109071898083468) (lf 3522845) (lf 711652307095502872)) (node (node (lf 1261021641035644936) (lf 15839420524) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 2023623) (lf 13086457872) (lf 113254932480028)) (node (node (lf 34637770743847) (lf 8707745985290935238668) (lf 34637770743847) (lf 34637770743847)) (lf 123709958062288) (lf 1008913530995081268) (lf 900806791724892190)) (node (node (lf 34638576148511) (lf 747687702123823140) (lf 34638576148511) (lf 34638576148511)) (lf 16577880243) (lf 109955994943504) (lf 954873077803057192))) (node (node (node (lf 112159649513604) (lf 8265096207105371308084) (lf 112159649513604) (lf 112159649513604)) (lf 53331750412365) (lf 3391803) (lf 900803493190008856)) (node (node (lf 10478164998020038606868) (lf 9002650693891923230728) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 14564368585) (lf 918841536568459288) (lf 8053440540)) (node (node (lf 8929061901273685835922) (lf 1098956382189109262) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7315693637) (lf 927853686511222860) (lf 7379508364282998194206)) (node (node (lf 125907840344261) (lf 765703200279183398) (lf 125907840344261) (lf 125907840344261)) (lf 17114783987) (lf 98959536537616) (lf 139646432821292)))) (node (node (node (node (lf 1335443) (lf 1144027563506122796) (lf 1335443) (lf 1335443)) (node (lf 7969930299079227113608) (lf 130849266188348) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 14020074998952721350716) (lf 954873077803057168)) (node (node (lf 12013707411) (lf 927843785873408058) (lf 12013707411) (lf 12013707411)) (lf 1745107) (lf 3424597) (lf 837753101628162072)) (node (node (lf 125356406513826) (lf 639588116927201292) (lf 125356406513826) (lf 125356406513826)) (lf 2056347) (lf 900827138461597726) (lf 1144016568389681180)) (node (node (lf 1098977826827436180) (lf 127554355527716) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15906726059) (lf 918817891967762448) (lf 8265069173412979130398))) (node (node (node (lf 10134610055) (lf 100063611633710) (lf 10134610055) (lf 10134610055)) (lf 100344827939109294114947084) (lf 3522833) (lf 83565970948120)) (node (node (lf 1237015) (lf 14966423564) (lf 1237015) (lf 1237015)) (lf 680007) (lf 3285391) (lf 86864505847836)) (node (node (lf 128654337392778) (lf 747674507984289804) (lf 128654337392778) (lf 128654337392778)) (lf 794719) (lf 13087211564) (lf 86864371712030)) (node (node (lf 137451504287898) (lf 13959299132) (lf 137451504287898) (lf 137451504287898)) (lf 16040911055) (lf 139646432673808) (lf 98959536537640))) (node (node (node (lf 13624270987) (lf 6863008549512073887796) (lf 13624270987) (lf 13624270987)) (lf 100948774286038799349235726) (lf 3473695) (lf 7600770210677578252312)) (node (node (lf 1261056275853246472) (lf 1062972118746890278) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 1777753) (lf 109964249595920) (lf 109955994976284)) (node (node (lf 34637770711055) (lf 9529950222) (lf 34637770711055) (lf 34637770711055)) (lf 1990885) (lf 927848737836482614) (lf 1008893184392396830)) (node (node (lf 69823216705567) (lf 8707628904894762926116) (lf 69823216705567) (lf 69823216705567)) (lf 8121131061) (lf 8053391376) (lf 1008922871206674472))) (node (node (node (lf 43432789811215) (lf 9371954894725486215220) (lf 43432789811215) (lf 43432789811215)) (lf 53331750412305) (lf 3260741) (lf 1143997876691894296)) (node (node (lf 10551960965571011592206) (lf 9127297032) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 14564270233) (lf 107212585238552) (lf 927840484519739420)) (node (node (lf 64325524299827) (lf 134150351650836) (lf 64325524299827) (lf 64325524299827)) (lf 15638241445) (lf 1144026468625399884) (lf 810734802398773278)) (node (node (lf 8412670172896167502018) (lf 882796790993616934) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8121131113) (lf 123151745138704) (lf 98964099989548))))) (node (node (node (node (node (lf 1138821) (lf 100063611633708) (lf 1138821) (lf 1138821)) (node (lf 5302198343) (lf 1098969576328642598) (lf 5302198343) (lf 5302198343)) (lf 8523833403) (lf 918833285130780688)) (node (node (lf 113259295359110) (lf 9371846809433940754486) (lf 113259295359110) (lf 113259295359110)) (lf 123709085573325) (lf 3375437) (lf 83570937151512)) (node (node (lf 122056462254230) (lf 8781388844198808289288) (lf 122056462254230) (lf 122056462254230)) (lf 614427) (lf 107214866432028) (lf 837769590141796380)) (node (node (lf 64325524299813) (lf 801722101559345172) (lf 64325524299813) (lf 64325524299813)) (lf 16443547813) (lf 1008922875703066708) (lf 9371765731446508404766))) (node (node (node (lf 9463472261) (lf 139646433427500) (lf 9463472261) (lf 9463472261)) (node (lf 5302231115) (lf 1044949469739221052) (lf 5302231115) (lf 5302231115)) (lf 140204511772894) (lf 1144026463994478608)) (node (node (lf 46732801155093) (lf 8265096218100487585864) (lf 46732801155093) (lf 46732801155093)) (lf 102762974726248130400632900) (lf 3424599) (lf 7822338305145354944536)) (node (node (lf 126456052375714) (lf 9395732492) (lf 126456052375714) (lf 126456052375714)) (lf 6510321693) (lf 107212987891742) (lf 112158239719452)) (node (node (lf 1499289) (lf 114360350015526) (lf 1499289) (lf 1499289)) (lf 15772246187) (lf 86863432089616) (lf 9371900839435329765406))) (node (node (node (lf 40133852274697) (lf 954875276826345518) (lf 40133852274697) (lf 40133852274697)) (lf 130305886822541) (lf 3473689) (lf 918817891967795224)) (node (node (lf 12282175639) (lf 122605076463630) (lf 12282175639) (lf 12282175639)) (lf 1777863) (lf 3408249) (lf 918821190502694940)) (node (node (lf 33538124898317) (lf 882782497342455820) (lf 33538124898317) (lf 33538124898317)) (lf 2089183) (lf 139651063988270) (lf 954849988058611742)) (node (node (lf 4094124077) (lf 114362363281476) (lf 4094124077) (lf 4094124077)) (lf 1958097) (lf 837756396002066448) (lf 139646432821288))) (node (node (node (lf 42333143965709) (lf 7822257255745224917044) (lf 42333143965709) (lf 42333143965709)) (lf 8781650092566125297862) (lf 3391797) (lf 810731499300388888)) (node (node (lf 10671579283) (lf 129757338239038) (lf 10671579283) (lf 10671579283)) (lf 6510288969) (lf 13087211536) (lf 139646432804892)) (node (node (lf 11142328850567594819598) (lf 747675607495917582) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1892547) (lf 1008913531397734458) (lf 837756396002197534)) (node (node (lf 565315) (lf 1044925280483246116) (lf 565315) (lf 565315)) (lf 134706416615604) (lf 109955994976272) (lf 102258474074156)))) (node (node (node (node (lf 1138823) (lf 102262634922028) (lf 1138823) (lf 1138823)) (node (lf 8486430125394151096454) (lf 1071950177185005610) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846315707) (lf 954863182198259728)) (node (node (lf 44531361898509) (lf 1008906380142968886) (lf 44531361898509) (lf 44531361898509)) (lf 15101206735) (lf 3408207) (lf 8264952076524132401176)) (node (node (lf 1351843) (lf 8560054936911655288840) (lf 1351843) (lf 1351843)) (lf 2056413) (lf 116559171977244) (lf 1144014369366392860)) (node (node (lf 11363716799950764670996) (lf 1098959680723976212) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 16577781927) (lf 123158389522528) (lf 8264979101420431556638))) (node (node (node (lf 11074117765) (lf 918833285130780718) (lf 11074117765) (lf 11074117765)) (node (lf 1679437) (lf 1099009158747635772) (lf 1679437) (lf 1679437)) (lf 1040481) (lf 116556286296080)) (node (node (lf 117110136283269) (lf 9371900864724097204300) (lf 117110136283269) (lf 117110136283269)) (lf 9003002018649834406084) (lf 3318163) (lf 927825094175735832)) (node (node (lf 57727112241189) (lf 127552744914956) (lf 57727112241189) (lf 57727112241189)) (lf 761933) (lf 113262784528424) (lf 113257751363612)) (node (node (lf 67624193466427) (lf 107763548586026) (lf 67624193466427) (lf 67624193466427)) (lf 15906676941) (lf 100059182235664) (lf 102258474057768))) (node (node (node (lf 900803497552822404) (lf 1144027563506122798) (lf 900803497552822404) (lf 900803497552822404)) (lf 8707800064226900869260) (lf 3440925) (lf 83570937004056)) (node (node (lf 12282224791) (lf 14966620196) (lf 12282224791) (lf 12282224791)) (lf 1827015) (lf 3441021) (lf 86869471903772)) (node (node (lf 59927477723173) (lf 1071933684510588940) (lf 59927477723173) (lf 59927477723173)) (lf 1013431976714764496) (lf 918841538447507508) (lf 810734797835304990)) (node (node (lf 4094074909) (lf 129756331606096) (lf 4094074909) (lf 4094074909)) (lf 130857723298000) (lf 1144001175226662928) (lf 1008906378532012072))) (node (node (node (lf 112159649513604) (lf 900818889574252596) (lf 112159649513604) (lf 112159649513604)) (lf 8781650092016033906830) (lf 3473719) (lf 83565971079192)) (node (node (lf 33537050976269) (lf 8559919828922833928200) (lf 33537050976269) (lf 33537050976269)) (lf 5973286937) (lf 107212584583192) (lf 113254932529180)) (node (node (lf 8929061901273753084066) (lf 1044913185855340558) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1990819) (lf 954873085252239432) (lf 1144001175226794014)) (node (node (lf 46734412161093) (lf 8781695104366632828964) (lf 46734412161093) (lf 46734412161093)) (lf 134705476960436) (lf 123151745122320) (lf 116553870065708)))) (node (node (node (node (lf 1204363) (lf 1144024264971190316) (lf 1204363) (lf 1204363)) (node (lf 99135164195684672269221896) (lf 1098976173398392882) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 958525) (lf 954865381221548048)) (node (node (lf 1225023080250834952) (lf 8265060181606887161914) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 15101206729) (lf 3244369) (lf 7600896311467144855576)) (node (node (lf 1351717) (lf 8707908112678497615880) (lf 1351717) (lf 1351717)) (lf 2056403) (lf 107212987285534) (lf 954865381221548060)) (node (node (lf 16443154597) (lf 11006361636) (lf 16443154597) (lf 16443154597)) (lf 15638241481) (lf 83565970915344) (lf 9371846796239801221150))) (node (node (node (lf 13221798021) (lf 98964099989550) (lf 13221798021) (lf 13221798021)) (lf 59928551661581) (lf 3375377) (lf 139646433427472)) (node (node (lf 7822230218758660702340) (lf 1144030862041350228) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 9003002017000365523092) (lf 3473761) (lf 9371954879332323426328)) (node (node (lf 32438747504683) (lf 6272631652368769122316) (lf 32438747504683) (lf 32438747504683)) (lf 15101305037) (lf 123156241842220) (lf 123153356161052)) (node (node (lf 102816351084699) (lf 11945869362) (lf 102816351084699) (lf 102816351084699)) (lf 17114718443) (lf 113254932381712) (lf 123151745122344))) (node (node (node (lf 9597722763) (lf 123153356161070) (lf 9597722763) (lf 9597722763)) (lf 1695823) (lf 3359007) (lf 6641539518842936737816)) (node (node (lf 10330573011789929414664) (lf 122606552858660) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1630359) (lf 107212987154448) (lf 3087368220)) (node (node (lf 61026049810471) (lf 8707908114877520871436) (lf 61026049810471) (lf 61026049810471)) (lf 942183) (lf 98966986227764) (lf 918821190502809630)) (node (node (lf 69823216705591) (lf 747687702258040868) (lf 69823216705591) (lf 69823216705591)) (lf 16846315699) (lf 113254932480016) (lf 109959216431144))) (node (node (node (lf 13691363460) (lf 954862085102796852) (lf 13691363460) (lf 13691363460)) (lf 44535523155985) (lf 3506491) (lf 918817891967926296)) (node (node (lf 10478164998020038606860) (lf 666607515668217864) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 14564368537) (lf 927848735823216664) (lf 139646432821276)) (node (node (lf 1482805) (lf 93468420816916) (lf 1482805) (lf 1482805)) (lf 15906709733) (lf 954875284275494988) (lf 7600869293167915466782)) (node (node (lf 125908377215173) (lf 801731997298212902) (lf 125908377215173) (lf 125908377215173)) (lf 17114783975) (lf 100059182383120) (lf 900818886352863276)))) (node (node (node (node (lf 1597587) (lf 116556286296108) (lf 1597587) (lf 1597587)) (node (lf 8560226109437932765320) (lf 134148203724860) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2089087) (lf 109959216431120)) (node (node (lf 12013756563) (lf 8265096210403906191418) (lf 12013756563) (lf 12013756563)) (lf 1728707) (lf 3473749) (lf 7822320290746845429784)) (node (node (lf 125355399856260) (lf 81373255860236) (lf 125355399856260) (lf 125355399856260)) (lf 9224371956932425629850) (lf 918841536971112478) (lf 954873077803057180)) (node (node (lf 11437512784544503578646) (lf 129753378816036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16846282987) (lf 954846689523597328) (lf 927828392710619166))) (node (node (node (lf 11208351879) (lf 1144014369366392878) (lf 11208351879) (lf 11208351879)) (lf 100344827939109294114897932) (lf 3293461) (lf 810731499300290584)) (node (node (lf 2080579607) (lf 116007872479244) (lf 2080579607) (lf 2080579607)) (lf 581655) (lf 3482023) (lf 810734797835190300)) (node (node (lf 1053944578863022218) (lf 765688906493804556) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 778319) (lf 98966985670702) (lf 86864505929758)) (node (node (lf 137451504222362) (lf 15570108476) (lf 137451504222362) (lf 137451504222362)) (lf 17114718415) (lf 86864371630096) (lf 100059182383144))) (node (node (node (lf 11476885643) (lf 8264961099116549947444) (lf 11476885643) (lf 11476885643)) (lf 100949364644900102929465358) (lf 3490079) (lf 7822131139562495524888)) (node (node (lf 1269787) (lf 122606955511850) (lf 1269787) (lf 1269787)) (lf 6510288981) (lf 112163272884240) (lf 112155286667292)) (node (node (lf 61027123585063) (lf 9529966606) (lf 61027123585063) (lf 61027123585063)) (lf 1876163) (lf 1008913531129298998) (lf 86869472018462)) (node (node (lf 34638307647519) (lf 801730897652367396) (lf 34638307647519) (lf 34638307647519)) (lf 66528305913909) (lf 139646432772112) (lf 123153356161064))) (node (node (node (lf 43433863553039) (lf 1144013269855305780) (lf 43433863553039) (lf 43433863553039)) (lf 44535388905489) (lf 3293509) (lf 810731499300438040)) (node (node (lf 10551960982613777399830) (lf 107761266884616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 761931) (lf 1144021517937393688) (lf 954862082686615580)) (node (node (lf 29140480991253) (lf 6567779561946705330196) (lf 29140480991253) (lf 29140480991253)) (lf 16443613413) (lf 954876383787122766) (lf 9371756724247253647390)) (node (node (lf 7822338331541218279556) (lf 936839987327369254) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8121032793) (lf 8053440528) (lf 1144013269854748716))))) (node (node (node (node (node (lf 1204357) (lf 1144014369366392876) (lf 1204357) (lf 1204357)) (node (lf 13893181639) (lf 8781695105466144456742) (lf 13893181639) (lf 13893181639)) (lf 17114816755) (lf 954862082686615568)) (node (node (lf 113260302033034) (lf 7822338321638029361206) (lf 113260302033034) (lf 113260302033034)) (lf 14027448525) (lf 3391821) (lf 6862999526919656341528)) (node (node (lf 122056462254222) (lf 747672308961034248) (lf 122056462254222) (lf 122056462254222)) (lf 104576584825608356753915930) (lf 109964249595932) (lf 954863182198259740)) (node (node (lf 64325524299797) (lf 9002812830075578630164) (lf 64325524299797) (lf 64325524299797)) (lf 15369543845) (lf 1008922877850550356) (lf 7379535385880762466334))) (node (node (node (lf 10000343173) (lf 819754091852234798) (lf 10000343173) (lf 10000343173)) (node (lf 13893214411) (lf 1062963868517138492) (lf 13893214411) (lf 13893214411)) (lf 140204511707358) (lf 954876376337989648)) (node (node (lf 46732801187861) (lf 7822347340931912024140) (lf 46732801187861) (lf 46732801187861)) (lf 102762089264516544363790356) (lf 3473751) (lf 8265060162915189489688)) (node (node (lf 126455045701766) (lf 9395748876) (lf 126455045701766) (lf 126455045701766)) (lf 6241820749) (lf 1144021518340046878) (lf 1144026463994478620)) (node (node (lf 1482905) (lf 129753513033766) (lf 1482905) (lf 1482905)) (lf 1941613) (lf 2684583952) (lf 1008893186003435550))) (node (node (node (lf 40134926016521) (lf 954876376337989678) (lf 40134926016521) (lf 40134926016521)) (lf 130306960629901) (lf 3490073) (lf 927825091356753944)) (node (node (lf 10671546515) (lf 1062972117136277518) (lf 10671546515) (lf 10671546515)) (lf 2023641) (lf 3424633) (lf 927828389891653660)) (node (node (lf 59927477723179) (lf 936825693676208140) (lf 59927477723179) (lf 59927477723179)) (lf 1826975) (lf 819754099167117364) (lf 1008893184392364062)) (node (node (lf 4094124061) (lf 129755526299716) (lf 4094124061) (lf 4094124061)) (lf 1941737) (lf 918821190502694928) (lf 954862082686615592))) (node (node (node (lf 42334217707533) (lf 8264979113515059462196) (lf 42334217707533) (lf 42334217707533)) (lf 8191291231262545068174) (lf 3424565) (lf 954846689523728408)) (node (node (lf 10671579275) (lf 130856849883198) (lf 10671579275) (lf 10671579275)) (lf 8120967257) (lf 139651063988240) (lf 98959536537628)) (node (node (lf 1466419) (lf 765690006005432334) (lf 1466419) (lf 1466419)) (lf 1990891) (lf 107214866939962) (lf 954849988058660894)) (node (node (lf 1614019) (lf 1062939679261163556) (lf 1614019) (lf 1614019)) (lf 134706416484532) (lf 112155286667280) (lf 109955994992684)))) (node (node (node (node (lf 1204359) (lf 1144016568389681196) (lf 1204359) (lf 1204359)) (node (lf 1646665) (lf 1062942977796063274) (lf 1646665) (lf 1646665)) (lf 16846250171) (lf 100063611633680)) (node (node (lf 44531361898505) (lf 8265042167208377647162) (lf 44531361898505) (lf 44531361898505)) (lf 123709085556937) (lf 3440975) (lf 810731503863889944)) (node (node (lf 1368227) (lf 1044909887320457224) (lf 1368227) (lf 1368227)) (lf 1810587) (lf 116561319460892) (lf 900822184887795740)) (node (node (lf 12148170917) (lf 1098959680723992596) (lf 12148170917) (lf 12148170917)) (lf 15503777959) (lf 1144037463741677664) (lf 837756400163045406))) (node (node (node (lf 13221601413) (lf 927840484519739438) (lf 13221601413) (lf 13221601413)) (node (lf 59928820162629) (lf 1098986069003108414) (lf 59928820162629) (lf 59928820162629)) (lf 8523817057) (lf 1144030862041055248)) (node (node (lf 810731505810817156) (lf 8265096221399022469198) (lf 810731505810817156) (lf 810731505810817156)) (lf 8117540287063797563540) (lf 3375457) (lf 8265096191712208519192)) (node (node (lf 57727112241161) (lf 129751768203276) (lf 57727112241161) (lf 57727112241161)) (lf 6241755165) (lf 116561319460904) (lf 1008922871206674460)) (node (node (lf 34638576115755) (lf 114360618450986) (lf 34638576115755) (lf 34638576115755)) (lf 130307833233612) (lf 102258473926672) (lf 109955994976296))) (node (node (node (lf 109960357789828) (lf 1008922871206674478) (lf 109960357789828) (lf 109960357789828)) (lf 8707854109071898132620) (lf 3473693) (lf 711652306692849688)) (node (node (lf 12282159239) (lf 1728572) (lf 12282159239) (lf 12282159239)) (lf 2023647) (lf 3383707) (lf 2953117724)) (node (node (lf 59926403915789) (lf 1098955282677465100) (lf 59926403915789) (lf 59926403915789)) (lf 123709958095064) (lf 927848737702264884) (lf 819741997224263710)) (node (node (lf 4094009373) (lf 130857722298476) (lf 4094009373) (lf 4094009373)) (lf 7852679219) (lf 2953117712) (lf 1144014369366392872))) (node (node (node (lf 112159649513604) (lf 8265069185507607035956) (lf 112159649513604) (lf 112159649513604)) (lf 1712209) (lf 3506487) (lf 810731499300421656)) (node (node (lf 10478020865789331144716) (lf 639585917903945736) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 8120901657) (lf 810737553325326360) (lf 116553870065692)) (node (node (lf 8929043885775664726162) (lf 1062927584633257998) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1597603) (lf 1008916280780783688) (lf 6715425577628246376478)) (node (node (lf 97926681079912863791333380) (lf 9003074047650059616292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2023543) (lf 8053424144) (lf 123151745138732)))) (node (node (node (node (lf 1335435) (lf 112158239719468) (lf 1335435) (lf 1335435)) (node (lf 99135754527527676485877768) (lf 107756703432764) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 892989) (lf 1008908577555300368)) (node (node (lf 3422724115) (lf 918836586618650682) (lf 3422724115) (lf 3422724115)) (lf 1008921229322191048) (lf 3375445) (lf 7822257240352062128152)) (node (node (lf 29140078370853) (lf 8781695088973470040072) (lf 29140078370853) (lf 29140078370853)) (lf 2056395) (lf 810737553727979550) (lf 1008908577555300380)) (node (node (lf 16443154581) (lf 107763145932836) (lf 16443154581) (lf 16443154581)) (lf 128108541542600) (lf 810731499300257808) (lf 7822338308443889827870))) (node (node (node (lf 9597689991) (lf 1144013269854748718) (lf 9597689991) (lf 9597689991)) (lf 100344827939109294114947140) (lf 3440913) (lf 711652306021744664)) (node (node (lf 954862087049461892) (lf 639588118470705164) (lf 954862087049461892) (lf 954862087049461892)) (lf 729159) (lf 3514795) (lf 1143997876692516888)) (node (node (lf 102266058326154) (lf 738667308729532428) (lf 102266058326154) (lf 102266058326154)) (lf 14832804045) (lf 123158389325868) (lf 1144037459110920220)) (node (node (lf 102816283967642) (lf 507964) (lf 102816283967642) (lf 102816283967642)) (lf 16040943823) (lf 116553869918224) (lf 8053424168))) (node (node (node (lf 11476770955) (lf 1144037459110920238) (lf 11476770955) (lf 11476770955)) (lf 61028331806735) (lf 3408159) (lf 6862900447727854010392)) (node (node (lf 1261056275853262868) (lf 122606687060006) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 2023575) (lf 107214597963792) (lf 100059182366748)) (node (node (lf 61027123585067) (lf 9003074034455920082956) (lf 61027123585067) (lf 61027123585067)) (lf 1892581) (lf 107214464286772) (lf 927828389891768350)) (node (node (lf 34638576082975) (lf 8781397866791225835556) (lf 34638576082975) (lf 34638576082975)) (lf 2007157) (lf 116553870016528) (lf 1144024264971190312))) (node (node (node (lf 1171471) (lf 9371900851529957670964) (lf 1171471) (lf 1171471)) (lf 53331750412361) (lf 3547567) (lf 1008889885857513496)) (node (node (lf 10478164998020038557708) (lf 90169080578056) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 15101272265) (lf 954870333587488792) (lf 837768490630152220)) (node (node (lf 33538661834789) (lf 9932603412) (lf 33538661834789) (lf 33538661834789)) (lf 16443580645) (lf 1008918479804039244) (lf 7822230222052832739358)) (node (node (lf 117111478853765) (lf 9002812839971183280166) (lf 117111478853765) (lf 117111478853765)) (lf 17114783927) (lf 109955994992656) (lf 918833285130780716)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144030862041055276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560262138234951729288) (lf 936856480001851452) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8523735103) (lf 1144024264971190288)) (node (node (lf 1220629) (lf 954865383637680186) (lf 1220629) (lf 1220629)) (lf 1990867) (lf 3490133) (lf 8265042148516679974936)) (node (node (lf 1026919682161262724) (lf 666609714691473420) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 6510321749) (lf 927848736225869854) (lf 109959216431132)) (node (node (lf 11437512784544503480342) (lf 130852890460196) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16040943819) (lf 1008889885857349648) (lf 9371873817837565493278))) (node (node (node (lf 11208417415) (lf 1008908577555300398) (lf 11208417415) (lf 11208417415)) (lf 130306155323589) (lf 3375385) (lf 819738698689249304)) (node (node (lf 3691192343) (lf 122604942245900) (lf 3691192343) (lf 3691192343)) (lf 974871) (lf 3277173) (lf 819741997224149020)) (node (node (lf 33538124898341) (lf 765688906628022284) (lf 33538124898341) (lf 33538124898341)) (lf 778271) (lf 113262784528430) (lf 819741997224230942)) (node (node (lf 33539064504349) (lf 15838576700) (lf 33539064504349) (lf 33539064504349)) (lf 1144045712696983758) (lf 86864505847824) (lf 109955994992680))) (node (node (node (lf 13624500363) (lf 819754096281436212) (lf 13624500363) (lf 13624500363)) (lf 100949364644900102929432590) (lf 3522847) (lf 8264852997332330070040)) (node (node (lf 2080612379) (lf 14965784636) (lf 2080612379) (lf 2080612379)) (lf 5973385289) (lf 113262784528400) (lf 116553870049308)) (node (node (lf 61026049777679) (lf 114358739402766) (lf 61026049777679) (lf 61026049777679)) (lf 1876131) (lf 107214598504502) (lf 1144001175226777630)) (node (node (lf 69823216672815) (lf 9002812838871671652388) (lf 69823216672815) (lf 69823216672815)) (lf 7852433461) (lf 3087368208) (lf 1144037459110920232))) (node (node (node (lf 43433863667727) (lf 8264979114614571089974) (lf 43433863667727) (lf 43433863667727)) (lf 53331750395921) (lf 3408201) (lf 900803493190025240)) (node (node (lf 10551960982613777399822) (lf 129751499767816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 761883) (lf 107212987154460) (lf 1008905279020367900)) (node (node (lf 64324987412517) (lf 738671706776043540) (lf 64324987412517) (lf 64324987412517)) (lf 15906676933) (lf 1008919579315667022) (lf 6863008537417445982238)) (node (node (lf 8412634141899923931268) (lf 1044926379994873894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13872496543863466164312) (lf 139646432821264) (lf 918834384642424876))))) (node (node (node (node (node (lf 1335429) (lf 927843783054671916) (lf 1335429) (lf 1335429)) (node (lf 13490512007) (lf 93462649602090) (lf 13490512007) (lf 13490512007)) (lf 17114816747) (lf 1008905279020367888)) (node (node (lf 113260302033030) (lf 8265096208204882935862) (lf 113260302033030) (lf 113260302033030)) (lf 123709085573321) (lf 3457357) (lf 7379508360984463310872)) (node (node (lf 122056462221454) (lf 8781397851398063046664) (lf 122056462221454) (lf 122056462221454)) (lf 1827037) (lf 112163272884252) (lf 1008906378532012060)) (node (node (lf 64324987297813) (lf 81368021696532) (lf 64324987297813) (lf 64324987297813)) (lf 16040911047) (lf 116561319755860) (lf 7600896314765679738910))) (node (node (node (lf 11074084997) (lf 837768490630152238) (lf 11074084997) (lf 11074084997)) (node (lf 15772278987) (lf 1071986461069115452) (lf 15772278987) (lf 15772278987)) (lf 140204243271902) (lf 113257751363600)) (node (node (lf 83418980840614172431630340) (lf 8265096220299510841420) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 102762974726248130400632852) (lf 3359067) (lf 918817894920978456)) (node (node (lf 1035927981061849222) (lf 107761535320076) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 761941) (lf 13086588968) (lf 954876376337989660)) (node (node (lf 12215287960) (lf 11408998442) (lf 12215287960) (lf 12215287960)) (lf 7315497005) (lf 3087237136) (lf 98959536521256))) (node (node (node (lf 40134926082057) (lf 1008919572671741998) (lf 40134926082057) (lf 40134926082057)) (lf 8707854109071898132676) (lf 3375389) (lf 954846689523630104)) (node (node (lf 12282159251) (lf 1098956382189281294) (lf 12282159251) (lf 12282159251)) (lf 1777815) (lf 3449251) (lf 954849988058529820)) (node (node (lf 59926403964941) (lf 1044912086343712780) (lf 59926403964941) (lf 59926403964941)) (lf 1843297) (lf 837768497676632116) (lf 1144001175226744862)) (node (node (lf 33538661785629) (lf 134153572876356) (lf 33538661785629) (lf 33538661785629)) (lf 1941713) (lf 954849988058529808) (lf 1008905279020367912))) (node (node (node (lf 42334217805837) (lf 837768494790950964) (lf 42334217805837) (lf 42334217805837)) (lf 8781650092566125297806) (lf 3506485) (lf 83570937102360)) (node (node (lf 12550660251) (lf 1071986468652433516) (lf 12550660251) (lf 12550660251)) (lf 6510288921) (lf 107212584484888) (lf 100059182383132)) (node (node (lf 32439284441139) (lf 78069486813198) (lf 32439284441139) (lf 32439284441139)) (lf 1925315) (lf 1144021520219095098) (lf 1008893184392413214)) (node (node (lf 1630403) (lf 1071946878650122276) (lf 1630403) (lf 1630403)) (lf 1103514964915290292) (lf 113254932512784) (lf 112155286683692)))) (node (node (node (node (lf 1335431) (lf 954873077803057196) (lf 1335431) (lf 1335431)) (node (lf 44535120437257) (lf 9003074050948594499626) (lf 44535120437257) (lf 44535120437257)) (lf 1144052310303654074) (lf 1144014369366392848)) (node (node (lf 10035389073414974177288) (lf 900822188109135930) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 14027432137) (lf 3457359) (lf 7379535382582227583000)) (node (node (lf 1400995) (lf 1098953083654209544) (lf 1400995) (lf 1400995)) (lf 2056415) (lf 123158389325852) (lf 918836583665713180)) (node (node (lf 99517816152213) (lf 93469494558756) (lf 99517816152213) (lf 99517816152213)) (lf 66527500509225) (lf 139651063988344) (lf 9371783745845017919518))) (node (node (node (lf 11074183301) (lf 954862082686615598) (lf 11074183301) (lf 11074183301)) (lf 44535388872717) (lf 991329) (lf 123153356161040)) (node (node (lf 954846693886673028) (lf 1008922872817385556) (lf 954846693886673028) (lf 954846693886673028)) (lf 9003002018649834406036) (lf 3408225) (lf 954846691940007960)) (node (node (lf 57727112224777) (lf 130851279847436) (lf 57727112224777) (lf 57727112224777)) (lf 761885) (lf 123158389325864) (lf 116556286296092)) (node (node (lf 94905178124558541550665754) (lf 129753781469226) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1957999) (lf 109955994845200) (lf 112155286667304))) (node (node (node (lf 109961364447366) (lf 116556286296110) (lf 109961364447366) (lf 109961364447366)) (lf 8707854107422429315212) (lf 3490077) (lf 711652306961285144)) (node (node (lf 1253401) (lf 1826876) (lf 1253401) (lf 1253401)) (lf 1826967) (lf 107212584452112) (lf 109955994943516)) (node (node (lf 59927477723149) (lf 1062926485121646604) (lf 59927477723149) (lf 59927477723149)) (lf 123709958095056) (lf 954862087988478004) (lf 837756396002181150)) (node (node (lf 34638576148527) (lf 134156257230956) (lf 34638576148527) (lf 34638576148527)) (lf 16846332147) (lf 3087335440) (lf 1008908577555300392))) (node (node (node (lf 13691363466) (lf 927840487338524724) (lf 13691363466) (lf 13691363466)) (lf 44535523156041) (lf 3359035) (lf 837753097467297816)) (node (node (lf 10478164980977407000588) (lf 639585918038163464) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 15101272277) (lf 900827138058944536) (lf 123151745138716)) (node (node (lf 8929061900174174208146) (lf 1071934784022233102) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 8929278100447367282850) (lf 109964249989192) (lf 6862999530218191224862)) (node (node (lf 97926681115941660810297348) (lf 765703200144965670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8121147447) (lf 139646432804880) (lf 8053440556)))) (node (node (node (node (lf 1597579) (lf 113257751363628) (lf 1597579) (lf 1597579)) (node (lf 8560262142083443769540) (lf 129749620342844) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7852630077) (lf 102262634922000)) (node (node (lf 10134659219) (lf 7822347331036307374138) (lf 10134659219) (lf 10134659219)) (lf 696403) (lf 3391829) (lf 8264979098121896673304)) (node (node (lf 98967120789636) (lf 78074720927756) (lf 98967120789636) (lf 98967120789636)) (lf 1663131) (lf 878304192522305566) (lf 102262634922012)) (node (node (lf 134702322458773) (lf 114360215797796) (lf 134702322458773) (lf 134702322458773)) (lf 16040960235) (lf 837753097467133968) (lf 7822347315643144585246))) (node (node (node (lf 11208302727) (lf 837769590141796398) (lf 11208302727) (lf 11208302727)) (lf 100344237589254090412032012) (lf 3457297) (lf 83565568294936)) (node (node (lf 954862087250813060) (lf 9395920908) (lf 954862087250813060) (lf 954862087250813060)) (lf 729111) (lf 3309929) (lf 86864103194652)) (node (node (lf 128655344099490) (lf 8707601870102859120652) (lf 128655344099490) (lf 128655344099490)) (lf 123160135106764) (lf 10939727916) (lf 139646433427484)) (node (node (lf 137451504287914) (lf 13153894460) (lf 137451504287914) (lf 137451504287914)) (lf 17114718439) (lf 8053293072) (lf 139646432804904))) (node (node (node (lf 11476787339) (lf 139646433427502) (lf 11476787339) (lf 11476787339)) (lf 100949364644900102929465414) (lf 3440927) (lf 7379409281792660979736)) (node (node (lf 1261056275853262856) (lf 122606687076390) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 9076798002143725928598) (lf 107214866432016) (lf 102258474057756)) (node (node (lf 61026049810447) (lf 90169483231246) (lf 61026049810447) (lf 61026049810447)) (lf 1925349) (lf 918841538581725238) (lf 954849988058644510)) (node (node (lf 69823216705583) (lf 765702100633337892) (lf 69823216705583) (lf 69823216705583)) (lf 8121131093) (lf 123151745089552) (lf 954875276826345512))) (node (node (node (lf 25840603766799) (lf 1008905280631341108) (lf 25840603766799) (lf 25840603766799)) (lf 44535523123217) (lf 3227973) (lf 83570937135128)) (node (node (lf 1302559) (lf 93467615510536) (lf 1302559) (lf 1302559)) (lf 15101272217) (lf 1008913529116033048) (lf 900818886352863260)) (node (node (lf 33538661834773) (lf 107762072190996) (lf 33538661834773) (lf 33538661834773)) (lf 15638241477) (lf 112163273244748) (lf 8264952079822667284510)) (node (node (lf 125908377247941) (lf 91263626346534) (lf 125908377247941) (lf 125908377247941)) (lf 1144050111280365750) (lf 116553870065680) (lf 1008905279020367916)))) (node (node (node (node (lf 4630585349) (lf 123153356161068) (lf 4630585349) (lf 4630585349)) (node (lf 8560262142083443769480) (lf 1062957271447273532) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140204578889967) (lf 954875276826345488)) (node (node (lf 29139004497941) (lf 1008908579166224442) (lf 29139004497941) (lf 29139004497941)) (lf 1744981) (lf 3539285) (lf 900803496411463704)) (node (node (lf 30239724216359) (lf 90169349013516) (lf 30239724216359) (lf 30239724216359)) (lf 6510321741) (lf 954870333990141982) (lf 954875276826345500)) (node (node (lf 1107986125593821334) (lf 134151425392676) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16040943787) (lf 83570936971280) (lf 8265096195010743402526))) (node (node (node (lf 13356032135) (lf 102262634922030) (lf 13356032135) (lf 13356032135)) (lf 121510062301325) (lf 3408153) (lf 837753097467166744)) (node (node (lf 3691241495) (lf 78070896099342) (lf 3691241495) (lf 3691241495)) (lf 103367511432038938879508502) (lf 3309941) (lf 837756396002066460)) (node (node (lf 24741897609229) (lf 8707628891700623392780) (lf 24741897609229) (lf 24741897609229)) (lf 1843423) (lf 123158389325870) (lf 900806791724859422)) (node (node (lf 4094124085) (lf 16375513148) (lf 4094124085) (lf 4094124085)) (lf 1958125) (lf 810734797835190288) (lf 123151745138728))) (node (node (node (lf 1155085) (lf 7527109350565335220276) (lf 1155085) (lf 1155085)) (lf 100949364644899552838074382) (lf 3457327) (lf 83565836828696)) (node (node (lf 3959660571) (lf 130856849883196) (lf 3959660571) (lf 3959660571)) (lf 8120901717) (lf 116561319460880) (lf 123151745122332)) (node (node (lf 61027123585039) (lf 129751902421006) (lf 61027123585039) (lf 61027123585039)) (lf 1925351) (lf 918841538850160698) (lf 810734797835321374)) (node (node (lf 69823216672799) (lf 90164114718756) (lf 69823216672799) (lf 69823216672799)) (lf 112434528969722038816768052) (lf 100059182366736) (lf 139646433427496))) (node (node (node (lf 86871016292486) (lf 837769594302578742) (lf 86871016292486) (lf 86871016292486)) (lf 53331750363153) (lf 3424585) (lf 954846689523777560)) (node (node (lf 10551960982613777367054) (lf 134149546344456) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 680011) (lf 107214463729692) (lf 98964099989532)) (node (node (lf 64324987412501) (lf 9002749779680795328532) (lf 64324987412501) (lf 64324987412501)) (lf 15906676901) (lf 113262784872526) (lf 8264961087021922041886)) (node (node (lf 8412670170696942895236) (lf 1071947978161750054) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056315) (lf 837768490630152208) (lf 954863182198259756))))))
set_option maxRecDepth 524288 in
private def p14532 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x40207cc33d01f103fe19e80fe84bf0cec12f425d8676097212bc33b04ad096e19d825a889f12d422744878976121a21bc4bb086d128e26384a2894f131c2624465898e1192252c4c90949118e2648462860b1334182446f899a11ba182c4a7060912962548304857f129415f44a389460afa554c0bf01f70cf407d434985ce0ce619c834894bf0d1452f44ab821e12aa528c10d14a11036087840c94770d0c51d4a37822228da08ec10b023907e60f281f883ff07940ff41198216046208dc10b0235045e0858116824f04340934135821e04d21a7c33f069d0d3619f834c86970cfc1a54125821a0492091c10d02450486086812085670a6415942ad85320ab2158c299056108a60f4822883f707940fd4265868209921a8c33f06a1082e0f3820a826f043c09b413b821e04ea09cc10f0271099e1a0826684c70d04131426b868209aa210c343084110961a1842482df04440b74171822205c20b6c11102d905ae088816a820f0d140834103868a040a082c3450209109e1a1842680e7043c0394a4b821e292a146c2f5051904261a2810894c303e41818258896302f406bc2e70672035c2588a6080a302ec0284aa780460122552c47108a92a5619780df038a03c2240c4810976110c0684497892e132421f80d0950b0f745424485867e2a5223ec203046e084c23e84849547130c1fe4a85865e072c2344a67950a034223ac33d017603ea228c47508a124a60318928886b011421a4a5b868a296a152c29705491ede03180f288ff028453644358f6e024423f84c708690856101821481df0cb40774469814a299a0cec45708d20672550c0bb01a92a7e02080d6951b02740784a2f867a077c5174a5d8686297253cc33d03b628ba483c2051519127625a849c887311d421c4903922a240c09589068913133424449f3804601a206cc10f14f1034606c82b701a1274e14b82df014a0f6c19482a68f6f0e3c1748045040609dc10a47b593e6280c0be89d28f67047c0ce4269851209a222fc4bb08bd1ec605080f08f570cbc04f8a930f4f2a0c06a46cd868a032c07381088cbf037c0de809f01e103be03180ee8a4f029419483db14cd021e36687b70f56149c0d087a7037a068c32f80df0f661ed40438a9705de1ec254ec33f14b92a3e19480a1017629b23dbc5270f660cfc3da8a5d08521eda3d9ca8f0f652a66185830d037129d61a28a74952f0cbc17683d715011eb619f87ac94f70c341838a7a898728fc2614471899211c23d7c02300d91eb617b834c8943133425082be8f530fc41f9836e8e730cfc14982f50695123e25d848e8b9b010c06b45278d9a1ea43da8a970e7202fc2938a8f0f660bdc177865f15361ec2293ca8f0f66021e19f86cd0f6a149c1a6835106620ccc14987b10f5e01bc2e687ad07ae018c0f58931010e249a0cdc3ef03352a5e36687b50f522a5c54c87b305ee0bbc32f87b1017a2a6e19480a107ae29b254cc2c7058a1ed42168a8b0f6d2a5e1a28a990f6e2a5c547c42f0f69108e1a28409151e108a54cc4290f692a5e3d9834d06160c3421182d5020506de0b381b6853b0a7418d4a9586660a441a54a93813e072c0784a918086034a4e1c1eb138528c61a28a30951f0b3416a8a3094ab0a6452a445d88ea1172234c4c708d112c62588441898e1102546c3bb04c52a2e1a181030632108a229c33901c20d2425684cd01760754229405185ce0ce4070805101f52a26203840506dd0abe14c8335055d2a1e14c82ae85570a641554a8581e22a0e224843e9467037405d8a6501f5014651980d4809f013c000805095030284533c29714cd05a60b481b894ff0ecc1db836e88a7114c07d4a7d868a29ee065810294db0b8414b8a6c94f30e6409c4a77811203ba53ac0cb146129ce0708401067a02fc0b381d1035e11c4264845501f529c60b3818894df018c02188e888fb132423e4499898e1262536c2a701aa29ae24b84c9087d29a61a1842294cf0a9c24c84c7089603c222dc4b508b51126264844894cb03c4531c453099a111a530c2e70691297e072810287170e341c582d694bb102452dc3f5084529660ca83e2888b12d422242a987020aa2039c39900aa04ea037c06f000601ca52bc38107c5295619882ae8957015c09c447b895611ea529c35906ca0eb20f7c1e3054207ba25ec2f105ad08060f28200897300fc16b447988f212e425e4a5180760492527c3830216064c08c44c1821600cc1c2811c85530aa41f54251821610ec08d835506ae094221dc001000604941af813883fb0794019838503f910c6218843a84a30494005813884970944184824a88ef130423b4a4d821600cc1c2811a94970e8c02e813a949313342294087870207e2042c0850016021a523c60907ba18aa522c6090d1a010c4354a4380ba0c6a520c4bb090122ee19f829905de0b5a134c34104d1196602a80688ca322ec45e82d6881b0e8409c440b881a102c1b7422181ca007210dc2210586086a1cec0770ca10e6e1ce839b06351946328807b0cb128fe2648496947b112426484ae846f088c11b4269840a09a2143c205067e0a1c1324a3b88121092146c33f051a0ccc1a54a39844a091a51bc40907a605ba51ac0d71467114c266843c836f037c0de81ae836b06dc18c81b49463039c081419b82ce066a2aac5550aa60dba517c0bf01f5) (q (ReplayFast.packedGroup 6 0x2d0402a88b882b31d245a8874d118221540af815911be0ef446a474d96a21d2420a88c510aa057c0ac88e7077a23623a4c84111b907661a183450e9a1d243f887e103b205a43f1474d86860d14402875d0e9a05a456c4805868607840ea81db101a05a4402478386860d1441d878f106e1e0a0c7c18f03711d361a183450eba1d240ee874c96a704d409b800316912d461a0834501092d3e02a80d896970d7c09c48e3821e04ec1b3801c80e72d2c471807311b604f44698b4d80562d025a5c1450296236c4698055027600ac5a4c35702352d1e02a8134919f0de4465c02b023522e645c88cb0292233a23ac0e108e92d16013811a90af00ec0904841882a238a41dc343068a20dc3b58841107521561a1833f0fbf1f7c42a842f10ad1f7e215842910a505a6188830f02d11f3601b81248e8f00dc090473d8e7a1d1c0ed87cc8e7b07840ee873c8e8301ec03b87408fb71f6c21587de96870e24092484183a2210241bc343068a20da1dec34106860e7e1cf83890779175e2ed842b0bad2cee1c48a5095b3075c0f0874e94db029453643b9873212aa104c3b90412098a504c27315b108ee16e823a8a5b0fbc1c783fc89bf14b428f84df0ad628242bd44eb89d613a427984ef099e282603c8434802b001c00a806893cb0e7c575499f87f2267a4ecc9d913ca24ec0a0893493cb051c59d49d99292279409f8a08926f24dc0a1814913b124de49f813d126d28360018013015d253e000800d015d01c600b800900e124f65a1893d141a050c4a7493d828a053c49e4b43942e281c0a3894096830dfc08d4a3f85b628fa4d1c27d13452cfe0de84688127018c049461180ce01843084b3d924204f448f4b3b829a275a59cc02b022d2cde0e881cf0ebd28f651e80f2958311245604b35906204cc4324b33873e04da32fc2e70cbd149e16f852695470f6c5514a3986fe046217ec389147103d640480610c2903b607682fd01e90bee217877884b7096c17d833884ff09fc598c425084e0fcc544427f876609fa251c42f10b90bfe17f84a2965f0d74003836b015a0f8c5434b2d839a03ca2a3c111021e06d42a34b2b88b2123c22b833d00f2080c25182ff04b100c61558a87006202b2594c30b061a06ea047c06304f6023a43cc42910f108860628107020a03241104b2783b625c256ac053010521ee215887a84ff0edc3d48ad481af09fc06b4b258d1a2c8e217868a94e7039c082421d858e0b4c10e49d3837e29ca062c0e3018a040a35ac42b0d691cd621487348f4f0314518449d87b6274c05281bd02ce127232fc09f06461e9c32f4b218446096a58fc42f0d592c3e052898a8337066c5878aa8864f028c193470188521c0258ec28b0776098c58dc31508490f4e1e9816c95a307ac0318ad096332ad41a68b17858a0b1c5454b1581ba0bb405d87aa962702ec06e87aa956b0c341858ab514d12bd61998af495470b7c55182a688ff0ca405e847e96230b14534477b88521dea0cdc0bf03352c3e22d846c94db0f744c6423b864a07ac11d419b83a2066a193c32714d9127624e8188961b0b1c1a64b0b87b20f5c4384b09805e0e0c08e48378ec61d863b081e103ae1df23b0c76103b220da3b1c78f03a6077c3b1478f83b6073c0ee878e960f0b9458340d78086035a583c2df05da1ab2582cb0516060b9417682e90d392c1616d82e105ba1a72581c6af05ce22ba06ac0bd01a92c060f582a495ff22bc21488b095fb06e420681b495f7000c09c4af983d62b4257bc28b069d127624e846695eb0a441a74a71837e29c2222c44501a92bce163810295e3037c19781c501e51f860ef81e10fc102de2278472816302dc00280b09567037c5334a778176037417080a106522acc1538495093e29242288a7701f12bbe015806895db0e7c09c4aeb80aa04e2574c1e90635208657488210852207a574c42f0856208a573c07d01f1114e33a842f0ced03fe0f080fe84eb09d42294ae58776098a571c3bb084d2b8616a810895bf076c07fc07701fd2b760ea80fc95b7292453c4abb80f22aec12d4ad980f2023a56bc07901f12b565448a68896301042584a2f81ba28ba569c20b05ad28ce03c8a8084770a8c519823a95a30c9411b8a3305452b3e1828482959b10041824acb888e29242448abf957e03e21e7c3cf07c5257603c895c9593014c0344ac7840a098a078c0dd01e12b1611183049587080c26441ff83fe0df41264a398076049a4e4c28514710e161c28200934727244d1812b132d28fe1538a3f158312bc19c4abf8576096255ec07d02012aa60e880e115512aee18180f8898f0bbc2634ab985ea0a4c1a84ab785a209aa1cdc44107352ad616a81029567034c1534487864e028c1ee82a6889b08e4243844c956300340564aaf881229a2556c25b1557123c22c4a93805201a2262c227076a098a246c01301590e6e22b848d098909861cd826104512a06101825894d702ec06e80f894c312b452480f89467121c24d43eb844a098a1f2c3eb06b20f92483c3f514d1034e53580d2899b0cc4177834a8993088c12b434986460d22263c3310699131619d8a60886b09dc21a4469865211a225dc33d146512d61948a8088a70b9c22944a9865e2a4a21dc289120d07b6087843a81fb0cf407e41e383c607b212cc33b04b10a9e14b82a685470a5c1514101867a) (ReplayFast.packedGroup 6 0x2974305842f0c522c7458c85f70c4a02142e3807d164d04c6079862b0342175430585f7023e18642e387b303b611ac22f85b50c5a28ec1d7816302c201f40988625165218ac2178af70c5116d631585d50bee068430586190b8e1ecc236845b145e16d22cdc1cd074e252223cc4290c5503ce2da84790c5218ac214862d1632171c30984010bd203cc17b859b0bee0a060ea8475154a06c2079c4790c5212142f4861f0c2611e4314862b085218b458c85c701c2070c14080f3088e292455481a10c1511e6217862a85030a0430286130c5611e42e383e507b210a431688d7077617dc312808503aa27b2332c90706161eb2140c2810b8e18663158479885e18a458c84290c590a0630586130c0a066c31541b181be07040d841e38802070c0d841878802071406f81ae830b0eac1b7418383061f4402380410c31060e332869a830308b410781e282ff0bdc1a8417d854207bc23c83de82f7095414041798f8210bc3df41778016000c026417582ee05ec0be818302ea26120bbc17902ee27a40bf89da82ef05dc0c289dc82f325ec4be817912fd05f60bd898302fa262a0bdc187030205ec50946b38d6610a435846b5885e1ad249bc42f085218c2499c00b00060122053c9d9126e053c0a28932812b025405345cd85d6173256ec4950f6d2afe0518497090d27c62448a4901ba2afa42ec00d0026020a39bc42b0e6d1f26217876685fb2c6442d80c102060c6437f81c51066109452d82fd10ba073c3e4811f13ed216e21781a315ba1fdc1f9842f10ca216c25e8831166a2b7c0e789f095bf216c418811f0f8d2b760d1885695830cac0318ac115e100d601a804b0006020a02cc05915c12b663f6842f0fdd0e861d0813a95af002c092438b87162b4a566c3a1026d2b2e04f84ba958b0cec18f8ac48f670fbc3d94ac381be2cfa1d1c3a302712a0e05084ba8577122452482ba856b1164541848f056a0972296c2e90a59235617288d48f6f0b743db4abb80322cba55bc277165511f6137847c90932adc21347d380f201dc42447d18baa010c3e845d98bb2010c3e942af85362ba20fbc3f5055e07dc1638a3315110f9e1ad836907cd295e0ea81d10be50aee03c8abb057609721a0c0e114ad0a761a082090539102e13c831f067212b45248489157d0a761b7840b05392afe1118079157d2a1e1fa8ae295071164524848f095a096a53cc225050a2b921c9c393042d295e03b8adc94ab089421d4a4381420a9a51fc007003202b20feca8705660bc40fe4299853229a20a0c141134d28d6017811694670444086819e8427080c13782128f6702fc0ed87b294530df41bd82aa833b02fc0ed8a79023e067250eca9515062a8250ac0bb146a03e20ffc1ff049103ce196806701e50c960f583251409283e57b83bb05160c24185826305a21082502c26f158527b603e8970879f0f9418a830b079e07dc1bd824693d702ec19349d5855a295c543409b836a06ec1f8809b02d9239e03c8223159603ca226c063089a1e3a192c8e70649261e0f58324887310e424f432585be0c94151422984520c6a4a8c37d03f1251614584cc8453102444081bb074608a211bc273046d08ce50e82331289245613d82231465240e164842090eb0bbc52a484787b221d215cc33d044601e4139884701f20ae42528454888b111423348e7891e126a41dc35b06d20f8a1fbc36306d20fdc41d487587ae21d2472c19b110d199633280450b350e160f0895a806700cc1c248c5832200bc08e4261805e2312029c05300fd026604c816e807b0484091803d0715081e1038260917b22f41a648e186ae0d941f148df806a012246ec35706ca0f8246dc3831195236605d8ad691af0fd42134805867a201246ac2df05d2228a469c399026d23161bf811c91870dec1f048c184f6080c423443580ee10d223ac1d508e922f61628aae91730e0c1f148818686102452181ba836304cc0d848558002000c03f4847844601e407c8aab04b121065078a29027a27b241dc1e705360b5a41bc35706be0e5210fc987142a0a8450d4201843e08641bb82008a170a5c19284a4803b142c286801c900b038456647e3820a041c1868b0c8fc3032c08347b7864a2c02193c3dd064d1e3e19687b68f070bb454f431d863a28fa3b1cb0716051d8605f8ade8e9b1d8420d876281e30c8c07847498182040a013c027022d12f602b8134890f0b84243443b868610ea1f9c0c114610b2e17782ca832f065c584429987e60fc45448a7f0849098614c84bc80b30c6c02c82608ca30bbc19882aa896b07ac1d3895086230c44481812d025e27521dec1e506d20d6c17982ad055602a41f14311922a281409489ea8227044c4ec814b126d0b3e1a1829b03ce030e1fa80c2859b07a40f38ae48187030c16b42cb86620ab2160c2e10969076603d85ba82b305643f480770bcd056603e80790bb9055e02b8aec80e70c44187815900e606ec0d08343068a20dc41d87830f1e0754440407380e60d041a28085118501ce0ac8311061e0b2c16682cf0582055c0dd88db11ba050c039865082d301e4423415782b2236c46e8841077e0ef40ab88e482b305641dc8399077e04dc09c81690016000c02a8b4103b2234c46e88c311ca22f40a483bd02ba048446b43bd877e23941a087e904aa0f1c47041d983b205641cc81390006))) (q (ReplayFast.packedGroup 6 0xb741ee8468861f079404e80a1059615ea16bc313061e0b5a21cc079109505f61eb817c8867011c5334431885e16321fdc06700c2188a1e6c12f0f850e6e1cd866100861ef21cdc041008a19f21c8c8fd082223fa1c5c84f085221421b2cafd02720d940b640a981520ac21b0c2730ba90ca61458350842b028419482e9090208541fc849686a7088c1828adc81df037424d80ee86230bac54842d5894212544c342c180f209dc10180bb056f0e6c2e641878656088c13989f100c616d42418186854b018c2e3425b86661eb211cc063122d084e25c838a8127028402187b70872024a0c3c415047105f606e82c081f703740788a6301f50566552818681ff03e425682b70671035e05e8a9e812b0cbc0e58aca8123035c04a8087103e0244400821301fe1d6405f87b303b611b422d825b02fa040207fc087012a024406b88010426047c29980ff084620240ac86df039e07144fb40ff812a208206bc095104210bc37080870122200c3f7811f064214dc04a85ed01ae114c0d287f901fe072c0ac89a084b701dc2f5425388b62aa20ecc107020a0b5418c8a6882b3048c42b812106c6000411040d385122b1a04ac1d901a6094c2638091010e10a404a87ff103a0fbc2638b190eae03741a3819d0425025657a8ab9098e0f5c043806f02b20254031892b12620dd41f08361072902563fe83ef08fe025433981a50fe905662ef85e502b2178a129cab9098e021c1fd838f07f2203c214881316321d4406e8a8f0ce2069454287f2812b029404a40d395ea076419780911006021c40a84c710362ae440882dd03d6094c0bf8677017a011c05080d30549094e14585ed102e018c022847c83b3024404386e10daa131c36e83d715722bd436c86db02b314b4261898681ff1fe43ad89d301ba202c55783ed033a2b6206bc0bd0962035c13e82791022205452a8816812b0ca4551409181220d1c10980910346068404a86770cda10a433c8a5d1632235c337864f077606fc0ea808502b2259a04ac0910342021c04a80ff0ff217b440b8041128a2afc40d40ff812a024404382ed04a6076407f8a9d07ea109c1dd85e7100e05641ef40ff81760bb40438391008201dc3c18a15087a037452480ff0dc5094e58c825314f62bda129c429103107663aa8429150e1d7204ac091034606841a98253012a01f40ec425385da094c0438b19019629d426387e314be29ec1a787390106013c1e4800100760f0c08b831107621fec40686e3108e2b0c40e409584a6068c0d08087010a02541e689070616096c3a585bb0e9e01040df8739009e23b212dc08704b6178439c81d5009e178c20bc04711dd096e176804108b2096c36b43df8082096a1e6c2ed010e0e4402084290eba096c40640958342297404a84290eb90e4621485ee812b131c1c280bb01290d4e12985ed00f60d4c52e882314ea02141c2875a86a7202c1a9882303ae06843fc880b037e26d21a9cb19010a1d6c0ea895a8123068c0d080871042297446b83af06a610bc33b85ed07761fbc048881686a71fdc33a88090bd606fc02086df065e027c559425b81c22852048c2e7008209e403d8091086610dc24484b304b5084614884cc83df0ca45414191865a16d20bec0dd0dbd050618f8338812b207419387fa8043008420b814502820e942f48a4d136d00861d281410bd2051c0158417028a0dc408b88cf11b605cc4dd89bf032225d4010818d13660f3404a820d07f205f204ac3f9079a0084150837103de0f7c10884bf11f210c404a80cf009d07be010837103de05f423d8353096e0e420c8c02b0321105e0a083a5131e105c0a341ef804207ba017c02f0323064408b441791b626c420b89a68c0b002c0344147828e248c4908145125917a64c7899b028a26420fec1fd0283052c0a041fd935e04f44de4193832604fe09f898f0292269a09fc143027e26420c9c1470bd207f40c989b083fb17a40fe8147134e00cc4d5837f118a25cc07582a10c0a1c7a2f4c14703fa00cc0a181930bd226da0c9c193147117a60a381fd04c2050c4ba81430bd226fa2ccc59900ca019c2c845998b320184321460580ca03ca0fec1fd028e0e0c1d6819311c107f60fe85f78bee0184032872283fb181443a81fd00c2019421787208c0b051c130c19104c107f60fe830b0c09051e0a389af028626f20a3c14f028e269a302c875126e293458882b08bef188403385b68bd30a84079806100ca1c7a12ec20304ee0972152c0a10549125e24b8a428bbb2c6c42445d580c627c42198a0885070ccc1418248846f0cb403182368b8f0ba41eb8af88b6b0374031827311cd126e4f8844688f30d045318af088d70184596445981ba01e450a42ff8c6610ac317425f88b2123c22b833d040601f417f825e88bf0744174807901c22adc08040c38686030a1daca4707ae03ca109c7ed15ea1fbc26387eb0fce2ae43f281eb076a19ac17084290fe20f5c4c3849509361224520845f0616084c1a882c508420ebc1dd8a050fd1084e145821288bf131c3f587e715721f940f583b50cd60b8457b82138fd217740218212876b1fbc17b834d05ee0cc43f583d705be1b4c24287e702fe2ae4136828b0fca1fa456885dc82c729745668b33084105861a183f505ae0c4c5344131876a2b1a079c1310c0a18ac07984790c5a0f641f28aaf05a2) (q (ReplayFast.packedGroup 6 0x8d60f28009003602b441d82b0842b0f5c2b541bd885e01aa0d4c06b035210bc29041a98352147c0d5c1e50ca20b2c1b4835b14b106a60ff804b0a2e01ac059851b035206ac1eb832483530ebc51d81a90a4906ae55c851883530ec428940fd81ba03f207fc2e3140a122415c408181760374573406b810213e407f8009002e07fc10c857700d6116207fc0170022020c07f4127839a246207fc04b0aca03fc29186cd0aba162c288808109f202cc2718279064612c4298411d876207744b740ff89c6020427c858b016609e403c80bb0a22037453083488103012c2b280b30352020429184e30a22162c07f83af1476049a07fc32301ba09e403c82b5057603fa040c0b30352148c00880170102096c28884e30012005c08e85768353012c1f98564824f10ac2c7411d80d608e2025c04b0a2202cc08e812709f2138c0d484c70b1506a613c830f0a71049e08e804b0a22071406f84010166002400b801102e60a6c2c585770a82138c03580830f1e018c03d88b5158a111a08ec04b0a22071419780df035202cc004836706d2006c0f3836306b600442c383e1037a162c16d842b0b1e06ac10a82350a46030458b816102e215740938541039e0694298811d0aaa047c3da4235867212b45248aa9034615720d5c5870a2213e40d58449095e0d2410ac27909c506f614b832f01be100419d81bd09f2028457a8ab90aee0d4c2b741bd8f5a0bdc1998307157205fc2bb85230ade09b4111823483570c8c3d8414186560a8a06dc44f1529030e1eb85848097030c10a842f0a1e002400b80db0aea01a427080df09ee079400481e90022071454b8585066a0924147804b0ada14d4021810780c223a206dc42f042a138428780b304e60cb411180df038a11341d385348187036c10a842f018615d427080b3002e0044040852100f214841b4835b08220a6c2c283e107ae25c206dc0c1002e004404181068187085405980c305f2036c07081ab05ca10b4205814109ca12b416784028357143c270832d0b6a06f40d2855081b708541568009002e08ac035821506d20d6c06d850f0a42018c3a4830d077a0f842c283d71261036e0048017045601ac05982230676006c00882e5063e050425684af089206ac27e84010e920c3406d850b077a00720d5c0df00c61e3c45b83050356249212cc3af11ad030e1158215052a02cc0f280170022030c12c80f701020f7c27084d904e2270a12cc215018602cc19f822b055a09cc14f822303520cec1b38369066e0a94200840f068a030415780db0a16122c0838215016601d412c8203085e15b219fc0b3055a09cc00b8011054a020c0ec42ad885e1382061c22b042a0a54059833f055a02cc00b801101ee02041ef84d109c20c8c1728271085a0ce427284ad0186100e5248aa909a90f7e139895c855b02cc10a82ac867f002400b822b00d6161428680f304e224a2156c2ad077a0bcc18384d30a32148413982e9158213f2183c30d060e2ad41ef42ad91aa161428680f304e22b0210ac0b30012005c10a84c715ea2ae40358403067e143407980df0802071415643df94fa0f7a19fc17f04da0bdc19f80b3034610c41528b1907bd10c60598223002e004407b8081086208d42824431844608e411a84d8854b13f426982a50a31100e26385730a0e068c2ab849d034a152a11bc4290af1085621880b3067608640ff821509ce13a427884ef099e037c1968b19044613ec263840309ea0a5c0f58236842b086400481ff002e01ac059821508b30024008804b03ca006c00b84c7015e1164282801d09a207ac02188fa88b311640798a6f0ad511660f280a112ee246c0f5806309b10856283856909b6010c13b84c7042a15ca1b0c50d01e615ac02183608863038407b81a9016600241b3801b002e2bd455c84c7015e10c409d84df09d602ec22c80a10a0a141c46084d088b3246c0c9809088632bd4038441183aa14fa1fbc429086108660f2800903ce004417a829304310f7e06083f685370cd41de40c38536079c17980c28433012410c43db85da0f7a0cbc2cb032e194211bcacf046d07fe00481e9002e0ccc242828d05220bbc03481fe861f037c191834900c2070451e42dd81c2236215cc4ad0281044e04880a78226029a11cc07904710a8e05d82b8846b0cac14b81eb05ba20142418495046a104415142ad867608ac111832d0f1e018c0358447116e0c120a0c271028106b617982ac816715fc0d685090afe002400d845909e60c3c059854d107602b41ec81cb131502ce059857f08b6156454e83da88b7079422d82cb032a194222dc45909e602f42bf8a9b0af511660d2817306d20d6c1f0857f0af60f5c004801b0a9a02d40e58b0e82e70cc41de40b38afe158405985590a120cbc0e281730a3a0744217857d08b61164279445b861e12ea22cc57f0a1210bc2be800906d2005c1ad84c70f5a15ec1f0833307ae15c426e806b00c624c20b9c57f085e10a40b9857c87cf018449140a985e602a21edc4290b0105ce58c8580816702cc0d0854c816702cc2bd8173107615fc0f28651035b10bc2be40b380360da40b9816f0ac215fc1b18011053e0f6c1f380b30ab2059c295812713ea047c29e40b38ac2006c1b4817302de0a7c1f3857f07b600241b38017034613cc05980a3130a26340d6813b130107f60fe85e888a7) (ReplayFast.packedGroup 6 0xb6c542405f80061232028c05f006203bc20480c5019e03e458a832f0396027c06883150c2a01441dd80d30bba235c213888d00ea21f4168804301aa29e42218893086e023a028c0c5065e072c04f80cf01f22c5406884090f16014443e80d5087e112407a80ec80a3014446b40d185da10241858b190e72283c2e187850f0e010c19d82770406299c0688301060610f412484890efa096412b40c583960cbc204830b018a03c434b81090e72283c06e85970d1e1a4c2da84530d22084434a40f188120c643a4830b0f5a1e2c0d1887d07de037441e819d0f9d0316204830b0d321eb444f405f806203bc0e5840508120c2c02f80c5085e050434c80dd055a027441f80f10346111c56d887e818b03bc01882e7085e101420480c502d62c4c05e878c818b0b9c21780cf08120c64589878d018a069a03fc1e7009601fc1dd826a8283102418c86990e921e3202fc0ef00620ffc21781cb065e102418a830b02820f7405282db054e0c7424f849904da114426580ed0832017c1d28231049a22520a0c409113903be204830b10ce03bc34287ad030103be20488670062050443180ef030310bc43240ef880a10241858b19099a283c15a876f04da0a442ff8861013a03bc42f41418812219c01883d7085e219458c876f14ee17fa084c6971632195207cc409062a1a6444f809f16321e3406e80bb0952111c2258a49088203e403a861700f20c4444c8287111d00c6204810900621c54204842f0e2d00c60188109056e1bf2018c1410212274c0188709085e1c1a018c1a30061050618c80310e920424364842f0d9500c601881090c9210bc325410980620c2c3d6864b0062102418587ad0c7e18ec58c8635033618f446b83af0e72283c31c85910c8219141ce825d092211741a04101839e2842018c10100621bf41858b190d761ce450786f70df20b042d44101819e040405e81a6820300c420481090e661b2438a80bb03361c1c204871501c2235c37783bb03aa1ca403e810108aa11c40f186de8213102408481410e2627ac35f414182120f9406780b1037e05041ec818105561b1a0c0c30b01760c9c0798739141e1c6c16087268283042439786cb090e125452484750de1042620483ff099a042438b86cb0b6e03841488a0f0e4605043954109899a09b41858405056a027420483d902121afc2d182910e72283c36186c10d8a010c10180d1087a10fc2448463099229c41d788d70d7904261858405056a02741768aa1087a122452480bb099a102408480f901c216b4204830b05221ce4507870f0e1a245438841098616101415a809d05da2a8421e8a490812042423a85a705ba283c37541098b5a01e45078710806300c415b40c587ea08d446b4031885e00c205ec8d7077601461fa8319019608d405e8108806300c41fa831900a2032c08488d7077608d405ec85d146d014601884090e2e0604202830b0d96014404e89d505e21c7419088d707761cac13a86f080a301440ea86f08063102438b818105ce101418c830b0e1202f44e986cb00620f5408182c713aa02742228a708063033c18c830b0206031416380308303060415bc42f0dfd06061f280cf016210bc20487170e5e06040df82ab8146262a154c37706ea0aaa129c1d104a606da11ac0cb033e2cec08441f3883e101418a830b0686275411a8a29012e0aa4127409786aa0c4c18580310556003404b81f315a508d61858abb046a107c20283e3151200c41c3809705ad0136002804c85370a6c4fe42b585de2752157c42f0e590ab617989d4854b0c2c1a6429f8132067a129c25308e50a6e09789d081cb07ec07281f8852f1f0c0ef873a852b0c4c481427d839a02420bdc08d045a05ea03fc011002e01fa0c0c3dd0e5d05ee0c0820f08ee124c0bd42399296279c0a68a26844f089c29f842f0a81089e0258a0f0a8610a42a0422184fa2b0206ac2ed01a9058e1fa816283030dc40c04131844e04c202ec05d07450856166804a83ef29441af84aa837b07940fb40e981d222020d4c0dd08d5065601b8b4282e70c345794105821e000c00b8057044103961ab8003027502ce25e813501ca0412054c2b1066d01ae2178888809702cc0d480a901ba012c03583f7155e0fb452e842f0ab614fc0ce852e81670da41ad80b307c607940b983e081672ae40f28651035202a4025806b01660da400d8195034606f42148589117a06940b68a98837b01ac0d480a9016606540f281bd05be03741eb8a85138e07ac0d2825b0a9506f616f80dd150a06942a4419583ca1944004801b015e06542778215052a15aa0cac1e50ca206540de81ff047106f60de81ff00120794328801b015e13c414ac0a112f106f60f2865103fe15ca0cac1e50ca206f40ca81e503d6271a0dec3d7032b0d8427a4173832a0b2a054c2950a0e02cc0b9850504de080c0d4806b037a143c05484e70176134403c82b682e706f455c850e8153141c004801b002e00440b980a9003a068c28083ef017e0a5c55c8504852f0b7c14b833b04060b52054c1e507aa0f641eb84ff0152143214ac06b03fe10bc287404b80d6012c14a842f0ac50a560d4804b0166135c28181ff030e157a0d4c295009601ac0d481bd0ac62c642148566852b06a407380170022020c0824279878e0d42138c749061a1eb2124c3ef017a128211cc3d70ae5)))) (q (q (ReplayFast.packedGroup 6 0xc2c2028a89019a27241bb83ca806b22bc21488b10d5a226c45680f50f3e07640e2820d01e600d402188f881eb0b0407940878b060a3c21488b1155e021c16282d103e20e4a05dc42911620eec51d408181760bac5578a3b07da0ebc426825f010103c60ce87d881df1e8c21487a081b7035405bc0db016d03b6217884e81b7031c067c3f514d2068401240b7819e01ac21780f301be0c8c42781cf080202440d880b708d50356217872e819b0ea40c240a5814a10bc066888881a710bc3d040cf817a033c068ca5d018f10ac06340cf819e10ac05e8423018d033e21580c7017a029421788890f4203360ed884e818f10bc45940bd885e227205cc0b9114e10bc45440598812016205cc0b90f2a2c6405e40b9915202e435187ad06160bdc1a8842911562ae4145890701e62284452888510860ba405f876107de2ada05cc0f30172229450780bd915610a445440b9817601e438f8a6b08ae110445487830fad01660738345155e016451d40b583ce07a4131804a815b098c0ab805d04c9029e009800500d102960488409014a2704053810b06fe02b41cc8299002e04e2056c0a7014a27044d48b4d124a050c4da40a79326029c4d4813d1369029e4c980a513822d3c49281491369029601080a51326053449289e51475029601089b5029e2494015c02b00aa2d2409c409f80861cfa04ec4c7016902660da83d30375025e21587c2812b1cf414b87ba810f102414c40598592016202bc057010501fe217883280eb1d8c58382db05c21ac2014cb3700521db202fc4c707c900c60b38100804b009405e803080a32b240008ad4804b0094018c0a5034d00a60e881d510490096052803100a20714202830b07ea0094088835d021628fc51982c715760f8c0ba84ed0aa614540be854e804b235c0528051006210142038409061601d416380c702de00944ea83e5077e0f0c09b834b005205d406d81fd0e9500a603a82c70616235c1e1834b0812101c09b8405004a27541f283bf07820b4c052803100a2037c2608117004e085c015802901b6051c3a54029960a0e445428182804b235c0528405062a01fc53f83f500ea0b1c05883bb018e02b401481f306160aa40128343012e0e0410e88b9080e102402f813b1452027406680b9076e0ebc09284c7012a0f0c05387590ea6021c4d185ba812b02940188051038a037c197809503aa02640788b150cbe214a04cc7b90cf610cc4144095814a00c402881c5065e12ec07780fb0d1501d646b83b707ea0294202840900ea02640cf812500022ac203ac34306160c4c204840507ea235c1dd809f019e01d407680d300a202540ea88d7076e0eec067807501aa0b640528031162603c204ac34306160c4c204840507ea235c1dd809f019e01d407680d3075e00c404a80d101de0f0c1e740ef8062025405280ef012a10bc35486810d3a1a9403e826f16422aac07e40d18616235c1dd83b7075e029415981bd01a20f64077c6b10d3e1aac07f86a681a300c4068805081db235c1db83bb013e033c03a80d505b20294018805101be0f94589804f150a19fc0c186af03aa0f64488407591ae0edc1fa80a50062014406f840508120c2c1a1873901da02c41f280ef162a02540ea885300ea213a077c0ef14da0754078c683085e1a02077cb1f0d5d033e46b83b707ea02940288031080a10241858343019e1ce406d80ed840e0bc44ea8099024a067a06dc1c5164a036c419887303aa07ba06dc1c501be2a5c2178870819f235c1dd83b7014a014401880cf01aa0b6406d86630d1a19ec3438689086a165206dca1d014221cc079882f0f8a01dc1ed40d587ea0c4c1a181610426082c0cf800d146d033e1fa832f080a1024189830b0686034c06788770d1a20cc437827510d5033e59183f5019e0594217883103aa056423a40cf833e29443e6842f106221b443487c703aa01f420b409f91ae0eec1d780a5006201440e280df065e1014185809f0ca61d7c3b9877905f61ddc39c85bf0ee201ec54b825d0eea122c15a84491519027e052803100a2071406f80cf11ae0eec1db83f5080a1024189830b068610bc293809f0cba196c39c80d385de0ad4109829e813f149c1ec832f013e0bb42548a670f56112c15e8465094e0ff40c58189025e05940cf81250e8a1d0c01f88ba819f102420380510062071446b83bb0ed21e6c04285c90eb604dc03d813312c902960d180d3014a0c643a4803100a2071406f832f07fe03540678167085e1da40e781af08e6113c2e4846b0eb5033e06a83190e92033a06ac1c501be0cbc20283ff0616094c217807511120ab404e883901aa1832069c03100a20c643a480a503460bec06f84a303a22aa4217845508e220cc0f187f8814b029418587ad06321d243bb803100a20714197883101a6027430380d581be29941a040d386161014156830b0f5a029418c874900a21ddc41881d507ca21dc585803101a3071450d40a586161eb418c874900a200c420280d3013a029415681a301a1034e028803101a60c2c3d683190e921e9406a81a30efd03561ec830b0f5a0c643a483ff14e2118423781b7039e1f22069c05113a6068c18587ad006201440e2888b07b203540c5830b0f5a034c3e540d581b6119a069c30b0f5a045440040d1915e23943cf40cf885e1e02062c42f0c11023e14d890480eb) (q (ReplayFast.packedGroup 6 0x4fc491405b8162016a044c00b078a04b201fc0bf11f100de01b80df154d008604488f88017008407b800b07122b5c576400b804203dc005816300ba07b404881f704a2196407e8125007e03c207ec02101ee024412881ed0cb207dc005816300ba0e34078c26b0241037e0d18746817f256404689b8815300043024089924602244ac408f8fb610bc21487dc80b700d401840218122016c1e1808f02820082047c05b0786024404780ed0fbe03bc03089391282056c4a54097812203b43ef80ef00c2045202dc097149a042c047824b017e0d0c10a827f06ae0e0c1bc83cb077603f45a980ff02721024557805b031e0b1416480a901bd02fe0478097149a04041258091017e03c207fc119022e0d5c57d40fd811e04aa05fc3e701d9025e048806b011f03dc02a89e500de2bbc0348023017e0f2c047828502462d1c02885d7012e29cc0a840bf81ee01540378069004600b40008a9313ca0f240918aeb00ba0d5c1af8247066a00c407e8057017e0e5204bc0970f7d03f607687df11ba03fc098810901fa0a844c4414d83fa0242097c19511ae1d1a095c1470121048e4f28a3b025d0486089839f047204ac09187df02be0482095c03b00ad042651089f902ba25a206ec39b01ba164a045c109029a022c4b5812b12c1053649a812b128d04b64c889a1025626ea08ac94b1272054c49d41018202289408a8948811f04b4047412392da24640a689608243277c50b814d1281002e090812300162d2a0a0ca3b159a1092096c141025604b448041518e8225620a0c9e3121a04a44fe413b828204ec4ff8151141505065038a1902a627da01ec2950686235c21382c5007904ee0ad815513dd04c651580fd140104be1d08424822b08bc50f41099272022c4b14101846608c4116894281ff27ec482808d12c503f60ad815d12cd035e06b86b681f716e407cc4290b6d03de010809081eb1ae403c85a681e31c84215872481df03bc39b873281df10bc39a40ed926e0bfa071c37f168903862d781eb01e5037e2048228813f027c32b80450c9903762fa80470b9d036e03b839a813f010404f40d78b4a18dc36882c10d9d035603c85b300fa169a03cc07700f21baa069c0650e49034648d8927054224c2010c021137901d603a8a4a80d726f40358990818f0e9c11d40c180ee10e2021c043008a19a200fc01f02f502fe1448130817b0edc1d983bb00960dba05dc32f035102de2608196814b1f4c3b4807b0f35024e0fa82b0810309ec049406b829a248a031ca2313c204ac4fd40598272000c08d403592ea26dc15089be8063016439782af006a016401882710d8d00c603180f300b20cf407b80350e5e10bc214872d0e622ae40d28a0f153a2abc018871b0df60f9439380850e0a0fb424782e907b201e410188c7017e0afa018c0f300b200d401880b9157205fc06d871a80c7016438980f300b21cbc0318705017e0fbc21784290e5a1cc455c8a0f0e36117c393406380b21cbc01a842f08521cb4332873080b301ac01a805907e6034c031406b80b2018c06880a5018d018e01a806b02fe0a2c040803500b20fcc0778031017203cc031803500b20fcc042838b00ee01bc48b408180b20f0c51d406b806a0164040888707e61e7c0d288af07ca2c2c57f8aaf0686213416282c903b600f43ec811f14050166035803500b22274138842f113501ae05b803500b201ac06340b7806a01640358749061a1eb457f406b81821d240d180e3151607641f88171016e06940e282fd00d6059c08080ec816f1d2407181a301822a2c1f8817103b22c64443884d038a0694080816705f9016601a8031017201643c480bd113605fc14580f3030e225a02cc059017600d40bf80f3051609b455c803101720214031832d038a100405b84790f221e5c19d822300f62a0424588bf094902ee07980310172018c05d80d3085e00c405c806308f2213a05dc79f08f2213205bc7650322211201ac0b7006a035458c80ba81ab02dc36380d50e2603cc37680d70175036e48a828b0e4d035e03b8035016e00c405c8a9d1476283c38283af0e4e1d8411182731559035605b86c701c2100401880b90656191c01a80f305461c9c50780bb8e6210a439740b7806a00c405c8ab901e6018c0378183009e23a2043c30b1621016606e80df0f1100d601a80d50e5900d605b8031066e00d4043805915fd021e3cf80dd010e221c45783ef01e22132043c0350103297457f4075862a0c5c0dc4025804a241a01ac075006202e401a80bd085e1cbc11080f2806b00c405c872d0d5a22bc21488b1006a21c40128b150f3e296c0d340359136071406f86ad00ea068444380f30f1e112c22080d70fb100c606d803504b61cb401883f30f3e037445785850176021c45688a311aa10a44588a5d155e28ec44383ed075e213405f825f03b62af2018c03504b600d406d872d113622bc0e284291162068c44380810f3e03043a481d91516038c0d2885b109a0fc40b880308103036c01a81a3110e066c0d28870806b2bd406d80350e5a1ab445785850176021c45688a3085222c421180810f3d00d606d86ad006a228c06d872d051e22bc2c28583085222c452a80f50f3e076413f83ab03e2014412540f5909a226c2008281012100d606d872d115e16142c18429116200d411283bb14f20a1410482d10842) (ReplayFast.packedGroup 6 0x5cc1944021801a006c57a809100de09c400e80210fc62c64263803100520b1c06580c906a209e404183c9004a24f45068033004d00a6006801b15ea02440378271003a00843f18b19098e00c455c8a5f0206020c1868001129e0d3c0fd83c9078e009449e81170342009e07a806100e2105404b402196522c34518401d810200e2006c01d05ee1eb40d181a5061a005c1948af5012201bc55c82790042009c0bb800d004a031c09a4021810a0724010401d95ea02440378ab9009e00a4040828b141e2bdc194830906160c3416184c504ca098c0dd8855077e0f04012893d022e068400e40299572013c57a809100de0214014804500ae041c03c4057810a131c018801b07ae23c2022c06f0082036c2cc89168053021402780d700c223a406d8916803b0254078874d005201141c7801c8053224444181d10f25006e2638af5149e024400d807f001d009603781128037294c4614017802e2bd4048806f00360224007801704e21eb457a8091004a01bc00d800501fe2a64014893c80731f8c0598a310072015a00dc017004a09e417b81a6802f006c04c81b500ca0f44557801680cb006c04c81b5004a05b40488005014e02fa002c1170232001407b402980ca00a43b781db10b1026604c80b5002d026604880ff001e0efc1cc81371476005a044c025034d007e00f899a80ef23dc09e88f48037006c04840258122009408a809d01962bd453a806f0fc229ec0598a5f15ee0d3c04183c70002045c08940258346026c04c806500ee028401280fd15ea01bc044873905260bd419880a5010a215410288df0401029604c809100c2049a044c0990122018457a806f011213341458085024d022604883e5006202c404440a18122045404ec0ab0df9026e3bc80250ef50266048809915ea131c30185a900de03cc55c80670c0207ac1d381cd129225444a14099818a181a032c5f101220274032807f95ea01ba032c6e500fe209c0e080a110560194491407f80fe20c404c809b153a0402050c07f15ea20c204ec07f1061026603f8831013a026425e87e28133026404ec07f10621d7c3728af5010220ac0c3882c813702643af88250dca02ec2238a49145e20d45578409013502660738a750f4e031c082809880fb029431385c900fa17ea031c3ab00c5022602781cd0112028434685950cc61a1c1eb8045121d0226479898b07ae2912040c28b00ba02b41618328809708941d5804a803f26744ca895711ea007c4cb407192aa0fe44a9404981220fec0698124807b012401e406d806a03440a189ab12e60a844d8406b8d6a1aca004c0090199018e004827e8097002414e403f80121ea200ec913121a053c0a288eb15d6242a00dc00b039a042200cc92f12420554492401781c60472007c12100d5001e1b5810b0032001c1ae8111001e005c263809d07d205d200bc091001e00460e4800a801f151c048853b021e042c003810d001e070c09989ef13ae14a408f81290a8a00fc4844009809600241b3836900360db40f3801706b60044036842f003a0fdc0488a79017a13840388575075a28ec03283a70ac6238c031406d8122012c004836706d2006c1b681e7002e0d6c008801d0b1610ac2c78a79017a138c0388577075a28ec03283a711c61594031c93f0266089a00ec1ab011201b40ff806300960a2c0bf8219003a00c41eb84e30ade020427c4089811201b40258009002e283c06180690259030e11b8576811301b41b4835b07c2012c00481e906ce079c115828b01220eb405683a702362102031c0630aed0076004801b002e004428883d7003901b604880890122012c0f2800903d20d9c0f3801706b610bc21585870b1e10ec53c84e30ade01b42bb83ad00ca12d2044c04b03d2079c2c5858501860fdc21d8a79042a13842b6857504da0222096c04b03ca07a414141218242052c0a4892c8243247c0a7899a822b02e41a38114821307240e186f4817f04fc59e80be807700ec2ed40f58242042438140db81b6027a03cc0f500f201ec362412b80ee05a2078c0f1025504962dc80b90c6103c609285bd03ba03c2095c60f0b96076c2fe412583be03c2091c71708521c62090c1090dce075c385411d90f221da08ac0cf01dd042608481cf03ba1c62084c6e903a61bca06ac5a30b56169c2dc85b301aa0472026c3b50099040641a8429106503f638086fe81ef0d640b640f18be607842e040eb8b4210a42cf404d92f226fc0758930801b003402640e3885e21ea063c365013102e61a3827d001502ae0e6800a812702ac1788092816b01540914087810e0d3a045cb330281022603280c680c70f5c05c404980920104022869e8093186c023859e807b1764333403b80861f5201bc5d104d2174a005c0370016018c01d83bf078e294442b835506be0e341d683eb010a020c0658a5e806f00f4031800b01c6065409787df01da024401b8b4f01de018448c894102be252a01bc03701e100fe0d18048807b002c0318089007a03b41e3803e81130efc005406380160efc031800b01120e6451d813680c7002c044806300b30dfc1cc805880c7022400583b9078e02d41cc808f01da018c575808a81bf01543d740b5878a002a04bc91d12860a844a64089801602241e380b506fe042c598800b01122d3404b40898112037a078c0bf0121037e09d8178817f))) (q (q (ReplayFast.packedGroup 5 0x16048800b003e0454002801101fe06d200fc1c9039a1bf200bc067002d004601d800a801b0034037825b051a00f2000c00f03fa015400883c913ca2bac02e8837158e00a432c8001005a008c0f68083003e002a008c1fd00aa279405a8b47081a0f2c03f8a9300ca06cc0088073034a00cc11f80df004d00ce02e80610635004603f8011002d009e021808f01da0104035401f8086007c0194021926627ca004c0170122072400484c707ca00840018333069e08f412d84c700b50086048800f004e017c0378021051a096c027839100da10a4012402780060904199834e801304640048383016e2bd400680170122130451a8b39006217dc0e480968013009c1ac8355000e0024001403b812207340e18717024600842178714806f28ec5348397007d009601d80370c3a0104350401f803e052c4e689a5138a00944af404391ea23e40a588fc806f00ec021804700990096046820f04aa04a401b402180420f0c012407195ea000a036c03d072101362cf842f001a167200cc41b012203e4076800d15ea000c03785f70b361882009c5a7017217e2001c00300320e641d6837b06e60dfc03783bf07720f1c02e80d904ce04140488013012200e4026800b0292267a026c3f91261004e2fb8070800700641cc8091075a0df41bd806f001a131c01883c701b205fc00180130bee02bc068401980de0244036837f023628e45268261149e0064049804c803301b451c81a506fe2d141df806f0122064c474801901b901b6036809080e301f448b406d80de02fa033c00b038e03ba032c19902ea005a030c8d11192052c466405782561d9c03d8798809b01b40184045935a26e409e8996807326644958149137500ce4cb89cb029626e2014c28d00dd009604383508043109c21282c505490076060879d00f61daa00dc141011629a457682c901d10036006802100660efc51d80fb098e00cc13c82f7012200841e3834f1652036450683bf14762bd455c802500360074006803100720684078802880732bd403784c7009900ce57a809100de051c57a84c715720094010801b01220074006803101020214013802f01fe06840c68a99069e22f41e180f101aa00a60e6821e804f2bd4048806f001d009652681f912a207ec1ab8afb004900862638ab915ea0084526895101ca0092010caf5012201bc00e800d098e00c400d8ab9004e00840d080cf0346005c05883b501d6028c0e3898a804f169c2d885ad0b46075407083d7145900861eb81cd14362534308806714ae171200ecaf5012201bc00e8021058e09e40a3402195ea0244037801d02060c341a783c7028d0036006802115ee) (ReplayFast.packedGroup 3 0x9041218015078a007c0068017000f06940034017817e02a402980450042086c03b802501ba00640468385013d003600a8241048a0ea40738a7300960142004c0050299001e0038063002d0016004800d0036004400281b4803702440388146801300340488a4d00b200240cb802f149e00c40688035029e104c4e74009801a0044002805900120244526802f149e2a6400d82b30062034402484290bed00260068a4d004600140c68008804701d4127833315320042006c02b16720694465838316722d340c681b500220034037828d009e0e4200ec0570856007200dca99036a102400d4005831a001200fc409006d)) (q (ReplayFast.packedGroup 2 0x4a007c149125e23a448b8925083a057c1e64007800e00360078001802200340048005012201545a789e500de2a4c03489f3027228ec016800111ba0cd40d68026802301fc038800f800a003c048400d8012001404888d3168e003a003c00315ea001c04840098012000c57a800b00220eac0028091017e) (ReplayFast.packedGroup 1 0x48091001a036408283b900060004008805d021e001400583c7077e0f1403182670072001c499800f1326255c4ce801d02be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14532 : (runProg 6 (evenMask 217) (s14532,get4 s14532 0) p14532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [40] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h88 h92 h95 h96 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u96 (R u88 Z1236 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1242 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1245 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1247 88) 96) 120)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u96 (R u92 (R u88 Z1662 88) 92) 96)
  have u80 := (R u96 (R u92 (R u88 Z1668 88) 92) 96)
  have u128 := (R u96 (R u92 (R u88 Z1669 88) 92) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s14532 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5449 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1782,(R Z7537 u94 94),Z1782,Z1782⟩,(R u62 (R u45 Z3115 45) 62),(R Z4829 u72 72)⟩,⟨⟨(R Z348 u72 72),Z5662,(R Z348 u72 72),(R Z348 u72 72)⟩,(R Z2072 u56 56),Z3656,(R Z4974 u87 87)⟩,⟨⟨Z750,(R Z6784 u94 94),Z750,Z750⟩,(R u45 Z2308 45),(R Z4144 u78 78),(R Z5126 u78 78)⟩,⟨⟨Z1324,Z7225,Z1324,Z1324⟩,(R u113 Z2556 113),Z4672,(R Z5255 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5502 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1889,(R Z7779 u94 94),Z1889,Z1889⟩,(R Z3258 u128 128),(R (R Z4880 u72 72) u124 124)⟩,⟨⟨Z472,Z5790,Z472,Z472⟩,Z2175,Z3716,Z5028⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z6919 u16 16) u80 80),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R u62 (R u45 Z2332 45) 62),Z4236,(R Z5167 u78 78)⟩,⟨⟨(R u96 (R u92 Z1440 92) 96),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,(R u113 Z2725 113),(R Z4750 u72 72),(R Z5300 u124 124)⟩⟩,⟨⟨⟨Z158,(R Z5541 u87 87),Z158,Z158⟩,Z1985,Z3434,(R Z4912 u78 78)⟩,⟨⟨(R u107 Z545 107),(R Z6136 u94 94),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u107 Z2227 107),Z3854,(R Z5064 u78 78)⟩,⟨⟨Z1102,(R (R Z7001 u94 94) u95 95),Z1102,Z1102⟩,(R u109 (R u107 Z2419 107) 109),(R (R Z4412 u87 87) u124 124),(R Z5201 u84 84)⟩,⟨⟨Z1527,(R (R (R Z7373 u16 16) u80 80) u95 95),Z1527,Z1527⟩,(R u120 (R u88 Z2873 88) 120),(R Z4772 u72 72),(R (R (R Z5337 u84 84) u87 87) u124 124)⟩⟩,⟨⟨⟨Z261,Z5601,Z261,Z261⟩,Z2038,Z3563,(R (R Z4938 u84 84) u87 87)⟩,⟨⟨(R u45 Z634 45),(R Z6608 u95 95),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u43 Z2246 43),(R Z4032 u72 72),(R (R (R Z5099 u78 78) u86 86) u124 124)⟩,⟨⟨(R Z1170 u24 24),(R Z7073 u94 94),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u113 Z2512 113),Z4528,(R Z5223 u87 87)⟩,⟨⟨Z1592,(R Z7455 u94 94),Z1592,Z1592⟩,(R (R Z2993 u124 124) u126 126),(R (R Z4802 u72 72) u86 86),(R (R Z5419 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5459 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u107 Z1827 107),(R Z7601 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u109 Z3147 109),(R (R Z4835 u72 72) u124 124)⟩,⟨⟨Z354,(R Z5695 u124 124),Z354,Z354⟩,(R u120 Z2081 120),Z3680,Z4984⟩,⟨⟨(R Z776 u95 95),(R Z6809 u94 94),(R Z776 u95 95),(R Z776 u95 95)⟩,(R u109 Z2315 109),(R Z4164 u78 78),(R (R Z5135 u78 78) u124 124)⟩,⟨⟨(R Z1330 u28 28),(R Z7262 u94 94),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u113 Z2614 113),Z4692,Z5262⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5512 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1939,(R Z7792 u94 94),Z1939,Z1939⟩,(R u64 (R u62 Z3265 62) 64),(R Z4889 u72 72)⟩,⟨⟨Z501,(R Z5825 u124 124),Z501,Z501⟩,Z2201,Z3735,Z5037⟩,⟨⟨Z992,(R (R Z6926 u16 16) u80 80),Z992,Z992⟩,(R u45 Z2336 45),(R Z4262 u84 84),(R Z5173 u78 78)⟩,⟨⟨Z1466,(R (R (R Z7324 u16 16) u80 80) u95 95),Z1466,Z1466⟩,(R u120 Z2763 120),(R (R Z4755 u72 72) u78 78),(R (R Z5315 u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5569 u87 87) u124 124),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,Z1991,Z3452,(R Z4916 u78 78)⟩,⟨⟨(R u107 Z556 107),(R (R Z6234 u16 16) u80 80),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u107 Z2233 107),Z3875,(R Z5068 u78 78)⟩,⟨⟨Z1112,(R Z7005 u94 94),Z1112,Z1112⟩,(R Z2457 u16 16),Z4436,(R (R Z5208 u86 86) u87 87)⟩,⟨⟨(R u62 Z1537 62),(R (R Z7383 u16 16) u80 80),(R u62 Z1537 62),(R u62 Z1537 62)⟩,(R u120 (R u88 Z2885 88) 120),(R (R Z4781 u72 72) u124 124),(R (R Z5349 u84 84) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z5620,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,Z2047,Z3575,(R Z4951 u84 84)⟩,⟨⟨(R u109 Z664 109),(R (R Z6715 u16 16) u80 80),(R u109 Z664 109),(R u109 Z664 109)⟩,(R u43 Z2250 43),Z4056,(R (R Z5104 u78 78) u87 87)⟩,⟨⟨Z1281,(R Z7138 u94 94),Z1281,Z1281⟩,(R u113 Z2518 113),Z4592,(R (R Z5232 u87 87) u124 124)⟩,⟨⟨(R u113 (R u65 Z1723 65) 113),(R Z7459 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2997 u126 126),(R (R Z4807 u72 72) u86 86),(R (R Z5424 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5478 u86 86) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1853,(R (R Z7697 u94 94) u95 95),Z1853,Z1853⟩,(R u64 (R u62 Z3169 62) 64),(R Z4851 u72 72)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5724,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u120 Z2089 120),Z3688,Z5004⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6861 u95 95),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z2321 109),(R (R Z4180 u78 78) u124 124),(R Z5141 u78 78)⟩,⟨⟨(R u92 Z1347 92),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R Z2649 u56 56),(R (R Z4733 u72 72) u78 78),Z5279⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5516 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1959,Z3326,(R Z4897 u72 72)⟩,⟨⟨(R Z508 u78 78),Z5856,(R Z508 u78 78),(R Z508 u78 78)⟩,Z2205,Z3760,(R Z5048 u124 124)⟩,⟨⟨Z1042,(R (R Z6930 u16 16) u80 80),Z1042,Z1042⟩,(R u109 Z2356 109),(R (R Z4304 u84 84) u124 124),(R Z5182 u78 78)⟩,⟨⟨Z1490,(R (R Z7330 u16 16) u80 80),Z1490,Z1490⟩,Z2807,(R (R Z4760 u72 72) u78 78),(R (R Z5321 u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z5576 u87 87),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,Z1995,Z3458,(R Z4923 u87 87)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z6278 u16 16) u80 80),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u107 Z2238 107),(R (R Z3980 u72 72) u78 78),(R (R Z5081 u78 78) u84 84)⟩,⟨⟨Z1159,Z7018,Z1159,Z1159⟩,(R (R Z2486 u80 80) u128 128),Z4452,(R Z5213 u86 86)⟩,⟨⟨Z1584,(R Z7402 u94 94),Z1584,Z1584⟩,(R u113 Z2934 113),(R (R Z4790 u72 72) u84 84),(R Z5384 u84 84)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),Z5638,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z2051,Z3591,(R Z4957 u86 86)⟩,⟨⟨(R Z694 u16 16),Z6746,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u107 Z2270 107),Z4092,(R (R (R Z5112 u78 78) u87 87) u124 124)⟩,⟨⟨Z1306,(R Z7150 u95 95),Z1306,Z1306⟩,(R u49 Z2528 49),Z4624,Z5238⟩,⟨⟨Z1769,(R Z7493 u95 95),Z1769,Z1769⟩,(R u107 Z3037 107),(R (R Z4813 u72 72) u87 87),(R (R Z5430 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5493 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1885,(R (R Z7773 u94 94) u95 95),Z1885,Z1885⟩,(R u62 Z3183 62),(R Z4870 u72 72)⟩,⟨⟨(R u65 Z440 65),(R Z5735 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u109 (R u107 Z2129 107) 109),Z3710,(R Z5009 u124 124)⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z6892 u94 94),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,(R u109 Z2327 109),Z4220,(R Z5147 u78 78)⟩,⟨⟨(R Z1358 u94 94),(R (R Z7302 u16 16) u80 80),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u113 Z2714 113),(R Z4743 u72 72),Z5293⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5529 u87 87) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1967,Z3399,(R (R Z4907 u78 78) u87 87)⟩,⟨⟨Z512,(R (R Z6040 u16 16) u80 80),Z512,Z512⟩,(R u43 Z2216 43),Z3823,(R (R Z5059 u78 78) u87 87)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z6950 u94 94),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u45 (R u43 Z2383 43) 45),(R (R Z4360 u86 86) u124 124),(R (R Z5193 u84 84) u86 86)⟩,⟨⟨(R (R Z1515 u94 94) u95 95),(R (R (R Z7364 u16 16) u80 80) u94 94),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,(R u120 Z2819 120),(R (R Z4767 u72 72) u78 78),(R (R Z5327 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5587,(R u65 Z233 65),(R u65 Z233 65)⟩,Z2018,Z3464,Z4930⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z6388,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,Z2242,(R Z4016 u72 72),(R (R Z5093 u78 78) u86 86)⟩,⟨⟨Z1165,(R (R (R Z7059 u16 16) u80 80) u94 94),Z1165,Z1165⟩,(R u113 Z2508 113),Z4488,(R Z5217 u86 86)⟩,⟨⟨Z1588,Z7419,Z1588,Z1588⟩,(R u62 Z2959 62),(R (R (R Z4796 u72 72) u84 84) u124 124),(R Z5403 u84 84)⟩⟩,⟨⟨⟨Z309,Z5646,Z309,Z309⟩,Z2058,Z3637,(R Z4965 u86 86)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z6770 u16 16) u80 80) u94 94),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u107 Z2277 107),(R Z4112 u124 124),(R Z5120 u78 78)⟩,⟨⟨Z1314,(R (R Z7186 u16 16) u80 80),Z1314,Z1314⟩,(R u113 Z2552 113),Z4648,(R Z5244 u124 124)⟩,⟨⟨Z1778,(R Z7532 u94 94),Z1778,Z1778⟩,(R u64 Z3063 64),(R (R Z4821 u72 72) u87 87),(R (R Z5440 u86 86) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5451 u86 86) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u43 Z1789 43),(R Z7544 u95 95),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u45 Z3121 45),(R Z4830 u72 72)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5679,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,Z2077,Z3671,(R (R Z4976 u87 87) u124 124)⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z6790,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,(R u45 Z2310 45),(R Z4148 u78 78),(R Z5127 u78 78)⟩,⟨⟨Z1325,(R Z7239 u94 94),Z1325,Z1325⟩,(R u113 Z2557 113),Z4674,Z5257⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5507 u86 86) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u45 Z1892 45),(R Z7782 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z3260 u95 95) u128 128),(R Z4882 u72 72)⟩,⟨⟨Z475,Z5802,Z475,Z475⟩,Z2176,Z3719,Z5030⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (R Z6923 u16 16) u80 80) u94 94),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R u45 Z2333 45),(R Z4244 u124 124),(R (R Z5169 u78 78) u124 124)⟩,⟨⟨(R u96 (R u92 Z1445 92) 96),(R (R Z7314 u16 16) u80 80),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,(R u113 Z2726 113),(R (R Z4751 u72 72) u78 78),Z5302⟩⟩,⟨⟨⟨Z159,(R Z5560 u87 87),Z159,Z159⟩,Z1988,Z3436,(R Z4913 u78 78)⟩,⟨⟨(R u107 Z548 107),(R Z6140 u95 95),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u107 Z2228 107),Z3859,(R Z5065 u78 78)⟩,⟨⟨Z1103,(R Z7002 u94 94),Z1103,Z1103⟩,(R u109 (R u107 Z2420 107) 109),(R Z4420 u87 87),(R Z5202 u84 84)⟩,⟨⟨(R u62 Z1528 62),(R (R Z7377 u16 16) u80 80),(R u62 Z1528 62),(R u62 Z1528 62)⟩,(R u120 (R u88 Z2876 88) 120),(R Z4773 u72 72),(R (R Z5339 u84 84) u87 87)⟩⟩,⟨⟨⟨Z262,Z5602,Z262,Z262⟩,Z2043,Z3564,(R Z4939 u84 84)⟩,⟨⟨(R u109 Z657 109),(R Z6616 u95 95),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u43 Z2247 43),(R (R Z4040 u72 72) u124 124),(R (R Z5101 u78 78) u86 86)⟩,⟨⟨(R Z1173 u24 24),(R Z7086 u94 94),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u113 Z2513 113),Z4536,(R Z5224 u87 87)⟩,⟨⟨(R u49 (R u1 Z1688 1) 49),(R Z7456 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R Z2994 u124 124) u126 126),(R (R Z4804 u72 72) u86 86),(R (R Z5420 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5461 u86 86) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1833,(R Z7602 u94 94),Z1833,Z1833⟩,(R u109 Z3150 109),(R Z4843 u72 72)⟩,⟨⟨Z357,(R Z5699 u124 124),Z357,Z357⟩,(R u120 Z2083 120),Z3682,Z4986⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6813,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2316 109),(R Z4166 u78 78),(R Z5137 u78 78)⟩,⟨⟨(R Z1333 u28 28),(R Z7263 u94 94),(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u113 Z2616 113),(R Z4700 u124 124),Z5263⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5513 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1943,(R Z7794 u94 94),Z1943,Z1943⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z4891 u72 72) u124 124)⟩,⟨⟨Z505,Z5827,Z505,Z505⟩,Z2202,Z3756,(R Z5039 u124 124)⟩,⟨⟨Z993,(R (R Z6927 u16 16) u80 80),Z993,Z993⟩,(R u62 (R u45 Z2337 45) 62),(R Z4288 u84 84),(R (R Z5175 u78 78) u124 124)⟩,⟨⟨Z1470,(R (R Z7325 u16 16) u80 80),Z1470,Z1470⟩,(R u120 Z2772 120),(R (R Z4756 u72 72) u78 78),(R (R Z5316 u84 84) u86 86)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5571 u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1992,Z3454,(R (R Z4918 u78 78) u124 124)⟩,⟨⟨(R u107 Z557 107),(R (R Z6236 u16 16) u80 80),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u107 Z2235 107),Z3876,(R (R Z5070 u78 78) u124 124)⟩,⟨⟨Z1113,(R Z7006 u94 94),Z1113,Z1113⟩,(R Z2482 u128 128),Z4440,(R Z5209 u86 86)⟩,⟨⟨(R u62 Z1538 62),(R (R Z7384 u16 16) u80 80),(R u62 Z1538 62),(R u62 Z1538 62)⟩,(R (R u120 Z2887 120) u128 128),(R Z4783 u72 72),(R Z5358 u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R Z5622 u124 124),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z2048,Z3577,(R (R Z4952 u86 86) u87 87)⟩,⟨⟨Z688,Z6726,Z688,Z688⟩,(R u43 Z2251 43),(R Z4060 u84 84),(R (R Z5108 u78 78) u87 87)⟩,⟨⟨Z1302,(R Z7140 u94 94),Z1302,Z1302⟩,(R u113 Z2519 113),Z4600,(R Z5234 u87 87)⟩,⟨⟨Z1742,Z7480,Z1742,Z1742⟩,(R (R Z2998 u124 124) u126 126),(R (R Z4808 u72 72) u86 86),(R (R Z5425 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5480 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1859,(R Z7703 u94 94),Z1859,Z1859⟩,(R u64 (R u62 Z3171 62) 64),(R Z4853 u72 72)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5727,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u120 Z2092 120),Z3691,Z5005⟩,⟨⟨Z883,Z6874,Z883,Z883⟩,(R u109 Z2323 109),(R Z4200 u87 87),(R Z5142 u78 78)⟩,⟨⟨(R u92 Z1348 92),(R (R (R Z7299 u16 16) u80 80) u95 95),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u120 Z2666 120),(R (R Z4737 u72 72) u87 87),Z5284⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5518 u87 87) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1962,Z3392,(R (R Z4902 u72 72) u124 124)⟩,⟨⟨Z509,(R Z5861 u124 124),Z509,Z509⟩,Z2206,Z3761,Z5050⟩,⟨⟨Z1044,Z6933,Z1044,Z1044⟩,(R u109 Z2357 109),(R Z4350 u86 86),(R (R Z5184 u78 78) u124 124)⟩,⟨⟨Z1509,(R (R (R Z7344 u16 16) u80 80) u94 94),Z1509,Z1509⟩,(R u120 Z2815 120),(R (R Z4761 u72 72) u78 78),(R (R Z5322 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5578 u87 87) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1996,Z3460,Z4924⟩,⟨⟨(R Z587 u16 16),(R Z6320 u95 95),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u107 Z2239 107),(R Z3984 u72 72),(R (R (R Z5088 u78 78) u86 86) u87 87)⟩,⟨⟨Z1161,Z7027,Z1161,Z1161⟩,(R u49 Z2496 49),(R Z4458 u124 124),(R Z5214 u86 86)⟩,⟨⟨Z1585,(R Z7403 u95 95),Z1585,Z1585⟩,(R u113 Z2937 113),(R (R Z4792 u72 72) u84 84),(R (R Z5387 u84 84) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z5640 u124 124),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,Z2053,Z3595,(R Z4958 u86 86)⟩,⟨⟨(R Z695 u16 16),(R Z6755 u94 94),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u107 Z2272 107),Z4096,(R (R Z5114 u78 78) u87 87)⟩,⟨⟨Z1307,(R (R Z7175 u16 16) u80 80),Z1307,Z1307⟩,(R u113 Z2549 113),Z4628,Z5240⟩,⟨⟨Z1771,(R Z7514 u95 95),Z1771,Z1771⟩,(R u107 Z3042 107),(R (R Z4814 u72 72) u87 87),(R Z5434 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5496 u86 86) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1886,(R (R Z7774 u94 94) u95 95),Z1886,Z1886⟩,Z3211,(R (R Z4873 u72 72) u124 124)⟩,⟨⟨(R u65 Z449 65),Z5738,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u109 (R u107 Z2139 107) 109),Z3712,Z5023⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z6901 u16 16) u80 80),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,(R u109 Z2328 109),Z4224,(R Z5159 u78 78)⟩,⟨⟨(R Z1383 u28 28),(R (R Z7303 u16 16) u80 80),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2718 113),(R Z4745 u72 72),(R Z5295 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5531 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1969,Z3418,(R Z4908 u78 78)⟩,⟨⟨(R u43 Z519 43),(R Z6070 u95 95),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u43 Z2223 43),Z3830,(R Z5060 u78 78)⟩,⟨⟨(R Z1093 u86 86),(R Z6962 u94 94),(R Z1093 u86 86),(R Z1093 u86 86)⟩,(R u45 (R u43 Z2393 43) 45),(R Z4370 u87 87),(R (R Z5194 u84 84) u87 87)⟩,⟨⟨(R (R Z1516 u94 94) u95 95),(R (R (R Z7365 u16 16) u80 80) u94 94),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R u120 Z2821 120),(R (R Z4769 u72 72) u86 86),(R (R Z5328 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5593,(R u65 Z237 65),(R u65 Z237 65)⟩,Z2020,Z3465,Z4931⟩,⟨⟨Z618,(R Z6420 u95 95),Z618,Z618⟩,(R u43 Z2243 43),(R Z4020 u72 72),(R (R Z5094 u78 78) u86 86)⟩,⟨⟨Z1166,(R (R (R Z7060 u16 16) u80 80) u95 95),Z1166,Z1166⟩,(R u113 Z2509 113),Z4496,(R (R Z5219 u86 86) u124 124)⟩,⟨⟨Z1589,(R Z7435 u94 94),Z1589,Z1589⟩,Z2962,(R (R Z4798 u72 72) u84 84),(R (R Z5409 u84 84) u124 124)⟩⟩,⟨⟨⟨Z310,(R Z5651 u124 124),Z310,Z310⟩,Z2062,Z3639,(R Z4966 u87 87)⟩,⟨⟨(R Z747 u16 16),(R (R Z6772 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u45 Z2299 45),Z4120,(R Z5121 u78 78)⟩,⟨⟨Z1315,Z7191,Z1315,Z1315⟩,(R u113 Z2553 113),Z4652,Z5246⟩,⟨⟨Z1779,(R Z7533 u94 94),Z1779,Z1779⟩,(R u64 Z3069 64),(R (R (R Z4823 u72 72) u87 87) u124 124),(R Z5442 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5453 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u107 Z1815 107),Z7558,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u109 Z3143 109),(R Z4832 u72 72)⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z5681,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,(R u120 Z2078 120),Z3672,Z4980⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R Z6797 u94 94),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,(R u45 Z2312 45),(R Z4156 u78 78),(R Z5132 u78 78)⟩,⟨⟨Z1326,Z7246,Z1326,Z1326⟩,(R u113 Z2558 113),Z4676,Z5259⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5509 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u109 Z1918 109),(R Z7783 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z3261 u95 95) u128 128),(R Z4883 u72 72)⟩,⟨⟨Z478,Z5817,Z478,Z478⟩,Z2177,Z3721,Z5031⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (R Z6924 u16 16) u80 80) u95 95),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u45 Z2334 45),Z4252,(R Z5171 u78 78)⟩,⟨⟨(R u96 (R u92 Z1451 92) 96),(R (R Z7316 u16 16) u80 80),(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,Z2734,(R (R (R Z4752 u72 72) u78 78) u84 84),(R Z5304 u124 124)⟩⟩,⟨⟨⟨Z160,(R Z5566 u87 87),Z160,Z160⟩,Z1989,Z3437,(R Z4914 u78 78)⟩,⟨⟨(R u107 Z551 107),Z6156,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u107 Z2229 107),Z3860,(R Z5066 u78 78)⟩,⟨⟨Z1104,(R Z7003 u94 94),Z1104,Z1104⟩,(R u109 (R u107 Z2421 107) 109),Z4422,(R Z5203 u84 84)⟩,⟨⟨(R u62 Z1529 62),(R (R Z7379 u16 16) u80 80),(R u62 Z1529 62),(R u62 Z1529 62)⟩,(R u120 (R u88 Z2879 88) 120),(R Z4776 u72 72),(R Z5346 u84 84)⟩⟩,⟨⟨⟨Z263,Z5603,Z263,Z263⟩,Z2044,Z3566,(R Z4946 u84 84)⟩,⟨⟨(R u109 Z659 109),(R Z6620 u95 95),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u43 Z2248 43),(R Z4048 u72 72),(R (R Z5102 u78 78) u87 87)⟩,⟨⟨Z1254,(R Z7098 u94 94),Z1254,Z1254⟩,(R u113 Z2515 113),(R Z4544 u124 124),(R Z5229 u87 87)⟩,⟨⟨(R u113 (R u65 Z1714 65) 113),(R Z7457 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R Z2995 u124 124) u126 126),(R (R Z4805 u72 72) u86 86),(R (R Z5422 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5463 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1837,(R Z7608 u95 95),Z1837,Z1837⟩,(R u109 Z3151 109),(R (R Z4846 u72 72) u124 124)⟩,⟨⟨Z360,Z5720,Z360,Z360⟩,Z2086,Z3683,(R Z4988 u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6851 u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2317 109),(R Z4168 u78 78),(R Z5139 u78 78)⟩,⟨⟨(R u92 Z1335 92),(R Z7270 u95 95),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u113 Z2617 113),Z4708,(R Z5265 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5514 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1955,(R Z7801 u95 95),Z1955,Z1955⟩,(R u64 Z3270 64),(R Z4893 u72 72)⟩,⟨⟨(R Z506 u78 78),Z5838,(R Z506 u78 78),(R Z506 u78 78)⟩,Z2203,Z3758,Z5042⟩,⟨⟨Z999,(R (R Z6928 u16 16) u80 80),Z999,Z999⟩,(R u45 Z2338 45),(R Z4292 u84 84),(R Z5178 u78 78)⟩,⟨⟨Z1477,(R (R Z7326 u16 16) u80 80),Z1477,Z1477⟩,(R (R Z2785 u86 86) u126 126),(R (R Z4757 u72 72) u78 78),(R (R Z5318 u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5572 u87 87),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1993,Z3455,(R Z4921 u84 84)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u107 Z558 107),(R u107 Z558 107)⟩,(R u107 Z2236 107),Z3881,(R (R (R Z5073 u78 78) u84 84) u86 86)⟩,⟨⟨Z1114,(R Z7007 u94 94),Z1114,Z1114⟩,(R (R Z2484 u80 80) u128 128),Z4444,(R Z5210 u86 86)⟩,⟨⟨(R u62 Z1539 62),(R (R Z7392 u16 16) u80 80),(R u62 Z1539 62),(R u62 Z1539 62)⟩,(R u49 Z2902 49),(R (R (R Z4784 u72 72) u84 84) u86 86),(R Z5362 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),Z5633,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,Z2049,Z3578,(R Z4953 u86 86)⟩,⟨⟨(R Z692 u16 16),(R Z6739 u94 94),(R Z692 u16 16),(R Z692 u16 16)⟩,(R u43 Z2252 43),Z4070,(R (R Z5109 u78 78) u87 87)⟩,⟨⟨Z1304,(R Z7141 u94 94),Z1304,Z1304⟩,(R u113 Z2520 113),Z4604,Z5235⟩,⟨⟨Z1754,Z7484,Z1754,Z1754⟩,Z2999,(R (R (R Z4810 u72 72) u86 86) u124 124),(R (R Z5426 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5485 u86 86) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1862,(R (R Z7769 u94 94) u95 95),Z1862,Z1862⟩,(R u64 (R u62 Z3173 62) 64),(R Z4854 u72 72)⟩,⟨⟨(R u1 Z414 1),(R Z5729 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z2097 u72 72),Z3707,Z5006⟩,⟨⟨Z894,Z6875,Z894,Z894⟩,(R u109 Z2325 109),Z4202,(R Z5143 u78 78)⟩,⟨⟨(R u92 Z1349 92),(R (R Z7300 u16 16) u80 80),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R (R Z2678 u84 84) u124 124),(R Z4738 u72 72),Z5286⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5520 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1964,Z3394,(R Z4904 u78 78)⟩,⟨⟨(R Z510 u78 78),Z6029,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u43 Z2212 43),Z3763,(R Z5055 u124 124)⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R Z6937 u94 94),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,(R u109 Z2360 109),(R Z4352 u86 86),(R Z5186 u78 78)⟩,⟨⟨(R (R Z1513 u94 94) u95 95),(R (R (R (R Z7362 u16 16) u80 80) u94 94) u95 95),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,(R u120 Z2816 120),(R (R Z4762 u72 72) u78 78),(R (R (R Z5324 u84 84) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5580 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,Z2006,Z3462,Z4926⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z6368 u94 94),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R u107 Z2240 107),(R Z4004 u72 72),(R (R Z5090 u78 78) u86 86)⟩,⟨⟨Z1163,Z7032,Z1163,Z1163⟩,(R u113 Z2506 113),(R Z4460 u124 124),(R Z5215 u86 86)⟩,⟨⟨Z1586,Z7408,Z1586,Z1586⟩,Z2946,(R (R Z4793 u72 72) u84 84),(R Z5389 u84 84)⟩⟩,⟨⟨⟨Z300,Z5642,Z300,Z300⟩,Z2054,Z3620,(R Z4961 u86 86)⟩,⟨⟨(R Z697 u16 16),(R (R Z6764 u16 16) u80 80),(R Z697 u16 16),(R Z697 u16 16)⟩,(R u107 Z2273 107),Z4100,(R Z5116 u78 78)⟩,⟨⟨Z1312,(R (R (R Z7179 u16 16) u80 80) u94 94),Z1312,Z1312⟩,(R u113 Z2550 113),Z4632,Z5241⟩,⟨⟨Z1772,Z7520,Z1772,Z1772⟩,(R u107 Z3044 107),(R (R Z4817 u72 72) u87 87),(R Z5435 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5498 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1887,(R Z7776 u94 94),Z1887,Z1887⟩,(R u64 Z3220 64),(R Z4875 u72 72)⟩,⟨⟨Z459,(R Z5740 u124 124),Z459,Z459⟩,(R u109 (R u107 Z2140 107) 109),Z3713,Z5024⟩,⟨⟨(R Z933 u84 84),(R Z6908 u94 94),(R Z933 u84 84),(R Z933 u84 84)⟩,(R u45 Z2330 45),Z4228,(R (R Z5162 u78 78) u124 124)⟩,⟨⟨(R Z1385 u28 28),(R (R Z7304 u16 16) u80 80),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2719 113),(R Z4746 u72 72),Z5297⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5537 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1981,Z3432,(R Z4909 u78 78)⟩,⟨⟨(R u43 Z522 43),(R Z6072 u95 95),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u43 Z2224 43),Z3847,(R Z5061 u78 78)⟩,⟨⟨Z1100,(R Z6963 u95 95),Z1100,Z1100⟩,(R u45 (R u43 Z2395 43) 45),(R Z4396 u87 87),(R Z5196 u84 84)⟩,⟨⟨Z1525,(R (R (R Z7366 u16 16) u80 80) u94 94),Z1525,Z1525⟩,(R Z2839 u87 87),(R (R Z4770 u72 72) u87 87),(R (R Z5331 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5595 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,Z2021,Z3467,Z4932⟩,⟨⟨(R u45 Z622 45),(R (R Z6572 u94 94) u95 95),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u43 Z2244 43),(R Z4024 u72 72),(R (R Z5096 u78 78) u86 86)⟩,⟨⟨Z1167,(R (R Z7062 u16 16) u80 80),Z1167,Z1167⟩,(R u113 Z2510 113),(R Z4504 u124 124),(R Z5221 u86 86)⟩,⟨⟨Z1590,Z7442,Z1590,Z1590⟩,(R u62 Z2965 62),(R (R (R Z4799 u72 72) u86 86) u87 87),(R Z5411 u84 84)⟩⟩,⟨⟨⟨Z320,Z5658,Z320,Z320⟩,Z2064,Z3653,(R Z4970 u87 87)⟩,⟨⟨(R Z748 u16 16),(R (R Z6775 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u45 Z2301 45),(R Z4124 u78 78),(R Z5122 u78 78)⟩,⟨⟨Z1316,(R Z7193 u94 94),Z1316,Z1316⟩,(R u113 Z2554 113),Z4656,Z5247⟩,⟨⟨Z1780,(R Z7534 u94 94),Z1780,Z1780⟩,(R Z3076 u28 28),(R (R Z4825 u72 72) u87 87),(R Z5446 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5457 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u107 Z1819 107),(R (R Z7597 u94 94) u95 95),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u109 Z3145 109),(R Z4833 u72 72)⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z5693,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,Z2080,Z3675,Z4982⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z6803,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,(R u109 Z2313 109),(R Z4160 u78 78),(R Z5133 u78 78)⟩,⟨⟨Z1327,(R (R Z7257 u94 94) u95 95),Z1327,Z1327⟩,(R u113 Z2613 113),(R Z4684 u124 124),Z5261⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5510 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u109 Z1930 109),(R Z7791 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R Z3262 u95 95) u128 128),(R (R Z4886 u72 72) u124 124)⟩,⟨⟨Z483,Z5823,Z483,Z483⟩,Z2178,Z3733,(R Z5033 u124 124)⟩,⟨⟨(R Z988 u87 87),(R (R Z6925 u16 16) u80 80),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u62 (R u45 Z2335 45) 62),(R (R Z4256 u84 84) u86 86),(R Z5172 u78 78)⟩,⟨⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R (R Z7323 u16 16) u80 80) u94 94),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,(R u62 Z2754 62),(R (R (R Z4754 u72 72) u78 78) u87 87),(R (R Z5314 u84 84) u86 86)⟩⟩,⟨⟨⟨Z161,(R Z5567 u87 87),Z161,Z161⟩,Z1990,Z3451,(R Z4915 u78 78)⟩,⟨⟨(R u107 Z554 107),Z6161,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u107 Z2230 107),Z3861,(R Z5067 u78 78)⟩,⟨⟨Z1105,(R Z7004 u94 94),Z1105,Z1105⟩,Z2435,Z4426,(R Z5207 u84 84)⟩,⟨⟨Z1536,(R (R Z7381 u16 16) u80 80),Z1536,Z1536⟩,(R u120 (R u88 Z2882 88) 120),(R Z4778 u72 72),(R Z5347 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5605 u124 124),Z267,Z267⟩,Z2046,Z3569,(R (R Z4949 u84 84) u124 124)⟩,⟨⟨(R u109 Z660 109),Z6692,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u43 Z2249 43),(R Z4052 u78 78),(R (R Z5103 u78 78) u87 87)⟩,⟨⟨Z1255,(R (R Z7137 u94 94) u95 95),Z1255,Z1255⟩,(R u113 Z2516 113),Z4552,(R Z5230 u87 87)⟩,⟨⟨(R u113 (R u65 Z1720 65) 113),(R Z7458 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2996 u124 124),(R (R Z4806 u72 72) u86 86),(R (R Z5423 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5475 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1850,Z7628,Z1850,Z1850⟩,(R Z3153 u126 126),(R Z4848 u72 72)⟩,⟨⟨(R Z375 u16 16),(R Z5722 u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u120 Z2087 120),Z3684,Z5003⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6854 u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z2320 109),(R Z4172 u78 78),(R Z5140 u78 78)⟩,⟨⟨Z1341,(R (R Z7294 u16 16) u80 80),Z1341,Z1341⟩,Z2648,(R Z4728 u124 124),Z5267⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5515 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1956,(R u64 (R u62 Z3276 62) 64),(R (R Z4895 u72 72) u124 124)⟩,⟨⟨(R Z507 u78 78),(R Z5854 u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,Z2204,Z3759,(R Z5044 u124 124)⟩,⟨⟨Z1005,(R (R Z6929 u16 16) u80 80),Z1005,Z1005⟩,(R u62 (R u45 Z2339 45) 62),(R Z4296 u84 84),(R (R Z5180 u78 78) u124 124)⟩,⟨⟨Z1489,(R (R Z7328 u16 16) u80 80),Z1489,Z1489⟩,Z2787,(R (R Z4759 u72 72) u78 78),(R (R Z5319 u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5574 u87 87) u124 124),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,Z1994,Z3456,(R Z4922 u86 86)⟩,⟨⟨Z565,(R (R (R Z6260 u16 16) u80 80) u94 94),Z565,Z565⟩,(R u107 Z2237 107),(R Z3976 u72 72),(R (R Z5079 u78 78) u84 84)⟩,⟨⟨Z1115,(R Z7012 u95 95),Z1115,Z1115⟩,(R (R Z2485 u80 80) u128 128),Z4446,(R Z5211 u86 86)⟩,⟨⟨Z1583,(R (R Z7393 u16 16) u80 80),Z1583,Z1583⟩,(R u113 Z2924 113),(R (R (R Z4785 u72 72) u84 84) u87 87),(R Z5368 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z5635 u124 124),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,Z2050,Z3589,(R Z4955 u86 86)⟩,⟨⟨(R Z693 u16 16),(R Z6740 u95 95),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u107 Z2269 107),Z4088,(R (R Z5110 u78 78) u87 87)⟩,⟨⟨Z1305,(R Z7149 u95 95),Z1305,Z1305⟩,(R u113 Z2521 113),(R Z4612 u124 124),Z5236⟩,⟨⟨Z1755,(R Z7492 u94 94),Z1755,Z1755⟩,(R u43 Z3009 43),(R (R Z4812 u72 72) u86 86),(R (R (R Z5428 u86 86) u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5491 u86 86) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1884,(R (R Z7772 u94 94) u95 95),Z1884,Z1884⟩,(R u62 Z3176 62),(R (R Z4856 u72 72) u124 124)⟩,⟨⟨(R u65 Z434 65),Z5732,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u45 (R u43 Z2103 43) 45),Z3708,Z5007⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z6885 u16 16) u80 80),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,(R u109 Z2326 109),Z4212,(R (R Z5145 u78 78) u124 124)⟩,⟨⟨Z1353,(R (R Z7301 u16 16) u80 80),Z1353,Z1353⟩,(R u113 Z2708 113),(R Z4740 u72 72),Z5292⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5521 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1965,Z3395,(R (R Z4905 u78 78) u84 84)⟩,⟨⟨(R Z511 u78 78),(R (R Z6037 u16 16) u80 80),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u43 Z2214 43),Z3799,(R (R Z5057 u78 78) u84 84)⟩,⟨⟨(R (R Z1090 u86 86) u87 87),Z6942,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,(R (R Z2381 u78 78) u126 126),(R (R Z4358 u86 86) u124 124),(R (R Z5191 u78 78) u124 124)⟩,⟨⟨(R (R Z1514 u94 94) u95 95),(R (R (R Z7363 u16 16) u80 80) u94 94),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,(R u120 Z2818 120),(R (R (R Z4765 u72 72) u78 78) u124 124),(R (R Z5326 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5585 u87 87) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,Z2017,Z3463,Z4928⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z6372 u95 95),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,(R u107 Z2241 107),(R Z4008 u72 72),(R (R Z5091 u78 78) u86 86)⟩,⟨⟨Z1164,(R (R Z7053 u16 16) u80 80),Z1164,Z1164⟩,(R u113 Z2507 113),Z4484,(R Z5216 u86 86)⟩,⟨⟨Z1587,(R Z7414 u94 94),Z1587,Z1587⟩,(R u62 Z2958 62),(R (R Z4794 u72 72) u84 84),(R Z5391 u84 84)⟩⟩,⟨⟨⟨Z308,(R Z5644 u124 124),Z308,Z308⟩,Z2056,Z3635,(R (R Z4963 u86 86) u124 124)⟩,⟨⟨Z724,(R (R Z6766 u16 16) u80 80),Z724,Z724⟩,(R u107 Z2275 107),Z4104,(R Z5118 u78 78)⟩,⟨⟨Z1313,(R (R Z7181 u16 16) u80 80),Z1313,Z1313⟩,(R u113 Z2551 113),(R Z4640 u124 124),Z5242⟩,⟨⟨Z1774,(R (R Z7531 u94 94) u95 95),Z1774,Z1774⟩,(R Z3047 u124 124),(R (R Z4820 u72 72) u87 87),(R Z5438 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5500 u86 86) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1888,(R Z7778 u94 94),Z1888,Z1888⟩,Z3248,(R Z4877 u72 72)⟩,⟨⟨Z471,(R Z5744 u124 124),Z471,Z471⟩,Z2155,Z3715,(R Z5026 u124 124)⟩,⟨⟨Z941,(R (R Z6917 u16 16) u80 80),Z941,Z941⟩,(R u45 Z2331 45),Z4232,(R Z5166 u78 78)⟩,⟨⟨(R Z1412 u95 95),(R (R Z7305 u16 16) u80 80),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u113 Z2720 113),(R (R Z4748 u72 72) u124 124),Z5298⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5539 u87 87) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1984,Z3433,(R Z4910 u78 78)⟩,⟨⟨(R u43 Z531 43),(R Z6133 u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u43 Z2225 43),Z3848,(R Z5062 u78 78)⟩,⟨⟨Z1101,Z6967,Z1101,Z1101⟩,(R u109 (R u107 Z2409 107) 109),(R Z4404 u87 87),(R Z5199 u84 84)⟩,⟨⟨(R u62 Z1526 62),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u62 Z1526 62),(R u62 Z1526 62)⟩,(R u120 (R u88 Z2870 88) 120),(R Z4771 u72 72),(R (R Z5335 u84 84) u87 87)⟩⟩,⟨⟨⟨Z247,Z5600,Z247,Z247⟩,Z2022,Z3540,(R (R Z4937 u84 84) u86 86)⟩,⟨⟨(R u45 Z628 45),(R Z6592 u94 94),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u43 Z2245 43),(R Z4028 u72 72),(R (R Z5097 u78 78) u86 86)⟩,⟨⟨Z1168,(R (R Z7064 u16 16) u80 80),Z1168,Z1168⟩,(R u113 Z2511 113),Z4524,(R Z5222 u87 87)⟩,⟨⟨Z1591,(R (R Z7453 u94 94) u95 95),Z1591,Z1591⟩,Z2970,(R (R Z4801 u72 72) u86 86),(R (R Z5416 u84 84) u124 124)⟩⟩,⟨⟨⟨(R (R Z347 u72 72) u87 87),(R Z5660 u124 124),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,Z2067,Z3654,(R Z4973 u87 87)⟩,⟨⟨(R Z749 u16 16),(R (R Z6777 u16 16) u80 80),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u45 Z2306 45),(R Z4140 u78 78),(R (R Z5124 u78 78) u124 124)⟩,⟨⟨Z1317,Z7200,Z1317,Z1317⟩,(R u113 Z2555 113),(R Z4664 u124 124),Z5253⟩,⟨⟨Z1781,(R Z7536 u94 94),Z1781,Z1781⟩,Z3105,(R Z4827 u72 72),(R Z5448 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14532 ok14532)
