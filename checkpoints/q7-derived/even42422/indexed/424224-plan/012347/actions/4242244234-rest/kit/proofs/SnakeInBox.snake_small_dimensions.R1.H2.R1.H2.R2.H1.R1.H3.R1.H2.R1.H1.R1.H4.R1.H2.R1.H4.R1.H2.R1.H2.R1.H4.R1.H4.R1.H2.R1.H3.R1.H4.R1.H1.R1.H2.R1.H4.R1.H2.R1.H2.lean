import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31299 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 210267) (lf 3589) (lf 3589)) (node (lf 46488235) (lf 11980306930732) (lf 46488235) (lf 46488235)) (node (lf 31327621769) (lf 17486992439408) (lf 31327621769) (lf 31327621769)) (node (lf 62248619) (lf 6627326216400916) (lf 62248619) (lf 62248619))) (node (node (lf 11286027) (lf 16518892019756) (lf 11286027) (lf 11286027)) (node (lf 32397157037) (lf 8949635720180782) (lf 32397157037) (lf 32397157037)) (node (lf 28105874121) (lf 16246162642992) (lf 28105874121) (lf 28105874121)) (node (lf 15195230801) (lf 17617461999652) (lf 15195230801) (lf 15195230801))) (node (node (lf 29193) (lf 30109940780) (lf 29193) (lf 29193)) (node (lf 29239) (lf 14592989243446) (lf 29239) (lf 29239)) (node (lf 56994505) (lf 8596275067897864) (lf 56994505) (lf 56994505)) (node (lf 17487962426550) (lf 17618537318442) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 6587435529) (lf 28495638612) (lf 6587435529) (lf 6587435529)) (node (lf 50690745) (lf 28504553556) (lf 50690745) (lf 50690745)) (node (lf 124579) (lf 17614234994702) (lf 124579) (lf 124579)) (node (lf 211225) (lf 8175718309591096) (lf 211225) (lf 211225)))) (node (node (node (lf 83603) (lf 209261) (lf 83603) (lf 83603)) (node (lf 89647) (lf 8457054238831660) (lf 89647) (lf 89647)) (node (lf 105037) (lf 34418266120) (lf 105037) (lf 105037)) (node (lf 6561611424266754092) (lf 17623900280852) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 73231) (lf 27431632972) (lf 73231) (lf 73231)) (node (lf 16654588003474) (lf 15420588857390) (lf 16654588003474) (lf 16654588003474)) (node (lf 109267) (lf 15972898492476) (lf 109267) (lf 109267)) (node (lf 32409232049) (lf 6626366559638566) (lf 32409232049) (lf 32409232049))) (node (node (lf 41760399) (lf 14043242338358) (lf 41760399) (lf 41760399)) (node (lf 8202774059) (lf 25818624058) (lf 8202774059) (lf 8202774059)) (node (lf 114379) (lf 6486037360566280) (lf 114379) (lf 114379)) (node (lf 66975419) (lf 8175442357940272) (lf 66975419) (lf 66975419))) (node (node (lf 24874667657) (lf 11842331105320) (lf 24874667657) (lf 24874667657)) (node (lf 13578312261) (lf 14045649344584) (lf 13578312261) (lf 13578312261)) (node (lf 61196965) (lf 8386544028643342) (lf 61196965) (lf 61196965)) (node (lf 199979) (lf 7331843665856572) (lf 199979) (lf 199979)))) (node (node (node (lf 51718789) (lf 217465) (lf 51718789) (lf 51718789)) (node (lf 23802498703) (lf 14041890199596) (lf 23802498703) (lf 23802498703)) (node (lf 58038981) (lf 15348108648484) (lf 58038981) (lf 58038981)) (node (lf 17075330607) (lf 8596691142857764) (lf 17075330607) (lf 17075330607))) (node (node (lf 21241353) (lf 27423207500) (lf 21241353) (lf 21241353)) (node (lf 14961173) (lf 16516059815982) (lf 14961173) (lf 14961173)) (node (lf 8600134121530516) (lf 16248990390376) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 124531) (lf 17618536269862) (lf 124531) (lf 124531))) (node (node (lf 15691170269858) (lf 25005979706) (lf 15691170269858) (lf 15691170269858)) (node (lf 16793237037) (lf 30113593402) (lf 16793237037) (lf 16793237037)) (node (lf 115421) (lf 8175436989231112) (lf 115421) (lf 115421)) (node (lf 13449173917031518) (lf 8177091625394224) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 8175441434724488) (lf 16518488317992) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 20746823) (lf 16522792722508) (lf 20746823) (lf 20746823)) (node (lf 61197991) (lf 17623898707982) (lf 61197991) (lf 61197991)) (node (lf 209815) (lf 8601229849581628) (lf 209815) (lf 209815)))) (node (node (node (lf 70153) (lf 219519) (lf 70153) (lf 70153)) (node (lf 90673) (lf 6556823522405422) (lf 90673) (lf 90673)) (node (lf 8389164252632262) (lf 14525087119402) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288293583) (lf 8386134664569892) (lf 34288293583) (lf 34288293583))) (node (node (lf 43541) (lf 13766485381160) (lf 43541) (lf 43541)) (node (lf 48590515) (lf 16518491988022) (lf 48590515) (lf 48590515)) (node (lf 108183) (lf 8594763239398408) (lf 108183) (lf 108183)) (node (lf 64349412) (lf 8315766725174314) (lf 64349412) (lf 64349412))) (node (node (lf 8104935923207842) (lf 17481632119880) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 49114799) (lf 14183642995788) (lf 49114799) (lf 49114799)) (node (lf 52837) (lf 8317823746088968) (lf 52837) (lf 52837)) (node (lf 34560663776) (lf 8597655094587442) (lf 34560663776) (lf 34560663776))) (node (node (lf 8245948021818506) (lf 14178792283176) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14114132489) (lf 17482429036622) (lf 14114132489) (lf 14114132489)) (node (lf 32407669417) (lf 8315214016566292) (lf 32407669417) (lf 32407669417)) (node (lf 218445) (lf 8390126299830352) (lf 218445) (lf 218445))))) (node (node (node (node (lf 69253) (lf 197987) (lf 69253) (lf 69253)) (node (lf 49633963) (lf 7190141956287532) (lf 49633963) (lf 49633963)) (node (lf 8177095005538440) (lf 14522662278152) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 65918635) (lf 17616920932372) (lf 65918635) (lf 65918635))) (node (node (lf 87691) (lf 25817597494) (lf 87691) (lf 87691)) (node (lf 16518490709164) (lf 30115191854) (lf 16518490709164) (lf 16518490709164)) (node (lf 32401366729) (lf 16797529073712) (lf 32401366729) (lf 32401366729)) (node (lf 12955629021876304) (lf 8177090014781476) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 79507) (lf 17477874023468) (lf 79507) (lf 79507)) (node (lf 31748663) (lf 17484859636790) (lf 31748663) (lf 31748663)) (node (lf 47691) (lf 6626087655197704) (lf 47691) (lf 47691)) (node (lf 13237654830239800) (lf 8319477576945706) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 14103628297) (lf 58801272) (lf 14103628297) (lf 14103628297)) (node (lf 67470009) (lf 58818684) (lf 67470009) (lf 67470009)) (node (lf 30724709) (lf 6626363338413070) (lf 30724709) (lf 30724709)) (node (lf 218393) (lf 17617467242552) (lf 218393) (lf 218393)))) (node (node (node (lf 18092549) (lf 209263) (lf 18092549) (lf 18092549)) (node (lf 6589009423) (lf 13769710276652) (lf 6589009423) (lf 6589009423)) (node (lf 11688643994620996) (lf 15346493835284) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 31871310509) (lf 6485353923890212) (lf 31871310509) (lf 31871310509))) (node (node (lf 27829018251) (lf 58820288) (lf 27829018251) (lf 27829018251)) (node (lf 14968357) (lf 7473266470984750) (lf 14968357) (lf 14968357)) (node (lf 109141) (lf 16247776401468) (lf 109141) (lf 109141)) (node (lf 34557254353) (lf 8174891259944998) (lf 34557254353) (lf 34557254353))) (node (node (lf 20003) (lf 16517143519286) (lf 20003) (lf 20003)) (node (lf 65895099) (lf 7473130642643002) (lf 65895099) (lf 65895099)) (node (lf 128723) (lf 8174887233413128) (lf 128723) (lf 128723)) (node (lf 16807942717) (lf 17616928272432) (lf 16807942717) (lf 16807942717))) (node (node (lf 23800924809) (lf 7189591663598632) (lf 23800924809) (lf 23800924809)) (node (lf 28642218693) (lf 16522791673928) (lf 28642218693) (lf 28642218693)) (node (lf 64342725) (lf 7331287736023054) (lf 64342725) (lf 64342725)) (node (lf 216365) (lf 8598481070491708) (lf 216365) (lf 216365)))) (node (node (node (lf 10231303) (lf 201607) (lf 10231303) (lf 10231303)) (node (lf 32124526223) (lf 8951009841290284) (lf 32124526223) (lf 32124526223)) (node (lf 106063) (lf 15971281588260) (lf 106063) (lf 106063)) (node (lf 6597710796861000750) (lf 6626778608066596) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 25097) (lf 27700031566) (lf 25097) (lf 25097)) (node (lf 30702117) (lf 17478134067246) (lf 30702117) (lf 30702117)) (node (lf 45591) (lf 16386966215788) (lf 45591) (lf 45591)) (node (lf 64349875) (lf 6274935689863210) (lf 64349875) (lf 64349875))) (node (node (lf 85543) (lf 27699264590) (lf 85543) (lf 85543)) (node (lf 50690733) (lf 8953348182564922) (lf 50690733) (lf 50690733)) (node (lf 48719) (lf 6909074462504968) (lf 48719) (lf 48719)) (node (lf 34560929519) (lf 17620149510192) (lf 34560929519) (lf 34560929519))) (node (node (lf 7931189803) (lf 7191378370007080) (lf 7931189803) (lf 7931189803)) (node (lf 60661447) (lf 16520087396428) (lf 60661447) (lf 60661447)) (node (lf 60657319) (lf 6274108103346196) (lf 60657319) (lf 60657319)) (node (lf 202053) (lf 17624984512572) (lf 202053) (lf 202053)))) (node (node (node (lf 21001) (lf 51216542) (lf 21001) (lf 21001)) (node (lf 12868137) (lf 15417636056110) (lf 12868137) (lf 12868137)) (node (lf 8389164117101710) (lf 15971283161130) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8953355324476590) (lf 7331015810904100) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 28183) (lf 30108892200) (lf 28183) (lf 28183)) (node (lf 48590503) (lf 7472855227863094) (lf 48590503) (lf 48590503)) (node (lf 126663) (lf 8313700577454088) (lf 126663) (lf 126663)) (node (lf 64342228) (lf 8597654020845610) (lf 64342228) (lf 64342228))) (node (node (lf 86569) (lf 16520096309324) (lf 86569) (lf 86569)) (node (lf 66942639) (lf 27430809676) (lf 66942639) (lf 66942639)) (node (lf 120549) (lf 8319473013542920) (lf 120549) (lf 120549)) (node (lf 17695059853504) (lf 8386823738390578) (lf 17695059853504) (lf 17695059853504))) (node (node (lf 8200149547) (lf 17484855966760) (lf 8200149547) (lf 8200149547)) (node (lf 5912387943877871624) (lf 16521161138260) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16524007557288) (lf 6486038971179028) (lf 16524007557288) (lf 16524007557288)) (node (lf 218447) (lf 8390129521055848) (lf 218447) (lf 218447))))) (node (node (node (node (lf 99973) (lf 199017) (lf 99973) (lf 99973)) (node (lf 31856089765) (lf 12530061700140) (lf 31856089765) (lf 31856089765)) (node (lf 104011) (lf 14525078206472) (lf 104011) (lf 104011)) (node (lf 16805844557) (lf 8386819711858708) (lf 16805844557) (lf 16805844557))) (node (node (lf 44906123) (lf 26222883898) (lf 44906123) (lf 44906123)) (node (lf 30174771) (lf 17480562572334) (lf 30174771) (lf 30174771)) (node (lf 32405562061) (lf 16791473536562) (lf 32405562061) (lf 32405562061)) (node (lf 32409246441) (lf 8319476771639332) (lf 32409246441) (lf 32409246441))) (node (node (lf 41760395) (lf 30110465070) (lf 41760395) (lf 41760395)) (node (lf 31748649) (lf 24460193846) (lf 31748649) (lf 31748649)) (node (lf 63051) (lf 6204150064894984) (lf 63051) (lf 63051)) (node (lf 13237654558650424) (lf 17623906048042) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 14107824649) (lf 32253737072) (lf 14107824649) (lf 14107824649)) (node (lf 34544644785) (lf 17487009741936) (lf 34544644785) (lf 34544644785)) (node (lf 28625477) (lf 6626775655276558) (lf 28625477) (lf 28625477)) (node (lf 202021) (lf 17620151607352) (lf 202021) (lf 202021)))) (node (node (node (lf 70277) (lf 216433) (lf 70277) (lf 70277)) (node (lf 14910510631) (lf 30115190828) (lf 14910510631) (lf 14910510631)) (node (lf 54893259) (lf 15349178200084) (lf 54893259) (lf 54893259)) (node (lf 31869737645) (lf 6204153822991396) (lf 31869737645) (lf 31869737645))) (node (node (lf 27829026447) (lf 51216504) (lf 27829026447) (lf 27829026447)) (node (lf 16016917) (lf 8458841213675566) (lf 16016917) (lf 16016917)) (node (lf 6128983214411523092) (lf 34409070140) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34557252273) (lf 8175441015762982) (lf 34557252273) (lf 34557252273))) (node (node (lf 85667) (lf 25818643514) (lf 85667) (lf 85667)) (node (lf 49108635) (lf 8950874281383994) (lf 49108635) (lf 49108635)) (node (lf 128667) (lf 6626912288924680) (lf 128667) (lf 128667)) (node (lf 13378667731269692) (lf 8316454725253168) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 31317117577) (lf 15417634483240) (lf 31317117577) (lf 31317117577)) (node (lf 30788651653) (lf 26876112968) (lf 30788651653) (lf 30788651653)) (node (lf 29151847) (lf 8597925140658190) (lf 29151847) (lf 29151847)) (node (lf 219445) (lf 8388199470112828) (lf 219445) (lf 219445)))) (node (node (node (lf 39654023) (lf 215421) (lf 39654023) (lf 39654023)) (node (lf 45962895) (lf 8951422158153772) (lf 45962895) (lf 45962895)) (node (lf 6020685853485732878) (lf 16797525927972) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288819947) (lf 8315628480913444) (lf 34288819947) (lf 34288819947))) (node (node (lf 18702447680520) (lf 32271074928) (lf 18702447680520) (lf 18702447680520)) (node (lf 10844766130423828) (lf 12806281786422) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 6165082517612825622) (lf 34423809652) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 8813030826419378) (lf 7330466860392490) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 5299825134215644166) (lf 50412664) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 50689695) (lf 14045667170376) (lf 50689695) (lf 50689695)) (node (lf 130783) (lf 8386818101245960) (lf 130783) (lf 130783)) (node (lf 66975479) (lf 8390122004863024) (lf 66975479) (lf 66975479))) (node (node (lf 25144679083) (lf 8458015774642216) (lf 25144679083) (lf 25144679083)) (node (lf 14112034373) (lf 17482160601164) (lf 14112034373) (lf 14112034373)) (node (lf 16270021161) (lf 8314801699702804) (lf 16270021161) (lf 16270021161)) (node (lf 213321) (lf 8319481066606660) (lf 213321) (lf 213321)))) (node (node (node (lf 27022135943) (lf 58820254) (lf 27022135943) (lf 27022135943)) (node (lf 23802501801) (lf 7049679613228078) (lf 23802501801) (lf 23802501801)) (node (lf 21274189) (lf 34418283562) (lf 21274189) (lf 21274189)) (node (lf 8953285932850350) (lf 8597653215539236) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 48053911) (lf 17477337152552) (lf 48053911) (lf 48053911)) (node (lf 33200369319) (lf 15420590954550) (lf 33200369319) (lf 33200369319)) (node (lf 111193) (lf 6203737748031496) (lf 111193) (lf 111193)) (node (lf 31254071) (lf 8175716430542890) (lf 31254071) (lf 31254071))) (node (node (lf 14103629349) (lf 14596219381838) (lf 14103629349) (lf 14103629349)) (node (lf 66940575) (lf 30118871118) (lf 66940575) (lf 66940575)) (node (lf 120551) (lf 17624165571592) (lf 120551) (lf 120551)) (node (lf 201987) (lf 8599304362041394) (lf 201987) (lf 201987))) (node (node (lf 14645746219) (lf 6415536008748076) (lf 14645746219) (lf 14645746219)) (node (lf 28104298121) (lf 17483234342996) (lf 28104298121) (lf 28104298121)) (node (lf 16524007018664) (lf 8597101312237588) (lf 16524007018664) (lf 16524007018664)) (node (lf 217429) (lf 17624190737512) (lf 217429) (lf 217429))))) (node (node (node (node (lf 99975) (lf 209257) (lf 99975) (lf 99975)) (node (lf 31859235493) (lf 7190416834196524) (lf 31859235493) (lf 31859235493)) (node (lf 53843595) (lf 16246152157192) (lf 53843595) (lf 53843595)) (node (lf 15195216429) (lf 8599300335509524) (lf 15195216429) (lf 15195216429))) (node (node (lf 88709) (lf 26893914147) (lf 88709) (lf 88709)) (node (lf 32664022707) (lf 8458016579948590) (lf 32664022707) (lf 32664022707)) (node (lf 16522794081484) (lf 14526165583932) (lf 16522794081484) (lf 16522794081484)) (node (lf 34557255401) (lf 17623904475172) (lf 34557255401) (lf 34557255401))) (node (node (lf 96917) (lf 17478142458926) (lf 96917) (lf 96917)) (node (lf 48589992) (lf 14044591855674) (lf 48589992) (lf 48589992)) (node (lf 113355) (lf 8174474916549640) (lf 113355) (lf 113355)) (node (lf 33355379) (lf 8315767530480688) (lf 33355379) (lf 33355379))) (node (node (lf 31317118629) (lf 34132786300) (lf 31317118629) (lf 31317118629)) (node (lf 102083) (lf 7262026287585352) (lf 102083) (lf 102083)) (node (lf 26511909) (lf 8597100506931214) (lf 26511909) (lf 26511909)) (node (lf 200999) (lf 8390123078604856) (lf 200999) (lf 200999)))) (node (node (node (lf 76421) (lf 211321) (lf 76421) (lf 76421)) (node (lf 46489259) (lf 17480562048044) (lf 46489259) (lf 46489259)) (node (lf 31864494789) (lf 34418272276) (lf 31864494789) (lf 31864494789)) (node (lf 16317982808236) (lf 7330053738222628) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 14179607584394) (lf 34142519422) (lf 14179607584394) (lf 14179607584394)) (node (lf 30696981) (lf 16522784858158) (lf 30696981) (lf 30696981)) (node (lf 32940337813) (lf 34418296900) (lf 32940337813) (lf 32940337813)) (node (lf 8495820645179568) (lf 8175715893671974) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 5263725831013024772) (lf 14593535027258) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8809037429298330) (lf 14593526114362) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 32815701) (lf 17616112477192) (lf 32815701) (lf 32815701)) (node (lf 13449173917031518) (lf 7331842055243824) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 31321313929) (lf 8949634914874408) (lf 31321313929) (lf 31321313929)) (node (lf 7473132551373956) (lf 8458432923343948) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27037223) (lf 8317824551395342) (lf 27037223) (lf 27037223)) (node (lf 214327) (lf 8389848737566780) (lf 214327) (lf 214327)))) (node (node (node (lf 43851399) (lf 211867) (lf 43851399) (lf 43851399)) (node (lf 62742183) (lf 8953346303516716) (lf 62742183) (lf 62742183)) (node (lf 28105870991) (lf 14523476500522) (lf 28105870991) (lf 28105870991)) (node (lf 32409243311) (lf 6486178557617188) (lf 32409243311) (lf 32409243311))) (node (node (lf 47001235) (lf 34150123134) (lf 47001235) (lf 47001235)) (node (lf 15986880039) (lf 14044590807094) (lf 15986880039) (lf 15986880039)) (node (lf 126681) (lf 6624438387743752) (lf 126681) (lf 126681)) (node (lf 32830069) (lf 8597104265027626) (lf 32830069) (lf 32830069))) (node (node (lf 24606232199) (lf 14595414075464) (lf 24606232199) (lf 24606232199)) (node (lf 66945719) (lf 16519568351304) (lf 66945719) (lf 66945719)) (node (lf 15491736383696) (lf 8316999112361992) (lf 15491736383696) (lf 15491736383696)) (node (lf 34560926433) (lf 17624981366832) (lf 34560926433) (lf 34560926433))) (node (node (lf 31590276779) (lf 15420587284520) (lf 31590276779) (lf 31590276779)) (node (lf 14114132549) (lf 16520354783310) (lf 14114132549) (lf 14114132549)) (node (lf 6489131342348980264) (lf 6204151675507732) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 211277) (lf 17624986609732) (lf 211277) (lf 211277)))) (node (node (node (lf 13766479907972) (lf 34142502014) (lf 13766479907972) (lf 13766479907972)) (node (lf 32392961705) (lf 15418172929070) (lf 32392961705) (lf 32392961705)) (node (lf 15187876425) (lf 14527773057072) (lf 15187876425) (lf 15187876425)) (node (lf 15195757105) (lf 8175715625236516) (lf 15195757105) (lf 15195757105))) (node (node (lf 29207) (lf 13767022252076) (lf 29207) (lf 29207)) (node (lf 48058007) (lf 14180672379958) (lf 48058007) (lf 48058007)) (node (lf 31765065) (lf 6907425195051016) (lf 31765065) (lf 31765065)) (node (lf 64874167) (lf 17617463572522) (lf 64874167) (lf 64874167))) (node (node (lf 7661178377) (lf 27690334286) (lf 7661178377) (lf 7661178377)) (node (lf 17480565746846) (lf 17482446339150) (lf 17480565746846) (lf 17480565746846)) (node (lf 124651) (lf 6203738553337870) (lf 124651) (lf 124651)) (node (lf 218023) (lf 8601228507404338) (lf 218023) (lf 218023))) (node (node (lf 14645746213) (lf 7471067179277356) (lf 14645746213) (lf 14645746213)) (node (lf 28104297097) (lf 34150087800) (lf 28104297097) (lf 28104297097)) (node (lf 29152811) (lf 7330601346556948) (lf 29152811) (lf 29152811)) (node (lf 213335) (lf 17624997619822) (lf 213335) (lf 213335)))))) (node (node (node (node (node (lf 5639) (lf 215387) (lf 5639) (lf 5639)) (node (lf 25412589221) (lf 8948810818018348) (lf 25412589221) (lf 25412589221)) (node (lf 31329718921) (lf 34124396664) (lf 31329718921) (lf 31329718921)) (node (lf 65920747) (lf 7331013663420436) (lf 65920747) (lf 65920747))) (node (node (lf 19682827) (lf 25815500334) (lf 19682827) (lf 19682827)) (node (lf 32397157033) (lf 14044588709934) (lf 32397157033) (lf 32397157033)) (node (lf 30253883085) (lf 16247773255728) (lf 30253883085) (lf 30253883085)) (node (lf 15195230769) (lf 7331840444631076) (lf 15195230769) (lf 15195230769))) (node (node (lf 9857679020795912) (lf 16515801341996) (lf 9857679020795912) (lf 9857679020795912)) (node (lf 31748663) (lf 8951423500331062) (lf 31748663) (lf 31748663)) (node (lf 59093705) (lf 17614233421832) (lf 59093705) (lf 59093705)) (node (lf 16271594041) (lf 8177090820087850) (lf 16271594041) (lf 16271594041))) (node (node (lf 14105727525) (lf 28495640660) (lf 14105727525) (lf 14105727525)) (node (lf 50690737) (lf 17483251645524) (lf 50690737) (lf 50690737)) (node (lf 8530729332999330) (lf 6626088460504078) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 213273) (lf 8316455798995000) (lf 213273) (lf 213273)))) (node (node (node (lf 99987) (lf 197999) (lf 99987) (lf 99987)) (node (lf 6589011495) (lf 12804939609132) (lf 6589011495) (lf 6589011495)) (node (lf 14651005509) (lf 14527764144142) (lf 14651005509) (lf 14651005509)) (node (lf 6561611630827837484) (lf 17624974026772) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 20733455) (lf 27700068430) (lf 20733455) (lf 20733455)) (node (lf 16655124874386) (lf 14042158635054) (lf 16655124874386) (lf 16655124874386)) (node (lf 108227) (lf 16243057796668) (lf 108227) (lf 108227)) (node (lf 34557254377) (lf 8315216432485414) (lf 34557254377) (lf 34557254377))) (node (node (lf 41758351) (lf 14180681292854) (lf 41758351) (lf 41758351)) (node (lf 11056284680610842) (lf 25818626106) (lf 11056284680610842) (lf 11056284680610842)) (node (lf 128735) (lf 6626774849970184) (lf 128735) (lf 128735)) (node (lf 65922747) (lf 8316179847344176) (lf 65922747) (lf 65922747))) (node (node (lf 31321313959) (lf 8948672842192936) (lf 31321313959) (lf 31321313959)) (node (lf 5840188786643076100) (lf 8458432386473032) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64346853) (lf 8597650262749198) (lf 64346853) (lf 64346853)) (node (lf 203051) (lf 8176268602279996) (lf 203051) (lf 203051)))) (node (node (node (lf 51726981) (lf 219513) (lf 51726981) (lf 51726981)) (node (lf 32124526247) (lf 8950872402335788) (lf 32124526247) (lf 32124526247)) (node (lf 62233285) (lf 15349182394404) (lf 62233285) (lf 62233285)) (node (lf 15195741743) (lf 17615046071332) (lf 15195741743) (lf 15195741743))) (node (node (lf 25103) (lf 27431596108) (lf 25103) (lf 25103)) (node (lf 30700069) (lf 16516060864558) (lf 30700069) (lf 30700069)) (node (lf 8600133718083732) (lf 16386429344872) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 30729779) (lf 17623368126502) (lf 30729779) (lf 30729779))) (node (node (lf 8033879178167428) (lf 17479753071674) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 32799277) (lf 17484860685370) (lf 32799277) (lf 32799277)) (node (lf 58043085) (lf 8316174478635016) (lf 58043085) (lf 58043085)) (node (lf 34560931575) (lf 8317829114798128) (lf 34560931575) (lf 34560931575))) (node (node (lf 8175442375036040) (lf 25813905448) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 54366919) (lf 30118312012) (lf 54366919) (lf 54366919)) (node (lf 64872167) (lf 17624972453902) (lf 64872167) (lf 64872167)) (node (lf 222127) (lf 17623910766652) (lf 222127) (lf 222127)))) (node (node (node (lf 4615) (lf 221567) (lf 4615) (lf 4615)) (node (lf 12869165) (lf 7190142224722990) (lf 12869165) (lf 12869165)) (node (lf 7825252091006094) (lf 15349720840234) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288291535) (lf 8597240898675748) (lf 34288291535) (lf 34288291535))) (node (node (lf 55913107) (lf 14041363290152) (lf 55913107) (lf 55913107)) (node (lf 24878343847) (lf 25817575478) (lf 24878343847) (lf 24878343847)) (node (lf 114375) (lf 17611280620552) (lf 114375) (lf 114375)) (node (lf 64349396) (lf 8597241703982122) (lf 64349396) (lf 64349396))) (node (node (lf 8104385361822854) (lf 14183634082892) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 49114783) (lf 14595959859276) (lf 49114783) (lf 49114783)) (node (lf 54887) (lf 8388192490790920) (lf 54887) (lf 54887)) (node (lf 34560663744) (lf 17616928796722) (lf 34560663744) (lf 34560663744))) (node (node (lf 8245948290253962) (lf 8458840408369192) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 5912387943877872708) (lf 30120407124) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31332864681) (lf 8596688995374100) (lf 31332864681) (lf 31332864681)) (node (lf 210255) (lf 17623916009552) (lf 210255) (lf 210255))))) (node (node (node (node (lf 71301) (lf 200035) (lf 71301) (lf 71301)) (node (lf 62216875) (lf 7260510700989484) (lf 62216875) (lf 62216875)) (node (lf 8177644761352328) (lf 14523467587592) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61707947) (lf 6909076073117716) (lf 61707947) (lf 61707947))) (node (node (lf 104075) (lf 26222881846) (lf 104075) (lf 104075)) (node (lf 16518490709160) (lf 16518489890862) (lf 16518490709160) (lf 16518490709160)) (node (lf 32405562063) (lf 34415140912) (lf 32405562063) (lf 32405562063)) (node (lf 12955629021863984) (lf 8317827504185380) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 79499) (lf 25815497774) (lf 79499) (lf 79499)) (node (lf 29225) (lf 16517133557814) (lf 29225) (lf 29225)) (node (lf 63069) (lf 7329775102217224) (lf 63069) (lf 63069)) (node (lf 13237654830231608) (lf 17623369175082) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 7663276553) (lf 58801276) (lf 7663276553) (lf 7663276553)) (node (lf 67470001) (lf 34150121598) (lf 67470001) (lf 67470001)) (node (lf 27576901) (lf 7330050785432590) (lf 27576901) (lf 27576901)) (node (lf 220441) (lf 8317005554812984) (lf 220441) (lf 220441)))) (node (node (node (lf 9710085) (lf 211313) (lf 9710085) (lf 9710085)) (node (lf 14911036967) (lf 14044588185644) (lf 14911036967) (lf 14911036967)) (node (lf 11688645606021706) (lf 14522665423892) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32408718029) (lf 6626091413294116) (lf 32408718029) (lf 32408718029))) (node (node (lf 23529856647) (lf 32262669936) (lf 23529856647) (lf 23529856647)) (node (lf 14968341) (lf 14179597589550) (lf 14968341) (lf 14968341)) (node (lf 15725791765) (lf 16383604743228) (lf 15725791765) (lf 15725791765)) (node (lf 34557254321) (lf 8315628749348902) (lf 34557254321) (lf 34557254321))) (node (node (lf 22051) (lf 24469106742) (lf 22051) (lf 22051)) (node (lf 25416263339) (lf 15420592003130) (lf 25416263339) (lf 25416263339)) (node (lf 108187) (lf 8315624722817032) (lf 108187) (lf 108187)) (node (lf 13378667733375068) (lf 6909079831214128) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 31319216805) (lf 7259960408300584) (lf 31319216805) (lf 31319216805)) (node (lf 30789702341) (lf 16519549476936) (lf 30789702341) (lf 30789702341)) (node (lf 64342693) (lf 8175712672446478) (lf 64342693) (lf 64342693)) (node (lf 198961) (lf 17618542037052) (lf 198961) (lf 198961)))) (node (node (node (lf 10235399) (lf 211325) (lf 10235399) (lf 10235399)) (node (lf 45962919) (lf 15421662079020) (lf 45962919) (lf 45962919)) (node (lf 14919441935) (lf 15972892200996) (lf 14919441935) (lf 14919441935)) (node (lf 6597218146260130862) (lf 6908253586874404) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 41481) (lf 27700033614) (lf 41481) (lf 41481)) (node (lf 30702101) (lf 17478134069294) (lf 30702101) (lf 30702101)) (node (lf 60999) (lf 16799283079276) (lf 60999) (lf 60999)) (node (lf 65924851) (lf 6486041923969066) (lf 65924851) (lf 65924851))) (node (node (lf 7394316839) (lf 28504570964) (lf 7394316839) (lf 7394316839)) (node (lf 25819444396) (lf 24997064762) (lf 25819444396) (lf 25819444396)) (node (lf 65119) (lf 7331286930716680) (lf 65119) (lf 65119)) (node (lf 67501815) (lf 8319478382252080) (lf 67501815) (lf 67501815))) (node (node (lf 5372024291182269986) (lf 7261747114709032) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 54365831) (lf 8953350598484044) (lf 54365831) (lf 54365831)) (node (lf 8671741968485542) (lf 6485214337452052) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 206149) (lf 8317831799152708) (lf 206149) (lf 206149)))) (node (node (node (lf 37385) (lf 26894744648) (lf 37385) (lf 37385)) (node (lf 29647405) (lf 12530330135598) (lf 29647405) (lf 29647405)) (node (lf 107089) (lf 16246161070122) (lf 107089) (lf 107089)) (node (lf 8460704723606702) (lf 8175440747327524) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 41758355) (lf 16515264471080) (lf 41758355) (lf 41758355)) (node (lf 48590487) (lf 13768355516470) (lf 48590487) (lf 48590487)) (node (lf 102039) (lf 17612085929992) (lf 102039) (lf 102039)) (node (lf 126583) (lf 17616926699562) (lf 126583) (lf 126583))) (node (node (lf 6587436581) (lf 27421896780) (lf 6587436581) (lf 6587436581)) (node (lf 66942623) (lf 27430811724) (lf 66942623) (lf 66942623)) (node (lf 124645) (lf 17623360262152) (lf 124645) (lf 124645)) (node (lf 34556985536) (lf 8597929972496434) (lf 34556985536) (lf 34556985536))) (node (node (lf 14642600491) (lf 16515254509608) (lf 14642600491) (lf 14642600491)) (node (lf 28104298181) (lf 8953351672225876) (lf 28104298181) (lf 28104298181)) (node (lf 8460291869348008) (lf 6626776460582932) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 211285) (lf 8601235755161704) (lf 211285) (lf 211285))))) (node (node (node (node (lf 71303) (lf 201065) (lf 71303) (lf 71303)) (node (lf 49636013) (lf 12530062748716) (lf 49636013) (lf 49636013)) (node (lf 20748875) (lf 15349711927304) (lf 20748875) (lf 20748875)) (node (lf 15195228749) (lf 8597925945964564) (lf 15195228749) (lf 15195228749))) (node (node (lf 53302923) (lf 14182433463354) (lf 53302923) (lf 53302923)) (node (lf 30176819) (lf 7191379175313454) (lf 30176819) (lf 30176819)) (node (lf 32405562057) (lf 34418287666) (lf 32405562057) (lf 32405562057)) (node (lf 34557255405) (lf 17623367602212) (lf 34557255405) (lf 34557255405))) (node (node (lf 49102491) (lf 16516069777454) (lf 49102491) (lf 49102491)) (node (lf 25952612009) (lf 17479207809078) (lf 25952612009) (lf 25952612009)) (node (lf 6237280849675981850) (lf 6626362533106696) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 128635) (lf 17624979793962) (lf 128635) (lf 128635))) (node (node (lf 23800925861) (lf 17487000829040) (lf 23800925861) (lf 23800925861)) (node (lf 17618139443376) (lf 50395256) (lf 17618139443376) (lf 17618139443376)) (node (lf 28625445) (lf 7330463102296078) (lf 28625445) (lf 28625445)) (node (lf 207141) (lf 8319479455993912) (lf 207141) (lf 207141)))) (node (node (node (lf 39129733) (lf 218023) (lf 39129733) (lf 39129733)) (node (lf 14910510607) (lf 16518489366572) (lf 14910510607) (lf 14910510607)) (node (lf 53843653) (lf 16246155302932) (lf 53843653) (lf 53843653)) (node (lf 16524545476812) (lf 6274522567693348) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 11978432910470) (lf 50415228) (lf 11978432910470) (lf 11978432910470)) (node (lf 30702131) (lf 14591914453038) (lf 30702131) (lf 30702131)) (node (lf 6128982939130169364) (lf 34418292796) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 32407659185) (lf 17616925650982) (lf 32407659185) (lf 32407659185))) (node (node (lf 87715) (lf 13768901300282) (lf 87715) (lf 87715)) (node (lf 65894059) (lf 8951011720338490) (lf 65894059) (lf 65894059)) (node (lf 8811378329097370) (lf 7330599735944200) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 6849877879488034876) (lf 8386823469955120) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 24876765833) (lf 12529524829224) (lf 24876765833) (lf 24876765833)) (node (lf 30791801541) (lf 17481623728200) (lf 30791801541) (lf 30791801541)) (node (lf 27577895) (lf 17617456232462) (lf 27577895) (lf 27577895)) (node (lf 220469) (lf 8599305704218684) (lf 220469) (lf 220469)))) (node (node (node (lf 43848327) (lf 217469) (lf 43848327) (lf 43848327)) (node (lf 62742187) (lf 16522784333868) (lf 62742187) (lf 62742187)) (node (lf 6020685853485730830) (lf 34415134756) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32409245391) (lf 8385997225615396) (lf 32409245391) (lf 32409245391))) (node (node (lf 75283) (lf 58820216) (lf 75283) (lf 75283)) (node (lf 93751) (lf 12806282834998) (lf 93751) (lf 93751)) (node (lf 111315) (lf 5780013451320328) (lf 111315) (lf 111315)) (node (lf 125557) (lf 8174891796815914) (lf 125557) (lf 125557))) (node (node (lf 5299825683971458054) (lf 50412668) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 66945723) (lf 14183106124872) (lf 66945723) (lf 66945723)) (node (lf 114335) (lf 8597924335351816) (lf 114335) (lf 114335)) (node (lf 66975471) (lf 8601228238968880) (lf 66975471) (lf 66975471))) (node (node (lf 31587130027) (lf 13766475419688) (lf 31587130027) (lf 31587130027)) (node (lf 9816541705) (lf 8951426721556558) (lf 9816541705) (lf 9816541705)) (node (lf 15194165801) (lf 8596276678510612) (lf 15194165801) (lf 15194165801)) (node (lf 214345) (lf 8600956045414468) (lf 214345) (lf 214345)))) (node (node (node (lf 27022135941) (lf 32263453808) (lf 27022135941) (lf 27022135941)) (node (lf 25950510765) (lf 7190417102631982) (lf 25950510765) (lf 25950510765)) (node (lf 15187877449) (lf 14525088692272) (lf 15187877449) (lf 15187877449)) (node (lf 123505) (lf 17616925126692) (lf 123505) (lf 123505))) (node (node (lf 48049799) (lf 11980315843628) (lf 48049799) (lf 48049799)) (node (lf 48064167) (lf 14043232376886) (lf 48064167) (lf 48064167)) (node (lf 23374409) (lf 6274106492733448) (lf 23374409) (lf 23374409)) (node (lf 33353271) (lf 8316453919946794) (lf 33353271) (lf 33353271))) (node (node (lf 7663276583) (lf 30118853710) (lf 7663276583) (lf 7663276583)) (node (lf 66936479) (lf 16520373657678) (lf 66936479) (lf 66936479)) (node (lf 124647) (lf 17624970881032) (lf 124647) (lf 124647)) (node (lf 203659) (lf 17620150034482) (lf 203659) (lf 203659))) (node (node (lf 8200149541) (lf 7048854711065644) (lf 8200149541) (lf 8200149541)) (node (lf 31325523593) (lf 32271038576) (lf 31325523593) (lf 31325523593)) (node (lf 120427) (lf 17615847186452) (lf 120427) (lf 120427)) (node (lf 218453) (lf 17624996046952) (lf 218453) (lf 218453))))) (node (node (node (node (lf 75403) (lf 199021) (lf 75403) (lf 75403)) (node (lf 62216869) (lf 7260785578898476) (lf 62216869) (lf 62216869)) (node (lf 61710027) (lf 16383591111688) (lf 61710027) (lf 61710027)) (node (lf 16805829165) (lf 17620142170132) (lf 16805829165) (lf 16805829165))) (node (node (lf 105093) (lf 26893914179) (lf 105093) (lf 105093)) (node (lf 32662972051) (lf 13767281774638) (lf 32662972051) (lf 32662972051)) (node (lf 16522794081480) (lf 14527776202812) (lf 16522794081480) (lf 16522794081480)) (node (lf 32409244337) (lf 17624172911652) (lf 32409244337) (lf 32409244337))) (node (node (lf 113301) (lf 12806291747894) (lf 113301) (lf 113301)) (node (lf 25818393768) (lf 14594347673658) (lf 25818393768) (lf 25818393768)) (node (lf 128733) (lf 8315212405953544) (lf 128733) (lf 128733)) (node (lf 33355323) (lf 8597242509288496) (lf 33355323) (lf 33355323))) (node (node (lf 24876765863) (lf 6415398032922664) (lf 24876765863) (lf 24876765863)) (node (lf 104131) (lf 15420595673160) (lf 104131) (lf 104131)) (node (lf 62247653) (lf 17615845613582) (lf 62247653) (lf 62247653)) (node (lf 202023) (lf 8601229312710712) (lf 202023) (lf 202023)))) (node (node (node (lf 84613) (lf 213369) (lf 84613) (lf 84613)) (node (lf 23802500751) (lf 13767012290604) (lf 23802500751) (lf 23802500751)) (node (lf 54893253) (lf 14522669618212) (lf 54893253) (lf 54893253)) (node (lf 16524543891628) (lf 8174478674646052) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 14179607584390) (lf 30117299784) (lf 14179607584390) (lf 14179607584390)) (node (lf 16020005) (lf 30110445614) (lf 16020005) (lf 16020005)) (node (lf 32939281045) (lf 15971293122640) (lf 32939281045) (lf 32939281045)) (node (lf 9023792654426288) (lf 8316453383075878) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 30781297317) (lf 30113610810) (lf 30781297317) (lf 30781297317)) (node (lf 96829) (lf 8951424037201978) (lf 96829) (lf 96829)) (node (lf 32815693) (lf 6627324605788168) (lf 32815693) (lf 32815693)) (node (lf 26267917806686) (lf 8176266991667248) (lf 26267917806686) (lf 26267917806686))) (node (node (lf 6486041818646664) (lf 13769709228072) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 8036082504795268) (lf 8951014136257612) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62771943) (lf 8388193296097294) (lf 62771943) (lf 62771943)) (node (lf 220471) (lf 8600954971672636) (lf 220471) (lf 220471)))) (node (node (node (lf 52240007) (lf 213375) (lf 52240007) (lf 52240007)) (node (lf 32123997839) (lf 23118016556) (lf 32123997839) (lf 32123997839)) (node (lf 32132931215) (lf 15348110221354) (lf 32132931215) (lf 32132931215)) (node (lf 34288819919) (lf 6626916047021092) (lf 34288819919) (lf 34288819919))) (node (node (lf 7400970914441363) (lf 11842340018216) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7395364375) (lf 14182029761590) (lf 7395364375) (lf 7395364375)) (node (lf 111255) (lf 6905913366551560) (lf 111255) (lf 111255)) (node (lf 31779413) (lf 17615852953642) (lf 31779413) (lf 31779413))) (node (node (lf 31048683143) (lf 16519559438408) (lf 31048683143) (lf 31048683143)) (node (lf 50683551) (lf 26893938760) (lf 50683551) (lf 50683551)) (node (lf 17622443342040) (lf 8598474091169800) (lf 17622443342040) (lf 17622443342040)) (node (lf 34560926401) (lf 6627330242932786) (lf 34560926401) (lf 34560926401))) (node (node (lf 6556273527833738) (lf 8458290652551208) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 10890807817) (lf 16520355831886) (lf 10890807817) (lf 10890807817)) (node (lf 6489412817325690920) (lf 6274520420209684) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 212301) (lf 8319482677219408) (lf 212301) (lf 212301)))) (node (node (node (lf 26887656070) (lf 25813927464) (lf 26887656070) (lf 26887656070)) (node (lf 32397157039) (lf 8457054507267118) (lf 32397157039) (lf 32397157039)) (node (lf 21273161) (lf 15352406777904) (lf 21273161) (lf 21273161)) (node (lf 15195755089) (lf 8316453114640420) (lf 15195755089) (lf 15195755089))) (node (node (lf 10761) (lf 14041900161068) (lf 10761) (lf 10761)) (node (lf 64843431) (lf 8951011183467574) (lf 64843431) (lf 64843431)) (node (lf 45641) (lf 7329637663262728) (lf 45641) (lf 45641)) (node (lf 66973415) (lf 7331841249937450) (lf 66973415) (lf 66973415))) (node (node (lf 14107824679) (lf 17482437426254) (lf 14107824679) (lf 14107824679)) (node (lf 17480565742750) (lf 30120443988) (lf 17480565742750) (lf 17480565742750)) (node (lf 120515) (lf 6625951021549582) (lf 120515) (lf 120515)) (node (lf 220075) (lf 17624981891122) (lf 220075) (lf 220075))) (node (node (lf 10562741395806762) (lf 15416561785900) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 31325522569) (lf 34150087804) (lf 31325522569) (lf 31325522569)) (node (lf 62773995) (lf 8315763772384276) (lf 62773995) (lf 62773995)) (lf 214359))))) (node (node (node (node (node (lf 34311) (lf 207763) (lf 34311) (lf 34311)) (node (lf 45438629) (lf 13218612276268) (lf 45438629) (lf 45438629)) (node (lf 8177645701663940) (lf 14521856968712) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62772939) (lf 8316176089247764) (lf 62772939) (lf 62772939))) (node (node (lf 73355) (lf 26222877742) (lf 73355) (lf 73355)) (node (lf 13217941772456) (lf 14182027664430) (lf 13217941772456) (lf 13217941772456)) (node (lf 32401366733) (lf 16383601597488) (lf 32401366733) (lf 32401366733)) (node (lf 15195218481) (lf 8176265381054500) (lf 15195218481) (lf 15195218481))) (node (node (lf 15480331) (lf 23126929452) (lf 15480331) (lf 15480331)) (node (lf 14970409) (lf 30112542774) (lf 14970409) (lf 14970409)) (node (lf 30121765064) (lf 6203875186985992) (lf 30121765064) (lf 30121765064)) (node (lf 16271069753) (lf 8317828309491754) (lf 16271069753) (lf 16271069753))) (node (node (lf 7661177353) (lf 17483242732628) (lf 7661177353) (lf 7661177353)) (node (lf 67470013) (lf 32271073392) (lf 67470013) (lf 67470013)) (node (lf 117349) (lf 8385307078052878) (lf 117349) (lf 117349)) (node (lf 214297) (lf 8386824543696952) (lf 214297) (lf 214297)))) (node (node (node (lf 6836920372497540) (lf 201071) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6589011471) (lf 12804940657708) (lf 6589011471) (lf 6589011471)) (node (lf 5984586550283113540) (lf 15352397864974) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32408721101) (lf 5992772710976548) (lf 32408721101) (lf 32408721101))) (node (node (lf 23529856651) (lf 28505374804) (lf 23529856651) (lf 23529856651)) (node (lf 8527424342803602) (lf 14042159683630) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 124627) (lf 16246165788732) (lf 124627) (lf 124627)) (node (lf 32408720081) (lf 6486041387098150) (lf 32408720081) (lf 32408720081))) (node (node (lf 15277104901262) (lf 14592998156342) (lf 15277104901262) (lf 15277104901262)) (node (lf 49641139) (lf 17480565718074) (lf 49641139) (lf 49641139)) (node (lf 114331) (lf 6908249828777992) (lf 114331) (lf 114331)) (node (lf 65918651) (lf 8386548592046128) (lf 65918651) (lf 65918651))) (node (node (lf 31317118601) (lf 13217537481768) (lf 31317118601) (lf 31317118601)) (node (lf 5840189336398889988) (lf 14595405162568) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62245573) (lf 17616919359502) (lf 62245573) (lf 62245573)) (node (lf 208171) (lf 8317006091683900) (lf 208171) (lf 208171)))) (node (node (node (lf 69127) (lf 221561) (lf 69127) (lf 69127)) (node (lf 46489231) (lf 14179329154092) (lf 46489231) (lf 46489231)) (node (lf 62241485) (lf 14525085546532) (lf 62241485) (lf 62241485)) (node (lf 17074789935) (lf 6274934884556836) (lf 17074789935) (lf 17074789935))) (node (node (lf 41487) (lf 14596229081166) (lf 41487) (lf 41487)) (node (lf 30700053) (lf 8953346571952174) (lf 30700053) (lf 30700053)) (node (lf 48729) (lf 34420663912) (lf 48729) (lf 48729)) (node (lf 64875251) (lf 17623904999462) (lf 64875251) (lf 64875251))) (node (node (lf 15690632610948) (lf 26893958216) (lf 15690632610948) (lf 15690632610948)) (node (lf 50690747) (lf 16517670428730) (lf 50690747) (lf 50690747)) (node (lf 113365) (lf 8597649457442824) (lf 113365) (lf 113365)) (node (lf 34560931567) (lf 8388197859500080) (lf 34560931567) (lf 34560931567))) (node (node (lf 8175442375035016) (lf 25813907496) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 60658375) (lf 17484865403980) (lf 60658375) (lf 60658375)) (node (lf 62770855) (lf 5992633124538388) (lf 62770855) (lf 62770855)) (node (lf 198981) (lf 8601367288536124) (lf 198981) (lf 198981)))) (node (node (node (lf 19141127) (lf 26221296698) (lf 19141127) (lf 19141127)) (node (lf 12869161) (lf 7260510969424942) (lf 12869161) (lf 12869161)) (node (lf 8389164252632206) (lf 14526160865322) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288279215) (lf 17616119817252) (lf 34288279215) (lf 34288279215))) (node (node (lf 55913093) (lf 14178802244648) (lf 55913093) (lf 55913093)) (node (lf 24878343831) (lf 25817577526) (lf 24878343831) (lf 24878343831)) (node (lf 126687) (lf 6624850704607240) (lf 126687) (lf 126687)) (node (lf 32946899156) (lf 6627329169190954) (lf 32946899156) (lf 32946899156))) (node (node (lf 8104935117636742) (lf 14595950946380) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 66942647) (lf 30118346828) (lf 66942647) (lf 66942647)) (node (lf 6381115388755739682) (lf 8599298724896776) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34560655552) (lf 8175717504284722) (lf 34560655552) (lf 34560655552))) (node (node (lf 88621) (lf 14591109146664) (lf 88621) (lf 88621)) (node (lf 5911824443228325896) (lf 30120409172) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 32407655081) (lf 17615041877012) (lf 32407655081) (lf 32407655081)) (node (lf 215375) (lf 17624184446032) (lf 215375) (lf 215375))))) (node (node (node (node (lf 75397) (lf 202083) (lf 75397) (lf 75397)) (node (lf 25413638821) (lf 7471616935095340) (lf 25413638821) (lf 25413638821)) (node (lf 8177645701663880) (lf 15348101308424) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 8812479994762410) (lf 7331288541329428) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 44899979) (lf 30115982390) (lf 44899979) (lf 44899979)) (node (lf 16518490708136) (lf 25815478318) (lf 16518490708136) (lf 16518490708136)) (node (lf 30253882057) (lf 34418286640) (lf 30253882057) (lf 30253882057)) (node (lf 12955629020815408) (lf 8599302482993188) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 95899) (lf 14042168596526) (lf 95899) (lf 95899)) (node (lf 31748649) (lf 16517134606390) (lf 31748649) (lf 31748649)) (node (lf 47643) (lf 8174200038640648) (lf 47643) (lf 47643)) (node (lf 6777679273082794040) (lf 8390121199556650) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 14107828777) (lf 34150104190) (lf 14107828777) (lf 14107828777)) (node (lf 25953661617) (lf 32262647920) (lf 25953661617) (lf 25953661617)) (node (lf 27576869) (lf 8315213211259918) (lf 27576869) (lf 27576869)) (node (lf 198949) (lf 17618540988472) (lf 198949) (lf 198949)))) (node (node (node (lf 18098693) (lf 213361) (lf 18098693) (lf 18098693)) (node (lf 14911036943) (lf 14182027140140) (lf 14911036943) (lf 14911036943)) (node (lf 11688645606021700) (lf 14523470733332) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 32408717997) (lf 8174203796737060) (lf 32408717997) (lf 32408717997))) (node (node (lf 27824823943) (lf 32263471216) (lf 27824823943) (lf 27824823943)) (node (lf 30700083) (lf 14179598638126) (lf 30700083) (lf 30700083)) (node (lf 6128983214411523140) (lf 34409063996) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32408707761) (lf 17615851905062) (lf 32408707761) (lf 32408707761))) (node (node (lf 26147) (lf 24469108790) (lf 26147) (lf 26147)) (node (lf 49112747) (lf 14043769247802) (lf 49112747) (lf 49112747)) (node (lf 128715) (lf 8597099701624840) (lf 128715) (lf 128715)) (node (lf 13378667733375036) (lf 7331292299425840) (lf 13378667733375036) (lf 13378667733375036))) (node (node (lf 24874666633) (lf 15416560737320) (lf 24874666633) (lf 24874666633)) (node (lf 30791799493) (lf 16519550525512) (lf 30791799493) (lf 30791799493)) (node (lf 60132005) (lf 8316450161850382) (lf 60132005) (lf 60132005)) (node (lf 211253) (lf 8177093236006972) (lf 211253) (lf 211253)))) (node (node (node (lf 18632199) (lf 212349) (lf 18632199) (lf 18632199)) (node (lf 23533014671) (lf 8458840945240108) (lf 23533014671) (lf 23533014671)) (node (lf 6020685853485732934) (lf 16246159497252) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 6597710796860988462) (lf 7330466055086116) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 21258761) (lf 17482447125582) (lf 21258761) (lf 21258761)) (node (lf 30689813) (lf 13219151770678) (lf 30689813) (lf 30689813)) (node (lf 36375) (lf 34421712492) (lf 36375) (lf 36375)) (node (lf 64874163) (lf 6626779413372970) (lf 64874163) (lf 64874163))) (node (node (lf 5298136284355380230) (lf 58818718) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 50689719) (lf 17479744679994) (lf 50689719) (lf 50689719)) (node (lf 115423) (lf 8175711867140104) (lf 115423) (lf 115423)) (node (lf 67501807) (lf 8389847126954032) (lf 67501807) (lf 67501807))) (node (node (lf 5372023466279846922) (lf 7472853348814888) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8106588688450694) (lf 27412983884) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 119401) (lf 6625951826855956) (lf 119401) (lf 119401)) (node (lf 209221) (lf 8599306777960516) (lf 209221) (lf 209221)))) (node (node (node (lf 19157513) (lf 27431615564) (lf 19157513) (lf 19157513)) (node (lf 29647401) (lf 12530331184174) (lf 29647401) (lf 29647401)) (node (lf 10892384841) (lf 16795916888106) (lf 10892384841) (lf 10892384841)) (node (lf 8953355324464302) (lf 8316178236731428) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 48049811) (lf 22590058536) (lf 48049811) (lf 48049811)) (node (lf 64844471) (lf 8950598866604086) (lf 64844471) (lf 64844471)) (node (lf 126615) (lf 5851894024521736) (lf 126615) (lf 126615)) (node (lf 33354359) (lf 6909079025907754) (lf 33354359) (lf 33354359))) (node (node (lf 7661178405) (lf 27421898828) (lf 7661178405) (lf 7661178405)) (node (lf 48062111) (lf 17482177903692) (lf 48062111) (lf 48062111)) (node (lf 117443) (lf 8601222870259720) (lf 117443) (lf 117443)) (node (lf 199555) (lf 17617465669682) (lf 199555) (lf 199555))) (node (node (lf 8199099941) (lf 22581145640) (lf 8199099941) (lf 8199099941)) (node (lf 27030030985) (lf 28486725716) (lf 27030030985) (lf 27030030985)) (node (lf 16042568028328) (lf 7330463907602452) (lf 16042568028328) (lf 16042568028328)) (node (lf 212309) (lf 17623922301032) (lf 212309) (lf 212309))))) (node (node (node (node (lf 75399) (lf 202089) (lf 75399) (lf 75399)) (node (lf 62218925) (lf 8949360573836332) (lf 62218925) (lf 62218925)) (node (lf 54368971) (lf 15971274248200) (lf 54368971) (lf 54368971)) (node (lf 16806894157) (lf 17617457805332) (lf 16806894157) (lf 16806894157))) (node (node (lf 88715) (lf 30115984442) (lf 88715) (lf 88715)) (node (lf 7933290003) (lf 7261747920015406) (lf 7933290003) (lf 7933290003)) (node (lf 15421268400328) (lf 16246164740152) (lf 15421268400328) (lf 15421268400328)) (node (lf 32409246417) (lf 8390120394250276) (lf 32409246417) (lf 32409246417))) (node (node (lf 79509) (lf 23395364910) (lf 79509) (lf 79509)) (node (lf 25818393768) (lf 17479207811126) (lf 25818393768) (lf 25818393768)) (node (lf 114397) (lf 6907837511914504) (lf 114397) (lf 114397)) (node (lf 33356411) (lf 6486180168229936) (lf 33356411) (lf 33356411))) (node (node (lf 24874667685) (lf 41482360) (lf 24874667685) (lf 24874667685)) (node (lf 35395) (lf 34141699192) (lf 35395) (lf 35395)) (node (lf 30722629) (lf 8315625528123406) (lf 30722629) (lf 30722629)) (node (lf 208165) (lf 8389848200695864) (lf 208165) (lf 208165)))) (node (node (node (lf 43324037) (lf 219505) (lf 43324037) (lf 43324037)) (node (lf 14910508559) (lf 25814954028) (lf 14910508559) (lf 14910508559)) (node (lf 62233291) (lf 16797521733652) (lf 62233291) (lf 62233291)) (node (lf 16524545476780) (lf 6485628801799204) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 14177456166022) (lf 51216508) (lf 14177456166022) (lf 14177456166022)) (node (lf 13388309) (lf 14591915501614) (lf 13388309) (lf 13388309)) (node (lf 6128983214008076308) (lf 16246167885892) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 34557239985) (lf 6909078489036838) (lf 34557239985) (lf 34557239985))) (node (node (lf 91811) (lf 14043779209274) (lf 91811) (lf 91811)) (node (lf 25145726619) (lf 15421665749050) (lf 25145726619) (lf 25145726619)) (node (lf 113245) (lf 8315762161771528) (lf 113245) (lf 113245)) (node (lf 13378666925963324) (lf 8597929704060976) (lf 13378666925963324) (lf 13378666925963324))) (node (node (lf 31321318057) (lf 15418171356200) (lf 31321318057) (lf 31321318057)) (node (lf 28642216581) (lf 17481623730248) (lf 28642216581) (lf 28642216581)) (node (lf 29150759) (lf 7331837491841038) (lf 29150759) (lf 29150759)) (node (lf 210231) (lf 17620152655932) (lf 210231) (lf 210231)))) (node (node (node (lf 52236935) (lf 219517) (lf 52236935) (lf 52236935)) (node (lf 32123999887) (lf 17484857015340) (lf 32123999887) (lf 32123999887)) (node (lf 32132931275) (lf 34418280484) (lf 32132931275) (lf 32132931275)) (node (lf 32409245359) (lf 8597103459721252) (lf 32409245359) (lf 32409245359))) (node (node (lf 40708755) (lf 58803836) (lf 40708755) (lf 40708755)) (node (lf 7664854567) (lf 8949636793922614) (lf 7664854567) (lf 7664854567)) (node (lf 114393) (lf 6202225919532040) (lf 114393) (lf 114393)) (node (lf 30729813) (lf 8315629286219818) (lf 30729813) (lf 30729813))) (node (node (lf 24607806119) (lf 34141715582) (lf 24607806119) (lf 24607806119)) (node (lf 50687663) (lf 14595422988360) (lf 50687663) (lf 50687663)) (node (lf 34553049809) (lf 17617454659592) (lf 34553049809) (lf 34553049809)) (node (lf 66973423) (lf 17623907620912) (lf 66973423) (lf 66973423))) (node (node (lf 31590275755) (lf 13766476468264) (lf 31590275755) (lf 31590275755)) (node (lf 14114132551) (lf 16522793246798) (lf 14114132551) (lf 14114132551)) (node (lf 16267907625) (lf 17614236567572) (lf 16267907625) (lf 16267907625)) (node (lf 216393) (lf 17623912863812) (lf 216393) (lf 216393)))) (node (node (node (lf 22584560772) (lf 51199096) (lf 22584560772) (lf 22584560772)) (node (lf 32392961709) (lf 7260785847333934) (lf 32392961709) (lf 32392961709)) (node (lf 21274185) (lf 15349722413104) (lf 21274185) (lf 21274185)) (node (lf 15195757161) (lf 6909078220601380) (lf 15195757161) (lf 15195757161))) (node (node (lf 11797) (lf 12530071661612) (lf 11797) (lf 11797)) (node (lf 64843443) (lf 14043233425462) (lf 64843443) (lf 64843443)) (node (lf 31765077) (lf 6485212726839304) (lf 31765077) (lf 31765077)) (node (lf 31247927) (lf 8386822664648746) (lf 31247927) (lf 31247927))) (node (node (lf 6587436553) (lf 16520364744782) (lf 6587436553) (lf 6587436553)) (node (lf 13219151830174) (lf 27699245134) (lf 13219151830174) (lf 13219151830174)) (node (lf 118467) (lf 17612087502862) (lf 118467) (lf 118467)) (node (lf 208131) (lf 17623371272242) (lf 208131) (lf 208131))) (node (node (lf 14642600485) (lf 7189592200469548) (lf 14642600485) (lf 14642600485)) (node (lf 29180138181) (lf 17487018130544) (lf 29180138181) (lf 29180138181)) (node (lf 29153899) (lf 6486176410133524) (lf 29153899) (lf 29153899)) (node (lf 221525) (lf 17624191786092) (lf 221525) (lf 221525))))) (node (node (node (node (lf 83595) (lf 200045) (lf 83595) (lf 83595)) (node (lf 62225069) (lf 7471891813004332) (lf 62225069) (lf 62225069)) (node (lf 54367883) (lf 16785836391944) (lf 54367883) (lf 54367883)) (node (lf 6561611630829422636) (lf 17623363407892) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 105133) (lf 26894762056) (lf 105133) (lf 105133)) (node (lf 12806297306258) (lf 8950597792862254) (lf 12806297306258) (lf 12806297306258)) (node (lf 16522794080456) (lf 15352409923644) (lf 16522794080456) (lf 16522794080456)) (node (lf 34557255377) (lf 17624978221092) (lf 34557255377) (lf 34557255377))) (node (node (lf 113341) (lf 25817594934) (lf 113341) (lf 113341)) (node (lf 50426536) (lf 30115198010) (lf 50426536) (lf 50426536)) (node (lf 113307) (lf 17615038731272) (lf 113307) (lf 113307)) (node (lf 66975475) (lf 17616122962992) (lf 66975475) (lf 66975475))) (node (node (lf 23800925833) (lf 13217269045288) (lf 23800925833) (lf 23800925833)) (node (lf 100933) (lf 8458294947518536) (lf 100933) (lf 100933)) (node (lf 64344805) (lf 8386131711779854) (lf 64344805) (lf 64344805)) (node (lf 208167) (lf 17623909718072) (lf 208167) (lf 208167)))) (node (node (node (lf 100997) (lf 214393) (lf 100997) (lf 100997)) (node (lf 32124526251) (lf 8950597524426796) (lf 32124526251) (lf 32124526251)) (node (lf 58041037) (lf 15347303339044) (lf 58041037) (lf 58041037)) (node (lf 122479) (lf 8315216164049956) (lf 122479) (lf 122479))) (node (node (lf 7689) (lf 30118348364) (lf 7689) (lf 7689)) (node (lf 16019989) (lf 30110447662) (lf 16019989) (lf 16019989)) (node (lf 8600134121530564) (lf 15972903735376) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 9023792653377712) (lf 8386822127777830) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 30780246661) (lf 16517680390202) (lf 30780246661) (lf 30780246661)) (node (lf 16021037) (lf 16522788003898) (lf 16021037) (lf 16021037)) (node (lf 59095765) (lf 6908799584595976) (lf 59095765) (lf 59095765)) (node (lf 26267917802590) (lf 8317004481071152) (lf 26267917802590) (lf 26267917802590))) (node (node (lf 8175442375036068) (lf 14044587137064) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 8036632260609156) (lf 14595940984908) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64869095) (lf 17620140597262) (lf 64869095) (lf 64869095)) (node (lf 212283) (lf 17623373893692) (lf 212283) (lf 212283)))) (node (node (node (lf 43855495) (lf 215423) (lf 43855495) (lf 43855495)) (node (lf 62742159) (lf 17477865631788) (lf 62742159) (lf 62742159)) (node (lf 27836386959) (lf 14523744937002) (lf 27836386959) (lf 27836386959)) (node (lf 34288819887) (lf 7330603494040612) (lf 34288819887) (lf 34288819887))) (node (node (lf 76309) (lf 12804412699688) (lf 76309) (lf 76309)) (node (lf 10915271776429078) (lf 14594346625078) (lf 10915271776429078) (lf 10915271776429078)) (node (lf 108231) (lf 7328125834763272) (lf 108231) (lf 108231)) (node (lf 32827989) (lf 6486179362923562) (lf 32827989) (lf 32827989))) (node (node (lf 24607805063) (lf 26885025864) (lf 24607805063) (lf 24607805063)) (node (lf 66945711) (lf 26893940808) (lf 66945711) (lf 66945711)) (node (lf 17622443342032) (lf 17618528405512) (lf 17622443342032) (lf 17622443342032)) (node (lf 34560918209) (lf 8316180115779634) (lf 34560918209) (lf 34560918209))) (node (node (lf 8245948290520738) (lf 14041353328680) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 14116229701) (lf 27681419342) (lf 14116229701) (lf 14116229701)) (node (lf 32407670441) (lf 6485626654315540) (lf 32407670441) (lf 32407670441)) (node (lf 215373) (lf 8389851421921360) (lf 215373) (lf 215373)))) (node (node (node (lf 26887656068) (lf 30115975208) (lf 26887656068) (lf 26887656068)) (node (lf 25950509737) (lf 12805208044590) (lf 25950509737) (lf 25950509737)) (node (lf 29663821) (lf 15971284734000) (lf 29663821) (lf 29663821)) (node (lf 15195755057) (lf 8386821859342372) (lf 15195755057) (lf 15195755057))) (node (node (lf 29205) (lf 14179339115564) (lf 29205) (lf 29205)) (node (lf 8668024526163094) (lf 15421664700470) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 62041) (lf 8174062599686152) (lf 62041) (lf 62041)) (node (lf 66973367) (lf 8176266186360874) (lf 66973367) (lf 66973367))) (node (node (lf 14103629321) (lf 30120426580) (lf 14103629321) (lf 14103629321)) (node (lf 17480564694174) (lf 16521178964052) (lf 17480564694174) (lf 17480564694174)) (node (lf 120483) (lf 7329638468569102) (lf 120483) (lf 120483)) (node (lf 222127) (lf 6909080904955960) (lf 222127) (lf 222127))) (node (node (lf 10562741395806756) (lf 8456229605104684) (lf 10562741395806756) (lf 10562741395806756)) (node (lf 31329723081) (lf 32244822128) (lf 31329723081) (lf 31329723081)) (node (lf 65919723) (lf 8597238751192084) (lf 65919723) (lf 65919723)) (lf 217431))))) (node (node (node (node (node (lf 4650039322884967428) (lf 220075) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31855040165) (lf 7049404466883628) (lf 31855040165) (lf 31855040165)) (node (lf 7614145052117128) (lf 15346490689544) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62772907) (lf 8597651068055572) (lf 62772907) (lf 62772907))) (node (node (lf 79499) (lf 30115978286) (lf 79499) (lf 79499)) (node (lf 16516476655784) (lf 14594344527918) (lf 16516476655784) (lf 16516476655784)) (node (lf 30253883081) (lf 16795918460976) (lf 30253883081) (lf 30253883081)) (node (lf 15194169905) (lf 17618535745572) (lf 15194169905) (lf 15194169905))) (node (node (lf 81563) (lf 23126931500) (lf 81563) (lf 81563)) (node (lf 16255315497) (lf 30112544822) (lf 16255315497) (lf 16255315497)) (node (lf 48733) (lf 6485350165793800) (lf 48733) (lf 48733)) (node (lf 13237654830239832) (lf 17620147937322) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 14107824677) (lf 32271055984) (lf 14107824677) (lf 14107824677)) (node (lf 50688689) (lf 58818680) (lf 50688689) (lf 50688689)) (node (lf 28627557) (lf 6204150870201358) (lf 28627557) (lf 28627557)) (node (lf 217369) (lf 8597930777802808) (lf 217369) (lf 217369)))) (node (node (node (lf 9703941) (lf 203119) (lf 9703941) (lf 9703941)) (node (lf 14911036971) (lf 8949635451745324) (lf 14911036971) (lf 14911036971)) (node (lf 11687544482993220) (lf 34415123470) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 32408721069) (lf 6203878945082404) (lf 32408721069) (lf 32408721069))) (node (node (lf 27824823947) (lf 58818723) (lf 27824823947) (lf 27824823947)) (node (lf 16020019) (lf 8950872670771246) (lf 16020019) (lf 16020019)) (node (lf 108179) (lf 16243057802812) (lf 108179) (lf 108179)) (node (lf 32408720049) (lf 6626778876502054) (lf 32408720049) (lf 32408720049))) (node (node (lf 18979) (lf 30112562230) (lf 18979) (lf 18979)) (node (lf 49641131) (lf 8458018190561338) (lf 49641131) (lf 49641131)) (node (lf 108235) (lf 7330462296989704) (lf 108235) (lf 108235)) (node (lf 17488499299514) (lf 8597654826151984) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 24876765861) (lf 7048854174194728) (lf 24876765861) (lf 24876765861)) (node (lf 5840189336935760900) (lf 8951425916250184) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62245541) (lf 6909075267811342) (lf 62245541) (lf 62245541)) (node (lf 212269) (lf 8387374836385852) (lf 212269) (lf 212269)))) (node (node (node (lf 10228231) (lf 199555) (lf 10228231) (lf 10228231)) (node (lf 62743215) (lf 14179330202668) (lf 62743215) (lf 62743215)) (node (lf 8318658068976836) (lf 15349719267364) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 6597710796861000782) (lf 6486041118662692) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 21258767) (lf 30118872654) (lf 21258767) (lf 21258767)) (node (lf 16009749) (lf 23386452014) (lf 16009749) (lf 16009749)) (node (lf 61017) (lf 34420670056) (lf 61017) (lf 61017)) (node (lf 65923827) (lf 17624978745382) (lf 65923827) (lf 65923827))) (node (node (lf 15691169481860) (lf 27430829132) (lf 15691169481860) (lf 15691169481860)) (node (lf 49641133) (lf 16517671477306) (lf 49641133) (lf 49641133)) (node (lf 113357) (lf 17616917786632) (lf 113357) (lf 113357)) (node (lf 67501819) (lf 8599304093605936) (lf 67501819) (lf 67501819))) (node (node (lf 87595) (lf 17480560999464) (lf 87595) (lf 87595)) (node (lf 52792967) (lf 16520086347852) (lf 52792967) (lf 52792967)) (node (lf 64868007) (lf 6203739358644244) (lf 64868007) (lf 64868007)) (node (lf 200005) (lf 17624179203132) (lf 200005) (lf 200005)))) (node (node (node (lf 4613) (lf 50415262) (lf 4613) (lf 4613)) (node (lf 29647407) (lf 7471617203530798) (lf 29647407) (lf 29647407)) (node (lf 8389164252630158) (lf 14527771484202) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8953355324476622) (lf 6627328363884580) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 28493292676) (lf 14591119108136) (lf 28493292676) (lf 28493292676)) (node (lf 33200369331) (lf 17480564669494) (lf 33200369331) (lf 33200369331)) (node (lf 114327) (lf 7328538151626760) (lf 114327) (lf 114327)) (node (lf 32946899156) (lf 8316179042037802) (lf 32946899156) (lf 32946899156))) (node (node (lf 8104935922943110) (lf 30118329420) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 49110687) (lf 16520105222220) (lf 49110687) (lf 49110687)) (node (lf 118501) (lf 17620139024392) (lf 118501) (lf 118501)) (node (lf 17695059853504) (lf 8316454993688626) (lf 17695059853504) (lf 17695059853504))) (node (node (lf 6588487205) (lf 30108872744) (lf 6588487205) (lf 6588487205)) (node (lf 5912387943877872648) (lf 16521160089684) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16524007557320) (lf 6274932737073172) (lf 16524007557320) (lf 16524007557320)) (node (lf 216399) (lf 17624989755472) (lf 216399) (lf 216399))))) (node (node (node (node (lf 83589) (lf 209251) (lf 83589) (lf 83589)) (node (lf 46488229) (lf 15417635531820) (lf 46488229) (lf 46488229)) (node (lf 8177645701662856) (lf 12937537026056) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 121453) (lf 8316450967156756) (lf 121453) (lf 121453))) (node (node (lf 53288587) (lf 25818646074) (lf 53288587) (lf 53288587)) (node (lf 15494707) (lf 25815480366) (lf 15494707) (lf 15494707)) (node (lf 32401365705) (lf 16383602121778) (lf 32401365705) (lf 32401365705)) (node (lf 12955628752379952) (lf 17620146364452) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 41760403) (lf 14591924414510) (lf 41760403) (lf 41760403)) (node (lf 62009) (lf 8953347645694006) (lf 62009) (lf 62009)) (node (lf 42571) (lf 17614501858312) (lf 42571) (lf 42571)) (node (lf 13237654827085880) (lf 8601227433662506) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 14105727497) (lf 32253735024) (lf 14105727497) (lf 14105727497)) (node (lf 34544646841) (lf 32262649968) (lf 34544646841) (lf 34544646841)) (node (lf 30726757) (lf 6274931931766798) (lf 30726757) (lf 30726757)) (node (lf 199973) (lf 8599305167347768) (lf 199973) (lf 199973)))) (node (node (node (lf 18106885) (lf 215409) (lf 18106885) (lf 18106885)) (node (lf 6319525391) (lf 14594344003628) (lf 6319525391) (lf 6319525391)) (node (lf 28105348805) (lf 15348104454164) (lf 28105348805) (lf 28105348805)) (node (lf 32408705709) (lf 17614509198372) (lf 32408705709) (lf 32408705709))) (node (node (lf 27829018247) (lf 50415224) (lf 27829018247) (lf 27829018247)) (node (lf 16016933) (lf 8951010109725742) (lf 16016933) (lf 16016933)) (node (lf 6128138514200037396) (lf 34415147068) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34557252305) (lf 6627328632320038) (lf 34557252305) (lf 34557252305))) (node (node (lf 84643) (lf 17479216200758) (lf 84643) (lf 84643)) (node (lf 65894067) (lf 14043770296378) (lf 65894067) (lf 65894067)) (node (lf 104091) (lf 17615844040712) (lf 104091) (lf 104091)) (node (lf 13378667733366844) (lf 8175717235849264) (lf 13378667733366844) (lf 13378667733366844))) (node (node (lf 31321313957) (lf 11979769011240) (lf 31321313957) (lf 31321313957)) (node (lf 28641168005) (lf 8953350061613128) (lf 28641168005) (lf 28641168005)) (node (lf 118375) (lf 8386818906552334) (lf 118375) (lf 118375)) (node (lf 212277) (lf 8317830725410876) (lf 212277) (lf 212277)))) (node (node (node (lf 37556871) (lf 213919) (lf 37556871) (lf 37556871)) (node (lf 32123999911) (lf 14591646017580) (lf 32123999911) (lf 32123999911)) (node (lf 6020121941324106766) (lf 16247770109988) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6597710796859939886) (lf 8174890991509540) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 41521) (lf 30120445524) (lf 41521) (lf 41521)) (node (lf 10844766130430996) (lf 15418175026230) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 60951) (lf 34421718636) (lf 60951) (lf 60951)) (node (lf 65922739) (lf 6908254392180778) (lf 65922739) (lf 65922739))) (node (node (lf 5299825684777029154) (lf 32262667376) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 50689711) (lf 17479744682042) (lf 50689711) (lf 50689711)) (node (lf 114383) (lf 8316449356544008) (lf 114383) (lf 114383)) (node (lf 34291445487) (lf 17623370747952) (lf 34291445487) (lf 34291445487))) (node (node (lf 5372024291182003210) (lf 15420050411560) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 102985) (lf 17482160599116) (lf 102985) (lf 102985)) (node (lf 16270021193) (lf 7329639273875476) (lf 16270021193) (lf 16270021193)) (node (lf 211273) (lf 17620154753092) (lf 211273) (lf 211273)))) (node (node (node (lf 19157513) (lf 28505357396) (lf 19157513) (lf 19157513)) (node (lf 10703752285149224) (lf 8949360842271790) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 15187877453) (lf 16797527500842) (lf 15187877453) (lf 15187877453)) (node (lf 8953355323415726) (lf 8386546981433380) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 41758343) (lf 22590060584) (lf 41758343) (lf 41758343)) (node (lf 24878337687) (lf 7473130105772086) (lf 24878337687) (lf 24878337687)) (node (lf 8670640303869078) (lf 5992631513925640) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 31780407) (lf 7331291494119466) (lf 31780407) (lf 31780407))) (node (node (lf 5513169417) (lf 17482168990796) (lf 5513169417) (lf 5513169417)) (node (lf 66940591) (lf 14596228294734) (lf 66940591) (lf 66940591)) (node (lf 117411) (lf 17623897135112) (lf 117411) (lf 117411)) (node (lf 201607) (lf 8598479728314418) (lf 201607) (lf 201607))) (node (node (lf 14641550885) (lf 17477328760872) (lf 14641550885) (lf 14641550885)) (node (lf 31327621831) (lf 17483234340948) (lf 31327621831) (lf 31327621831)) (node (lf 16524007542952) (lf 8315626333429780) (lf 16524007542952) (lf 16524007542952)) (node (lf 214357) (lf 8601373194116200) (lf 214357) (lf 214357))))) (node (node (node (node (lf 83591) (lf 207209) (lf 83591) (lf 83591)) (node (lf 49633957) (lf 7049679344792620) (lf 49633957) (lf 49633957)) (node (lf 61709003) (lf 15972884860936) (lf 61709003) (lf 61709003)) (node (lf 16806894125) (lf 17618531551252) (lf 16806894125) (lf 16806894125))) (node (node (lf 105099) (lf 26221277242) (lf 105099) (lf 105099)) (node (lf 15450533427) (lf 7472854154121262) (lf 15450533427) (lf 15450533427)) (node (lf 16520780028104) (lf 16797531170872) (lf 16520780028104) (lf 16520780028104)) (node (lf 32409246385) (lf 8601226628356132) (lf 32409246385) (lf 32409246385))) (node (node (lf 96923) (lf 23395366958) (lf 96923) (lf 96923)) (node (lf 50426550) (lf 13769713946682) (lf 50426550) (lf 50426550)) (node (lf 113363) (lf 7330049980126216) (lf 113363) (lf 113363)) (node (lf 32831035) (lf 6626917657633840) (lf 32831035) (lf 32831035))) (node (node (lf 22726658697) (lf 34132786296) (lf 22726658697) (lf 22726658697)) (node (lf 101059) (lf 34141699196) (lf 101059) (lf 101059)) (node (lf 30722597) (lf 8385994272825358) (lf 30722597) (lf 30722597)) (node (lf 197927) (lf 17623372845112) (lf 197927) (lf 197927)))) (node (node (node (lf 51712645) (lf 203659) (lf 51712645) (lf 51712645)) (node (lf 23802500775) (lf 25814956076) (lf 23802500775) (lf 23802500775)) (node (lf 29717011141) (lf 34415126548) (lf 29717011141) (lf 29717011141)) (node (lf 16524545464492) (lf 6626366291203108) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 14179603649670) (lf 34141718142) (lf 14179603649670) (lf 14179603649670)) (node (lf 30696997) (lf 8951422426589230) (lf 30696997) (lf 30696997)) (node (lf 29181184661) (lf 34415151172) (lf 29181184661) (lf 29181184661)) (node (lf 9023792654438576) (lf 7331290957248550) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 11817509) (lf 14181218163770) (lf 11817509) (lf 11817509)) (node (lf 33737762475) (lf 14593525065786) (lf 33737762475) (lf 33737762475)) (node (lf 24422989) (lf 8597237140579336) (lf 24422989) (lf 24422989)) (node (lf 130687) (lf 17617465145392) (lf 130687) (lf 130687))) (node (node (lf 31319216777) (lf 12804402738216) (lf 31319216777) (lf 31319216777)) (node (lf 8036632798268098) (lf 15420865158220) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 31247911) (lf 8177087061991438) (lf 31247911) (lf 31247911)) (node (lf 213303) (lf 8319479992864828) (lf 213303) (lf 213303)))) (node (node (node (lf 39657095) (lf 210303) (lf 39657095) (lf 39657095)) (node (lf 45960847) (lf 16515791380524) (lf 45960847) (lf 45960847)) (node (lf 28105873039) (lf 14522670142502) (lf 28105873039) (lf 28105873039)) (node (lf 32409243343) (lf 17615851380772) (lf 32409243343) (lf 32409243343))) (node (node (lf 47000211) (lf 58820220) (lf 47000211) (lf 47000211)) (node (lf 7664848407) (lf 13769712898102) (lf 7664848407) (lf 7664848407)) (node (lf 111303) (lf 6272594664233992) (lf 111303) (lf 111303)) (node (lf 16808995413) (lf 8385998030921770) (lf 16808995413) (lf 16808995413))) (node (node (lf 23532490375) (lf 14183097211976) (lf 23532490375) (lf 23532490375)) (node (lf 50687647) (lf 30117298248) (lf 50687647) (lf 50687647)) (node (lf 9022690991124688) (lf 7331836686534664) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 9024756340350174) (lf 17624176057392) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 25144678027) (lf 8950596987555880) (lf 25144678027) (lf 25144678027)) (node (lf 14112034313) (lf 30118836302) (lf 14112034313) (lf 14112034313)) (node (lf 6489413298765219880) (lf 8596414117465108) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 218441) (lf 17624181300292) (lf 218441) (lf 218441)))) (node (node (node (lf 26879528068) (lf 51199100) (lf 26879528068) (lf 26879528068)) (node (lf 25950510761) (lf 7471892081439790) (lf 25950510761) (lf 25950510761)) (node (lf 29663823) (lf 14526162438192) (lf 29663823) (lf 29663823)) (node (lf 15195757137) (lf 7331290688813092) (lf 15195757137) (lf 15195757137))) (node (node (lf 14954005) (lf 25814973484) (lf 14954005) (lf 14954005)) (node (lf 33199842983) (lf 8950873744513078) (lf 33199842983) (lf 33199842983)) (node (lf 45653) (lf 6625950216243208) (lf 45653) (lf 45653)) (node (lf 66973427) (lf 8597928898754602) (lf 66973427) (lf 66973427))) (node (node (lf 14105727527) (lf 27690332238) (lf 14105727527) (lf 14105727527)) (node (lf 17480565746862) (lf 27699247182) (lf 17480565746862) (lf 17480565746862)) (node (lf 118435) (lf 5992632319232014) (lf 118435) (lf 118435)) (node (lf 209815) (lf 8390122273298482) (lf 209815) (lf 209815))) (node (node (lf 14645748269) (lf 7259960945171500) (lf 14645748269) (lf 14645748269)) (node (lf 31327621829) (lf 58783864) (lf 31327621829) (lf 31327621829)) (node (lf 28628523) (lf 6626913899537428) (lf 28628523) (lf 28628523)) (node (lf 210263) (lf 17624997095532) (lf 210263) (lf 210263))))) (node (node (node (node (lf 99979) (lf 203117) (lf 99979) (lf 99979)) (node (lf 8316454742348964) (lf 15418172404780) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 8247326714725514) (lf 34415120392) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 6561189211801688108) (lf 8601224480872468) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 27425576068) (lf 27430831692) (lf 27425576068) (lf 27425576068)) (node (lf 16655125669538) (lf 7473129032030254) (lf 16655125669538) (lf 16655125669538)) (node (lf 43603) (lf 15971287879740) (lf 43603) (lf 43603)) (node (lf 34557255345) (lf 6204154091426854) (lf 34557255345) (lf 34557255345))) (node (node (lf 29577262228) (lf 13768364429366) (lf 29577262228) (lf 29577262228)) (node (lf 95803) (lf 16518493036602) (lf 95803) (lf 95803)) (node (lf 114387) (lf 6274931126460424) (lf 114387) (lf 114387)) (node (lf 66975467) (lf 6627329974497328) (lf 66975467) (lf 66975467))) (node (node (lf 31319216807) (lf 11842330056744) (lf 31319216807) (lf 31319216807)) (node (lf 11428729413) (lf 14045648296008) (lf 11428729413) (lf 11428729413)) (node (lf 61196997) (lf 17616114050062) (lf 61196997) (lf 61196997)) (node (lf 197931) (lf 17624983463992) (lf 197931) (lf 197931)))) (node (node (node (lf 43330181) (lf 215971) (lf 43330181) (lf 43330181)) (node (lf 46489255) (lf 15420588333100) (lf 46489255) (lf 46489255)) (node (lf 62235341) (lf 14523474927652) (lf 62235341) (lf 62235341)) (node (lf 17075330639) (lf 8385584908751908) (lf 17075330639) (lf 17075330639))) (node (node (lf 12852745) (lf 16520106008652) (lf 12852745) (lf 12852745)) (node (lf 30702137) (lf 17484857539630) (lf 30702137) (lf 30702137)) (node (lf 7755433910044820) (lf 16246171031632) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 9023792384942256) (lf 17617462523942) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 11842341913732) (lf 25005977658) (lf 11842341913732) (lf 11842341913732)) (node (lf 32799291) (lf 30113591354) (lf 32799291) (lf 32799291)) (node (lf 59095757) (lf 7331012052807688) (lf 59095757) (lf 59095757)) (node (lf 26267916754014) (lf 17618538891312) (lf 26267916754014) (lf 26267916754014))) (node (node (lf 8174891678910600) (lf 30115188776) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8036632797480068) (lf 8951426453121100) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61198023) (lf 17623361835022) (lf 61198023) (lf 61198023)) (node (lf 215355) (lf 8390123615475772) (lf 215355) (lf 215355)))) (node (node (node (lf 6977933276680327) (lf 217471) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8385998717799566) (lf 17477865633836) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 32132404879) (lf 14524550246442) (lf 32132404879) (lf 32132404879)) (node (lf 32409231023) (lf 8315765919867940) (lf 32409231023) (lf 32409231023))) (node (node (lf 22293011) (lf 25813924904) (lf 22293011) (lf 22293011)) (node (lf 10915271776422934) (lf 30115195958) (lf 10915271776422934) (lf 10915271776422934)) (node (lf 126675) (lf 8172550771186696) (lf 126675) (lf 126675)) (node (lf 32946899156) (lf 6626916852327466) (lf 32946899156) (lf 32946899156))) (node (node (lf 6415535501558918) (lf 26885027912) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 66945695) (lf 17481641032776) (lf 66945695) (lf 66945695)) (node (lf 17622443339984) (lf 8177086256685064) (lf 17622443339984) (lf 17622443339984)) (node (lf 34557248193) (lf 8386548860481586) (lf 34557248193) (lf 34557248193))) (node (node (lf 8245123388097674) (lf 15420855721000) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 14112033289) (lf 17482429034574) (lf 14112033289) (lf 14112033289)) (node (lf 31333388969) (lf 6626364143719444) (lf 31333388969) (lf 31333388969)) (node (lf 216397) (lf 17623379136592) (lf 216397) (lf 216397)))) (node (node (node (lf 11279883) (lf 14044990838828) (lf 11279883) (lf 11279883)) (node (lf 32392960681) (lf 12805209093166) (lf 32392960681) (lf 32392960681)) (node (lf 29663817) (lf 15972895346736) (lf 29663817) (lf 29663817)) (node (lf 15195742769) (lf 8597928093448228) (lf 15195742769) (lf 15195742769))) (node (node (lf 14952969) (lf 14591655979052) (lf 14952969) (lf 14952969)) (node (lf 94777) (lf 14592988194870) (lf 94777) (lf 94777)) (node (lf 59093717) (lf 8314800089090056) (lf 59093717) (lf 59093717)) (node (lf 64868023) (lf 8317003675764778) (lf 64868023) (lf 64868023))) (node (node (lf 7663276581) (lf 16521170051156) (lf 7663276581) (lf 7663276581)) (node (lf 17479759387806) (lf 28504551508) (lf 17479759387806) (lf 17479759387806)) (node (lf 124611) (lf 8314800894396430) (lf 124611) (lf 124611)) (node (lf 216337) (lf 7331293373167672) (lf 216337) (lf 216337))) (node (node (lf 23801976485) (lf 11980305882156) (lf 23801976485) (lf 23801976485)) (node (lf 29180138121) (lf 17486992437360) (lf 29180138121) (lf 29180138121)) (node (lf 62248651) (lf 17616115622932) (lf 62248651) (lf 62248651)) (lf 218455))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6b2865615f9a953b6c25610c9a2d148c25e1484433102a11d002c25e0028432148c3ca8464433002825e1488b4e0a0828a10c807e6a599ce16585626b2a1066994523002825e09e800a1489aca847840a68b9ac22c7a0ce693825e2b58b426af8d0610b9a9615985963949a66673a02e7fe903684c8eda3cfa1293b7c25e0218b5a0a245230978b5609ec0760a2400b09e9a660029a7e153a13614c400b82c840a82c9ac60d79abe0ca9a162d98f5609e9a660b49a2e84ba12a1488f423b78f320a8800a83b9ac22c3a00983bc43682cc07609e9a66097828e2d59aca15985726a58f3708c99cd3b9cee63cd600b1378bee3d2901f2b28eee4075ac78339a4e09783ca6b1a0b268b5ac70f2a0ce693825e04480760a38ad22d383c26b083ee1939a9514cc25e155855a67385326b24f5709e9a66833825e3d5a08a0ca9a7e15385561569a966739aca01f8b5610b828d3d5c4428339a4e0978f5669f832a68584561149ac666e8c0e046901b10283bd3d5c25e15385561569a966739aca101853301f8b560a344df2fb839509ec27a673825e01f84de0a38ad67fe8b566b281ae151a0ee1929a95137c27a67382d28339a4e09783ca8499a2e14c9a7e0ca835e84b9a168229abe169a12a2d99ffa3cf8f423d18ae62bc8d823648eda3b78ee66b28f563cc901a2c482a205d800a66e8aca2fc9ac612e84de3398cd23a69acd14ce13a09e99ce09785327fe8d926b2857e84f453384e827614ca00a10c9a9615f8dc26b26147319a1432fe8bfe299600b8499a2e833a13284a8f423b78f323cf8eda3e28f56169a13a09e99ce802a13f1a39a95802dac209d83ca0b4a0ce693857e6b284de3398d068029abe2dd8332685a01e5dc829a0a7879e2548976000800a2b0874a6ab612b0f2a12984ee12609e99ce06b825e835853a6b285a684b9a7e15fa13710b9a9584cc5e6822612f68b83ca0b4a0ce84b612709e99ce06b825e1019a96196a117835853a6b2a0ef15f85c269f427b09e9a2e83a840609da13183ac25e8428ad22b58b566b285966a5865615180360f0427b8339a4e097a11609ea0b30f59ac201da0ed09ee0ea169a1168499aca1629a7e0d79abe0e3a0ce0caa08a693825e8428ad609ea0b2150884200d813d849c25e2d58d920a3801a15061170e382d28339a4e0f282768499a7e0ca835e685a08a6af8b6684d9ac22fb8b0e34183963cf8eda40890362eba02e36ca11584dc43284cda96165a11583ac38e0b4a0ce83a83ca8499a7e84bc32a0d79a168229abe2d9829e3cc8ede3d0a12b0e58bee10d9ac1849c276162a1176b2a1073648dc183ae0ea69f858a84560eb0e382d28339a4e097832a0d79a168229abe2d9829e3cc8ede3d080760a38b4e6b08bee0f58395833c25e107a0ce69fa0ea673858a84161234248f41839c326097846e84882862b38ad2839612300480160b18ae20ef611f097a11b01d827d841daca2d5a105845daca844cb56842610f097828d842c25e841c0760a36103122851183fc72e0218b5a1dd60fb1cb80862d6877983dc25e2d0828183cd08e3cf60ef2d3828d83ac07e107a0ce69f825e0a38b566b2857e08c9a95839c2c600983bd838ca02837ca8a26060db41b8f91835cd9215160cf01da0cd834c4720ed60cf0d3a0cb097827d831c25e0218b5a0a160c340f8f2341b8f2182fcc1604983c182ecb563648546006828d82dcc0e0ef60b32c28b4e6b08bee341839682bcc3e3cf908e40d60ab14e853e0068ad60a360a729e89fe2ac4c7710e8c6f31b8ad231d4177095809211782a105cc17200981755dccd92372574767d9a9616399cd5ccd7725cc973a23897455ccc8fa23b9731828c26a084821a151577323f88f623a97717fcdff27f9609f0238b660a85ff37fb8cea7fc609b26a89a6085a0970498a653eacb3a36f4ef70468c020f14ef307093f12f8cbe247092ba2e892b5266d0824218ef23bd8faa3c487ce2668205824d082823d0663ea608b6859a4e1119a2d2f8cbe24768b9e4754be32e98baa4c74bdf2f88ace2f7608735a8515820ca9a25089fe277607f0bb82d667e607b2a6890620a88c581dc20e092604b2a7a04981cc65a1528af20f1606f30483bd391c672207ce4a3918b05204c81e26b881181ac72e25d8b521df4c0b0978b5a0a34c073028c0629960673628dc1818c2120858049817d09e3f6605b209884d815c83a234605309782620e04e872a889de3a18a653a8caa22778ea22994fd33bd8fd1813ca9e1e1882a24088c5812c78623360471e18a9a24388c5810ca9a2468a7e2ab603f20a888d80eda0a69082f66944cdf30383c5336ccde2b88cd980dcdfa1bd60330ed83be0868c123058a6580bcbee30e602b2d88bf2325602709d8bc60de602312d82cd807cb3a2f3601b14785b9805c9fa804c6123854a0f33d8cee7db498b24f898a2838961803c602571600b6b19ac233c9a4d801c10e0458a65800cafa2b49fff01f828d7fec1ae1505ff70938271) (ReplayFast.packedGroup 6 0x733590f1f989dd426c9566434f932a690993cbcf2e3e4627742a8fc34038fc142bcfe642a4fa31e0a05a1f28fa23ed4fdb0a59d7d3c1cfda267909e3c18205426ca7e2468ab139ccdda38a8a9624f89ea36b8e0e41c907642c909e42b8fda4268e722568e5631f873a3078c2a516945620aa27329f8906223626f41d8e0d3e9d07e3e9626b387a26741c90b22a590ae39d61d738da1d5898c94e277625f183a25b3778e1d257c93e25762572a68ab5894c7821f3505f347907a41f905d893c3226814f0f8238f0d88fce1e31fa23e4204fe74038fe53f1d0b23f1624b2a58dda89261df099a1dd892cc823468e7e891e1da41561a7250a1a5890cbaa27c80da1e088ea1f3623f3469063419906180edd520c8a03988ec29616f6237244a04988cce1688ae22a426533b4ce8e1588bcb9e1f3620b29ca20988ad09e41d620b38a8dda24f89ea36ba209889ce2e36ca22319f8e5d87ee1fa383621f24f8dae258533722d817146dd33646d620b2588fda3f9909e403907642d90aa3838e7233a8e554cee05e41d53374cd86ae4ce60e336d8e153dec9428384f6f16e86463db909e3de53374cd91b54d1c93e1cf89594d0ce2a875533f018813d3dad0b23da53374ce93361af93454cdd33e4cd8dde4d0a01641c90b242ba2094d0d34236c933d886e1da41c4fef42c8fee2684df737b8df62c160df250a0dd885ca9a2498a062ab621306e823d883d0be3f3d0663f3601b3778606806620b2a5933e3778e7638a9341881c9f22e78e1d879ca9687962032528a6587fcb822f561fb26587cd260c94226061f71649cc987cc5ba3dcd07e3dc4f0b41f8f0987bce3e38e8b05368c94a38e8da187acb3631a497b250897903ec78e27740f703d801203e61e73208e79878c60216e4f773e18f7586de1b63f661df30083bd876d0b242b61d72a58de639d61d31e18819873d09e4264fdf3f78e5e41f90a1872c51e16761c71f4a1c33f68fa34278fa186fd07e3f761bb426a1b742790b586ccfda4278f0586bce2a39760a72a6a0a509cc05e09c61ab2808a8a25f61a72a1875225f60b7044849e82d4b8f2e48b8e27761a32be8ae202982c5867d0863c4d00e3c460b32d4a0b1866cb362f461972ce8bd1846c266044a119864c3ca31a617f2f4a1172b98dc1699caf23704f3f3cf8f373cd9a953cfcf3e699800a15799f53cdcf3e699800a67d856a3cd60ef300811283b5acb2e09ac9834c1222995747044a0d13cfd7463cf5a7f09aa1155d1d74669f800a67d864a85f618f2b58bd1862e0a229961872bc8c696b2c0b20b359cf3538b362e0833e2f44f3f5d19a7e00299f616085866738f3e6b261833a58e013cfc26a3cf617f15d9a9585ecbf211980fe0e661771208b820cf828185cc0ae277616f06b853b09a853985ac0fe1178399260ca7a260612f046a1696afc11204f574717097464029aca00299f66afa12d402c26a36485413e5d00a3e5616b11d83bd6afc26a00299f61649abe15061672cd8c65858ceda3c6615f2b58af231c612721a888a299574700281ae8499745856c78a2066127192a125855cb4637061532ce8dc1849c5c2849614f2198a65852cbee310613f2de8b0584ec70e1228515842ccea84261371e3804984cc72a255874984bda961668f3584ac26a2b88af20b3802a152612709a800a67d853e14e8d9206b9aca16699cd846c4120f0611700980360b38ae6152610b2fa8c3983bc4160f060eb2cea105833cce62f460bb28089dd82cc976374606b020a06982ac10a059502b41b9029822cbf631a602f2d0a109802cf463b981757ffcaf23345ac712680b20ef8ae20b35abf3649ac9685cb4e31a501b303825e04684aa40642470918165410ccfa2eb4f433048a653cbd06e40f4f170f2a1091dfc72e221877d2cac72a2ca89561d34efb0979ffd14ccefa3c5428b0978b420a245272d3843309782890a3c72e1df427f097807610b827d0a0c0b20b1427b2d5825b0978281002c28e097827a149828e096800a0978b5610c9aca68b842e6a5864215f9a663d09a7d149e11e0a3c25a002863e0978f2e0a39a7e14c9a661499aca1629ac5149c25e82e428f3cba112096800a0979aca0a39a664108f426a5428f0d79abe2c4832a6858b663cb82d2096800a833825e149851e15c99ce01f828e2d38b5a6b09aae1caa00a68ba08a2fb829e2b28f324249015802e002096800a18f825e04483c1410cf2e096800a18f90423d55ac7673807e06b828e2b58545410cf2e096800a18f86261a54f57097a0a93d0c63e170853e14e8d9206b9aca16599cd3cfc1ae8354f2f3cf9a663cba1353cfc40a68b825a002864284d4eef3bb90413cbc25a002863e0978f2e06b99ce165857a6b29a7e36485c214f4f2f096800a18f825e8454edb4238f2d096c25e09482560969a1668b9a663b6832a69f8f3e1019a9615e857e6739aca06b865a8354f3f0949a163b6832a69f825a699825668b825e83a99ce01f81ae0a38ad62d58546)) (q (ReplayFast.packedGroup 6 0x34640c70469051003d01e031800d8ebcc2a2155a173009a158eac1120ef63a732fa3a324288c98e7c0a689f639b01b828d8e5c736299545f36c945d8e4c7a2386638f32d88c18e2c9ae230638736ea2218e0e1ee3ab637f3768e158dec4ee2f1c2aa0de4bbf2ef8bc62c163770ab8375888ce2e88863731218cd58dbc302794636b3e68f29330ccc63308b058d9cb4a1dd4223088814e09263632a0a2558d7d0a2395635b256a2be216635729ba05a8af8959430cfc24306353379a34f3fd90b98d2cb3a845a01d8d1cd8e37063431e188c18c7cc2a8c788493fec8263fe633f01e87718cdc07a2d487798cac7826b1414b05281560124f8702c8f858b0ca8e818823d80fc90a80f61c7229817e34654732d6828d51bca2e08f546b2888855519c0a60de54631ce8da625e545f1878e15514c942299897e01e88668bf540b1cf8a6e871895d47bd33a2584e7351b94622a08e72235a32a8298aba2ac94665178eb22788a7251a947236b91ed39cd4622a08e7227889ee27d8ab25179452249940939cd4622a0946e39ca28e514946a8b0945e27fa25636c8eb251c8e2a376861e8cbe26638562c3035946251a8a7236ba32e2ae8eb251c91ef38a8dda39d90b642ea05e404896207e8e1539cd4622a0946e5198e7251789fe895940a51480d651a8ec62e78db247b908282387d21ce897e06e861e266545b0748602081545701e8775502d4622a089fe895a0a6519946e3e4890e515945a29d8c2a209946a3b18db28b091ed39cd466518946e29ca336514946a36b8b9e39c940a51c633b42b8e558cdd4622a0946e281a25651a8ec636b940b47b9076817a07d47bd1ee80586e250262c78b190bd8cac8d623f94628ca94518ccc10a04f632f2488916515945a1cf878282789598caca822818ab18c9c1e281d6323215a31f2888e5581fca72070a07d8c6c06e03b631702780ed8c0ce2a376a30103ec0ae03e631321f813d8c3ce2a3a0630b2678e158c1ce2a8c0cc7e3a062ff801813d268c9a282387cd423c9fe42362fb20d8ca623062f72fa8b0e2eca2f330fa2ef40590258b1cfce2284ff33768e2a3fd8ff242e90a2421a2c58bace2a8b9cdda3a062e301980ed8b7c06204f802603b62db38da2d73768e75896c612896489f1e0889d8b4cbae3ff902587ecb9e87e62cf2d18c698b2c82e29941db07981d98b1ce823838e5631e8b9a3078d718b0d0763ed88558afcfbe3f862bb3daa01941ac8a68838e793f4cfd241a622f1e0a22d8adc1d601262b3376a2af38a8e758aacc2a34562a726da0758a8cb521dd4dd320a88c1371cdd22b58dc589eca822ac623b37789ee24f8dae29ca01641c90763fba05e1e98959870c826227616b2c69ff5842c1d606d609f87087c981fcdba25860732cf8775808e022383603336ba015808c9961f15ac720988995d1c0821dd50b33208e7d427c06601b897d424c0aa277508f29e8aad076c1da012499b27d899941fc26680c507b379a239302c076302506f09aa071419c59689e42732cc8271414c2666b150472c3a10940ec4025d15033094a169403c2ea81f44df0bea09d095c256137429b09482993e1c26280842a309482a10a7c2520a7439b09583990e5c2560e5439f095839d1d1c72a1d1474b1ca87491d3c72a1d3496724f8965227ca92227496324f8961256c93e256496b24f896939dca9639d4e7b2a58e793a0ca963a048a72a488a5226ca9222648a32a488a13d9cf863d94ff34038ff13ebd00e3eb4ee341b8ee13ffd0923ff4f8f4248f8d3c7d0923c7501742490393efd0663ef4f534198f513bfd0663bf4ff741f8ff5404d07e41e4fb74278fb53d7d09e3d74f4f4278f4d3fed0b23fe4f833e09051401cf8240c4f9b3e08f992b2d08e2b2500342390452b2d0122b24fff4058ac9289d0062894ffb4008a25268cffa2684ff73fd89a13fccffe2684eeb3fc89a1003ceea0034ee33b8800d8a7cb660a9c2520a9629b19683ba2bc83b68a5c0361514e7f2a58e7d805cdde80561ab250a1a92cac05a2ca5acb0989ac985ec25685e612f099a12d0a0c2620a060b7099a0b581dcaa681d4ef70998ef5835c26a835606f099a06d815ca9e8154cdf0998cdd1dbc72e1db477b1cb877906dc94e06d428709782850b2c2620b242cf09882cd0edc2660ed4abb2a68ab92acca9a2ac4aaf2a68aad0b1c2620b142c309882c10afc2620af4987250898525fc94225f483f1cd883d1dcc72e1dc47771cb8775231ca9e2314abf2a68abd1e6c7321e643c709983c50eec2660ee43c309983c10efc2660ef48cb2a788c9230ca9e23048cf2a788cd234ca9e2344eaf2a88ead67dc00a67d454709a8545152c26a152454309a854114fc26a14f5ffb09a9ff9092caa60924f932818f91368cdee36860ef099a0ed85dc26285d60bf099a0bd839c3fe8396043281a0418a4ca822adca9a2818ab58a3ca822a68a062498ab18a2c0f62f79a518a1c73e1f2628300a81cd89fc06203a627b162859a) (ReplayFast.packedGroup 6 0xf79c89719ddc276483ea719647391ca476731858a6e4647716185826fe64737b09bea1669cb17badec67bd8e0a7ba646f2d382593e1cb8a3e1646b29e89fe89564672de8e018f0cbca8f064632b78b02370645f2b68afe370645b056814e012645701f808625f64532a28979913ca028f0644b2a295a9911cbba32c8d79910c59e907c9fe29ea41d90eca7690e643f288889990ece2a30a89fe29ea0a623588268c090b63eda1ce212946239550c32098c7e21590c23a06437364a15590ccdc22d4897d90bcbca206642738aa423385a21a3a0640b2e382cd8fdc936869893120ec83a01261a7280a1a58f7ca0220663db01c807a25f635b0649e6d806c4c60e49d996ebc076902567338b8e5d59ac10a05b55fb2ec8f674018f29372c20e2a3823d29acaf237249678758f7680645a3377966d167c59e18985a217f960a4c497c627b81c25fb8dba81f8fea3d986a259c45a3167896618989fa1689bae37186a25f28db208395fa377966a29a867e1c09f916ebc59e16892f948fe36a1d145a3189859e168924e070859e16885fe48f45a30708db6167896618985fe6eb8dc658386a2567867e38b9c261c686926f885a25075baf6eb8dde070859e27e85fe1a8968229ca4256ebc1c236d859e259862618f851e3719bfa14f853a2b98af200a80361c0870e1ad9c266f882ce0f1867e6eb9bc61119579842c21e8425dbf76f83ce78b62bb385a22a39a4a6b17f871e08f8a6a59b97c98adc20e08f61f322d8931228c826228583b1e8895947ac1de8ad50c729fa3d9268ca921e089a13d6ce2e30a8e612afca062498abd167c62625991ea431a1f260e8a8256a85fe36d851e07081d2371859e8ae8f5960ed83a2a095aa17f928237781c28f961f343191ea259983a2a095aa18992721478dc64c18db219f870208f9ed60848539431c96660e9302189896660e8a8256a85fe37189ee431a1f236e932987cc1c271150c73ae90c5167dbfa167853a19d924b084823d47ac62647a896660e9255431d0c687c51eb189896660e91ea49262e329d966d60eca82083870208f51eb2598a8247a95ab086868a08f55a329b873e8d651eb25986263718db617f925a48d8e2e19f81c2709871a1a491ea6f84967259a422568a3f618989fa56a95fa496923629ca3de81f55ab568a42206e85fe4be923f90a9315259d5a290b8db22598eba2a0a2562788ab69088dc68a086268fda16e06e85fe8b895aa48d923e4928e2e19f80d66a9871a1a49a5a47ac5a247a55ab36c85fe37795aa499927207487a6035983956ac51e56aa4318f7e1be8f7643319f851e7b5871a78d642f2598eba2a08ab690895a2371a282189a3f685ba2e249692824af930614780d636d9a6d90acdde8f964278f9966e59a55a3259862656886be49555a38fd95a2908927d568c51e56863c730d8e61568d5a237186268fda16e908930219f8dba8f164231af89653d8cf6287255a325986be4ca49678fd862625995a159ce1ca59f55ab0649a6d259cdc6189a3f685b81ba17f95aa59c89665a7cdde3769629259cdb627a91ee3858a1641da05e259873a5a755ab8fd862627e85fe06e95aa8fbcdda8fb641f1c4a25559bcdb259b626738a8db2899641b0f383ea0f99de58e4c3da0f79e618a0c0128a04f0301f898b2d5a10d1ebc01600d81cd1e9c93e1e98fd63faa05e3fb853241d82061eb8e191e9c93e26289661e982063c085323fb908a8e447a71e987be3fb9072386641729b89611f7c7fa1f789dd2dfcb7e2de89dd904c8f2502640f29b88568af896187dc3da0f99db557fd5fe903a1f67b6640f159856e74055ff74e95fe7e4640b2d3843684363ff074a0198fdc072073802a00d86a21c4870e1a7a3fe4ca8dc6059a3f6900cdba4c063ff1c4807207380361a78dc61c386a200a8166900a3fd901cdda8f9640336ca3f58ffc072073802a00d81668fda3fb36d93058fddeb20619b858fccdb629b91ed257c73e25750af42ba1ad8fbcdb28cbce2a8cb4e673768dde58445a31a18db227a8a722588fea86f8f6642885a20fa8e658fae1be4288e65888c73e8d55edf2458ab9648c41687755ff1579ef5568c5fe87c95fe27b90c757f8a7236ea07e3f5a1be87690a2888969a4d095a13ddcf76431569f24f89ea8fa962a5a78dde074a01614791ee41c90866489ede29b8fee3c497f65e8945a3e487a65da63eb27a8dda8cb63e727a8dae29c91ed899cdda899a0158f8c0720735677872a1d68768f5956ad5aa581967636ca0168728f6642255ab27a8dae29c91ee2588dde86f95aa8f7d0a28894f633f98f618f6c9222ae63d70358205872c67e87263d3805a3cf886a1d587cd622601a1f25a5566f88ca22557fd66e57f97de87ce1d6074851e379a1f18f2dae60649eb159cd6025f897da59c81d2377a1d6147a1f387c90b98f1c7027b563c31e1891220661ab1d781ca86a63bf23389ae2ab639b8e688098eeceee30f63b736b8e158ecc01603b50531338c82))) (q (q (ReplayFast.packedGroup 6 0x9a4dc1207d9a8d9a3c78e206668b30083b98f0ca028f06687187966d9a0cb4e843667f30d8686396667b3c2820599dcb5610c66232a28f7a98866732d18dbd99bddf276d83e6721666b1e588d1999ca8a299666372f9d018fcc61e8fc665f2a2a43390ca0dd996c15e012665710f813d519d4660e2665303595d5905c1c236da4158f1ce2e8f1664f3138b05519d46603b66039809e118f1c6828f1664b30d8855977c91297766470748965990cdda5876013377a01198fc33a98ec0a603c66372d58dc198cc8ca234878624e65a7969909598bca76889662b03593a1989e1ce3ed8a7630da321988e0fe26148a323e8c862288fd28aa48a332188a1874c0120058165417ca06243a1d1387d05e387546b415905a8768fb639d8a1651a661f07181ca012661b36c8c2a396661788a8e55984cbba2f0a1ed8f8e3e208f660f728a39276a660b3778dda573660736c8db65c05993640998233e99916bfdb5a6bf83da6c666037738e0a78765ff0f08ad284365fb1cc89462775c83720a5fa0fa83ce78765fb7a983de76c65f72b48ae22f665f37959e6a2559bd597bc81a2038b3e0a365eb027a5e701880f17b9de0e7b986427da60e327aa0e1978e2562ac89263b1623f2288fd23464e13376a23d263ce122638e21502c8f22e79409977ccbe8d065db3768c7e975ce7e974e20e228633b27aa339973c3ae0e8813d29acad229a65cb281890e2ac65c730a8c3648163f327e81c28fc65c326b8ab1257ca6e2576427376a4253d6ca763d66413279a411502c9e650265bf27ea5bd930c30e93064c737990b192ac1d60926487162a4c58e4c3ce8e4625b27ea259631cb52631639f0cea39d8f3cb76921623302ea4a972fc06a72f607f27ba07d09cc24e09c503b0999039882ca9688261af27fa3cd20ec8ce232879620e60bb250a0b94cecdae4ce89591f6cdda88ca1ad1e6c0aa1f6879996fcdde1848e19966c2260925fd71cb8afe2b68a8a966517f7829e860f49f5d440d10245f857e1649cd945fdf067e0858673d51037cd9d2e15d9f813f7cdba3f7896143fd0fe30a8c3644050ff45f8c2e43f51772f391767f565bb2bf8ada37365b742da5b38738e5596bcc2a430c8de43062731cb873689c65ab3839072969e1da8ac65a327f8a7a25e659f1cb8afe2b689fe29ea59b3708979965ce4e299633b36ba3397eedfb67a08cf27ee655f91c9c0e1549ba5682c3520a1517745d91a1403da0a957900e716830268665931988a65963c8f6568658b9619dce0fa9d95961c3ce0f79e45960e42210f657f16785061c9657b140872595dc20e299655f6829a5272782de7545ebf0d5a0f5737ca8a25f5cc37309ebe737855e7c25ebf154854e73e5cc37309ebe15d9ed192cd1421cf91498ceca728ce89618aac8fa8aa63cf29e897d631c9761de4e6b13598c5396ce5a2858e69631cc2e34558b70468c0e92c588f27ea3ce896587b62d988e63183e661e588f0f4988d62dd8ea62083da62d592304499221a7a0ed641c012009813d627e55e62783e60fc9905627d8820fb989d1dfc07a2d2877d95cd8aa65983e6646656f32c8caa2c1647f2a78a9a91f656b05192f1959d99e65983f262a581b0449921137c252137580f6039819958c2660f08af6012588f0f3988d957d95263a83ea623655b04483b5955cb820b065532d0836201a828594fc34a94f58970db8d66146582f2a88a9a35a8ecd603d80e60b8302625580f0c1980d953cb82351a199952c80203c581b620981a0c498fd951c0a602784bd950d2961cf928994fcb8294ec0a60b265372fb8399603c31e603653331f955994bcb8a0b0652b02c82bd949cbea30f602b225a029948c06603c42c702982c5947c0a60af651b2e082c5945ca4a2918aa22a986f21be83a219c6513023a4e9943cb8a0b1650b02382a5941ca9e2a9810a93365032fc839993fccfa93ecb622ec64f719686f193cc09211aa4e993bc46293acb6a0a864a7339a4a5314cc522c164e70428169938cd3a33664df0468cdd936c2a2935cbb2934d0063ce64cf0278169932cb8a0a064c715e858273f64c30c1831269064bf0139ff592ee0c230f64b71fca0fd92cc4aa0ef4ac32b08ac630f5beb92c9bea1639cb192cc5621579b9592bcc8a39e64ab2768eae2e284b217c82cd929cbf63194caf32b879223055a327995a1928c30685a61e738da1e5908c1120f1510f01b8b3e1fd877543ecdda908460f46891a644690fa4438ba21838296758649f9279cd671682f267e649f92782da0c29a19927da820b79d61770c79e2f35a0b68283060bb831e6765a0b77083120b89a09770ddc2678649b9269de273c83ce797649b92683d20f99c75926dc9e0f69da5925cc0e8ea649306b8549923de160f69d25922c2e20bb9c91921cd2286664830a591b545dd1a62e7917591fc87e24c647b1678631720dc8274b83d672a647715b9c4578cc47a30383b9770c2fa7135cbf0d4a0c9719dc667709e320f39cbd770c3d6) (ReplayFast.packedGroup 6 0xf168af0e2837a02982cda2ac06a0a2686f04683b59b9e6e67a78cf67a466e733f8cfa7ef5407364853d500cb0e2d987c23408bb14fecb1613793f31d193eb3e38f314f8cb323e3a86d3bcc6be5018ef24fe8ebe4fa4ef34f893f23bca20a50053e72a0a2b54f8d402479a46a33989fa39b8e2a3b1a6e64f98b9e1ab93e2a29c61289a66e78298f92243a6e54fad0c64fa68a330483c17b0e8a27319ed615d9ec1a28e8a273f85527c368a3153855e738689f2a9820e8e5689b3aea469a25c20e8cc8249a24c8c22328796059688f02484520a8688b7239cd60bb9c516e5db9615c9ce1a21cde616f688330483b9a1fdc467cf858274e687b250894a37368773908eada1ccb3a9d18bd90afc5d20af686f0708749195c01a005865610183c22bc8545703c7be1d14cdf1968cdd0afc4ae0ca82bd700c53a14f802a2b982cd4fbdc0270385926e553eb4fa8a824fb93f2827e46a3af8e714fbd40227e8dae39c8ebe2af9ede2ae93e64fb88d61cf8e760358782827686b30583bd9b9d3ea90e93ed92ac02e00e816591ee47a18b495f279895d087c21e92a612b305a6e569fc5e6125865a69fa12a0f14ff32a58ff1183e73618347a727d87a5871c8ee87154532a2945188ec1d288e4fa32368fa1a19ce5269668630cf8515a17c1ae9b2539b03593991d9c98a1d9a10d398ce2a398685b253894a150507b1829079a15c82a99a67bb2a7882a242a7ba37468537c687be7cb679f01da79d8e5c9468e5684f32da3a1a12df8277b83d679a684719e9645a10cdb6804683f253894a15267d738b8c2e9f5683b2f288098e8c82a8e8476b1da897da0ddf127ce83e27754caf2a7882a2428cae80f8c56312a2018e9c82a8e9665b7da8e527f14153054a659a0ccbb21d1a82f3e3902587ec0d687e682b36b8e0da09c82a240a341880cb06207a2018e3c82a242a38da08cbde7cb625f2e8a25da07c2aa0dd681b2d2828da05e09604883bd631c08263168130ac80bda03cf823ce626b376a269a02c07e83268074059049a00c2ea94467ff9878f799fec07e99d67f79e49076873a6199fcc78223687c99fbe08e89467eb2d28b4625e67e736ca011346cc863464f0f0818f0e89467bf2b88c69186c61a9ef67e38aca1b688767df29c8fdd9f6cafa31a67d71a08e619d8ca729d8617302da1719f4cd623b567cf02780498edc9ea8ed602336ba0218c7ca768c7439f119839d9f2c8768cf47671d989859f1ca7e2488ab19f0c0b205967739dc8cb62458a3228d88c22748ead8cac8da8ca621f29ca21d9efcbaa26367bb26e8a655cee7ba5ce8baa4ed67bb2e88b9e4e465c329f89069708dd19edc9062ac67b30d6827d3f4c13a1a54d1b3468fd222967af0da8bdd9eaceb243166ef1cea6ed9e9ccbe35b630b264a3091f1cb9e27c90121f18996881602323ca0219e4c61a9e44e771cf8e75808ca6e1cf8b9e80867a31a3823d39dc9ea29b8959213cfd63f8a1da3ef884e39d679f1029abd9e6c61a8fb602327ca0215f2cdb236d97c99e5ca062438aad808c95a3f8a05e823907680867932e8898d9e3cc1620f678b238a0598c2d0128c267872e7a259172c5ca277498327f89819e0ca061e1890e20361371cca1358c8cfb6873a3219dfe5ee01e880d9deceb291a65e32a0a5e19bbc1ba86b65e327fa3da9bb639b2818a82978546329d87d9388c90e1e18a068e6905d1f1d0123e98e2251887c59ddc12a07667733ac9edd9dbcdfa3ab676b3aca2159d9cbca35c67630708fdd9d7c3ce740675b38a8e2e5926097825907d8f1ca768f1675736b8e5d9d4c2ae0df674f299811620f674b0858a659d1cace84567437c3858e7385beb6fa9cce7ad856a700673f7f5a3da818673b36c8db65f447930b387922e288d12e3cb8e0b267372b68aea2f466d32b3a6d1965cafe2bd873696567332b68aea2f3672f2b78aee2f4672b1028f0147bc9ea47b6727004813d288c10a649484f288884d649c09e059587362a987215a99259b6c59e9b6547302194719c8c1ba56a671f1dc876e83f806e2cf8389289cff6289671b2b48ae22f46717133957d9c4c8022f7670f08485499c2c07e9a067072b48ad6393670306b8545519d4660388389892cb9e89266ff8d18a659becd8a3708ace38066f70af82c202e8b8d9bcdf827a983e674b66ef27f89828a8a1ad9bacb5251566e704983c56a1c3e674c485b30083c1214c8522848859674d9d26a1624b133a24981cc7ee81c4efb2d68ef9887c9ea88766e322b8a659b7c22a29966db13e872585fcb3a85f66d72cd8bce9b4cae231966cf1ef93a19b2c07e073657b3afa5799b1ce527f666c33638e4d9afc78e0388815699cad269966bb9a6a1559adcd8e3938ad28d166b302780e96b6dc3e07d9ad996dce2a96d6643377a641674c1fa08099d17c9de467c98cfa7cc66af1009abd9aacb5201e828d9a9e69a99c65b796da2b19a8c42a31b669f26a8a659a6cad62bc8c656a1dc0a07d9a859a5dae607d9c45)) (q (ReplayFast.packedGroup 6 0x47f90b636ba5b147cd47647c86be1ab86a251e940e991942da69c6b64fd54171849415a68c6b249464579158989a67d2064828b9e47c699b200893941ec1d241e60c38308271703c05270369971af92013d8cdba070a07e1808f61a64dd620c19d49a63c14647e698b7539b221179d99a61c73e3e869832538942295a3e194bc4b294b697f01981cda5ec9128d06897083a896a5dc07208f69738c18c7186ce1b2081696f235a96b2a08ab9a59e46a1674d232cd8d2231a6963192853da57e89205c607321da071a56cb3e515650f121a50d2e3c9de1788b8da55cb622ec90223b68462137614f01ea14e8bf69534008c95a53cd6a3b561330bea131935ceda40ba50a1848bb584ccb661ef80522c893fa1378c32935405b016a131a52c0a203a64db0b88b66024a4d9a51c7f203b61ff0cfa1fd3dec07a1dd8f7a0a353e34f89025a50cb667eb693f0d98639682c06a682693b6998c71a4dc79e03b69333678545a4bcec68d8636b2cc874a033e36a09c400f033800da4ac06203b692747a89dda48cc3621448a71e088ea229506b3229069992c8269924dcb04e8696372632f36b8dda8cb691f42f8efe068598733c8d06661691b027a27da45c226299622329ea5c9587c9f236ba221570c73e9fc525349495c1586e46a3719f3d494d252585d61627e86be587961a187a3eda44cc8a38d8e81a43c8b63365c0f2c59c0d0e6cb6a2fc84620e6667f3b6a0f205d8ac640c64d327189ae27589ba2df836e1f98bd57ebc2a29348bad66ed9ba6db5b6b6b89fe21ef9fad66ed9ba1ef9b6968bddf61ef9a2d8c8c7be741630b7e39df21189d7d47bcdb618791ed89de0be300a0d20f04e1323b8e1100ec02e00e816d890cbee6fe609325285453f7c1ba3f74f7f29b8c2a8ed8dae8c890753dbe67e89da649346e0928904a1b0518d19191ca1a37786463dba30a3df67a339c938313484d64e06403086a7a15decdba5de411f047816d8fee3fa90093298fecdb28fe690b2a88e8a80188aa299690792c91395cec20e43490ce8184ba75ce87ca5e38ba65cf67bf2b3a7bda40ca6a8b36607981972636e96fd9cee73a5fe8dba5f368f721f8c7522acc0622a883d9b8cd6a14453ff090a6e14fdcef24fd51e708686668254ef34ff8e723bc91e5283e8f62839f5a33a9f5da3ddf627dc8d027df6393a3da41a8e49d99a3ddc9273d83d671b557b55e95759d0df1274082da75f557b55e957e1af922155ecdda27ea742a3d8da63859072876a2b255e6743184a7419b1e6c67f9674353486ae48853ef7e48e0a7de50674fb90669d068f755d87161c3861ea3d957972cc59272c68ff1599ec1a3ee8fa156858672d68fb733856e7ad68f736c9f3da3cc1ae7fe869a15168ef329a341a3ac04e942a1627fd441b1069cbda39c0660d9a6b1a38c45632562c732281468b18e81a37cc7e23b8e2a8aa90566b1cfc68769ac62658e819edcc3630a949996bca7e9ed651b29da5ad919c33e9464abf3af8abd8ebc61288163073af90c58b2e8be8f8618f1c287061c09e51802e2ca2c15cc77e19d020f79df170bc7ae8a0816d705cc562c14e930ef869e0f040fb124a1f222d8aaa59a8cda24b8e9203e5bfb8029031516ce9a12e8cd94f7c49a2e082814e6c0d24e653c335987de2f74b7b122848e2de53675ab88ea5b84b7b176837218a93664f083722dea19a353992212f53db51693da4f785921579bf9516d45a7059cfe15c9cb5705c5621659cc5516db926e685666e953df4f69bee15b9c254f6c59a163856a7b553cf009801603a53c317683724f093ce18a53d7017805670b53cf1768b7a0dc86ba4f3a4662008ad62f653cf1768b7a1c486ba35da18e91953cb33ca5254f0c5da0dc870e18a53bb33ba5254e9d3a6015805e70553a76e6805a73a5367178a53d4d7c80603d51db3ce8f4a0e6c2a200183993fdccb637da3811f2d3ce4e191da2a086be1ab93de4d987ca4f086b64d78a1e4f58ff6415a1da9314ff74f38a821f293c297293a64e18a1e4f588fe4e191da1f293c21ad935e4f386be4f78a8228793d632084ce34593da30b8c2a46d813a4ee4a1f3af9edd1f2d3ce1f293a63e4a28e8c193ba4f590b620988e24f68fb629da3ad1f2d38647686be4f786ae4d98de60748a9627d87821f28ff642e938647686ae4d986be4f786a2875936d1f2c8ea1e087ca4e193ce47686be4f7893e28793ca226a46a31f8ebe4f547cb4e193ce47686be4f786ae4d98de60748a963f28fce3e98f0a42fa3064e989f6035878223a8ff61f2893e1ce93ca86b81ba51663074e193ce47686be4f786ae4d98de68a393d68c193d9215cfb221568db0279669a35c70218b614b0f7a1497b1e8d6160856a7b168d770485526ff68d3a34a8d66ea856273268d7163855e6ff68d37409c2a15a9ed9a33daaa1ef9f55a32c03e008813da31c03a007813da30c83623468bf00a803605b68bb33e8d067fa65db237a5d9a2dcede10c8b4220567f736ca7f5a2cc11a) (ReplayFast.packedGroup 6 0x538cdae53854eb1cb80221cc803228194ee24994e953ec20e96554f777c9e6e0f59f8553ac0ea2034fcf36b91493ebe1ae3c0a5a1375cfde53a915a3f38aa245491621cb873245a8e2e967914a3758b9a2e7913a281880a246914230a81c28ce4dd7458916a967914a36b8a7238b89fa23b94f63978dd642a90a22818fae404a1fa44e54f719f9169375c9fa5388dd6377a5fa44581e243454e3397a1ce89b4fcf454915a3f7916245c8c7e38da2e642e8fa642f8fce41894e28e69139538c8ee27c8b9e1e094e153ac63e53a91522a08a9a008894600c973a96554ef1cb873253b54eb53a915153bca06249a83953aceb2008803e00c973a434a36226d86e605b8249539c4b605b54d31ab9615466cfde2bd803e2ba80321f486b60518c8a338816e0b39199532d4d291c855a15b9b95466db3a6d085aa6c251977b0919672ca8f9465dec215fa8f9464c1d28d4a1d5463c72e1cd918b2a3888d451ca9a2a0821a8e54fdf3f79145449c73e6ae484b39488493f7d1964638fde464872e2bf8ada2a086a656a919a06e8dc2968a7e24624fdf3f7918a917872e968918d3f7d19227a80462bf8546449919629c8e2e19f94ca3f7895296e919236d80222b694d284386927c39c261559ed5534e472957855615a9ce1532c0462bf8546254a5ba0088ada167843207387024f654c70d8a8a9530e0761ad816d327ca5229189dd326d6f232195212b1cc9a2b18c9d523cc5a993540f3e08f494f9cdfa3b45357850a1e9016cb121ef80594d4cb565dc4e570ff9a09383c35a99d47d31f49489268c4227af47d31ab86b61af94c22688e5656594da8b690ba40487d255a89eaa1047d326886b653487d239595861af95961ab94da383954a829a46a24387121c58cda5568c7e97686120619e49395c7d238389a253086ae1ad86be395a46a1c487164f99352537954e27e8dde184a2e14d4e0a62439352531a43a53253538ac90ba3dc901224381d227e8612805a25a897a8863698b9a0a4a5a21fc83864d588564d453e753486ae1ad86be4948f765624e5726894d21ab86b61af8e56494958a55889ea184a32d395d4c238b8e0e26886ae1ad86be4f994de55b954e29c8dae30a8e56428901280553e726894c238b87d238386b68ac90b6817a1ce503a21e29c8dae06e8e5e19d93e5503d53e2a0940e97295511f4ce0e26887d253094d21ad86be54c953a549a2da42da1ce54d867e3d64e0f1f486b63e4953653087d21af86b63e4953a26894d254ca2da42da1ce523952e29ca7d6383548f53087d21af86b63e4953a26894d254ca2da42f906282988d6241952a31f8e6a383c13a4fd49a353086b61af8e0e56447d31ad86be52395921ad86be534948e56287d2268954e8089595268ca7e1ab86b61af948e5378dde534958a2e788fe1f489e624f81d20358612268955e2418aba2ac870a26ba25a81e899a090a211523c7d253486ae1ad948e49494da535a2b2376a21a539548f53486b653a948e56154eb530a1d642e901237986b6523958e187a205523d4c287594c21f48a7252354e72798b9ea0a54e3871a2511f4c7d253094d21ab86b61af9562533956e379a1d642e90128eb95651f4d4d21ab86b61afa0a691a8a7a235870a1f494de564958a2e780d6184a25a26681ba8ad47d353094d21ab86b638d87d2536958e56189f22e7a8a51f4d4c253486ae383a2b237687d242e92523dc942d383c6ae1ad94d6379a1d642e8f721ad86ae50b94d51f4e0a6235a2b227c8dda2e790ba4048fa63838da6968873a03587d1530d4d21a886ae1ad86be530950253d8de653f94fa8ab90ba40494e68eb94e1539cf925398c2a29da5b636b94ee829a43a24394e9858c9e686c895d534d48a5349ac72a08a1d534c20e5228ebe534824a55fc9b68d8557769194f306199b1534d4d21ada8be5228ebe1c0a46a2a0a3e1534d48a3af90c61ad8a828d88a1e26da07652d94bf042a72659a54b71a4a57952bc0d2035934d522c6a21ad948a53c548f86ea385522c6ae1ad86be534957e9919575407c2522da901d520d9ee0ba9c553ddcde63dda1d551ed0be3f3a32951dcb9e89a48e71e088e631fa43e8b9544f0b69e4150dc5da277542729988628bf520f50d942648386ae39c543750d920d3ddcf7650b544b3aca77150dce7252d81d21af94be25986a2512542f074851e878542b0708db61e954171248511504dac6425485738a8a7630a88fa2098c7e6b1885547ee16292f51f339c91f247e86be3e486ae5059482504948607486a22599431505d1fa1af8a062a0a28e9728ab2235941652f94b65238dda1a888265128e368b1a9a5505c6ae1af8a76505925252ba64218486a227e966e510541729d86ae1af8c2a50594ba508948a38a8de6430541729d86ae1af941650a89fa1a88dde184966e513541729d86ae376940e50586a227e966e50d540f3768e2a94651fb2818f9248391f62a0a28e8d88a76972920a481a5c63ae91fa484a43a8c08e2a)))) (q (q (q (ReplayFast.packedGroup 6 0x714cb1a0c49ff5175c5d6277424702b824564aca5a28da38a2ac58db94a9b65635d0669c09195634dce61559cc9624d89268458cf30a9709619c60261958cb0359a81630c6268de58bf2cf8b3a25e58bb0248b661149fad624d89275c58b327fa4313e1cf8675f58af753846a79958930c49c5561dc94e82458671479eb5615c4a2a1b582b252894e19685c2152427b1158279602d80a660581361999962559969602d99638299290a7c4560a7545b51683060c09829516d80a0c79891410c2ee7b04bb72fda2cd2c4c8b634e94590cacb622c4831a38290410b9cb8a12c82cd0a7c2e616a827b2da829d07fc44e940405b7149876016806a09e842e26298da09f82320d6985616298bd016dc5261d827a2ed98be016835e09f405b63481fe62c98120c79c5261d827a2ed98be01d842e633827e6eb8232843898a302832a63598562c298da63298ae341805a2d98efba0b8bb12edc27a71498760a9985601d842e262858a636427b6308a56294894a253827a19c85421709c5261d807662f894225381ce15e985509ec94a253854609e98b9158c35e0a2427b07f98b271698c27149876153827a0d698bd0a9c942253a6c907fdc5261d841e07f427b71498761588566615a7fa63641ff71498760a9827a7f7981271498760a98f02615834e07f98bd0a9dfde7149876636a03280d82d20c9834e0d598ae62f98d22c48e0a3be98d22d9981202398ca1ef8bb64088eda18082a580ddc52a02987580cd8567f781f66045fdf714987672f9c5210798757f5cd523195ec32d9a88d758cb1a0b88b662ec546f295946d754c79e03d5d4b115a801714dd4a1649c51633c9426335c5371498c14fec7be4fe5d4b63689423715c531669c51738cdba36c949d0d2c062029834a9525cb3200a5e5633c79e1ef87c2632a7ca6335c7f2cea879716c1926045c5308c9855251c062251894e042a7cd709dc2662683e261d5c270fc83da6355c03269a69d6e9cb6a93c9b97a038c9557ed5fa7fd5b432d1a8796cecace2b48cd16c2c9429995ac37639fe60be9ae5686c03200f8165685d06619294c94d1c9e64d1577b38aa7dd5cdc8fa5cd48bb2a789ba22e8a65585c6ea9db86f5419d066585a4866e685867095197465a8fa7b0573b00a80360595197a3f9195585d066921857615f9ba5570cb6aa3a558f2fc84620e5558b80d86e9561c666964548b0ce948955acdf284f556717984ae7004e7736b8e75558c7be6b0510b45684ce442555f1ef8749539c10a22d80b253950472c38b62411a2ee2ec555b350a1f14fec0524fe48a313388a12a1ca722a1523f017923d43bca7643b5553017a36954fcb2685254eb2cc94e946cc3d646c553b1039a15348cbf63485537170a96154cc836a3b535f0dc935d54bcd8a8544cdf1298cdd383c06a383552b1079ebd549c43691b5523049a78d53fc126a1a54fb89c804553bc4c639c546727ca1f93c3c9f63c3533b0049465228c14622848df237a23d2a1c9ea4ce47672a18765517c9fa51754eb017874d229ce8288388a5530ca8e2a2828d48fcb3248f8271522c0a6943544f01e877e221a3de8d944b712da4c94becb267fd51b311280fe94d519f73582fa714514715a857274e476b2a1876944bd12e451a03a0c68316686514744b9a0e752831e758512f44b91460ba82ee6a0514744b9a420be9e4144bc2e60bd82f2694512b44b912aa2282e60bd9c9d44bd12ea6482fe0c39d5144bdc52713831a716512b0b582e251351232708249446cdb25de51173c890f32c9a4bd43bc8e299250eb12aa4dd437c56a166858278a940679350cb4be931636b9311375d2a64a58dae4a8460f37591ad0b2dfbe7f18cea7f240470b2804618391213f7c946965460f43282ca011912a2a0820e2a98946183404743286a245490ca1b190ca43789b6011a3624518e421a88ec5011cfde01190de26d8a929f1872e2bf8ada00ca36253a9fd63af913a36f914a45a911692ca92a36ba23a6ad50df432803e00c86ce05ba599239cfca42e88e5434cdde0748fed432d0e243482ca43280469678a8243795aa1a990ee06ea7e243c50db0c6830e67850d703595c12adc95670740470b2912e45891a6967868a0868a82011a3e10b2c2ca46982ca2ad90e9375cdae46742cb44682ca37590ee438a306436872e0088afe2b6803253aa59e43580ee4378dbe1cf80d636b9ab5446cdd63f78ab61af86ae0838aa618f89469658a8a52291ae46c8ddaa4490ba404911a80c919d466ddea76b83e671f50e77779da20f99c712adcdd60838aa618f89462a0860f1afa5950b2cdd618f89460b28a9a2a0860e1af94f9183cdd60b2a59e3f78af62bf8aea2b690e643790ee36f8dae18390d69cc8b9e7f98eba33390f231f9fdd183d0e643b8a822ad8f923ae90da21590f10b2d0e237586be37586ae466863237586ae2ba803246682ca1ad860d466d4c27f58dd61ab863e0118afe152859e1ab911a46691b1530cdd600f803226d94c1) (ReplayFast.packedGroup 6 0x8a4a33e7d5a37a9b6a5b603da5d379b81926aa637b97492d28de873e5d68c368de873e47c65d3974920e975cc324b665d330a8c2e47d65b74d8a46a9b6a2925f9c0f62f7841e8cb44e74a684e64c692764c3a6a279b87265f986aa493a1d642da1ce3d6d3163d692cd5f9d30e1bf862613691d1139c4e64a64f4384a8f41139df8651f931a4c397e679b84e64d8870e55e8c827e3841e8e1df12740a7420c2948a6aa57e7067818633c9f6a6d9a1f27e357874c38c2a4b3547f51f97e68e19785633d8ce5b254a72c3a94151fe5b65298c2a51f61874a0a1d64965bc32b5a1856e8cc1239354e33768e2a53858cb6e898ca0f39bc1950e5424a365c796296ed96ec82e3a465b730b8c365e065b338aa4b1965dcf61549ecd964e59230b8c325b565935c78c365b3569b03580d24dd550b5a68c8231f95095a6d6e63229515346ce2a38b9699186cd1a186658b32288e2051a5d5961cebe91a489f051889d95ec916829656f1c4871678f63af3719f910acc2b20df625f0b59d01886c2768eb4f877e38f866d950b337690b2886a25d78ede3a15a9cad958cbf20238b6a118959f0a8a80e324536b0e4959e0a59369957ce0a797654b9c79f192f3c8fe1f147df1f78bcd411ccea41165332daa8e1949c2dea3a48ab29388a920edc7a20e5fdf2c39fdd940c7229f4555f2c5955d587ccf658764df28ba981500c2fa5005c530139c512edcd262ed42bf02c82bd81cc07a81c553324495314cdc4924cd40fb35080f93dbca763db546723f94654f8c0564f864db0bea9554ffca9e4ff48ab28c88a9434c9fa43464cb2c6a4d980acb46a4e561f119a029236c8da58764b327ba76147bc1c247b5faf2d89fad84de13620664af225846a6e94ca73028fad20dd22a05192ed0eacca60ea8835921c8b2277489f209889d17ec1e60ac85f9227c8da227637b8dea7b6483600b3509f69599c81e802547b322947a92b55035a49502321966591cc9429faa145917c8c601164578508c6990fccbe42b4ffb2a48ff990ed2661cf926942bc9063744bd786d895d2cfcb3e2f5496342b8961870c7822368fc6870623736e97ed318ccb688d4c533188c51906cc3230b97998f7c73e4ae63af2b38bc2a2b58af62b9b218e6c86221e8a658e5c28a10f63930c29c91088c222056804988bcc8a238a5d28ba48e723f88e63e989fa035a22d286c782286483720d8c198e2d46a8aa638730c920d8dee7b630c97d18dbc8f63cf636b98c89318d2df060fa9ccd892ccf67974a1b1338a197bbc8fe8925c173129c155dfc3de7aa56c7606a1f5594c91e9d955df03d9a8d4b2d6c64b295de1a89651577d2ca1af977e1ab8f76577428312b8281683c2e268358bf5489585420c9f22ea861a037a7ee420574729e89fe8d298be5d157c37bb97c232195957bbcc8294c512f74a9f7e1579eed22ecade9189745047c0b626e8a6622e811d033c0ce53a512b2a9854214ea85a367a915149d12a44b806a149428b01d82898d4c26a09793d98cbdaaa74083127de62e76f49e4e15c9e29803c61e80362c728e8671439d0e68b983da8b162e78b99ced380cd8a38060571669e35719dc666e28556815632b0f69d9d8bdda460f69a2176fe2f615a9dbd8bddbd60f39bbd6ecc3da0f9858e6ec62ef8bb9ce672b831668162ef8bb9a8e0bf9a5d8bbc30a8db62e743983d272662c777783ce79661f799ba1f69d79e6d87de1f60f49cad71ec7321cd88c20115c638e4a2c671883d20fb9c79718dca20f89c618b1e39290683f298362af0d7a0f58a5c1120f06273230a26f62d8cbe53f88c5896c1123a4534729b9345712dc4a71383d271562538949d420f39d4d894c3e60f69d3d88fccbe011a56d815d8ca8159ba36e89b8d878c4527505ec776d83ea7885dc7721a21272b5b8b7b19b8976ec1129585b8b6e29c8d6f1c8f21cf88516eec06a0cba0c96eddbb66ee9dd215c9db96eddbb66f185567715bb7162855a6ed46578788656843623b9158979884c3ce0f59d317b1e58a71a83d67365ba363283d66e858d37b198d26ea620fa288a6587ec31673660570e383ce8155c13a1f9c12161858a6ea5c13704859a73961e32b48ad68a583c1871c33283d61b301aa0c9815db8a1609bb26f0c3de6f75b8b9619d95632dbc26ec83ea6e253d3028a0814f1d36246d53b703591c14d8c4fa4d885021c38716474a2921f28be22f791c203d861e63253af91a81cd4e8c14e81553631c5936291a87d21af86ae1a887061c384e614084fa04e820e8a4a3622a0a33e2f780f626d8aba08f87ca81da90e10781ba85b861e73093ae53493b64f1a62a4e881d285853af6a38c82a1493ad4d8c6be1ab86a213e936a4f48f764d85fff2b99ffd852e2468aa613f2968ea62345cd7735830a0c59c9d735de420c09cd5824c14641a603b3b18ab9285ca1643e4d138c3a24634460372418a7e2ae57479689746260603312a809e22d9eb57f7ccea9495faf33aa2f57adc11a05b5c5b22d892d)) (q (ReplayFast.packedGroup 6 0x3478f86488e9661c94f873479e6e0b982961399216133929d347c2e60a584e62a08f8634782e60a58f86139a54141ac3520d58f7d3e1c4e68a484fa91aa33e7d58c6e8de9f85347e7962d7c1729a79b65139c2d22a0821a8d8a96a1b589b627f8a061b1823e8cf86a296686ce04280728c5813e1398916a2f81cd139c3ca6aa9f5618f995e659892ea43815a22b9f8e5619df20649e6e1078d1e7408b3209c8f1a3caa0f2401958e75fa8620b39f7a2d7a8ce2ec42970a582e61b184e52dcc79e24a44e70a582e61a8970e56f861298344cb2d9a525026cb7202682a10a5c2e6139929a1a7929a0a5869a4889e6e3e19df213291d213192024b9821a19999669b681860679b0a6d988ae7da42970a584f64a642974a68506488869a474924e99382966aa9d7e05e98d9139c2e6139929938fd70a136937d139c69e4a6947e4c384e65e19e6d139c4fa4d886a61a6957a4c6924e32082967e3a52e75f42e738f84e608382e68d8a96a2a0a28e26d89fe245823e81d80728c59aaa8b2848a8d64fdb6aa850213f96990b9c4e60b986da0b98fda13986b65844ef70f2813d0b9cfda38f84e60b99e6e4da819e0649f6a6aa809e018a67659a42e71398e3e3f695423bd82e61ab97165b2963a38d906a57896ae99b80d613f90e941ac1425b89656962899641a55e358e814e54c89120f19f6a77c81969769aaa13fa919550c4e638f8fda4dae3260b950eb8b79aa93bdc2e61ab95110b9c6ee4da9e6e1f48f8677c82e63bd90ea35b9f8e6b295410b9db660b9a0754dac6ee1408506578a86e94a9df275f957a4daa48250755e365799666d9a07626d87d29bd9d7e11795e13f6c4e61b884e61b984e638f86be3f642e7077845a1149f8e0b99d7d595c196570e8da6aa4fdb5448fda79b8f86064818677c9aaa6d9a8b243a809e2b89f8e0b395431159d7d3f6d51258e95423f684fea1ba6653f6d5be544a52a3f6937d550db66051817a5b89aaa32d903a8e7a309470c3ca1464f7fa339f7938fc4e6657820e3dfa362a5a8a8226d89fe281823e0928072042a3169799c5a04f9aaa05893fe7e383ca38f907a47086ee169819279b8516107842a0b49d027e18b265709d7e17485e67c485527b651c31ab87d29b6a52a8c2507b304a8b138fc20e2a0823e01ca36226d824a042a96a04f83ca2819c5a7e3995e97993fe0568162224a3166aa8e6e1af86e238fa8b277c8bf20649e6e145841e10a8d1e0b49d027e1a56243c9d7e3c682ce4008b5e3234d1f0f28516107842a0b49d027e190f233a8f1a7de8eda83ca8623474f7f55084e641e970a3df9f6a41e88fa5b24f7f41e8f7e47086da584d63a56f8f765c551c33df907a08386ee078824a544a1f27e38c825c54f7f41e970a41e8f7e47096c93dfd07a5b2907a1b995121b8893a2359612053815a453915256f970e5c48dde18489fa6338a768ae8f7e369a7fe5bd561324e87860839b66092a13e88c9d7e114845e79b95e340e9df141ed07a550c9327da954255cd78223897a9550c9327da88fa98a507b1ab86b61afa62e7da957258488fa59597f2578954241ea1e555ce62e7da86be1ad94d259e97ea55ca1d6067907b062819642e9e6e6d99aaa3dc814e018813e41e936198bc6be98b94d259e8f765fa662f1af820e1ad86ae58487d23209f8e22d9b6609281de0b99d7e117845277c9e6e78c83fe1c3a3864d856139c59e6e1c396127c451c323e9f69139c4e6470a62d4edc0d24ed669f4a48146485666f03d969a6aa66679769df198bd29a8a3a54391aa541976d5120e48e7190ec63a7c463df13c862989ac1860649b6697a9aa9470e666139a62e8a4a36227fa33e7d589e22a09ede8f7a5da90e8e3699b84f679b872617fa96603da26a6aaa8ce0c791c198be66698b6677244a31598bd2764b3931a4c4a2da42da1ce98b9315999c4e6999944a8a486ba99bc1726d9818679b85061c380f67c482026aa66674c592764b3931229d89fa1ac924e992c61216852e748892e605ca649993d1d249392229478fd9992c1466d963df4b5a3de4c0643b90e9271983c62e7c465db4b7930a1cf92c1584c60258457f35e084ce55057874c384ce488560b5fc967e3dd96093e1c446112844e3e14f5b36e9f91347c39a75f44e7139a60e97692764c38f5a42990624c5978651f92ce4c388fa4c486ba48884ce79b8d1e98ccba24d8547f31b947e7e1662b24c976e23b9f69983d29a97ee46a8a4a5438cfa541979d73224b9f69950e5427d553c329d8e612e9d28e30a92a5139e5e61398ba679b8a828a48aba4a7a5fa9b59f7a33e93c197eca828a48aba7e19e6e33c93c37e39c5a0619b652e9c4e69798ba69a89f852e9ca8289589b626ca46a8a4a33e7d58aba8de8ba6107a60e30aa5fa657996603d93c26aaa32e9b39f79983e5fa657996603d93c26aaa32e7de87be4ea4ba72e9a5fb13886f52e9d95e65993c22e99f79979c4e6976e5b67e18c6e91aa6da8a4a6d62f89f7996de46a) (ReplayFast.packedGroup 6 0x8c29b66217886e0ff9586a1b47bb0018326107a0c516ddf8e0a588427f7903e3c8903683c8eda0019d027149aaa16d9df285e9b661e89d7e0b883991e8c4820ce809e59aa82697a45b70a588427f7903e3c89d027149aaa40a90363b68cea16d9d7e0b89d6293c82721e79b667d5809e8c645b77409c526aa80060ce846e86882a3100a3a909ec27a54a800509edf867e380060a5827a6aa836e7408b262fa88420a89df216d9b6685e8f4a3bb93ba30f9f6a339a71116dcb26027a5ea72c879e1fd9f6a7d593ba0178f2e1d142a37408b262fa8842657996610081122a3907e110847611b9b6675f8b6a0a89f6a33b93ba225a95240d42a30db8d669c4427b7408b267e380060a5827a77c85b675fa30a02382de2da91fa0a845b70138b26210a1760cf9b6685e8f463d2a0da3bb93ba54f9f6a21d9f5653a874636e879ea1c9f9109ecb260018296210995e659840209e9d7e0b7a4be3c68f2a3b68eee944a4f24ee84426d99f6a12cd4fea1b887a561427b00184020cf846e46da5560c285d27c4400700197e5040d0224098eda3e382a20008745026c7b293240970f28d21001c2560259f6a7e185b67de8b0e79b8d06001a5d20a58842026810275f82ee2d9827a0f294f662d97f109ec18e0a69b664069df1040df8679b832e12d8b8a6d982c61279df253d8101026c5b60259f6a79b9f867de8d06001a5d20a59f8e2fa809a0f294f66ee9d7e0bb84562e39b662a384a24da409b7e19f8e2fa809616d9f6a79b9f7a341a5d20018296210809a7f79036400827a75f82ee94c88ea7eb427b01a832e9ac409716d800697482967e19f7a210887a21d8862025827a0f284b253d427b2c39e6e341884209e9d7e0bb8b660a69df210284b3129a49509ec32e2e284b20b140977d59f867de8b0e79b8d0601a995a6589f8e35b8bea2899d7e02583ca53d936a09e835a832427b0449f8e79b9d7e1159f7a0bb995e6599f121289b6662e9ba656193ee22483c29ca8a6a3eba3f5025c4560bb82522d88bea1ca8b0e3419fae7f787ba1e8903640f8eda4008aca40a827a0a88c923788e322eb80968d3a2d5289c06a029832e03a47cf0f2a0c916dc006531a5d116cc09e03c429b2fb84468ee91d9001de6e00197a9040cbee82b91b1026d7f27da40077e19e6e74083ea2c9a5d20a5884221d9f5601780067de8d060c192fa0338f2a2548eee4018ac23118bae36ba3ad001dd020179f8679b83ea2c9995a6588b9a0d29d7e0b592fa48f80ce3c68f2a2798eda83c8eee4f29f8e0a69df210f844646da536026837200181027c4429b23580c26569962044a0326d98452024a88e026829a2db87ce3e78fee16d8cde7b6425721f8295041e8ce703a82e51f41032fb8b223c68f263ca8eda83c8f963bb829a94d82561d38c4216c85ae040810629c8e2e28958db2248b71633c3061118b1a2d99d6240890263b68f1e0a880027fd58bf352a9992e3c8966e945e317889dd1ffcf2a401947d1f8e94a03c87e21ff8b8d5fcc18e6d957e779b97ab0679f695e1c2d283256573029f55584c1827da55e30f2a02d563c4462d98bb240191d955edd4aa03a531550c07a9ab547f33aa4f9515c3ca30253ab2d38c021038c714b9cb4e1089a09488c3ca72f50eb0b8a67e3c682713f6c3ca9a04d1f1ec87452d7c3ca31b44e72d294550ebdaaa740a32e0b78b3687f9d7d0b9c2e27de42970a58a820b984e6347a21603d9aaa3f690ea0eb9e6e48891b62d7952687d821a2a0a97697352230c083160c79d027c4a2ae7de4b5f7e19e6e110863e46d95422d743af0eb8d5aa5a43af43a8a8288580f66aa821a7e183ae488847e75f52230b782fa740952a7de43af6aa91b60eb9df20f79d0283da0c67dea8ce4ea8c364e443af46d84f61108ce665799660ec83ae11b847611e9d7e6d99f8e2fa9ba6224889620f9f6a2998d6619b9f7a7b6a1327d5a0c6740855290e50eb13a90e93f6c2961398a820b98d1e88580f66aa8fda4b99e6e48891b64da981a549a1f54dad95e659936a53d52e72a0a21603d9aaa1428a1e52f817a6d952230c082ea0c79d0275f9f7a2e08b422f64fdb0b982961398d1e3f690eb79b8a82885a2693f6ca8288580f63f64d1f3478c6e7e19222146a7a279b4d1f43a8d1e0e8844218f842a77c83ca7e182563d18f228a483ca03d9aaa1079d0243c8bde8cb4d1f347850e79b8c6e9e89f86488c6a296d4d1f34790eb79ba29289a4d1f145a2925f99361139c2962a082e6086995e6598d1e13984f248892e639c90ea53da1f6850947d43ad9666578a8243a55430fa9d0201da5cd51fcb4e31c50eb12884a662f89168ef4f8724581692d7df8679b9df253d82563d18f222d79d028b780766aa813e05f810a6d94b5f43c90e9139c4e62a08f864b992222d78e722458aae26ba2fa51f8c722f08b4e35ea49687d547f53da26e35d536b044907d4b9ca8288584e691aa6da9504f87139850697e4d1f0a582e6347869e139a5f9347c296))) (q (q (ReplayFast.packedGroup 6 0x4f1d3c641a503340c9f5d4fad3ea73c99ee0c89ccd4fad3ea0c2830e6a653eb7c0831269d53cb05e818a3cf53c70bd82e273353bf107807613ca0c9462d18a624536b6c28dcd4b9ceaea1da88140bd02e75d51fb73c83de778518b46282e20be99ed46cdaf60f79b11462dcf26a682de75c506b75c9c560c39d5d40dc62e0e0503377783de73b502f71583de750501b0b79a453eac3d677243bb0f283b93e7d4ee13493493e2caa6a49444b47aa075111c44a6c484466c1444b112a1e12e3db0a37142870a18b8d3cbe36227f8dc53becb6a5674b9726b89b22e5a38112cc11a12c424704684a20914eef8a480f53b8cbea92b4e5702b816938cc0761584de383c8399348cd226a683167c04d230c7831a69d4d1f06494f1337da9a05f9b55311c3ea7db4c430639ced1f8c0a601887e12e3d9b20639a952e2cb8a67b831e73c4b8b0c183026a6410704199ed2ddd4820c082d66844b6f1e7892d2cfc19e7d74ac32cc805e1d1a82e75847778308775268c1866d7486f2d88b6a75c485f0619b59207ca8e41f42970a59e591fdc5c640247bb2c9a4ba43c47772c993c9137c79e1dd44b3126a7c10ebc19a73b42970609b210a1c19a05f9b5106fcb6a6e5a511069c266207a8a105dc17a6c8410705f9af5001c00604181a605d92e61088b4e6aa9ebe7de81be0b482fa0a19d7e004a50d06fc00606981760a592e66aa8842221952a5499f567de83260d3906a2c59c0e75f9f123e28f962d9a4d505dc10600181a60a59d0205d82d206f9aaa5229d7e0b8a3ce7de4257018a94906fdd022fd8d2e03082de8cb83ae75f8b7685da04e8dc41770698106001829606f9aaa0959df25229d7e740842a1379b663489f7a2d984b24fa8175137c42a2fd8d2e1248a2250586be6ce8c6906fc1be0659f69095c1a6041800611e981906fc256069c10600182967e181a67de81be740841e1379cbe6aa44df06f9d0210788421379d7e1fd87ba7da47f709e9df221088767d593fa11787a26d947bb50090263e39c0e59547a31248d424cda90e1af8511137c4860c984b66d98182802850d06fc27a77c8bee21083de06f9aaa5229d7e0b8948a75f8b6609e9df20f78bee2c39bfa6d98492027966a22d9f6a3408c3e40d903e3b68f2240a92fa2eb8002015a29e70a8606a399f1106fcb0e2109c523c98f2a3e58eee7038c3e7d58d0221d9f69069c106001829606f9d7e2dd8d367e1884254a9d0209e9df22fb83de13782d28e182de6aa87ba6d9809203f90323d181a61e89f55069c05e06947bb34da139137d52a740827a77c83de2dd8d361379b6699f8f1a43c82726aa9f560db87a31fd8b3d137cd3612484de7da81966aa836e4f18515137c49254a9d022dd8d36210887622d9f56335923e2b49dc109ec47a30382a106fc1060018d360a584860cf813a143410700182967e3810606f92e66aa827a7de84de75f82fa2d89aaa210887e2219f6a7d5a8ce33d8b163be9c0d137c00604181be0c9952509ec00604189a206fc1067e3829674081be7de827a75f887e22184b27da9f563e58cf61ec902e75844b32c6884221f88867da9f560178d1d09edf8e06f9f7a2d89d022c681060018296210827a77c887e2219f6a7d58cf601787b21d18f8a3e5900240b961e2ec9b661e8a32d09ec4de04141bf740827a0419f8e00182962108d4e2cd99ce75f81be8c2887e221888a7da9f561469aaa934836e37484b2143a7421229b662258aba4ef451b2cc805e0b7808e1ed93f293a44df001846e60644b31c3851906fc0060418d4e09e8c0287a41a7836824e1ca94ea3b8895206981bea5f9c2909ec10610a8005041c0060a59f8609e83ca04184b277c83de99844b32a383ca044995e659847241f410709e83ca7e39f8600182962109aaa12c84de77c807654a9f7a2c38cea1ee978604147bb54a9f7a83188760c99f6a75f85b71f0a4d9137daaa7e18bea0018296210a0e675f85b67de8b0e33a82fa041995e65984dd16ddebe00144b36aa827a0f29f8e7e18bea0018296210995e6599d022c983de77c85b675f82de12c9f7a33a8106137c8761379f6a92b9b6512cdf8e2da82de7e1827a0f79df20f28bea0a584b26d9846a93c8f321ee9f5621d9f6a33b8b8d1eecf8e7e18b260938bea210872a53a8ffe2548daa3608faa7e444b30018296659995e137847653f84b246244df11d811213744b311d84b116ddf8609e9d020f79df20448b266aa83ca7e380060a58842657996611b85b67dea32e13781076aa81067d545b709e83ca7e183de77c8112001846e0ef8ae22b4a1760cf9b662f48d6658444df220907d09edf8e7e18bea0018296210827a7de8b6233a9fde40d903e83c900283685b61379aaa1ee885e77ca30a85e8c966d98892027848a59a485f0d48e560ff8b562d69f927d58b2aa029c291eec06a0d4a0e677ca17a9ac9b65137c5b67e382962109fde40fa0da40a90363b6800665799667039f561ee9d7e0be9402137a4f27da8442) (ReplayFast.packedGroup 6 0x2ac87f28fc9702737a5a206e8da6427541307e93d21c292a54f4cf9200c51ef1c281fa41592a5427c1d227e8206867a011425d09e869898203b505b36ea0ad3c1c1c281f8f0647b50578a380313fbc70a3b14e7f30b8c364b44e7b39e8e7e38a8e3637995a53f9e5b247f4e8396c9301285d3064af92da4bc89ea3f0498302880aa82040332608032a4a4983a4a9962004802e0278449258c9fa37691ee36d8a151e6ce824a341ef24f8a721f68dae2589d4a53881ee42590aa3fb8fe660e476b3e48a7e27f876a260a1ae62ca5ae03ba7461e68d8a4f44fd318796d1284d70638a8a113f1d6da96c92c9284d7064b28a125b74e834a292a28089295226c89a23ba11d07ec70a3f481fa53b86e28034e6b18095b1284cc7e50493c1226ce2a30ba0c239a90564168fc6876a1ce3a08e622658a1229c889a5b751932a5919172fe4b2527599718792a1542c61e5c64fd307e94ee1b8870a1b5862e1a58c7672f81fa1c294ee1b58fd131de606371842679341fb1c281fa4a781fa1c294ee542821a4a98e421a38a9a08c8c7627f945131dc23239c8c2e19da6063718e5a42a8fe66658c766b6599739c8c2e2a08a9a04d8f926659fae81f96a9665e8f66659425542c70a53b822e08c8a822a6869604e843a04a950a27fa5e2260a65e9729a6638e883e6c2550b9818dc62e9950a4a5613b590a0325bf60c331fa0c1847e5b25b760db836972d542c1c270f4c9b5428c99839e5b24a560db5918f7657260c35b7a5b25bb54ef1c294ed80be75a92c5e4f6a28192793600b23f8b9e035899a8815faf23f80d63cf5ebf01186e204a813210b94ca09a853a1b9a8be1125cbf80b82324bde1aa82989fe9678942260a65e86b812a9188dee1f58f894b0d2c297292f54f0cc2a4f05bef36e95a1175c5da1755bbf27ea41553bc1fa3b1505f41796bd43bc9228294a8724894fa3499c7907ec1fa3af8eb22a1a28e5ad89f643b89165ba80d680b96d25ad8fc25bf50ef3af81fa5c98eb272f4a875ca972638a8676248a0a692c96fd07eceb23af81fa5cb86762a192aa5b6a28e5af905e80b9705417cdae39da05e86f9076428a01675295ce1b1a7592a1c9224aaa0a65c1a00a7eb41fb3af81fa2a1905e1a3992a37696d6591a3f23dd9702572a0a61b68916971951d417cebe07e8eb22a189fa8a3905e80b86761a5a60637186c618ba0c21849bbe6fb505f3af96ba5b580d623d8f3e24596ee3f0a02e5c04fc329ba9852a1e00a248a0a68a39ebd07ecdda3af81fa1a38a8627e92a64a3926229da6852a1cebe19d89224a98e2a92ca0a64a541fb3af867639c81fa4a9928e30d93c242a8fc23f990ee4a489168a3a0a64a28e764a541fb3af8dda4178676248a0da4a9921627e94ee8a3a0a64a292960358a722589a4e53881fa1ec8a85836c9223afa28e9f1928a26b80d690f8f3e23a9291832c61e1f660c380387da56e60af2098f6d80cce2e92c602f08ca5e1802c68e3f45fdf29d92c9258c9ea36b8a72258505f3ac8ebe35a905e5c99cbf82996fe5ca8e2a19da4b1417cd6a3ac8ebe417a0a68a39cbe13f9ebe5c19faf5cb8a721a591ee1b1a6097afc6969818dc61b1862e64a861e5ae9bbf0359a8964acdda8ac90ba404945d417ca8235a9bbe3588d3e3af8a9a7af8172874905e970a0a62ac992a72f89a613fa2fd72fd69a72f5ebf35a8d3e3af84f28a3969a3cf928a23a88f64a3a5c24a45cbf18e861e9818dc66a25bbf35a8d3e3ac8ebe6ef84f272f5d4b29ca75572fdcb64a89cb64aa9cb6376a28e708a69e4a9928a703929238a88a572dca828a98ab1708dc222335bbf3af8d6a6ef8a822ac89b681d91bd6efcd6a3af8eb234f8d626ef86768a3a0a63cf9d4a72d9cbe7335d4b06299bd733d6b623d96d172fe3a272d96b623a96e972dcbaa1889bed708c8ca26b8a322ac5c0f4a492aa32292156fbd6aa5af96b65ae87db29c8dae27a87d96efcebe8a396991ffcb1a1ff9c51361cd868b45b9753a9b95178cace6ef45df17785e16efcae231c555f014955d6e9ddda6ef895677b41b306c85396e5df5a6a587be7d05acb1cc873691759cf2a395a9658c0268ec533f044933d406c436042a311348c01e01081cd2ddd01a2dd9d4d2e2cd227979e3e0c89a450a5cb8a7249a460c49e5d0a1c2860a59a45656c332200806a98e445b11699b155dc46a2fa8ef9500db5a0f59b11347cb0e5008bee8bc417755d8d1e05d58bb43c8f66500493b1e78939624c1967d7509302890915fcd35ea528b7d111c446a62501b2dd901a72457e78368b293a7c2de6aa4c073018b863a78ccd5eac95670857877729f060f79ccd5cddd6e77784627d856571619f654f1c8fe5cd539702c9eb54d3d34e051939541ad06a4f19f020b69cf1584c6e64a6559f73e83de77a5393035939154fc0b259a54f3141850284754eb53a9f461f09a9153ac7b21ed9a994e7c8f64e751fb47e9f6d531d9ee6a783de68954834fc9cb61559b994fcc5521609bed)) (q (ReplayFast.packedGroup 6 0x37786128f9476b07e9299180d322496a7864af41fb1da860207e86761e6868a1a4a89a1af8dc62858c6e258920e73892067fb8c2a4b2a03250c49631e686921808a1631b81fa1daa89a1afa2922588e2630d8dc68fe82328b79ad9389c96207e879a1da8a168a4a96a235a89a1afa3fa4c192be4c88c325684e1b269907ea20a099258c60207e879a1da86be285a89a371a3fa25892d1285c79a1daa89a37181fa1af869251286ba05c8a164838ef2738a98e6e14a17386876a512879a1af81fa8d886baa5a88d6a2689e21a4a2921808172371a3fa2858c3638992b24b8921e03581468b799c1389c1c2568a40e20992ad386c6021da879a1af944aa2686ba05c8dc68fe92d64b1921a18784c60519b461c69b3131dc0d63e84a136ba9b3e15a9b011e6ca1231d8e1a1808e264a9879a4a74e2707ea29131dc76a1b581fa1b8a29218b869600c8c75386c1fa3718e269818e19389ce2607e876a5128dc61b78172981a69e6e14e271da944a37181fa8d886d61b886e626d869618ba07670b9ebd31de00e31d4a174af932a0358a15335e1c23ec49e72798fc12a4c2e268747c72a487c51dac1fa91a8769263cdda59b476b335898e1da860219d868a1a48d1a3899cbe30d8e623979301398cc3607e8a822ae88d68a48e5e4aea3fa5684e5f07ea36226d86928a486ae00ca07691e86b62a0860207e823252f99d27b78c6d389d2ca5968f6257986ae4b54cd7263876a180979a07e97da2a0a2921a481c227b8aba5d8920e25788d6035873e3f88fc23ef97ba214891690697f9263ccd607e898e5f8a29236c974e371930a03580326b9498f335898e1da860207e8dc63898dae8a4869208ca2de9a54e278a4a3f218781c25da899e035a161335c98e1da86763898692335a5a629d8e2a3988e5e30d9ce1335c6924838cd64c14e272638dda8fc4cd718787d2131a18d263c6024b2876a26392de5e886ae1a295ee3d89661263c6024b2876a07e86762638a828d8868a2ae89a626d8cd61aba0764ff8e26376a2d642d90ba8738f72752965e50b95e936dc916a5a498f18092ca1da86762638cd796c92d9263c1fa8d889b61a4860281d86b652f476b07ea46a180876a5b496fe07ea2925ad873e03592a200ca33e6ae476b07ea46a1da898e07e86768a48cd64aa972e4179705335ccd664a9701335cdda1daa3f2263c60207e96da58c8dda8d889fe4b2a2da42e90123f4a0e1226c9f603588f68a1476b07e8a8289589b6269a96a235a46a9818dc61a38e72180a2928cf86762268fc630d876a81d86ce19493fe52f489b5b597025ae92a6035873e00c9ab51f1c782434460329f81fa1f18aba24188d68c1a0422268601258c4d61c19eb1226c6be07ea46a371a3621a4868a19d889a258a3fa263927e4c0920a38b8a7281f8c2e8fa498f1879f3ea5980f64ed9ae5258c6be27881fa91a932a8fe92f24c192be18781c20358961226c6be91a93224bf927a3d8a9a1180ca7e07e87c62ae890691a86921a2a042180889a19d898e4cb8e824ca498f19d898e335930a80c9285335c6763f9861e135a18d263d2f24cc88e64af489b18081fa1f186ae4f4a8d61c187d21339a5e0809e51180c1fa1f1a30691a8676180931e4bf93228329325180c7c68c181fa91aa73a37186ae4f494d2a3587061809e4d1f1c7c62268cd603588fe28492a24a599962e781c236d899a2634e1b91ea00e7cf4cd707ea0424a2489b07ea36227f93d222680d6371a6066b9489b07ea36227fa96a24187c681086765ad96a65aa889a5af86e21b595ae58b861237796ba36b8a728eda22a59c47c733587c64a74cd707ea042a5aa362248890627f8cd61b89252074971a5ac96e65be950a3778a9250a4cd707ea362278a96a248971a5c8950a8fb971d284c1fa91a49632e78f0e266899e386489b1878c7e25847c707e90c51dad28e4a292966fb92a5168c0aa81e41fb1da905647b8a821c281fa030867622689fe28485a233599964a8928e2e9a61a36c89fa29d88fa42a90a28ae8f121f1899e4a2820606ea0a61fc9cdd335ca8227f81fa254876a41591ee1c280c22a6820e1b886d600ca0a691ca00e18b86961e7a5ca4bd87f220083ca06ea5a23699a669d186e63358fee30a9f167c9841a1459cda0b495513fbe00e5b4909e56c45a35c6929e54296ce27e86e21b58a7649485a258f4a134158fed226c76a47b870a07e80c219d889a28499964a88f064a54a1343b80c21b886d6803a13a27e8f0658d85a256e489b47b876a4158a821c281fa19d94123f1803280ea5ca2359462284889a39c868e80b489b226905a5bc54635c8a5b25be50ef29c9fdd1dac1fa4f4905647b870a030929e4a8999636c8f064a58f924a288fe2e7898e26681ba1da4f0727e8a723c1505747b870a07e86763ac905643b92aa4a899964a389fa36c946143bc1fa4158eb247b870a19d90ee504e0e64aa51ef1c294125b591ee2a081fa03097263b192a61b880325728a061848dde) (ReplayFast.packedGroup 6 0x938a26606ea3e64258a7646e966e5a451bb29d820e30a91ba91c9f3259b950146ed7a6228956d425d7765e5954e1338c86417c7167924ec31338c82379a389180d05e4ca905e0888e6652d8a8237786121828eba3b0932218093324af9072802a1da06e95aa8614ec33778a823e4a5ca4cc92da4bca58a48b869e3b09281421c0d22f89a81417ce6604e860a3ae91ba425932e4218de608894b61a792d64ae931e48a88fe41751bb399860a3ae813a08894b62a0a5ca425932e3798e2a4b5931e94692ed425e2663778e661828eba04e822252d909651790764b793264a1a1ce19fa619425c612399860a3ae813a08894b62a0869e56a81ba4b0460b1a482228a48609421cf7649f460b1828f71181cdb21819675417c4ce30a8fb751a8c828aa460b0b4860a03495dd3dcc2224d88725399ce663dc86a21af96093dcd312399cf7204e86a21af8e6658397f69919681399ce6618789fa8fb978a8b896853dcd24e3dc931a89993153dcd24e4c586121a4822236c86a649d867e7c394066194f5f5f2a2365f14f434cc92be4c8922e7bb93293c4cf420f14e133409e5d31fd19685b9065255d9a265b895661b499f038a68d1c8dd267cb830a6b546473209052891a30d189db3a23445033768dae96a42eb9168449088c69219182ea1af820e1ab8aa64b185021678f122a2812a08f8fde04c81c618987d25a097ee58397f646a969e8ff91ea1128f7208890baa4497ad189c6be3c485fe1c48c7e267967d140c7220bac2ea4b1850238491de18992823b092593c4cebea594e1314086463ad8e12a599315384c6b218c450319182ea38486b218985021a492c617f8f122a08a1e3afa2563bb89e21aa81723d7867e05d4f5f4dba3ee4dc4f130ba8e1218991d1384c6461a492c617f86321678e1296193124c69276264924d384ca8a3ada89a4929276384924d09dcad209d905d0bac2ea4ca8f120ba9332376864604e92da8fc930696193153c4c6b23c4498f697818667142eb0ba86461a4813a17f8f1226393122598ebe91a9301263c6b20b4867e2638abe3af8eee4ed9aa9263d2ce4c689fa29d898d0bac64614092c60b4863249d8abe3af80f691a8dc649f8db21749eb26b982ea7634ec33dd9331384c51e19f9ed931fc67e00146473848c7e5fb869219192c631f86be3b0867e59f4f130b4863131fce121918c7e1ab92c61af960e5a08f765fd4c7f31f8e1319186ae910863131fd2c61a4864617f86be3b0867e267c9fa8fb96851c8c6ae18c4647267932a267864618987ca31f899e19186924b1931e384927e19fa46a1c8862603484da50480f66914e1349f89664c04c7f4c4899f1918c7e18991de3d7899e91a8722a26864631f89fa18985fe03493224cc8ba21368e124bca2228a2499f1918c7e18991de3d78c7e27e85fe03493064c8a3fa070a79241d90868178f126ef82064b6899e3e4a00a4af4c7f27e8f5e19186261a492c617f9096a26a46a829872246e8fb647591e236c8dda909966e31f8a7647289064714fb727f89fa36c8fb64c98dda59b8a764b48f9296b92b618692e946ed1ba23589fa49e92862e884da3768e12387926e30a890649a509719186264b1909648d896647352374b18646189909648d89664bf52371918dc61a4a3fa189867e3ed87227e4509749c934a46e4fb72e884da36c867e4fb4f5f4c586464b1862649d930e474867e9fd813a4b3496738b93f1191e47a907931291e92c617f86464948966a2689fa49692364978dda36c966e9098a7631e8c7e490a5c24914967493864791e8a8a1a492c6191a89a074924a3d7928225993313d7c1d2a2689fe37785fe5178db241c90768768f5e8738fb6147867e259a1ca8899ed606e81f629da6fa69890964b74fb782988d637785fe49e92868c0926e88889064998fb69bba0093ede01641da1ce3ed942a8f493268c792dd50ad27a8c79269191cdde4b185fe27e931649d8e2e36c966e147867e19154132a08f928a4a5ca4b58eba4bba8de4cb524b85b924a14e4ec33b080054fcc67e92c4f5b19f8f59264c966264a3ed4fbde6a85f9e5d4f4c1ae4eb53976b99aba25599d54d2c0d23c152c74b1869a18c530b86792f7376945d4b8cdda38a8dae985a3b54b1e4424b152c34b08dde49752c34b7933248c9326228a00a4b052c71a893121a985fe4c6931627ea3ed4acc54246552af606888d487cbf6333521b3f19f1147bc4da1339349434c1ba9f850ab33a9e8937bc9b237ba431428c912204505f316a581386d3ee7c449ab26a8e193c1c61e3c14c9b3398c9916dccf616d505b20ca5b91f8c3421f8505701ba9453fbc3ce6334fe715d93f13e7c3ca3e74fd32c3947d392c1e6a0443ab39283a93f1c70a95b4fc307e8ed522aca4222a4f0f12693953bcc48254f42570d98255139c8861394e8346d850639c4e636ec9dbd286c8fe2864e5f051a22d047c9c60474e278949c49149c2d21494a1729e98b1052c1620118149258ca8e9ee479b))))) (q (q (ReplayFast.packedGroup 6 0x18381fa011872e008873600fa782243a0463889c7a12484aa9cd83629954bcf2b688422bd890a319860e2bf8dbe011872e3ed915a2ba8c2a9e08e22442a7360db9ea52bad162452913a8089159242c60e011944a2459c7a31e890a2ba8ebe458914a45c913a8baa1b639d4aeb242804618389162108afe2b68dbe1cb8af67ec9fce2119fee31c8222a41490b8a3860f4548bce469860e0888afe2b68dbe0118af62ba8fb62428c6a463890245d490b01187322424bcf46b822203780461cc8c2e30d91a245e890b8e3890929ece0a7a9490b0118a9e2428a7a2a39aca2f39a193edc222a324e8380d804539cc3f272b4bcf08386a23f74a7b011890a32f9c79287dc8a72a85726e34a1b3ed94f676d83e27aa48e720ba1422234767390821a2a886721b491e5191c62e0e1450301da1121d9a621037ca1a4838bce239850206ea7e22868bce239920e14081ba8878fe28238a7a39c91f20378a8219194b28c18a1e52190d652446472868bce239920e14081ba887a05e41d8fe28238dae51991f1140ca1a0378a8207e823e083921228681fa2a0823e083920e2f388e629e91f21e78646a678501191ca1a39c91f207e8a8208f820e0358bce19188e61e7a3063afa33e8b7912647d4bcf39c80de52e920a1ab86a25088f765114a7b28689f647c40df39c8a1aa268eba1a98e8247c920e07e9ce23718f5a5118f0618780de586a96646d4a1b39c8a1aa6594a9286ca7a5078a1a3dd943d29ec6ae4804a1b39c86a2480499336ba3d1239ce82191d1f2191a89a39c464719188e682794b1239c646239a09e48148e719189fe483a09ea4b86a253494421878991191c0d62e78ce61e7920e91a8ec62398c6e5d18646521921230a80326b4464748389fe23f8b9e29e8e2a37686464fd86b647d8db21878a7630a8bce8d748e727fa5ae339a46a3b18b9e41781ba42188e6286a9a648450875248dda187a009417e0a621da1ad3a0d496483905e5288e2a07e8e722a091f2527879e27c91fe1a8820e1ab943a08f941a87581ba074861262390ba51d8baa3c2949a46d82063afa3063a0859e1efa549417ce721af91fd336c4c23368d113f9c3ee0f59de277b8e0a7724fb753d83d20fb9e213dcdcc63dc9d320f89c853dcc3da0fc9e213d0c8ee23a96b139edad60b79d85399ccea33b9fbd379d8aa66383126104d1b9b99eae7f88d0e7f24d173459e827a58cee7a64d173458d0233d9ea1345d0aa7a14d137ee8cfe3429fd1336ccfa3439fc1302c3e26bb4bd79569c61237e34a78f469371886de9564603302a23915ec25e91894c913edbea3f9857a1539b910bac56678a422313e82220ba86021ac86aa52d8a821ab86929728f411a4c2ea1ab84fa180822252d86aa1ac813a4b693224cc922e32084ce4ca92f205c8cda05188de98c9b2d13ec2220ba860252d86ae1a484c213e93622f5931e50486162f780f64214bd70ba86ae180822252d86b21a4936204e89fa1a6a79a4c992864b7867e9fd469304e82220ba86021ac86921aa94b61ab869a344922a49f8bd64cb4d1364a932648c9286133867e1879e3d2f5d2d6188931d182cdb2182460318082ea1ab93112e8d3c65d488f65e048bb04ca775188e1e632084ce852460b187867e7c346030ba86ae4c582ea1ab860264a9319180c6b20bac22239994b61809252182813a1af86b60ba962253595e658986a21338c8223e8c2a345a24639e42eb0888e6652d86922a0812a180860a04e86b6083823e04c862206e86be49482ea22e95d699495ea502960122ec8ba376a20a57492ca5338b9e23f8c2a3208d1122ed5da57ba02258146230888e6652d8a82180860a04e86b61af9252972862253695ea58a969e96295f1188c6be64a95ee53788a257d460b1809256180925a399822252d8602494860a64a925d182c22252d8692a268eba8a48f729b686222e8a821180c60222e86be18298061a88f765a5460b0888e6652d860204e8a821a4813222e820e08f81ba04a8dde18489fa1828bd600c82ea8cf8d1a035a00a69e97921cf97d1346cdde5d0a3f25d24bd73778a821ad86be04e822252d8a069728ab29388bd634687d296297b65f0822213390b24d89e49346d79255284ce320905d2f5d80256584ce5f0905d22ec6923998a82180820e08f81ba04c86b61af813a04a822252d88ba34680320baa33e1828de63ed87d23b093425d58bd65f34ec330a88fa3b04fb75cf91825e3918655180d623f844a133a4c6050a91d379d7665e797fe56497de03584ce1cf87166924d1b22e8a821ad86be04e822252d8a0697286a22ac8d1a235909637991ba3ed958296297b13edca763798c2a43095561338fb546ec22252d813a1af86b64258f7659650975e797fe56488a25ef48bb1a48a82083823e06e81321af813a04a822252d8dde184a3e642582ea899974e80297d50bae59e82988ba07182ea24b50971a48a82083823e377861227e86b61af813a08894b62a6a292281a5ca1a88ab2) (ReplayFast.packedGroup 3 0x3ed9169008c022011860e0888af62b68c6a53ea8c9011c0221838ebe01140230088fce45840471838db6011403f2a190c5008c60e07e8afe2b68dbe011872e1cd80221cc891671e8cbe00f8a7e2a194fa4ab9f927898c5e34b80de0f49eb100fc046183891671e8cbe07e8afe2b68dbe2bd803e45082220378ebe0ef8c727e49e260f89fed1ccc0221cc890a3ed9141242c60e0118af62b68a7e53e890631a822280e473318380461cc8aea42b8e9a2424aeb008860e2bf8ada36f8af64508c660888eba43f9fed242ce821834023210890a2f380223ed8ae9008cada2bd8c66)) (ReplayFast.packedGroup 0 0x23008916a08880461838af62b694fa00f8c69011c022)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,67205180),(2,14315832778760),(3,539329297474671390233609),(8,108739),(12,52510345),(14,27694548623),(22,55399466),(37,32140284461),(38,1034912034653197847055),(49,12530075127439),(51,2960719208271909),(55,88108),(61,52514953),(62,2374719880105242485391),(64,1705716888382521411653671),(65,3392486933240242724),(71,8811238062109839),(82,6168419049741956),(84,3735818307338051204),(92,27694546063),(93,12942921240636),(105,4529722125584520842),(108,25012299415),(109,12252775786643),(111,1035021001272032513545),(118,6838365632402564),(123,307658581427763459327824444),(126,115389),(127,10492577332614666),(135,41756302),(136,98989),(145,44904079),(146,21381065870),(149,24876756617),(150,30646816933),(156,20075359784997),(157,2226964585608115739305),(158,62743211),(159,49631397),(160,30914203279),(161,7331292315717692),(162,61165733),(163,15696548432516),(165,4185967232827815977),(166,271315064128374722047791143),(167,10351840919839271),(168,31453437099),(169,55397013),(172,4185791311645839495),(175,24874142351),(176,15829952975015),(177,15828877659785),(178,4620076147974136400),(179,15829952974470),(185,4619861720077454885),(186,3320924254323896368),(202,12674429056479793),(210,31327604361),(229,10492234943715371),(230,5378642594998538279),(231,5372203513187933706),(234,8495683065444013),(235,3753620829985064969),(237,12805221734026),(238,16105367754285),(239,16103756617354),(240,16105367230090),(241,16105367754378),(262,25413634697),(268,30645766788),(273,3392911073898690607),(274,6836922118378628),(278,1736556780227576225288),(300,22995090575),(301,32122162831),(306,1895033997472057865),(311,15695472822345),(313,62230725),(318,6627330270242877),(320,28633549460),(326,1025256141130255059465),(328,44124717),(329,8354663845940265),(332,221977),(334,25012299410),(335,32529542323),(336,32528492178),(337,32529540754),(338,16655125669522),(344,31321311876),(350,24742807188),(359,28504847017),(360,7930736203600519),(364,13766481482372),(365,2003299476452429321),(370,2272956331817464852147),(373,7825802248417975),(375,4006810751190003367),(376,31870261420),(382,8668024526164615),(384,15147331836069),(385,4477021445713428),(386,8597930780193339),(390,8330646688297),(392,4477020376692271),(393,2347068024476692733070),(401,4186108384252349576),(405,6662652217611941),(420,1206383562196269579454509),(456,4619861459183128617),(465,11406618723912196),(466,11406619797654020),(467,11406619798702596),(473,4601426638149608620),(474,50428574),(475,15696548434117),(476,14595962014340),(477,1025760544288924520485),(478,15696547383940),(479,62236869),(484,3736100264967216262),(486,8606197247508),(488,16452052932751),(489,572496795310984978770964),(491,55650955),(494,1034984972337306159625),(497,14539471755973175),(498,44101672),(499,22591899693),(500,50675246),(502,4477021452531768),(503,1163919969537734050685590),(504,7825389793922697),(509,16861149089426),(511,1025761564841201388041),(516,15970888681608),(519,4006599298135447178),(525,14179607572495),(526,4294759441364491396),(527,16108059989642),(530,1568980704744424811825213),(531,6147386428255935044),(532,22829382801988),(533,8744180424269),(534,16311525660298),(535,8316450161850417),(539,8175715895529020),(550,22551417098822),(551,22962928652847),(552,8605121944111),(553,2292129227782001166),(554,8423454733579402),(558,13356185765015),(560,16383207118022),(561,14321487285390),(562,16383207117966),(563,16383207115918),(564,16383071587470),(566,4406372997044809),(567,2180108993658629419053),(569,2171499380150898100378),(590,16522794080329),(593,28362481289),(597,9023995178461269),(598,11970670340647492),(599,23376050819604),(600,8812686414289562),(601,32811579),(602,11970670339852308),(606,16797136956100),(607,15147331848340),(608,16935246172807),(609,16797136160916),(610,32928516740),(611,17615845658632),(612,4477021452531255),(614,6795092920142669832),(615,8177645701649031),(616,8386818906552369),(618,7755498996193451),(633,5851778945544),(643,4295746327954907708),(644,9019453372177422),(645,32539781780),(646,9023442330407981),(647,4401788171223851044),(648,23395376777),(649,43862665),(666,64345812),(670,2254760375819870433840),(676,4617535984146598408),(683,17622442815696),(684,30256771280),(685,2180107722959275461180),(686,34418833616),(687,32405557953),(688,2021312224493325861),(689,12886153900104750),(690,7011619336587609122),(708,34556715663),(714,22280833894933),(719,8317830725400625),(727,32274487341),(731,16520780027977),(732,15421268400201),(733,3392910798750775337),(734,8706576420789897),(735,8213862748890262),(738,4185967784194242601),(739,17212810826906),(741,1211282075089343940742306),(744,16522792767569),(745,14044584534637),(749,17693851638444),(751,4367733621030212258),(753,4185826977996690084),(757,2180109064028745189421),(759,32273436840),(760,16519562083433),(769,1187596491973376590060698),(770,1570932611300325607438),(784,3753620829985064975),(785,2180901762968771123749),(788,4367838968524921506),(792,17555867406990),(795,32274487468),(797,3243020169548356),(799,8597931064126628),(806,8951012538245743),(807,17281662946454),(809,30254913701),(811,1140123200426475392943258),(816,4602202692574348450),(821,22894209176078),(822,4295746327935244337),(823,4185964892599121969),(836,2199422119911302156337),(837,4295746327951761968),(838,9023585683333233),(839,529912288000423666404873),(840,55658133),(865,148836223240654081051914424354),(872,34289608370),(881,125652),(882,14113311374996),(884,16383207119558),(885,28504570997),(888,7017952859361398823),(889,9023172146958377),(891,17556676127380),(893,8989020060222626),(896,17487963212982),(899,32931924617),(900,2143215219699530102832),(902,4620286973416895036),(903,572496741761678349201456),(905,3392911073904450086),(908,61174437),(911,16522789605425),(913,1088250721305268557792410),(914,6979104057921671),(917,14177458265738),(918,26130208839740),(919,4477021450967599),(920,3392981855498164773),(921,9023170120310381),(922,14044590807097),(924,4617889752554954797),(926,4619860218466030117),(927,8458289313798701),(929,1216004116748851499054230),(932,16106306754186),(935,4618310034292756005),(936,2355930651352679134358),(939,17626477227246),(944,4477020376690223),(950,199463),(951,51728549),(952,2021525599668948495),(953,203559),(954,7498148007314492438),(955,34418806921),(956,27695337103),(957,27416660013),(958,1164166402032514649606),(959,217873),(960,32928516757),(961,16808978952),(962,215833),(963,27693764239),(964,2051559161377206383754),(965,59853357),(967,201509),(968,203557),(971,67234529),(973,14311925774344),(975,27952979976),(976,16519568335439),(979,213805),(980,217901),(981,12806297311397),(982,9023992072809019),(983,58828917),(984,16799528503),(985,185125),(986,211767),(987,4406028728046637),(988,9023442328832045),(989,33322551),(990,16798207543956),(991,4619862287038059068),(992,208751),(993,4349400908119741574),(994,1163698193149439382459524),(995,201541),(996,59087561),(997,207685),(998,208709),(999,13217537483309),(1000,1660426326808758280),(1001,215881),(1002,1737314581096188371501),(1003,15490522110117),(1007,217933),(1008,34556969149),(1009,17686825300016),(1012,12674016471191592),(1014,31852922925),(1017,1154400637325286567076397),(1019,2021311946521595429),(1020,153009814998457154985993873951766),(1021,1211282129203047132136610),(1022,7444245411029359130),(1023,7083676930625537058),(1024,199535),(1025,208745),(1026,32931145362),(1027,8174891275718697),(1028,215929),(1029,201581),(1030,16314610818692),(1031,7335878853892539431),(1034,203625),(1035,2180108500390225402406),(1036,2180469421953995798573),(1037,4186108383312038024),(1038,48849579),(1040,20217631886863),(1041,2237698385012348968),(1044,12956591496142895),(1045,28103217798),(1046,14114789611691),(1047,30254930580),(1048,217969),(1049,16792833575060),(1050,4185967782859405353),(1051,6415879905289354),(1054,17273598858895),(1055,4006951485453719178),(1056,4265291240215081),(1059,34418830032),(1060,8670640303837831),(1062,4402949244878872597),(1063,4265288012670984),(1064,8495404427872392),(1073,34423030477),(1074,30120426613),(1076,10256280515157),(1078,3176313734648058376),(1079,3357164577807682069),(1081,3753621669412905005),(1082,1893942594608318991),(1083,28507699805),(1084,10281332988987913),(1086,2292129434753871928),(1088,8601229867436140),(1091,31326309001),(1093,13975692058315273),(1094,14595942312524),(1096,28361700494),(1098,7754467668475538),(1099,4295743300265106540),(1105,17624978187797),(1119,2180469422367125315629),(1122,4185966545633048617),(1124,4474473593468471),(1125,16792833582244),(1126,2198555455845058501162),(1127,2143142813759340562441),(1132,1737062170685143538190),(1136,16518490705965),(1142,3746602165178009931815),(1145,4006951487199074475),(1146,6836922120737924),(1147,13217537516081),(1150,2180901767518229657645),(1158,6803527786590256),(1159,8953355325263054),(1160,23799861805),(1167,2678969353654309),(1170,15143566666931),(1172,32260022326),(1195,3970500136136694955),(1196,4404040798364584082),(1202,28507678796),(1208,2292234986791676472),(1209,4620674970290837675),(1213,50499222137),(1214,10281332988987908),(1218,37748537977),(1229,16452052925583),(1230,8175442375035015),(1231,27425592969),(1232,51304528439),(1233,23380213668425),(1235,3718014947127480335),(1236,32939009701),(1237,2217886914535896995994),(1239,31329710729),(1241,15420864168017),(1242,4512236459305571482),(1248,16518488285741),(1252,7191378369990665),(1253,4620284494134422024),(1254,14595416696841),(1255,7895065813097000),(1256,16383070518923),(1257,6909078241572869),(1258,31863166629),(1259,17622424167556),(1261,26887666697),(1262,6561154026619312172),(1263,32392961701),(1264,13378805574179388),(1266,54595599),(1267,44111497),(1268,17622432033412),(1269,17618531535365),(1270,16792832002196),(1271,16034633436815),(1272,24817412885013),(1273,9059389608657079),(1274,4185967782583629865),(1278,3699591022661129),(1279,4511354648426004111),(1280,2180108498726996433422),(1281,32932195507),(1282,2183723905202792456),(1283,188203),(1285,8460699072551055),(1289,2309849960703845282948),(1293,4006810751190003350),(1298,34288812751),(1299,8354667072948872),(1300,4511425430014735508),(1301,51726893),(1302,8177296181584425),(1307,55408788),(1308,28507736741),(1310,4476809654866479),(1312,6626916070094905),(1314,32124522121),(1315,4367980190405057186),(1321,1108826099373922340358),(1323,13767293295625),(1327,14183638325391),(1328,30659676804),(1329,2180108500249028352520),(1330,16792295131284),(1332,16518620176438),(1337,32132910735),(1338,4186249528665739836),(1340,32397157029),(1343,27291900075),(1352,27702433451),(1353,62214309),(1354,61170341),(1355,64875241),(1356,32408182473),(1357,32530330291),(1358,32274470565),(1360,27432149675),(1364,2960444330364965),(1366,8424486197093007),(1367,22279225379337),(1368,2180467588098120782405),(1369,25011506831),(1370,4457805617201508002),(1372,8459670166495313),(1373,1164166402237867499014),(1374,2021525393110224393),(1375,67224215),(1377,7826077127374507),(1378,16999529405598),(1379,271300924698901486188122151),(1383,2198555244319261095981),(1386,29578589844),(1392,4618946941730715656),(1400,61164077),(1406,529875341137308909849092),(1407,17624984544420),(1412,34284339375),(1413,4620498492503710878),(1415,12885122160547343),(1428,4349860166706225321),(1429,4402844515722883621),(1433,300138674135202012910626620570),(1434,27694538374),(1435,2256065243977381432),(1446,26893963273),(1457,4620037657542084653),(1484,16520376848465),(1485,2198916166027973785647),(1486,23395378831),(1500,32943220915),(1502,4477017023346708),(1503,4620001631322527269),(1505,2180108993246312558637),(1514,2198554467033253448252),(1529,27297355696661),(1532,2153214836029421326980),(1538,4403832719413408364),(1539,8178122433302569),(1540,4403831274281687125),(1542,62217387),(1546,28368529067),(1547,17690890961073),(1557,25009673871),(1561,6627330242934327),(1564,17622163343508),(1565,55407795),(1566,7859057904404525),(1572,8317830725400585),(1573,8212346883627145),(1575,8318861535430701),(1579,2198555455567214698543),(1581,32123213455),(1582,1007241916823841294857),(1583,8354737942796425),(1584,8176061791425188),(1585,32935873173),(1586,4257602202086955540),(1588,17616928852116),(1589,8601642184831140),(1590,15421267811913),(1601,53565575),(1603,2273154701721233337481),(1608,62227115),(1609,11978432910473),(1610,33356409),(1622,16039733447305),(1633,8389851825363505),(1636,4295746328354415212),(1637,50412601),(1646,2143576213353649967630),(1651,27565323924),(1661,14311925762056),(1666,15691842407049),(1667,1700095637231528856072),(1669,16792699357332),(1675,1921998196476869644842),(1689,125675),(1695,47011495),(1697,4620000814746067501),(1711,27425592964),(1712,4620286970451519529),(1713,32405561025),(1727,2180108500249846241806),(1730,17209721459866),(1742,17487022115502),(1744,64346835),(1754,4620075868245515337),(1762,4257884090190032941),(1765,4186672297880359484),(1768,17488499274923),(1769,2254040225464574048298),(1771,121509),(1773,8597655108790314),(1774,23129311881),(1776,32677943980),(1777,11688991352199753),(1786,6627330270242872),(1790,1913118077396995599),(1792,17209454072986),(1795,8951012538268783),(1796,17624983488660),(1797,4367980190407951522),(1800,16385489084046),(1801,8318034482592301),(1803,14596223609487),(1812,20080191621641),(1814,8460701361344655),(1816,8316454741559341),(1817,2180036724959191574573),(1823,64344787),(1824,4403828865614538797),(1836,16039733695110),(1837,30253596302),(1840,8386824561576046),(1843,14045667192913),(1845,4185826495331062281),(1847,29046966420),(1876,44110409),(1880,12674084645129765),(1902,6556135948094596),(1904,16524007557193),(1905,4620001647728286244),(1932,16448965925035),(1934,9019454986936341),(1965,14179610992262),(1968,10351427526348303),(1969,4620001647697089573),(1977,4619017311018852411),(1978,4620286972878451250),(1993,2199422118262034716728),(2037,9058701609640652),(2044,4620287392188786801),(2045,10280714513697284),(2046,32528492181),(2047,17487425035950),(2048,31586339477),(2049,17209723298955),(2050,4265433106771988),(2051,50424889),(2053,50497644599),(2054,3392911059649846829),(2055,16868545252552),(2056,4406376756714057),(2057,4132381985512706726),(2058,32945576108),(2062,8953353441747136),(2063,8495681052187332),(2064,34418825929),(2066,16383207117454),(2067,27836912270),(2068,15967659050632),(2069,4401788155896810005),(2070,11687544483519044),(2071,213845),(2072,13353362459780),(2073,64875236),(2074,32936921749),(2075,17271987721866),(2076,61186757),(2077,41757838),(2078,15489719176334),(2079,89193045),(2080,16935246204054),(2081,9056771813760168),(2082,16524814698668),(2084,4476809789606959),(2085,2309849960699147671194),(2088,63530651),(2089,59091664),(2090,23395376774),(2092,64326293),(2093,32123213479),(2094,8670639898856598),(2095,27295045803),(2097,26486067365),(2099,16042568011889),(2100,4511425704497862283),(2101,32932193938),(2102,17480565746812),(2103,32805857940),(2106,64344755),(2107,62223531),(2108,199467),(2109,31317905573),(2110,28506688165),(2111,27432946341),(2112,16518490708111),(2113,64342195),(2114,23932512403),(2115,30646815364),(2116,64313509),(2117,64343780),(2118,31456588971),(2120,201515),(2121,8812409389685402),(2122,27295046827),(2123,16104159270543),(2124,1967268544432590345),(2125,1097585026463819270525060),(2127,17557209582734),(2128,8354875116201114),(2129,2217886738614036568218),(2131,4511425704496552090),(2132,64349417),(2133,64349421),(2134,8178677569393288),(2135,32677140652),(2137,16524545479372),(2138,10281058111080964),(2139,25012299413),(2140,8670640303840903),(2141,31319215759),(2142,20493313791503),(2144,17694120856758),(2146,4512129530722882739),(2148,16524545476653),(2149,16868545252520),(2150,16524545215656),(2152,16172475043465),(2153,28642218644),(2154,55939717),(2155,30254925972),(2156,23129574025),(2158,196477),(2159,215893),(2161,31317905061),(2163,213885),(2164,23395376773),(2165,51304494647),(2166,211839),(2167,16309915047562),(2169,26267915417135),(2170,16524545479340),(2171,8989294401258658),(2172,8460703375923343),(2173,9020142183335981),(2174,2180036227688785266697),(2176,566865534806481813436712090),(2179,1050398291188904394306698),(2180,9023439075826219),(2181,17624591612105),(2182,2226964444595749477033),(2183,23381431069204),(2185,26130210142267),(2191,8531211577286306),(2192,1967161272925441551),(2193,196465),(2194,2143215219699798538288),(2195,4617465615406617124),(2197,34418833624),(2198,31457630379),(2199,4618311958440202791),(2200,8670640300698771),(2204,4348802642275293355),(2205,2310120247737564354731),(2206,59093200),(2207,44110470),(2208,55650951),(2211,63292105),(2212,67224265),(2213,31455795371),(2214,24070674603),(2216,16863704746628),(2218,12956454058760752),(2219,31321315493),(2220,51304528505),(2221,29577264788),(2223,174925),(2224,3699790403672804484),(2225,8811305308611754),(2227,16868546303148),(2231,27432933513),(2233,4401999416505954352),(2234,26267918594670),(2235,9019867303841833),(2237,1737170467761924885000),(2239,4511425704498387076),(2241,32405560001),(2245,26881102468),(2248,1921997983236976035849),(2249,48053902),(2250,1810957439385584294437),(2252,27425578628),(2253,32939020485),(2254,4406446555965972),(2255,28507738309),(2256,16383207118025),(2257,65923812),(2260,32798492308),(2261,2092772303757417028),(2264,67224280),(2265,16313948932740),(2266,4331844944100693134),(2267,14311924994568),(2269,3320853823866605703),(2271,13238067549745208),(2276,1737170251434220868105),(2277,4259608949863830696),(2278,8811376986659482),(2281,16589230792334),(2288,8494098757800584),(2289,26130198591021),(2290,17624981377140),(2293,9857681311411220),(2294,29584632453),(2295,8492652691022511),(2296,15146788402322),(2297,4406377427791892),(2299,8744182526008),(2302,55655541),(2304,29577009812),(2305,4477021452529684),(2306,2051487103508289498246),(2307,1071859813390835029012),(2308,2039292057778137096),(2312,31455796395),(2314,4406372991004180),(2315,4349084185837261448),(2317,64346803),(2321,4620181354263436969),(2322,28639065748),(2323,8495405234754184),(2324,32805857988),(2325,2217886738614036551834),(2326,3735817413582200452),(2329,16035440316038),(2330,67224277),(2331,31854776485),(2333,9023986684676628),(2335,32274497233),(2337,2272956331818946997391),(2338,3392910653373043239),(2339,4619860497102043693),(2340,16655125669525),(2341,32123738283),(2342,4185967233640484909),(2343,4185825808144715817),(2344,10281058783218180),(2345,16455824414833),(2346,23396695183),(2347,2021525393510518287),(2349,14389802781321),(2351,10280714513697289),(2352,6486037373407781),(2354,2021311946117892623),(2355,14177456166025),(2358,1035020967602979360265),(2359,108220),(2361,27690344070),(2362,10351839440555526),(2363,10351839037902342),(2364,20218434833935),(2365,8950049124734622),(2367,6489096157701104168),(2368,17692237066929),(2369,58531465),(2370,10351222039006729),(2373,7859334396077229),(2375,12530342776457),(2376,13766483055238),(2378,12530342776463),(2380,6597218146253824551),(2382,15829951401609),(2383,31320526473),(2385,8385998717784711),(2387,17692776288423),(2388,31317904009),(2390,25010198699),(2391,2143215220250354151984),(2392,2273762495512464905),(2393,9023447031171117),(2394,14177451138575),(2396,9022548977207341),(2397,8811378329097375),(2398,32405564111),(2399,9023789153482921),(2401,32405564097),(2402,8743231986223),(2403,7985977137737),(2404,16520105220653),(2405,4258024964297357369),(2407,59091651),(2408,32808217284),(2412,17078463036),(2415,25854794059831),(2416,32002907853),(2421,7188486256122413),(2423,16589230019247),(2426,26887659145),(2427,1996074744839839223940),(2428,2254040225876890908720),(2429,31602348200),(2431,6556135953077380),(2432,2254762350482360162346),(2433,55672949),(2436,4602519490029769378),(2439,7507624615810182),(2441,14680488685902381),(2445,64349349),(2446,13766487773828),(2447,13767695733380),(2448,8953347644386928),(2449,17077401143),(2450,4406373938918967),(2454,4620003849157274192),(2458,16383071558791),(2460,32946903764),(2462,14818675485321224),(2463,13689750181400079),(2466,16311526185131),(2468,17616920973368),(2470,32677944012),(2471,14182027705359),(2472,32274487473),(2473,16868546291916),(2474,32939022533),(2475,27426903684),(2476,22586135172),(2477,34157226682),(2478,32946379468),(2479,8177644760814215),(2480,17488500085946),(2481,4620287254184906813),(2484,32274501324),(2487,8811378329097365),(2488,9056771813760172),(2490,32936923333),(2492,2254760801819425822765),(2493,4006810749039628455),(2495,4421564956966229146),(2496,32529540757),(2497,34157218490),(2498,31854774933),(2499,16655125669531),(2500,16524002021513),(2502,32273978024),(2504,29578589717),(2507,32273420451),(2510,32267889264),(2511,7755433897440902),(2512,4618313347086972969),(2513,125671),(2514,8811378329097355),(2515,2310066204542041168026),(2516,4185544952321740935),(2522,17555872135369),(2526,34288812757),(2527,3898583486015310984),(2528,15489718126728),(2530,22827235056196),(2535,53565093),(2537,4620181701090173103),(2538,34288812749),(2539,16523999670961),(2540,25415731849),(2543,32274501292),(2545,32405565645),(2548,17692237070513),(2550,16524543875235),(2552,8744182524436),(2553,25855332233271),(2556,5911824375046506504),(2558,32927468181),(2559,4403021346264126598),(2561,188269),(2562,23129574037),(2565,2310066204542032763051),(2566,16315023723140),(2567,3321100183997335688),(2569,31998188233),(2571,185157),(2572,529875341137587553456132),(2573,4620002474242633773),(2575,28368792755),(2577,13219136567853),(2578,2254760801820231104557),(2579,17555867409038),(2581,16383072345223),(2583,28501166741),(2585,2253678104809418547208),(2587,12805221734031),(2589,17626476174523),(2592,17273598859435),(2595,10351221367918095),(2596,4294759446740548746),(2597,7754605910900374),(2599,33612203679),(2600,17273598334602),(2603,2143972110662565974692),(2604,16105367754383),(2605,3898195765886259332),(2606,9023586195264049),(2607,27694540431),(2608,16386830994574),(2609,53565603),(2612,17617465723028),(2614,27694538377),(2617,12736898866825),(2620,32531375765),(2624,16868546291884),(2626,2375008709303050016922),(2627,8953355317894287),(2630,44113545),(2632,11689812225722413),(2634,52499078),(2636,33737500306),(2637,18423023689),(2639,25818391177),(2640,1108825958292836601350),(2643,17691025178801),(2646,31326310597),(2647,4294759099380866698),(2650,67224272),(2651,67224145),(2652,4349824847988490924),(2654,16593392080073)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31299,get4 s31299 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31299 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf2a299031c3ca0314f070f2a12d385c3ca82d4c8b0f2a0c531cc3ca82f4c6f0f28f55317c3ca81b4c5b0f2a00110dc436037442310880dd313c3ca843443b10e80dd10bc42e037440b10280dd104c412037441f10780dd109c426037442b10a80dd105c416037413304c80dd103c40e037440710180dd0ffc3fe037440310080dd0e9c3a6037425b0f28259142c3ca142450f0f2850d0edc3ca0ed45130f28511266cc4e03744ff13f80dd13ac4ea037499331780dd242c3ca31c43c30f283c10efc3ca0ef47db80980dd1a5cc5a037461b0f2907d181c3ca1a544e313880dd0e8c3a2037460346e8222037860218197fa4c797fe5e386a253490e25a24607088860231b80de181932224293264b4861e29d822203792e24bfa0a623592f636ca62641d46072a0822203781fa534868ea258612641807226d81d61a89dba8d887d21c587121319d9648683e279146033e486025d592b65d6975e534868e1a881ba181964d180cf920358f0623589064648e164c893264ba861e3768a8208880de18092fe8f987da06e868256a9279180c0d627d89924948e2a2a0822227f905e18081ba4bd8db2186899a43e91d62e68c8a6309225264ca82074861226492fe41781ba4c28205385c9f603586ae534868e99081d218481ba21d820614c908a3858da6968a739464c9f608880de07e97fa4c797fe5ec86a253480321e0968a1a0981e4644f070358f922a0822203781faa5a8ab226d91ca3c1931e1a8a0765a287d21c598561a0a0193c1cf92035a96a472a0a64718f064bf4993184899246aa429471c22247180dd472c22203793225fe91c7534803218487d21c587121319a4146ed70a46e94d24c351bb4c3970a1a8970a59e8f761af97e946dce9a6d951af19e86865a351ab9c89279265c8e2962899682451a701691a60f483ce62251a763983da61f4ab797c9ba60f58ab67d251a3204891e3b5518f0d3859e1c483ca14083ca9c2a0028a58a19461c07208aa1268bf51837c18e0a7db517746091767a551830f483ee7844a7b29e91820f8a84a9579e3d460ddb27658e0a769517b4f3844945dc3e27694de33b68de145cc112207990545bcad242b516b08da6dd22edf5e73b83ea796402300888b9054c0220545163008a4592e5c0222e541a700881a53e2c0223e2444b0088449456c0225994c530088c51454c022705514f0089569452c022523514700891e9450c0229ff4ff70088ff532bc02232b513b008a20144bc0229845127008a61d076c0220764bbf0088bbd444c0228b04cc30088cc137dc02237d510b008a1ed441c0228184e470088e452c1c0222c1404b008804943fd4ea6a550e3875a1ba8f150d7193864a71950cf0f4a60129ede9629e9e45430cade9f650b742d9d220f69e1142dc3f20f89c751c8c72242d830e0c49a8d42de24e7394c4742d9cf23119e5d42dd0b60f983f27a550b774883ee72750b30f499dd42bc22289650ab0f89d9d426dcfe74b83ee72a4bd70888bd603750971649f3d421d0865959ced421c57615f9d191ccc43e08887320374fdf2d197713f3c61e4e14fb748f9fb13d7c1fa3d74e231c28e213b0d8ee42698593a0d85e620859a6444e7f61498a239dc58a6214e230889bc28559bae36dc2327044d2310783260964c6b192a109319c67a49d490b39f8909309cc263199eba15c9f35319cc2616285567bc4c2770f9bf61569c092f3d25230c8c2e57a4b031629c8104fd87604fa2fe00da9312bbcad22bc9369242e5d64c8455382f811208b823a883451f55c88ee23e976d132e10a052413b04e80dd010c552453804207e85522c0825e2b7826a43386e218b8909010c5522ba8ada2f390ce15481fa010801e1a393ae31a8c66447851e1b684ca35aa0a6348451f1548f7644444cb4558afa09782622bb826a4418cd214585128798c820f2813a10a90be730912e75e9ed273e913e4188366309851e23e90521329aa1319cc6a010868e00793ae15486c61b3911231991664d0a0a642d8d6a9b8a1ce455813a4f0913d31ac0421a3801e4eb8552459867e1a1911e03786c61b3813a4448c66441913e8298ec235a9155319c0420838a8207ea3e12f3c55245b4aff3b2a1f52bdd14691d9ba92bac2660978ada07e843e07e8b022b78a8215e89fe3708d228d4457b2be8ade2ac857a89544fb13e94812b6c552453457b21f9fd510fc43e71880dd154c5521c0826a08c85792a1c232532490b3709195154c2220378b02099825e09a8552718890a1c4a156465490b099825e088a1f6037455324282220378716154868646a490b2c0825e2b7826a242870e4658dce1c5a469242c2220378afa099825e2b79c62a5c8c69154c2220378266097826a7409eda77ca1f615483ce1c392191cddc621ccc7163dc472f00882ce00980b2112412b04a80dd1a3ca8207ea2b5183de5277583d67ce40479239f7900fc68e037402300f8022967915100fc02296790e20088a8a2bd8afe1a886be393a89d) (ReplayFast.packedGroup 6 0x5c192ca5aa944a1b986e227c96de54395ba22780d618481d299e8fc907cc1ea07c87a637696d65c0a0a624596ee962951e1b686ce572a64659147a75cba77a5c041f38a381ea27a81f25ae972e5b5944a29b873e31d96ed07ce28e5ae8dda1a381ba8a381ea51496d629b895e1cf884d07ac9229ea81ea8c181f23e488a6829868e04e86865cb97262a58dda1e995ca1b1a8451e9d7025c981ba18481d298187a5229e0a65ae96b65af96aa434868d07ccf92248a0a69ea81ea8c181fa1a3803206e943e0359a9607c81fa07a8a7e3e4a7aa8c180324318922829868e06e943e0359a96229813a72da7c62698a9a35890fe12291e6497543f5af943e5ae50ff03594c683e90fd50fd6b69f896a950cc0d65a94ff38bd99e1375d43e66a45a301685a20f483e264045a363983d665241eb07a90c6168a07a26ba7c5168c5a232fa5c1168c10a2488dd6168882a29fa95e874a4aa5ce8d3e3498d3250ba03e521813a515837d375c82a2488a06813878697794322888819229cd4622194e907cc19e69141ef3768e2a2a589f607b41eb526a30652488a652184f24a489228c189fa9ea92aa829a28e4a58dd64a2893e29c87823fc81f207aa405229c8a6526e3064a9522f95a922d229d4924318ebe9ea949a4aa8e2a376a69e70388a64a4549b4318ebe525e28e4a254934318ebe4a8548f02f8049521e30618ea3069f18a0627f861637180f6981969a6a25483a2f942d51fc7b21f09a2a0f699f151dd78651d9c6a0fc9dcd51dc3da0f89cd951ac66e6e85467519987e62683ee622546751983e60fc9901519d94a0fa98e5518dc26016994a0f79889517daaa6b98e526b754535b588f65ae5433a098d3281048c350c88c1511c0da8db54432458cbe1289c2150fc3e6669537b4de9e8514dd8d631f8536465543b50f944250e99e1510c3ea0fb99ed50fda5667f83e66a7537b0fc9c994ddd37623d937950ec3f2691543326ba279103c85a103439f2fc80fe0e7542f04280b2012542b0149305509d8fa63f8a6522acd7e22a8d6d508da662424fcf0d692c1185c6163f3541f3c892f9506ca8646545a3a4a809e16841e37908cea79241b307881b1505cd9e393541367e831a67a53f737da8750bfc2fe694497325c8dc54fcc1fa2a88eca61c4a1f28793f26f3856e6f853f315aa0554fbdd2670e859a7f953c77219bca1669e254f0cd9254d538772b9be61669eb14dcc0b2902536f7358c6a0c49c8d4dacde23c653632a9a5754d5d3566e79d1a1629cd14d5d35670c85867015357160859a7c7505f78e9be5402c06603a4af72bd9cca4029ef531ac31e735457331a9d1a72e85726e74c6b31a9ee215a9c3140ddd1e7f3859a70d500b1669bfd31ac56e1669bf1052c14a11246531c1876a10986521c19361194c4261418606141822e08e8aa6010842631aa07626d89c227589da1b58652417a0063e281364028c364b281fa19da5b25e2500b07e971131ac4260428c6a3bd807601884f24b886c6141900a4d590369d182cd40dc6c640d53571098c6a0428ef601d86c6141862e6854c6b31a86c613c900a01081361b59162a368ef2141842640d850207e96f607081fa19d89ee5c4977a5c5500b109935654a84264028706109936318186ce144500b0da8d6214186061b18c6a634900a704535707e929a141931630b930d4d2c1528e94deb8508b4a24245bf37a8b6616f533f08c9be54ccc232710532f06d80494cac1ca250912611280b63e253272c38b660be8bb14c8cc0e0f0531f2d3a1914c6cc0e0ef518f2d392f5345c2224638725344d1460924cdb3458cda3418d114c2d45622353072c587b22d8a8314c0c1fa3b2518721fa96922cc94ea2f88b23e243cb0f291854bfc3ca8a551730f29171154c3ca15446570f286554bdc3ca82250c30f2a15d1d9c3ca43045030f2850104fc3ca04f46930f28765037c3ca1a4402300880dd09dc27603752f388680dd088c22203745e30f285e14bbc3ca8cc49ab0f289a94bac3ca84052e70f2a7bd4b8c3ca64152df0f292e54b6c3ca4cf47a30f287a1416c3ca41652d70f29bc1207c3ca20741a70f281a50eac3aa0374ca70f28ca5314cc5203752d30f2a4554b3c3ca87752c78e580dd4b0c3ca86c52bb0f2a2ad4adc3ca89c4faf0f28fad4a1c3ca844527f0f2a81549ec3ca87152770f29bb949cc3ca89d526f0f2a1e949ac3ca956525f0f298552edc3ca2ed485b0f28859496c3ca4d5514b45280dd495c3caa02524f0f294bd491c3ca50952430f2a02948fc3ca68252370f2a14d48cc3caa25522b0f29415479c3ca47952270f2a901486e4020374e930f28e91484c3ca9b8520f0f2a8a1482c3caa2052070f2a86d480c3ca53f51ff0f2a8c5262c3ca26251f70f2a2cd47cc3ca82551eb0f2a689478c3ca6af51d70f2a5fd473c3ca95451cb0f29895471c3ca83d51ab94580dd464c3ca92550fb0f29e31438c3ca62d508b0f2a46d3c0c3ca3c0507f0f2a2dd417c3ca5144f57)) (q (ReplayFast.packedGroup 6 0x2958a5219c84720a8429b2c38b660a64ec3250877e1684bbf267804904fc13e515813e250813a51c4a4f3d4999928fc12a012413f26e89a60a9813e54a841e48888150ccc94e073413f6eb8076429825e28f894226e89c228b89a60cc82224a185223c5859e2d08816251a79e0168a9656aa0763b081fa04f92ca3098c364c543336eb8076429825e2948a4e25289ba26990b2205880ea2d8bca2d08bbe0cc8f161028c1a3eca1f222d868e12e81713ecc12a3ec50b342990b210b946d42ce79e09789462708a9681d8769429c25e25389a604e80761488f162d0a6be4314ec360483d63b04f530fb99153a0d06606b9195389cc4e08847af1eb870e3894e7f67e83da68c4e271eb87126eb8e2608c807208891e287d4c673fc83e63194e6362983e66454e2708887ae6eb8e263da90c249093da1708541389c7021eb4c6742c99e11ebdbae08890c239f87ae19dc6764194bb701683d263c47af1eb868a08890c26eb82325328f6a15149cf3f693090fece269d183f9149c32243643fb1c582220fe90d238991a661e85261d0cb46855a34684990c1149c71608883fa434852635490e63518ebe3898b462ed91a661e8a3a29883ca39f88422218c4a1d08e62926821a2738c6673e9cea4e9893d39fcb465088221149c71608883fa4348e262d7887e439888647d8bfa4b985262ed91a661e83ca489a1ae869a01e926930e396cd0e33d919a79983da7294e271c582220fe91a661e90d21c48d9f088906646582360f28d9ea3c49cf0b4a49a3198296922a27e0298e2519de8f246545272228b5d0fec2221c590d21c78e223ad8d461a281fa19d8c1e4c5931236c8e5a4298f5207e93164c48db2010867608b823227383fa14988a704d90c5149c7ae430854653243fb307933a474826e14983fa02988a5273c036006894e3bd8c563128e7e53281b69ad89ce8494e7f84194168498e8239f83ce63750d31c5870a10f50c704b804942dceee0628c09427dad26a683e268c508333d9429308d2e22a08c21416cad23c55033235851e8128ba1406d1ba23e93b13fec79605788c53facc028644fe33ae86013f5d20e2994fb327089ba253948d26bc9ae26d80bd302dafe46c83f23024eef40c8eee0f883f271c4eef78283da7454dd767783e267f4c0b3029afd2eac6864c54a732eaa36226b81faa5aa2922a080da088892e29c8b5e10f4a730888a7242b84a6128a8c12eac0da08881fa2d7843e47881122a0807a01ca1ae56a83c229a87120888b5e10f91e201c90652afde1a7df83da74a4a7349a821a29c49ab122a0a9198c4723dc42c348095860ed41f308881fa3dc40db08881fa07a8ebe036872613d8a828d8a96a35681f20b08731178d0b647e42c329c866226a41f33af81fa03694f21c940db3eca5861678abe3af81ea07e81f26b1a96a3bb82c217884f63598fe205c91de48b80da2ea99bd178c2221788dd613480da2ea9a5235292ba50e4dd716791dd178c5e2035945d178c59e30785e2036939a4e48dae96345e308886866aa42c33afa5861678eeea5a9ac607c8fb22af81ea08881fa3f58fe24ed945e35285e26aa8682499869e1a681720b09526375900e4d34fe335693b65174fd707c8abe4af4fbf6bc817a6784fb39618dc53dbcca608843b7480920a83483b53dac0360068ef531dcc7687d4e9308891ea2f54e2b0f69b0d335c1da898804931ddbae2864c6b0c498a5308d10608f495f257a2be6f14a974699bae1684a7308f807247849eb4b8a27d279c26252048a7229941124fccf64c145531548411248c4fe4bc48db908843d229c4c231a484f4168221212c22246a48273679469195c26250b43ab26683a9101c65610147c701d90191ebd24210e47a73a482211d0c26a3648b0516fc612427429b0f5829916ec2ee56345330dc97f114bc73e3ec8fd6212934514ac8e21cf89e605f8cd681642773f88fbe1cf8a6e9e2420b28da2c5081c0421eb8449003c00e07cca8207a81fa0888ebe55f9231003c00e5c981f208196fe9de9729081c00e8a396b607a96d238a81f25bfa0a624596ea51e951a1b686ce5718f7659041f307a800e5b48a768a396b64579cce1a3807206e8952257873e1dc8fe23efa922816812a5ba844a245815aa4a80d66ab400f1a381ba07c82769f8868e06e81f209da21e3f5893e8a381ea00396da5a8944a1b896c21f195b1003e28e07a868e01c81f209d89521dc8dae003820623d873e08296f22458dc67e6420b8a381ea1a3807207c827625487723ac944a50c80326ae42075af944a5a9400f1a381ba09da21e81790763fa85323f58f6a36b8a7227a893e8a388e223688268d596be44d913290387421b586e2308962e56b8e2e18481d237785ba96f8ffa08185be14b852a082800d09dc68e06ea28e07a81fa64a87a627fa0a691a88d62458d6a3ac80425bc96da5af8db218789fa035882629d8f6e420909e3e8812a4e395ce1ce932a1b686c6968827681947a71a381ba8a381ea) (ReplayFast.packedGroup 6 0x88811e61e83fa46988e61a886be505a12537bc22219a820e0fe466b2988a4a2958a3a19a9271372e0a208f81ae8f84a0b282a6f1309ce424834a87165859a73d4a0b42683f20fa9e6922cc716047843e19688b10c5c8de0c5a39122cc716047843e0888e924bf8af21aa853d1c2da664bf45571558c25047c70a047876914ec06a3f6443b2a7a485047c11e18b81fa1b88ec9101cbee16e43230108149047c1fa0478ec906ce49e0c38321047c1b208c8fc22a2820e2508aa6010840607e8dee3a386e61b58e9a8018606372843a04c8426112914635c811e4ffa0ba24a41b31b58fc2371860622c8a861b8843a10181b214ea07600a803600686e63a6816e9aca3162448a0922cc60637188b22a14a0b13f8d7122cc1b2181843a3f0804210181fa1b8a07685b853e14e86e63a58e9a3728ad600d801aa2f828e4288a0a22c8e753aed63e5c789665be4e771098d71388da8293099e92c0cf0e0df455715583d66ed4a1f00a86da59a821d20fc36614240db3ae80d9154e1066344407101870a2c0855271f8e228d19a663718a8a07e8eca2a8804207e822e04c823204a813a299883e4a6a10a15cd1621124553101870a2c0855207e8ed6357842e08c85720678a1d2a1c42e2a14e2308c8b3a2d0870a10181fa532a5023b58a1e357819e15c4b032c095e208c822e1c2840607e9c7e15486064fc8eca1d086ca18b90d52c0d5e21018232532870a07e86063b2871f1b2862d192c21a2a39159154c70a437440783a864a1c7868a61d8b02101823239d85512c0c64a38887161c7822283a95e22c0464b434864a18150fb358836a47050df07ea7d1434d0d2436c5c218b50d383a930200f81fa9f48ed635782321da86e2803842e4d5819e4344e7739d992e628858261a4e7739d8586166986139dce766144b0308c8b01434dc8e4379bd12c0cb026e24557155a2e52c0cb026324e231c78d4638850b7685853e5324fb3358a7ad3dbc5c293d4f430268ed53a9c5264db45573a9858a1559e353a9dbe21569bcd2ccc6d283b4b2f128821d142c50a02691c1194c232194457f2cb8b327e9456f15b99ee6808566679456f15b9a6e1649a6115bc55e15b9aa50bac2ea15f855a78b42eb0ba9e3d38ec25e099843d22ec87e2d743e722e937a0fb83e67454e273d096e623f96a5004ca8a00481ca13d4e1b054a66a0124dd704a9329308c12e44944f79cf823d026d3be02644f36d688466d344eb054883909bc0764bb409b13d826e02686da4a6426f09b84ea13d84f207a92e2003a27e3758d6a3558d623868c7e3cf91e2510807a2048c21386c0d246f4dd713c84ea07a92e289f8a8209b84f6885a96a35684725a68c7f5318dd60fc83da68d4c2323580f64dd8c2251188ea5b04c235a888e25a946633a092b111bd95e62983f2666409b11c866202684f6803826e13a84f21489475026c09a09b84ea3558b4e308846d198c4f68f7462b699862a31f409b026866235a847212284ea13c825a09b90b5348c18a3bb466313a809a13c825a09b8661331c876550409b13d84f218a8c223538d5609b84ea13c825a026846f7c49dd60f69ce5026c4ea13c825a3568d561108ce611d846e300890a2219f1a7c89b4a7599f2e0269ce531bdcee35a9d012afd59e2af4c2313da00d09bc26e13d84f21854bd77499c5e0be9a0509bc4f213d84ea3088c6e33181fa3b29ce609b8bd5331c4f213d84ea18a86c21814c6f13c827d308c4ea13d86d21814bd707e937d0c8c2f60c899d92e5c71648449af7db93fa7d243bb08881fa30840db0ee870e03643bb0ee86b20b381fa1a986ba2f546b301d8e250eec0da1c380da08883ba3db8076153c59e1f343bb2b482ce07e90ae10f40db3ec80da07e8ad20ee82ce1538f72088454f01d80da91a86b21ae82ce07e8ad20ee86a61af82222a0a96a1538ef63da82168f8454f2d08b56088890631b822207e89ae3868e3a7ba83e2159854e77449af05c88366d99b861599b3d0eec6a608886ba0ee42cf46187ad036c0420b381ea1eb86ba51280da1a986be08881fa20d817249a8c0a8d890d21c942cf07e87260b38a7e33189ae348952a2e5a25526bcea626b4e3ba0d9fee3829fd926bc2ce331822248f82a629f86be2a886ba8958aba14393360c989ae01d91064914cc70b38a7e436822207e8aba21f8f710b3e36226989b628189fe43e8e3a08886ba1aca96a2a8892e4b8907e1438cc60b387de0e04e3b07e86a63ab86b238e8dbe31f50fb434a361436c6a608890fa1ae92dd434c9a60888aa2348952a01d8b963bd8a823a9a005431c686a1144fb13e9be9430de566919e5e4fe9d4d42cd6ba19f962d303c8da2fdcc0e2fd843d429c0f605ca69e5a699b13ecc9b28d84a2f02780490a9d0a628b894a937868a61da6360a98fb26eb8c25429c41e4888076250894e0738a2e107952a01d9bae250813e83e946e3ec898a65a998260c980a1ef96b53ecc65209f4a2f107834e28b827e295925608f4f53))) (q (q (ReplayFast.packedGroup 6 0x501929a008824a55983764df459f167858a10b459f1628da6047842608c93860648411162c606154c2321a2803e04785521b1862e803a691154c68a1da441b1949fed104c03e0479a06675859a6b9403f08c811e106860270498d21048426018870a00fa0d600a811e1ab80ee16787da1544413106870a16286321428652106858a104811e74c85824cc458b08c841a180811e16244131068602104811e7759ce60f786fe7ce458b1aa9c11106c602104811e10b841a6eb860e10b9bae10692861c9858a1cc872e106811e4cf473310b9bae10692861c9858a04793311cbc42e6eb841a4a18726162841204783d608c9bc91c2c2221c292861069bae1c9822208c85023d74727104811e7899fee0f59eb11c2c2221c2870618c470b180811e1bfc6fe2d1823215446ff0478db5180e7b218082221c686321eb887e08c811e1bf870a0f3819e747470b047938690d905d1bfc6029ec82221c6863208b8232104811e01698e21d093c518cc4120479dc618c9ec5180c6024f081fa047a7b2018823201086ae4a68366842905e1c081861bf4703018810a28b460308ca7b218046ff0478a111abc04207e929a9ac91791aae436634469b029a465193c46685e88965038ac518cc4120479dc6884977d180c11e2bd90da70444f713d9fe27f68cf27a745fb0889299104c41217e864e18145fb1a28232846926a2b48af26998f161c086aa42d459f088804207e803e04c823204a929a1128656559a109158da7215a99d513de8ba7aa8cea3419ead01fc07e15844ef796a24a79943bb6f79bd60fc9b8d0b3c87601e91e1096c12a44984f507ccc5a0ef41ab2d18fe9049c12608881aa19e868607c86321ab869a4a041f30b383b9049c126031a46a07e859e07c8dc646541f307e80c691a859e2a08dca36483b9049c2220498f1506ac0c604982223c581aa09681f10eec2220498f1603181fa465906601c93d10b3c0c63cb425b04487a6031a46a0888dc60498f1607e8af219d870e031a46a049822207e8726167825a06a843e04487a62b88bf60b38d6e35d89262f642cf07e8bf60368222180a71a311a8ba79b41ab03182cd049c0c6088812632983ba495859e01f80da1c2860207e8b562d38b422b48ace2a693ae1c9894e06a84ee3349ff2a5a8f6a8e6a7061a8a3f90eec12601085fa01d83b917ec0da07e81260888ca62b5804229fa25626c8076372868e56a85224448d1616785fa13b86fd1c2c1fa0498222329822295f8521049c1261eb80422b38ad61c280c629f822222e8ab9049ca8207ea4de07e8a9a04987311c4e32267d470b45487ad1afdfc67ef8d067a4454f4478682459445f0318ec90fecc723f543175618fd50c2d89e519881d049cad21e9812204982220b0958629986ba9c140c71c480c50bcd99266198fa33a99090bac06a26240c70ba80c60bc806a088916e31342f30ba811e1c583fa42b8c163048222519989e22c916a13e40c70ba811e0fe87161178222519989e0318072478823608a884e2998c1242b40c7031811e11788b20bc84fa912859d0bcc11e11788b20ba93da1c28221031c2ea047871611780c61ad86a23a440c71c482ea04783fa1c5845e088943a42b80c63afa71a3118ea61f28a723e48be1031c11e1c583fa11782ea088943a47483160c283f20fb9c8e0bc9c4e0318fbd0c2c30a0c0a1f90c2de460c29ca1031c222497869a031445f08882ea41690ad111d8320fb98210bac44604787161c482ea1ab86b60fe843e088845e14895e20e1445f10f807638e872e2b38f15114cd5e24d44470ba871604783fa10f8a2600c82220fe8716047843e47387120ba86a21f486ae1af86b6083807638e88be087844a092844604b89b627584520fb83e21539b0e74f846a76b845e34e9456202445f1c582227ff854a76485aa2f344531c5811e0ba87d211183fa088845e0f49b1a1149d4522fc07609ba8da2a3882a24089cd117c2ea1c5811e0fe87d21ad843e01d822276a9d5611784626ca9ea209ba8da2c488be2a389cd1acdda20f89e590bac11e1c587120ba83fa1ac8221153c716088854e0f89d952a5cd9e2a546b34c4843e01d898a5788a79153c2220479f063ea8fc50bac3fa1c5811e10f82221538ca60ba859e49545570f49a350bac3fa1c5811e10f807615385560888f021c5811e0888ebe3f884d60ba8a95155c2223138ad6a3c454f2a0871604783fa10f823e15386b22b5a0a1153c11e0fe871610f807638e83ba0888fc2153843e01d8e3a0ee82223f08dc615550a338491760fb83e23409da1384d0a23428e11428df5a3419e59426c19e7984fe77989f6e33e9f7d29eca7a3678fe643391813f0e0a621d8fad2a5e84a2a59ea5367e84a0fb83d27874a970f89db10fed9221eb887e21a888a2218716088811e04d83fa2a9820e2a586a227388e684987121afa6c236743fb6489bae0fe4e772a392ad37bc0b282a466f83b866e84948b322c87ae2a388b264887ae21f888637b8716) (ReplayFast.packedGroup 6 0xa39836614c883e7079f6e28380562c68b6285a8f2a4018bb21e787b203c806e7d2465f00f86334269f5d16bc2d2a46453300fa8e6707994a654806214c9f86358a1962a19f81151de627dba17675d44c300f82560fd9a9e119df0600f9cf696585820109c1e06b87010fdc03e624439f00f9c5209c9f6e81c9f490d2c7e27c142db0639f5d095c03e095885e798425700f9b5a73d994a654869e6a780620e78402779a17a3d18f223b982567d782da11983f675d834a98f87e27db87f27c18b1a7d2830e0179ff5119c03e0b4833a18c43f700fa4f20b8a7127db42db00f8d6a7e1425700f839e6d68402779a17a3d28f821198bf21a79a9e225961e7db8256339809a325869a2da9d75095c03e1a79a9e0e784027799b5a85e8f4a3e0961e7db836e3d18ee61a2806273d994a65485167e182562e0a53e98f87e620185de8659101095c03e6d6994a6549d7693c82da7c182564d78fb22de990d0e7c03e31e869e6a7868a1309b5a73d9946653850a20f839e0b4833a0db9f067d78a0e75d9f6e92b809211a8b1a2f98bf2a50a4ca77983f627c8e061ea82a24bf8f4e3ba809a16b86c2494439f00f869e6a79b5a73d824e472850a20f9f6e0b4833a7c18b1a2d89d7693c8f32848865e4b68f6a4b89de64158bf20e79f4a18f872a3ff8d82151a595197c03e7c19cf665299522189102160a59670781ae364854619791691a7c0c200f9b5a05e9a9d1a2c03e194467714286531c59f8518ce4f275d43c31b483c1183c03e0c783027db91c673d460734b8d563ab460300f987a46983c9167c03e25291a60998c022c1458b00f8f02162987a46986061678601181cbfa2ff9169180c03e3c0858a469987a2d1890a21a916a36380422c1459f2b9a155162d81a3008b4606a890a21a888a1628b3207a845d162e11600f92fe08a82663c0a57244e455b00f9d1e7da83da78344274e793b1104c03e2bf437700f8ece87d42c300f94026c8423300f91923dc405300f80766eb92861f395e231394560b49f767db8ad22c29f4608c92220c9803e6a69d72014817a6d5405300f80520659f5a0b08f9a1ca92ee3c187a22109de27dc874e2fb8daa40742c300f808e3ce817a6d58f061e89de293b9f7108cc03e57882327d6819e797423300f95e26eb9f6e79783d6778811201d91d64a19f7664f99423bd8a8e086924639088267b2803e79781926a6855a3f39f01040cb660408bb1037c0c63b5403310482c208c80de026850a3588d6a005812e04d8a8e00c82660a8926a4808c5e2b4821a4ab9c023b28aa20c59b0a2538bbe1de403300f82320378d6a0268eee00c81b300f81960628c7ea368c0900cc03e08c80de34f8d6a3bb801604b809a20aa97aa24803e065803231f401700f80de005a6ae4bb8c0a08c8d6a348401700f80de08c8d6a0268062005926a1098eed005c03e10480de01c90664f6806200592e208c8d6a02682c23b28aa21b581660dd982a06c437700f8eee31f818230240df00f82320b0841210f989e5198eca03781b300f821a0448c2619686d247c82364f640df00f843e044841208c82c23b28c26519989e38e8c72037916a4f6837606c423316282c2104961200f858a167843e0449466627841212884a635d82320868666196a39a4f680723bd423300f81124838c72154916a4198f6e0878231167c09a162c50249a865a154456300fa565154c03e57f442f19693d90b0c2c2a5b81ea2a082c2885a46a8cf8a9a10b809a15885524b2850204491e21868072255456300f8a822a6809a1588eee2ab81122698619158c03e00381ea4b8809a82a8a822a6891648b8c0a044984e18645532a082c22a68c3610b809a14081126668619140c03e3dc442f00f81ea3da843e044850247842c300f800e10481ea154842e4a9949630d879e03582c241f8d6a50e42c300f8a822a683e63bb997e02682c1154c1ea104928d10bc41200388f6525441300f842e0448412627946615491e22a3881e158822a1a783f9158c03e10b855247884122a3946662781124f685624bf83fa2bca0a1158c42e15499ce478455300f842e044801a140c07241982324f64413104842f00f8735109c19631f441b4329ac2474423f00f823d104c09a0a88af21c3803e19d437700a801a4448f6909fca3a295821a0ed423b74d83f27fa4233170865a06cc54a2bc83c1047c1b2047422f4db8e21047e49e0479a0e67a411f0c4919d00fc03e088811e08c85023d7827d047c22e00f811e08c9c12104871a064938508bc03e088811e0dd823208e822e106871a18c87ae2d19b4290d886a61ca6fd106c03e08c822204798d290d86321c1803d0ddcda600f827e088403f08c858a10b803d07ec7be785403f162842600f811e07e83760649a050ddc1fa167841a0dd41fb16781fa0dd811e4f0905d106c1fa00f811e4f08192158437700f811e8f241fb154860607e427f047928609f9bae106872507ec55200f804204781fa109842e08ba2ee70498d2)) (q (ReplayFast.packedGroup 6 0x73b9cea2c7916a4ee9b9a5f9903d095c03e2c98c3e40f8f224be82724e9993245a424700f845281c892a79b9d027e39f562108775089c6d60f1420300f8102046843e07f813a54881122a89a660f18e420868b8d07fc03e10f81122a8803248081fe0ef411b13f8032080803e13f803214181020b480da2a88e6e33980563dc946234fa94e3588abe3bb85e22fa8b0e2d8811a210822631f87c24208fd24089002323889630281723bc820e2a3824216d9dda3a39235090c03e40b422700f80562fa82d20cea8da302a4ae40b411b00f8b620158bea0b4924e302889692b8c8e413902a3f4879e1f087b29ba8c7e0ce9d69040c03e0368cb6040a84e046850613f803247f8f6a0808f72302a94e20e806200f8eee0608c7d080caa204482a248081ff317827e2bb411b00f80da040811a10f811207f86a61b5929907fccb60f1a12a304a8c223289d21e58eae357837e0e285d21e4411b00f843e044a84e3188cb601892da07f83c6046a8c107fc03e088843e38e871e0ea86ca32d8c6224893f6196941a3708ae6a2b8d5e233811b1e580ed040c03e042810213f8e3a10f811a07f86d664941ff08084fe07f837d080c6d612c41ff0ea810a32d8aa22ee8bc23fd8df62c18d5e1b5894a82aa95e19682461e58a3236889de25c9219046c03e04084fe10f82220428cb641ea12a0468a2237ba95e0df8d5e585411b00f810213f843ea2ca12a41e803e1b88af213f8e3a2a8813208391626c2894e29a916a14f93d9040c03e32d88920b48e6e339805604092062af843e3dc8bea35a8d623bb85e22d88c8e413902a3f4879e1f08c7e018a315040c10a32d8e421b5a1d23bd821a25840ff1158ef9036c03e2a0a76a3ac800e51280da07a80564a9928e30d8a760409e6e4a4928a14a80fd040c03e02684fe42940ff91a929501ac0c63b1405700f806a798885e00f80fe01a9e620159f7e22d819212ea8da6a740ff00f863201ac03e194806901bc34e01b40fb084804901ac03e0159f7e01a80fa6d6818a7d78d42123851103ec03e01a80567df80fa48a406b00f80567df806a03ecd3e7e1406b00f806a75d80567df80fa6a780fe7d7818a6d6841e12485160d9846503fc03e1079cf60159f7e09e9de603f9b5a04080f600f88021fc9f6e43a9f49040c03e73d82d20d9a67e7c18f1a440858209c9c1e7d287f263140ff027849222d966903ec03e0159f7e6529952065817a7d79b5a350813a87c9c5a03ea29101ac03e0159f7e5229a9e01a94e60a2406b00f80567df948a6249a9d015c03e0159f5e01a811a0659a9d01ac03e7988b3e015c03e0159a9e0898192798405700f8226798885e31e805603f822201a825e1c0810a09ba316a09a4ce1ada8bd03fc05601a80fe8c5803e0898c7a01582560d88fe67db81fe75d80fe7988242779844e2fc82021e787f2040425700f81fe75d80fe02782267988242779844e2fc805601a820231e85b272c879e1fc9f6e3f981037d28b1604085ba210826d07fca2601540ff00f82260909de6015806a79882026d680fe0959d760cba63a656879e1fc9f6e7d28b1693f902283c927607f425700f9b5a7989de62fc82020158c7a0a48b6aa2384be6fe8f3a3e791ce401835a7db9f060ca92867e04243015840a00f805601a822679891ce7db82420d6832e7c19d760959b5a0b69f820ca90223b6829e7b3865a49742db0ba8055095c03e01590423ce90060ca898a7e042434b08055089c03e01582420ff82566a7835208942571a2803e015824209584760a2c17a6d642570ff803e130424300f9de600f80560908676107424300f805601d811a6a783560c99d76118803e05e9b5a042841e3bd80f221089ad046c0560d48119080c2020b4811a015420300f82d20159e620809a9e0c7860e7db840a4b1420300f805679882026d682d228980f675d82ee7db88020b642271a28509080c03e01582d20469e6208982027db422700f831a0bb9f060af9d75080c28a015411b1a2806f142841d015c03e73d825601b80560469a9e027803e0b4994a6549cb27db82e20c3834a75d411b00f83120c082de151405700f805610f806e095994a6548202089824275d811a04c8655046cf0e22b8dee69f811a08da109090c056080822600f9e621158222095843e01b994a65481926a78a22a3688ae0468a82544422700f805610f84a2095420300f8256015843e128803e095806e042843e798994a6549206317917282a82268e692da0649a9d046c11a09095863c4405700f83f60159a9e01b9cf614c82220e784023c69de63789d7616b833600f9f060809a9d16bc03e8219f8514cc03e1a284c34849f850fdc48a09540f321d807a4bb405700f8256119803e1a2806e0959cf6a39836620f9c1e01580f23398516120847675d9de6378a7123c6a16a7db40f300f9cf6095a8e670780561a2883e01b80f21e788027db8b1a2d895f903cc36697a406f00f825673d8c7a7d783f66a7809e13085ae197868a) (ReplayFast.packedGroup 6 0x49a8f710b5e27ea46802e11242c70b1855669542c70f883ee688429f0fb8e710a4c58a506428b6ca83e26c342470318d1508cc03e7d69e060f69d11080c8329d241ff04b8136052418f00f887e10f417700f85d217984f9040c48a08740ff00fa1f683b80fe47880720408b4610b411b0038f85040c03e87d80fe300890903fc03e26496c687da0ee21aa57222280fe3158c4a099887e04040ff00f899287da57204680fe051c66a19b41039118101046c03e398995d040c21a44e40ff00f908a57f858aa3440db03680fe1ed9a3a0f49a5d03fde7e0f49e01036de920f49e0d000c0da0158e6e040818e00080923ad80fe041c03e05d40ff00f8ce69f48d3ea53850a0b7803e14282d603f9aa266c9a96193832903fc03e14283127148f2a40180fe6d79b521f08fd103fc03e03f81827d840ff1429c523c690022fa8b623248146323409300f8005000c03e000818e08081020368e6e339809203f8d3e3ada94e0b681066c19d7a75b864e1009d41041caa294782c637e8ace2b98b9200f80a617c85d217984fa506a52282e8dbd03fc03e75fa51e02985d2179900a13e409300f8202000818e04080920469b05024c03e947a1a21b288d9000c03e063820239b8ce6015824604181fe08c829e00080920619e65000c03e6d79b222fa8b6a03f8456000423300f820207f82220638cb630386d69a791b5041c03e0a4818e0808e6e33980560a282e26d981067de82322d9827a8909df10b8c03e0a2818e08081020368e6e339805634f8eb6a5382da0b58b660b89b5e100a24277a42e300f80921009b1211893590a7c03e6bd809273e4247091828a0a78d3e00f80da0a2829e06382020408e6e33982da088a94e0b582e20b7cc6e6bd9cfa193832d0b5c03e6d59f727d6864e1009de10a7c03e0b7428b00f818e080810239b8ce63588d6634d9f8e6d99f6a0b6864e0c04247089828a34c803e089828a357820207f82920638e6e33980560a79c9262b9e667968b260918842211910e795429f00f82d63109af50a2c03e8979e6d089c03e9229e5e0b59cf1063c03e0808102063829e0a4828a10f810a08982550a2c202063829e04082e60a2803e0a49d029d082e2a399f7a70a859a7e4a0eaa3442e700f82924628d623a79d010b7c2e6740429f00f818e08081020a7843e042822609593de0a5429f063820204082ea0a2c03e358a91a0b79189063c03e0808102015818e0a282da088829e0baa086358a91a0b79c5675e9d6e75c9a121f087fd0bac03e75f82df94a80b21b889a90b6c03e1428eb63dc86a649a429f00f828a06380da39b8ce6015829e0b788d635a8d6631b9f8e6aa9f7a2fa90f21ee8f1a3ca884240090060b698da4c942df00f829e0a2818e39b8ce6015830e35882de0ba8bea0228efa118831e0cbc40271b431f00f8bea3be84620c7832b1009a250c7c03e2fa8efa11890f21ee8f1a40082da2388402777430f00f9f8e6aaa5620c0c40277c42eb00f829e0a2818e0808e6e339805659a840222482de0b6904e4128ee6848839a7779c6e77898ba68942df00f9cfa7d89f7262e9aa10b6cbea0b6429f040a9190a2c03e0638202040805632d8d3e34d8d4212d9d0208c9f7a7da9d7e62e95c1063c03e080818e00f820210f829e04281fe0408e6e3398056089828a0b7817282a889202282ea79981926a842eb00f8bea2da80fe3239a46445904d0b7c6d600f810a10f82020f186e204081fe08886290b6cb6a323429f00f810a080843e040829e089e8da649a5ea54c82250a7c29e94a86e212c429f00f9d4e0649a11063ccb60638c0d0a2c03e39b8ce67409c9267b808e03f9cfa34e83ad03fcbea03f425700f8b75091cbea2da8c3ea018c91080c0da1ae9611040c03e040809a10f84a200f8102026843e32e844239b805612582022689e65080c03e0b48ce62fa82026c89af66c183ea2da8efa000cc92000941e413420300f82d23398092046c186753410700f9f8e6d99d7e024c09255d410300f8102046843e07f8106303813a548803e3908aa23a6865a657916aa34418f1b58171041c03e040811a10f818e0a28d7208080da07f811238e82d239b8ce6015813204e892a1e7824609587f20a7810600f8cde00f8b262fa8b623f4902240990023c78c9292f84590a7c03e7249e5e1ff9a45095c03e1e780560959c927959e5e09c8f663f44257061803e0959af50a2e8da2c0425700f9b566d39b624118dba554424700f82d27dc9e6673e8246a3680e21fc9b5e0129f4e3a082720d08f1a75e8eda7b0424700f9e660df9aa2279817e6d7418f00f8202036811a07f843e38e81020b48aa20158bca44b824604e9522a56818e6559f6273e9f8a7d3916a21197aa033418f00f8bca04681fe04ea95a040843e5488e3a44b81120b48aa23398056095828a79599327d0916a06393da13c8172a2f86e241b428b00f8bca04ea95a0a288467d9993645a859a706428b00f9cee2119ce9095c03e2fa825673f988a)))) (q (q (q (ReplayFast.packedGroup 6 0x192a131fc0064a74c77001923931bc0064a54c1b00192612bfc0064854af700192a529cc0064aa463700186351bec0061be46eb00186e91bcc0061bc4a6b0019729292c0065c64a3b001970d25dc0065be48cf0019721220c0065c548670019649213c00659146f7001963d191c00656f460700180a202e86450f3cafe2bd86aa0f3839d153c0061bd43b703ba3161e588cd06cc1ea41f41232139fcd043c0062198a622978a5628e81ea4d89299000c09a00088660018a622978a5628e936208686f5000c86604388860978002086854d043c1222198a620438b4a3128df6181410f0ed810e32d800621981220268a622978a5628e936205c94569a78849043c3b6219810e21d81220268a622978a5628e9362a24945606c8a110edc122026886609fca4a09f412321988820ed8c8a221843e21d81223288d7297d875229a8031220c8862c743b72198a622978a4a2958a3a2208c4a3288c1a59489760ed945601e88760f9800607a9366084934925dc21a2194883219812222183c3515843d048ca622928a5628e927e04883c1153c0061534867515888600c8882219897608f486722180322198b523638dcd219c006221886621d807a2209c0231b89ba253894231c8aee29c82660448032142804a8cd80e290b4c73250813e83e4c6f219888207a8a660018aa64a6425b2a28259319c0068364c63375a0dd317c0065a64c5b578843d0ffc00614283fd313c8122324c473e488c9310c82a8d088c929fc00607a8a7d18bc00618b4c3f001862e0d848cb30f80062329289248c68201548cb00196b623296be001992a5ae48cb0018a821b886d656b862e58b892242c88c930fc0065ab4a3f04c8a3d305c0063b5809129fca7e80e4c1314c84b21ed8775303c2ee12e4c0ba1984b10c1c22615583061f24bf735488b90a4c21a9c3417705d85e617482912fcd2fe10f4b2f2cb81492f8c67216682e92e4cb922e34bcf76187be7604bc300191bd2efc44a17e4bb3441932d2eac49e10f4b93164858e7114b8f74e86fe1659ba9196c65a4d48fde10f4b8b08687cd24fc0064a642e3001971103fc0fe0a7c93e0a782e21bf429f0a79a8524fc2460a79ea9158c05e24f446f140856211b8a4f044881d1a8dafa0fc9b710a2cb8a0154223293864d049d91a19d83ee66740c70a28335001c126031822200186a22ea80912e2c32a33a871513bc11241683bd00fc03e13b4b7b00f9b952ddc03e4284b3f00f8e11111c03e111430b00f83090eec03e0ee46b300f86b12a5c03e2a5425b00f82592ccc03e372401300f80112afc03e2af4a0b00f8a092c7c03e38e4b1700f8e592c2c03e3d4466300f86612c1c03e4624b0300f8e8115bc03e15b4aff00f8ff12bdc03e3194aef00f946511bc03e11b4ae700f90c12b1c03e3b04abb00f8c6d2adc03e4294aaf00f93d92a1c03e2fd4a7b00f906929cc03e51845a300f85a128cc03e4274a2f00f8c7d289c03e5174a2300f94750a1c03e0a14a1b00f943914dc03e14d45e300f85e1284c03e3bb420b00f8209283c03e31d49f300f91a5279c03e29e49d300f8f7d0f9c03e0f949b300f8ab526bc03e4fa49ab00f8c45011c03e01149a300f9ed91a4c03e1a4496300f9085255c03e286494b00f98d5237c03e237493700f8f59182c03e182492300f9249242c03e5cd48e300f8b890a5c03e0a5486f00f886d236c03e87d48cb00f986522fc03e43948b300fa4dd225c03e283485f00fa8d1213c03e99644fb00f84f9212c03e302483f00f9ee520ec03e61e483300f917d209c03e8ad47ff00f88491f9c03e62747e300fa4991f6c03e23647d300f91111f3c03e39147cb00f9c551eec03e75c47af00f9f511eac03e6d347a700f9ef91e8c03e7d5479300f9a911dec03e776477700f9e551dac03e75a474f00f9f411d0c03e6d4473700f9f4d1ccc03e655472f00f9f611c9c03e799471f00f9aa11c6c03e7dc471700f9f8d1c3c03e6d7470b00f9f091c1c03e75e46ff00f9d011aec03e73e46b700f9c6d1abc03e73a46ab00f99ed10fc03e10f46a700f9bd51a7c03e639469b00f98e91a2c03e64e467b00f993519dc03e659467300f9c2919bc03e672466b00f9a61197c03e706465300f9821193c03e657463300f982518ac03e78b460f00f9f5917cc03e6a645b300f9e5d16bc03e7c0458b00f9aa5155c03e753454700f9c9114cc03e796452b00f9d6d141c03e73b44f300f9b05130c03e75744bb00f9a1112dc03e7bf44b300f9a45119c03e6d5445b00f9af5114c03e19c444f00f9ddd10bc03e6c443f700f9d410fac03e77843c700f9df10ebc03e77b43ab00f9d990e7c03e689439b00f99b10d8c03e78f434b00f9a750cdc03e6c8432f00f9f690cac03e7de431f00f9d7d0c3c03e7c4430300f9aa90bac03e7e442e700f9b65091c03e79b400700f82220b7800609180c6740a1f679ba0ee0b8c3ea015424700f82220018246148400700f871608880060b7c68619e96810b6c03e) (ReplayFast.packedGroup 6 0xbdc016142813a0be801624587720c1908e0bd430724582fa1dc8016142809a34f840282984263cd890a52b42fb01e89150bdc4260cb401724584fe000801601ea0fe8d9a2a200c401724584fe00082f651c877e9aa80150bdca0220689c6267a15a245875e1d6894213f800247fa6ae3bd94c2441a0064428dea8a3891613f82f611785010bdd45613f42d70268ce617f82f60be89160b58d3e35580560ee850a000838251ca0fe8f08a021e7899e10b924e0c18362060870d10bcf3614a872e1838fd22c390229368eda113a4f27ad87410eec2fa0b584fe03d439b12e85f21c78fd24088de2100839d0b5c2d60c042fb0be82f617f809a3398d6a3568d420ca83020c780561c58b662c38ec213f83820e68fd293690220f18eda94285aa3d589a10e6c79e274800283f42fb0be80ed0d8c18213c84662c385b601ea6ae10b430712e871e3cd8ee20e642fb0be82f635a891607a85fe1e7a0fe0e086150bec06e07a82f617f809a2a0800e88588ca0bea0fe0e08ab50bec9d20bdcd620c08d6235982d7065832d009c042009807201281ae04182d69fe82f60be817a68f856669642fb0bd9b1e1599b310bdc19206199c215999ad0b5c1060b5819206199a615799ad0b5cfbe0b5817a1579a3d0b5c55e6c740270098112042812a89f85220f3810605e819238a8fbd0afccc223442270898d0a33b8725089c22614c4263060842d089ccf21cb41f73cd818a0e640f70bd826208981f604c812a0af80f60b5a28e24f42bf09882fa08982f607d812a0af8d6a0268d6210789ae2c183063cd818a0e685d294a430706585060c4860d0becbc20038ec10afc2be0bbcf722f442bf0418d5e0be819217c83063b088e20a582ee0af84b90c1c192003811a2f080b230342fb12c82fa2498c5d0bec5b212c81063b088e20a582fa0af855507dc50a27a81064bb826e01c8a1a06481f60ee42f709881ea24f813a04d812e142810e0b582821348ec10a0c4b21dd819614c891e35782f623242630a0826204e850a3cb84b2065853221d87763058f922328bde0bdc7be16c42630a08262089805601a8f0604c812a0bd86e20c18f0e18d8c3e0648349098c262097a72e2c18ebd0c6ce7230a8ec90c1c51604081490bdcba631f428389f80a60a083060bd863a29e42f703d80624f382d624f8f9227aa27e0298282a468306107831a0bd863a0d8431b16c818611942f70c682f6155436316b83620bb84c10c1c30603d47bb3e4a0a69df478b33a871e05e870d095c5f205e8465089c2563df822604143371ef8775089cf7e549a27e03d80a60a082260c1c80220193ce01882d689e893d0a0d3ce01882d62f0422708983061ee42570a08f7e549a91a0a5a54e0954283a4683360a0877e221807a2d294c22f089422a9820e85142830cd95261e2887e304841638f81921aa87920e782723c681929b482822c484ba378871d38fc78a21f8c1210583363df952615187760ea82723c6a6d20a08b121558de21c94c130cd8b5d1e2cf7e0cd8c1223288122cd878a04e8f2e2f4c53206584b11e2cc12232881238f880e1e28bd138fca064068e3e14c4f7f1428429304cc123dcc19e0648f350cdc3363558f720678196a4684b13dcc3363558d5214c8192a468f350cdcd56354833606781861d0433714c818a0cd4f6f1e984b61ec85ad3d9c53216c87b21dd4217085807608691d53d7ccf233a85b131ec71e1cd87be1c6476b12e876a1ef87b92dec77642a9e79245c8122de88c9038c0e223248f701aa469208c786232452f32e80910edc10e26441ef28188c906cc68e2a08a9a25089fe91a8e8e3a5a0064ca406f01b80ef8a388c901bc06e0038c8901bc79e01b81b21e7800e01b944a24581ea04c80ee8c583b6829879631e88c620888f63ab8a722bd8c6e43b81ee8baa1da14b406f24581ea01b800e23280d63cf88f723d8ead01be57a24581ea1e18a069e0807a97b4007001806d0ddc0060dd441300184113aec0063ae4f430018f4139ac00639a4f5b00190f93d4c0064314f4f00191ed389c0063894ab70018ab5185c0061854f4b001a94d3cec0064684f2f00193813cac0064ba4f1300199953c3c0068034c9b0018c992e9c0062e94e3f0018e3d3c1c0069644ef3001a0393bbc0065624eeb00193e53b9c006a4f4ed700192293b4c0069814ecf001982d3b2c0064594ec700191553b0c0064df4ebf00190f5142c00614245170018515144c0061444eb700196d93abc0064a34ea700196d13a7c00656c4e9300196cd3a0c0065b24e73001913d398c0065ba4e5b00196dd391c0065b94e3b0019291388c00656d4e1300196e1381c0065c14def0019635375c00656e4dcf00196f5372c0065bf4dbf00196ed36dc0065c74da30019725367c0065b54d330019389348c0065904d170019599337c00658e4cd3001911d18ec00618e4cbb0018ed11bbc0061bb4cb7001951d329c0065414ca3001950d325c0065444c930019515323c0065464c8b)) (q (ReplayFast.packedGroup 6 0x3c58031095c1a6098804e00c818254a891614283260b482560a242870698056098804e00c818254a850a0c982d200187921c7834a17c858a19b8b2221b8cea3828b2aa0b8bad094c1a601582620138032060952a14283260b480061e4871e0d284ba17c858a19a872a2c8886e2fa8cea0948e0a3614283013818200c952a245826201d92ee3bd81168da8a8209792e2441823d069c04e060803254a81a5098c04e060803254a8916350848e144424f16b87a684c84c100cc1820138032093848609889163508511098c48634d833e143424f098824d09bc19628b4263013803209e8d360a58a2e3b5826d093c04e00c81822458d4222e8182245804e0a0803209e805628b85e2090a1321ab83de1de4033013808e093809a0a1803269982a1093c08e013847214441a70a182e5023c08e0a181a6060824e0b986321948286013850a2d7836a222834a49b8bfa0f2858219b424f02382860698182013824e245826214285120da833e1108b5e21085820b34263023818209389162cd828609881961a2867a1d0865e04280723bd888a08a92d1098c1420b0424f023887e0a18b5d023c1a6060804e0158a2e2af83de1de83c60988b9609b844214282d21ca80560f78b262fa824e1208242023a1322daa4ea1788f323d68ffe2888d82161a1520eb426301583de013818228b83c61de89161138d62211826285d8512090844214641a71aa86ba069826e06982f60138f2a35885010bdc1821ab81a60158b221ad86aa013891617888d61ef8cea93687ca2ae847e14441a706086aa0a181a60b9c8ba24541a706581a614142d718fa7010b3c4b61e9870a14684c10a5cb364bd4287060804e3568d4e24541f70b483260d383560058295060c04e0a180021448876060847607d82c3065817a1d04183515828621d818228b8196284428751582850a5c2d60c3428701e92ee478818228b826f05e8849085c056225827a2848d0217841c32948a4629892d1060c04e22181822d78d5a353944d060c4e6221804e1e387861f58b5e0268d5659a82e60cb81820c040f320588c9013c2ee013887e03c88ba01341a721f8d4a2d740f33548285013c1060a5804e0708216069927a03c830623282ee09b891a3ce809103cc2ee03c81050a5c04e0708216069927a0bb82f603c88760b382c205f82f9085c69e0648445070c04e1a695e251582f5069c04e01581a60cd810606495e215583aa013826e21082ee03c81c211887262c48245069c04e01d82ee04482ce9e788422a3881e0858442086924630981c24718b420698bba01a83020648245070c2f62b9404f28681920e38aee1f9843e07082961a9804e0bb85461fe83461668a090d1c2962e08b3a69f8bda0d184f90e3caee1f9843e07082961a9804e0bb82ce73783990a5c11208d81061268619013c05610f81c238587262fa82ee0b387761ca85462c98a1a013824e044830626a82962d88fd240890262b28f8e557874636a88422828f6a3bd80721a9856a160862a1fd88dd070c2ee10f82ce07088ca0c181121f98aee0e3823604184a2186438f15186a615a859a18aa0ea28241c3155805615182ee10f82ce1dd81121e7838e3bd807286a86a64f881c230c9d6216c839b151859a282856a2ce977218a41c307092c90e3c2ee247891a305436329089cd0cdc4b20f5839d0bdc9160bd819219486320cd887a21f88620158a1a0f5839e561821704482160fe43372d782fb0158a1a0f5a79e0e742f71348916064865218c83020058d520158a1a0f580760e791e2044881e12681050a6c91e2324287091830203f817e09b82e50a0c4422e585120a092e23568d42274831e1c58502232846a044891205b82e50a0c91e27488c9095c28200582861078bf60158512095848e1e242870058282107851211084921f180f2015805233a871e1c1a1321cd42830bd81061f180562c481bf3d787263418719005c01635a82f60058d6a06f8a9a01b8aaa041810a03d800e046838618b8e5602d88b250d41bf0058d6a041810a0a081be21e88620be819219486320e7840a0858a66309845d06fc2820058d6a354805634e8ce69e781be1e781920a642830058d6a354805634e8ce612c85561c982829e783aa11882850a0cd6a21d82810c1c4b20cd85b10bec01621d891e232876a34e8c7a1158842354805635a8ce60e382860c1419b0f581990a6c4b212e85f20e78b0e0f5840506fc8ca83f892a1da8c7a2248bea21b81be12c839e115a5323e083d647641bf06f957a11883a90a1cbea0238efa39b845d066cb0e16e401700589160a1807a04282fa6eb825e2d68d72066a0fe51ca44e280881a84d89d61e38212071a8be06d9142364a23d066c9166eb80563398842043840a0c1819a16c855614c8d1e0ea419b066852a183829a113430712c84ba17c829a0e742fb00582f70df80f5005cd3e355801614280560bd879e0e6801601581961428ce614a872e1838b0e3f4a4da409844e3c783fe43c8ab9) (ReplayFast.packedGroup 6 0x6d8996391442731f841a1bd86e61b688ce3dd92510fec1ee8d8439331f868e01c88b22a08ec6083841a2a9813a04b91ae0fe844a001839202786e6a4d82e63bc43ab10686f62d78f062488db50e4c41a1bd8db61a08c9214484c60e483a9106cc7e10686d623391ba1a3a46a06e8a4a25da7e236d441b31f86d601a441320888c5085c2160b3430b4b38309101ca5e22a419b34181990ffc6a21d041e7079860508ec23a1c5414705184150facc1e2dd436328a8361070ca3607040cb2e680c90b1c2c600142032a382010f3d28610f43cb2ed86790a0c07a0a043c72c6857d004c01e00443bf1e7876d0eec79e1dc43af20688c90e9c80a232439f20388c90e6c75e232439724088c90e3c91223243771fb88c90d3c7f2232434b1d488c90d1c7d623243432f288c9039c0e6232433f1d688c90cdc75623243331d888c90cbc7ea232430f28088c90c1c78e232430307386ca7fe42870a19acd0bfcbd639e83122a442fb33980dd0bdd16209242ef24988c90b9c91a23242cf2cf8055078df260788cf23419f290b0c5ce17242bb45d805616c83d60fa413f47389ba04f805a25188c623282ba0f48e2619e42bb2958a5263b98f21ec9425036c0da00142ab68b87b21f09a290a5de0677e87b668c403320488ca0a582aa00c9a4d0aac7b21f09a490a5c8120a588c90a8c7b21ef8f3d0a5de8269487b679d429322f87e21ec8f668ca9c950a3c872a06400302680024808e750a2c00608c88122329a2e0f687110a1dfbe1ef9f9d06fc1be001428321d828d098dfda6b787be7ea42577819fb60f8860d069c00606982561ed9d0a0f69df9095ce7e00141a751f8005060c0060608a3206987b60f89df9094c6b220c41b724388c9067c3a600941972208cde3dd8645046cfbe064818666940eb03a819205e9b3103ad9c20619a5902dcb8e2e48be1023c19205e9b3500dc09a9e940272be843e00d8a8603a808e2fea54628f894e2ff802602d811a2998a8224f81962be8af210f80362a180ea2fea54628f894e2ff802602d811a04c916a14f84c9065cae22be8af210f80364528a8603a808e2fea54628f894e2ff802602d8c520468a662a0a36a40c80de05ddb7a0619e91046caa62a886f103acaf202d802603aa49210f803608a81322fe8bfe1ff916a6c2833103ac0362be8ae22bc843e314914a2ff8a8603a8a82046a36a40c8f3e4f281926c9411b03a811a2b88afa2bc843e00d914a2a08c52058851e24c8175046c0ea2a0803617e40eb2bc802608f8292009862e13e408f018a546441403710f8bfa2b48ae21678bfe20e916a02d80262a18af22be8036152808e1c084be94e834213e408f02d8a86023403710f8bfa2ff8ad22b8859e20e916a2be802a00d801a1f48ef502dc21a1b480b603a8a8210440b708680b61b4843e1b38ad22b88afa2e2863e2f98af2110914a04c811a2a28a8208d94c232e865a31b93c62e393860e593d606781923d190364e58f2262fa4a24fb415f0649e91046cae22be8af22b48b8a0099ffa48640eb10f8bfa2ff8ae22b4859e20e8a6502dc43e2fe8a8e04e860208f40271b086de03a811a0098a8e04e8ef20dd402710f811a2a18afa2d7812a04c802202d84be0ae82aa00940b72be811a10f8b5e008813204a8bfa2ff8a862bc80b695189461c0a506441916a6c28bb299c85c214d40b7046843e2d7813203a8afa1b78bfe2a186da0578a3e13a80b605d97321478a061ee41770bb843e2fe8bfe3cf819263d98f2726916a1639bd9057c02a93988c28d08cba2328ba20359acd046c0ea10f8a862bc8afa2b8899a454817604688bd023cf52023411b3da81961c083cd03ac43e03a899a35488d903ac43e21f8afa1b78bfa2ff8a8622ea47e04a8132008811a45a86da03a84be05791062ec8a6617081b62a08bc662fa81d06de27e06d415f057893224b806a8a441b791f8afa22e80220958bfa2ff916a04c91062ec9b0a2998fde2a08cba10640eb2be843e22e802204c812a91f8a860aa81b603a411b2be843e22e811a1b78a86253894228f86da9518bc28dd85c28a0806a217411b0468251095cae2866411b10f86de2a1899a046817710f817612f411b10f887e4b8810a0468411094c2d210f8a862be88ba91f812a04c802203a81b6094a54689f42530b48ae2866900d06dcaf22be8bfa2ff82ba19591062539b0a45aa67206d85c614d40eb008813212f82ba009c5e62ec80ea009422f08b852673582fe67e424f037829d07dc43e0448bf20ef86d2117829d073c21a11441bf68b83e25589f95069dad21ed9fa1060c7c21ec9ab20f89a29032c81223299ba1f087b266d405306f8055013cbce687403379c87be7a0400707d8c1600c804e060952a24582622d58fae014884224688ca0018286a178251014c18200c8fae07d80763da81ce0a04007060804e00c952a001850a0c981f61448442069805609382620148b5609582d21da80ca1ef94a638287ad07dc04e00c81f61424263))) (q (q (ReplayFast.packedGroup 6 0x1438f8a145817e02d9ffa154417f17685f60e04157055817e004838e037417f1df842a004839a25081560e383922a788722d2801600d83760d3802a1058a8a023819a05f8656084a14505fc37e3d39db67a79a5e72b9d5a7ab936a714415701e828e250801600a80120cb834e0dd887224c8d5a354807a0a3808e05c8aa62668ce6105810a2a2820e05ba74e00b80b285c837e365914a37f86363c39d667cb9ce67758fee794401705584a205580120d3802a05f8376005819f125837d014c45e143401705f8876004834e0148932078815605f88760148932067801200d83a201e828e11383760d3850e1258015014c17e067801200d81560e8807a0a3844e0dd838e0e482ae12c80510abc4a6055419f0558402004837600a834e00d819e0df8ec1067c012067834e055849a079c0de023419f004834a05580360dd834e00a83a2067809a105850e0e8844e125837e005c4b2005419f11e849e12a837e06781e334e808d067c44e24c8cca12c852d066e1f25568d2a10f4157055817f00d84e23b0415f1649d31055c15600a843e2d2819e21d80120d39fd6023415700a803600483760d384ae0df8ebe00a80120cb834e10f877e0dd84ae0df825a00d815647440a721d893100dc0360b480120dd834e00a80de18e8721024c5de18d403702982d200483760d1834e0cb802a00d809a18e822d00dc2d20248d6a08b980e00d945a63e987e0c49815024c2d2024415316480e9029c0120dd834e00a900e3d282fd024c72237980366628c6a60f406f024853e7394037177a6f5004c01200a806e04e8b7205f80a600d812a0578ad61a58b522a2843e81c89422a79586101845e1b2862e198408717586f900dc17e004813a2dc806e00a807a04a815e2b38ad22b58ade1a5843e1f68b2e01e8cbe066a07200d8a8a250844e2a7823e25b81c644981524c5867e0419092021a181066ca5e0848e1905fc06e35a801235984fe00a9d5218e87223b0406f004813a24e401301b8b4a21c84de0ef89fe004406f01b8b52057c07a106406f01b80a701e813a0ee406f04e89fe83780821378ad601b80a62db81c6010894200a8cc628fa46a1e5815e01a8e420c0415f2a6894a175862d029cd6a91a406f2a08a9a00a887610f807a13783ba2b48ad62d4894227fa0de08aa46a029800e01b8eb29d38e4e0e88af638e8a723ab8afe3978c89029c02a21d807a0ee89fe1378b52837a46a08a8b1e04a912607189422b5a0722a083922db857205fa90a029815e9d48f1218e81e1029dd520298982161837905fc87601e88f60ee415f0e48af605781923d3856e0ac8541057c0d615d40ef027816d00fc54a00f8d0e33f8719021cdfa117402b3b782d20218b5a31c825e530813a51c84de10d840a107812a0578ce60d080ee1018d7e92d838e143830e096808e539817e00a850e64682467aa9e9e76d9a5e756a1724c98b0e2fb8b662e1902240990063b69016476a50a30e8442169867e05c912a113820e1f3417f0649ade68e9ad60669a1d023c08e26340ef05f8b5a021813a137815e03b825e04a8bbd05fcede2d6808604e84de057834204a841e05f800e0bb806e05a82ae05c417f3b78b5a021813a137815e0d0841e51c830e31c825e05fa4b609680b20e181e6117858737e862d079e1722a8845d05fc3420c3825e096830603883ad057c1e603781e60578392107843604e84f6160a1f205f458313e86bd05fc1e6057839210d813a161817e16084fa92d9fc505fcd063429fbe6dfa4b605f9ad5161c1e60e4841e04e84fa7a4a4b60239a5d160db8205f9add079c13a2d6808613784922d68ede021813a51c84de107815e0c3825e0d1a46a01a825a0798e96820415f2d6808604e84de0dd910e124839210780de13e815e00244fb23e8e810abc30603882ae13e457f082844d15dcc0a695456b0268391108c42254e93aa35680010a5c29631345672e2844d0aac2ee0e442970aa8295157c0de346454b00f860e33e872d0e7c8fe0e7453f15d90950a1c2863134537a4d839514cdb766db8cea6dc4227089805514ac06e0e44067019a935149c3a2113428b1b1844d06fc67e2bd418306081be09541a70a281a6313428723f8285147c68636f451b0e480f223f893a0a1450f13d8d6e0e4450726d89d60e944fb0eb8c4e0df830e51c44f31b5844d13acef232e44e729f8cb9132c4ce32944c3390845d12fcd7e0e444bb0d0839112dcd4603f44b319f8d31124ca8207b8ab1066cbee06644831b2844d11accda35c8391113c46a1138cde3488d1611a8c1a1848dde334868e06c884e06ea3e637b446b2138d2264a8865119c1ee0b98ab1115cdfa2a88cd5113c6e2306441320a8411111c1ea0e4442f2648391109cf52001441b04e84dd0eac5ea36685410e4d1ba31f841a1bd8ec60e488ce1b881b24948db63d889750e4c3923a48c7e2a08ec61098c9210b841a1bd8e361a380720ea812a112947a39191620718eb910bc41a1bd8e3607b8ab2) (ReplayFast.packedGroup 6 0xe44103315839103acd4e0e440bb351839102cc21a113406b339806902bcce632e40a718f86ed028c6d211340931b0844d022c6ce113402f9b18329007c02e007a93501dc0b2028813604b809221f8b1e01d808a0838b2e1b98d122558cba0418299022c0a604d812e024887e218887a02292fe48391d62bc87e62bba18a45a9a662ab408b21f80a63d4805602c81360248076110818e57882ba0f3852249d8fce2bd8b0e0b480ae2798c2ea508392022a9360a640b30298425028c0a610982e604d812e024887e2c7a936027844a029887e07a839211380a22bd40a704d809221f807608680ba04091ce02c8a9a07a82e6241a93602983921b38a9a03a8119029c87a024807626f80a63018666951411b046808503ac3921358aaa03a411b16884a60bc40b301d86d208680b221f8092046a39a1178125046c87e024845e08840a726f80a502cc0ba04d809221f8076390866602c89560a68d3a951a935041c09ea4d4103024887e218887a06387e62bb958502ec0761b380b903adeaa037cc2e2bd40bb001809b1a18af5024c076110809a1428392024825e0a98326488835621d887a21f80be037821a02e823e3c080ea3b38cba390a39903ac0062108af630ba6c62899faa4fe9d89037c00611380c71a08af502fc10207f40bb01d86ce2bd80920868a9a0a9a39a39082e601d809a21f8876488850a0d5839230b806a098409321f809201d809a0e4850201a86d211380a21b98af5028cc2e248409311c807701d85123568d6a11b8076144810e0a68d6635a8d5a0a9922200182620f8809202880ba1ef997229340bb6108a4d028d98e293409378081fa68e407702480a201d8093063811202440a313b8fda02880060b180ba21d84d60f483ee0e480be77f40bb21d80a20b18b7a02f80ba037895502fc29a1ef895635782b902ec0d60b940b332e8955028ca8e04b887e02480a229585a207c823d028c87e04b809247380b214380a20a682e603740a304d887e2c7a93602880aa02c80ba02f812e112809247388762a39d520d680c608f821a09f844e2628af62618a961a089b231b40c704b809207c812e0248f0208a887e14388622a389e62bd931207a8aaa0e48e861358c2e3269ea102fc396a15a93502ec136a36809e14d40b304b8092473887e4c682ba02c88b6a3640b321f812e4c68b1e04d844a02c81ea0b989060e48b9e135883603140b304b931a21f895634e8e9a32e40af01585560f583f5029c9ca8e640930c2818d009c1ee0094087424a935020d3ca14c406f346805335e8391009c55e0e4401725080ae85c8b7e37d914e380401300a80120d38376014802601b812a0058b1e10f807a2cb819e2f0401701484e2005806e04a8bc21a38102020832101bc02601480120dd834e00a806e021848e40340871218ba901bc02a00483760d3806e0b4811e0058a9a0d1832e02185d618d408700a80120d3837601b900e014848a0d189c2253894202f82822b78a3d01bc2d2005802600482ee0e48a9a0dd83460d3832e00a806e0bc809208b406f11f8051009c01200582e62d2805200a877e105842a91a80267f54053004832e0058a8289582ee014806a004801606d832e2a0a2561a382e6020820e04a8a9a0d188b20084053004801606d82ee0b983922bd80372bf8eae2288e39008ce8e3a5a74e2be8f89005c0363b08052004834a0cf89420dd83460d3832e00a8016010862e008806e13f82b2096406f24c8a9e0b089de3ba8df23708551005c012014834a0d3802a0dd838a13f89322a7a0520e0839a0cf89420d1832e0058a5e084822a44186563de80ba39282b62778d8a0af8e01005c012014834a0d3802a0dd838a13f89322a7a0520e0812a2a2839a25080160d1832e01b88ae02c8656299912605981d68428c9e17b937101bc012014834a0d3802a0dd838a13fa0520cb83462a2825a08f8e4a81a8f0e037806d014c052021813a371815600580120d388d600a873a3a08c6e2bd8a6e02980562148fba86f80ea25a858e74b40eb36e8af5029cc2a0e4838e35a81720418e5203a40870a08ad6371802a0218b3208d80b5021c016046814e145805200483760d1834e0cb802a029817222b8a9e0a0812a1008ad205980b202b83820218eee22c8439021c21a2c2820a3a88085029c11a0298016046814e145805200483460d3832e054807a0a0812a2b786ea1538e4a1154153005811a053821a00483460a084021148a5a84f8625053c11a05580120dd834e21d8932079839222d80de13d411b014801600d80120d3802a0e3828205c8b52054814e04641530538152041414f13f91d1014c02a0048376005815605382822b48ace0e3819a1f686d63388051066c03605384fe3b0417f1709ff9053c14e04e8931053c28208380122b7833205389c225382f5053c0120cc8ade00583460cb814e6ce812a3aa8f89053c02a004832e0d383460dd801605580de2d483320538ade08393a2344414f2b78ad622d814e)) (q (ReplayFast.packedGroup 6 0x80320a883661ce856a23f800a11e803e2258f6e06a896100fc026000826602f809900cc026000856a23f80260008472007c07628488867419df60f6874d000c026142800a01d838e043801e2458352000804e04d804600ca9361ec809e06287a900cc0260e3801e1428076043800a24583520ce80020128046013812e21080e206280322b0803d012c31e0638241011c04606385e100fc7a21de818e0f7805500cc07611686fe05b8166310401f009838e142807600080320d9835200780e2010813604b804a1f48b023088dc5007c076009838e000850a00c8352013801e00f404f156818e284403f2a3810e11188ea0b780b208b8e1100cc0260e38446043850a002807631381a60a581820c98156063804e6da8462325402701d8026002812e111803200f92ce0a680aa01480a211740ab00c802604b803e0a680b24b381d6040804202a8a8e0548126646886a08a403f00f803301d8026002844600c846a12f8e9a1174033009810e002807602a803214e802602a80ba0438446002807621080fe20e89f21f888be05480c61a080b20dfa125031c77603d85461c982d215840ab00984462b680ba009810e002807602a868624540ab009844624f80aa031802601d810e002850681d40ab031802611184d23b080e204b80e601284c632580aa05a808a28786e606540c701d802602a80c61118e1223a81866128026111807604b8a8e1d098460fb83d20b79b726c580b221a8315031c09e04da93502ac4c6009844602a813632581060a940bb00984460b840ab01d8a8e009810e20a8c4220882ba07c8152283402713580aa23f80760098252044800a11a832a464808a0379e8502ac0aa00983c201d800a00982ce13580aa09483ea23b9eaa02e882214740ab009803f01d800a0d58469009c4d600280760bb888621a803200f81ea60680c602a8ffa03683a600980a20ed40db01d84d6002888600f81aa0a388fe3d99e8e1649c99031c076135800a2218032018803e04482fe012a93600f8c0260681ea22182ee002807603183a600980a2438841204740c70028076253803e07a8c0222282ee271882205182f6047838a01b403f01d84d6002888600c806222282fe0bb803e236829220e89f222f87e22c580ba0c188220ed8e8a80180fa84940bb00280760ee82f900fc076135800a2218032018886a22282c20bf82ee0cb83322d3836204f88e600f835a08380c5025deb20918e527aa400b04e800a142836e0e58095002c00a02e809604e8076a5a84d60b78245002c0ea02e80da04e8a8e046800a23f8465002c3be135807622f9b26473817a002411b0be80b903ac0ba05380da04e83be0bf811a03a414f2a68aa202b411b01d89a626e8ac60f289460e740eb03680ba2cd813a07082fe0c08a8e02580760a08202084820e03a8dd21e588a503ac16a02780c600140db04e80ba025807604b8c5a0ca834208940bb02580762a380ea03680ba04e810e223882e578834d036c0ea01d80da046819a053813a0c88955036c0ea01d837a078842e04b833e47380da12e9525066c076046813a464895503ac0ea15a819a54a82da04e409704e8a8e09780961118076043827a02e888e20b95e207d427b57880fd097c09601d80ea066952a04e800214041e30e4842d025c13a07888fe23b807602583be097827a0898357129919109ec07609e90e20acc412147427b01d8c42147425f02588fe23b8076142827a0db8c421478005025c096316850a0d5836e09b409723f88ee01d888a0258c421198e11078c07604e84d607898f663c82b222f82520978b420b082ee0d642b304e82b20efcb360d142b304e807607895e20f941e301d850a0d581e20ef8559078c0760e3850a0db8f3e0d581e211d82b205e83fd0efc38e01d80a20e143bb07b83a501dc07604e40f30c180f10edcce6487402733980250e4c4b60e443b333989390e8cce62db413f339813d0e6cce624c439718f84250e3cce6144438b33984e90e1cce613943833399dc10dfc4c2113437b0ed83910ddcce614640030008391073c1ce113424f339824d065c63e06542df18f82dd070cce6070435b192844d0d3c63e2fc410f043839103fc0fe0e4434b18f8c650b6c63e0b641ab33981a90d1cce63fa434318f8f510cfc63e103400f00383910cccce6463432f339931d0cac63e4c8432318f92fd0c4cce62d7430b486844d0c0cce64bd42ff33987650bdc69211342f318fa83d0bbcce64b942e733985150b0cce64b542bf33987dd0aed2b60e442b73398ef10accce649b42af339a1450a9e3a60e4429b18f88590a3cce654e4283339925909fcce6a434263339a16508bc39232b844d08ad13a1134223339a6d1086cce69a6420b339a6b907fcce69a941fb339a6a107ce03e0e441eb18fa0ed079c63e40e41e30ec844d075cc4a0e4419f3ac8391066cd620e4418f3558391059cd3e0e4415734b8391054cd260e4414f32a8391049ccb20e4411f3398ccd046cd76) (ReplayFast.packedGroup 6 0x2802e020c2467ac859272b402f00b806f2d28012043806d00bc00a078801a0648ed26b9402b005800a00a843600b402b002807a107802a6eb9fee0258092048807f0068ed101ec0160028c1e039802e03a8096107800a0058c1e00b8c1e0208122039801200680de01e863a06382d23ed9d3901ec0de01380c5006e45296881fe0c34017002801630780e6037801a02580aa048801238c843e03e81ea149867e24d86fe03387a1006c36a0058186037800a006867e0228181006c2ea36e80d291a80b9005c00a0059fee0ba813e04e81462cd8c020064017002807a04f813a0518b36300801a19d864e6eb85521bfa0a2166816619c82d6005401b010867e15985c27fe85422e4801a0d7843101ec056164859674c807e710406b0048ab1005c17e15f400b0028b3a005836a9d18069005caea0028b3a04d8dc69d1952e71f8a8a01a81d60d7830e10fa3da04480162a6862e076817a82940170128dc60028b3a9d181d60c38a8a01a835e8f6813610f811207d83726998aea023825a0058aa62a784a205c400b18e800a82c89720108136371807a01280b20828ee607840b307c81fe20881ca3838366038829e096407b0028dc618b81c604d80724eb80261b8848206f8182015400b08481363718a8a002928606b807a02c823d002cdc604d8212012863a002820a0d981e22d4a1068d18202073400b07f801200241cf082840220f81cd084ca9a2a08dc6285894227f897e363a00600d8ab1046cb4604b8942059407b14283660e54037004807a07d40078918119000c0060008035008c002008420b0008582001420300084fa00141ff00083b200141fb00180020e841f70008ef507cc006000839907ac00600084c9078c28600141d70e08005072c0020dd8005070c0020c6800506bc24e00141ab0008e69069c95e001419f0008312001419b1888005063c002446418b8028005061c2e600141830008ba6001417b0af800505ac2b6001416700180020ab41578088005054c856001414f09f8005051c002098800504fc006000822104ec002086800504dc006000820904bc00207f800504ac00207e8005049d40a001411f3878005046e2aa001410f001800292941074148005040e1e600140ff904800503ec4da00140f7135800503bcc8200140eb3418005039cc2e00140df30a8005036c0023ad40d300092c9032c0023ab40c70008ea502fc0023a740bb0008e8102bc00239c40ab3428005026c8f200140933438005020cd02001407723e800501ae0ce001405323f8005013cb9e001404b0be8005011c002367403f321800500cc4ce001402701a8005007c002329400b0c39cdd001c0020028e820018da628e893e0b88a7600786468059076873802688984f1009c006369800a28ea01641ca1da0b8a2b2220401f00282e224f8a3a1b8992a2204007002800637389ee0b8a07e817907600786469f98a39007c00a0018dce0b889660a2800a24f40070028ada0b88a8a009801e03080d6034830e3b0897a12e800600483ae0c18259009c00a1878a39007c00a0b8801e06e802691489e228e893e36c85be191a3ee1b88881009c01e000896e07181ca2a289420028ada3a082e224f8aa6083802600a8c6204a83aa15c844a05280ee15b40270008c361a18dea015401f2a2800a209893d003c20e2a9912245a400b0038c8a27e801e009800e07b89fe002401f2a0801e2ac4027003852a38e401f000800e3ab800e14a8e3a00382aa009889e2bf801e29c8c8a376800e27d800a27f8c8a0358af629d8fa21ce9cde91481ba3698f1216f966e0248c75007c00e27d819e00740270098fca3e982aa1e0800e29c889a067a46a31b40273f28fa640482aa1e0800e27d80d6226a7f231b873a27fa4523698c8a3c4a37d007e46a002c0023ab8c6e29b873e09da3fa25640071a18005000c13a009800215a803200282c20bf850a00780e203983520d988a61f481c606ba672506400b009850a007835200c800215a800a01d8c4600f8a1211e8f420b2403f00c80263118076142801e0d4800215a800a08588ee0b7803e14080a202b403f0098032000807611d82b1007c032009800215a800a01d8c4e0cd803e007847a0d18c460be82ca08e8e6633d9fd9007c03e00c80760028c4e1ce801e221826d00fc07600c800a5158c4d00cc026000856a142800a01d88fe00c835200f847611e8422020403f009850a00c8352002807600f9456060403f01d8002009850a00c83524f2803e221848a032403f009850a00c8352001800215a88fe002807600f8256221888a0a1838a1b9804500fc02614280320d4800215a88fe002807611d93ca6db4033009800215a88fe002807600c9976183997a08c9d120fc9fbe7ed8386051888a07a82f500cc026000856a23f807600f8a12222855a0e286e600c80470008af61a080a100cc07600080320a8802615a88fe00f8a1214283661ce800a3db8076009800215a82c2855896100fc0261428076))))) (q (q (ReplayFast.packedGroup 5 0x1208c76005804e02689fa1848dde062811e06e80f60c2400b002800f000868e1b881ba007800e01081b1003c0160038da237280de069400f00580d60498dd61848dde062400b0608af632281be002860a04d8055000c0060038a72008800202880160088a76003800629c8c8a00089fa1b7a64a31d40232bd800f0048a822a6820e1a38072009802a8d88e8e00ba07600389c22758116008402f004802600aa3623a68e961b984f21b88a9a00ea8da04281b205ba1720bc802e64798361cc8192190990a079805900bc012009868e1b984f21b881ba00b8e2e00c803e3888e621e68e5900cc0160378c8e8ce8ca100bcdbe00f8cb500ac68e1b9807227f8029009ca8205a802607e83f9004c012005400739b80060128006014802e0228e6e2a0816a08389b62aa8032092402f001805200d80460078162035a07626d816281d81de27689d6270821e007868e01c8a822a9802e017814a28f93a2044819e12382c5017c26a099857a0709a6a015864268d40470148e6e00d86da01780460d2405f3dd8e2100dc05239b80a68c9802600cc01639b80062a0816a014810a00d814e1a3a36291a81ee07e80d605680666b89aba03b873e328400700580520b880060a286da0668c95001ce6e01480060658089001c2e2005864632580324d080ee00140530058e6e3228026014801300482e1014c0162a0a46a8958af631b815607b40470548015007c1b612440170058045006c02691a401702e8a8200580da032816a235801a0a286da8c9801e050810a00c810200d90be3bf9062068810603080d62e681ee06d80f205b401b02e8016032868e06e80da02f81d24d090ba3c281aa00681ee012c0268d8401b27da3d5005c0ba03280c61b8801618480bd005c0c602b868e06c86e206e80d290a80bd004c00a01280de28e8076004861e7ce401328e861e067893e0838aa60129f2200480162a2811a006401728e804a373812e36b9f3d002c016002804900bc062021402b70b8205002c02e002819e0398029002c9fe002a5a22a0806900bc01618b80261b88c6e2598481005c07a005819e00ac686015401701e800a00a801604a802d005c02a01e800a005802f015815e7fb4017002801600a806e00b9fb21e88592743402f002801600a806e020802e7499d3a024807e747402f002801600a806e00b808203e813a0f1805e09c8f263e580521d2895202d82362cc8551014c13201480b6a4da282027801a05d402f005802a) (ReplayFast.packedGroup 1 0x120058002001800a29c8a6a1a381ba007804e03580fe0068e05002c002007800e0028c8a0608a82)) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z522:=zu 10 0 [11,26,42] (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2246:=zu 43 0 [42,41,11] (by decide)
  have Z2251:=zu 43 0 [42,35,11] (by decide)
  have Z2252:=zu 43 0 [42,59,11] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3658:=zb 35 4 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  intro h8 h12 h16 h26 h64 h70 h76 h78 h90 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u15 := (R u16 (R u12 (R u8 (zu 15 0 [14,11,7] (by decide)) 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 (zu 15 0 [11,7,31] (by decide)) 8) 12) 16)
  have u48 := (R u16 (R u12 (R u8 (zu 15 0 [11,7,47] (by decide)) 8) 12) 16)
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31299 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 44 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u70 Z1124 70),(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1882,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z1882,Z1882⟩,⟨bk113.2.2.1.1.1,(zp false [9,27,29] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zp true [21,55] [32] 0 1 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1242,(zp true [22,28,62] [] 0 0 (by decide)),Z1242,Z1242⟩,⟨Z2076,(zp false [23,53] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2852,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R (zp true [14,21,47] [] 0 0 (by decide)) u15 15) u48 48),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u26 (R u12 Z1416 12) 26),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,17,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3047 u124 124),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z1001,(R (R (zp true [14,41,59] [] 0 0 (by decide)) u15 15) u124 124),Z1001,Z1001⟩,⟨(R u95 Z1652 95),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u126 126),(R u95 Z1652 95),(R u95 Z1652 95)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3432,(zp false [27,29,51] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 53 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1148,(zp true [21,28,55] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1943,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z1943,Z1943⟩,⟨Z2759,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),Z2759,Z2759⟩⟩,⟨⟨Z300,(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),Z300,Z300⟩,⟨(R Z1304 u90 90),(R (zp true [22,37,47] [] 0 0 (by decide)) u48 48),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [29,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2876,(zp false [18,20,29] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R u95 Z764 95),(R (zp true [14,26,37] [] 0 0 (by decide)) u15 15),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1471,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1471,Z1471⟩,⟨bk109.2.1.1.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [23,27,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1023,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1023,Z1023⟩,⟨Z1748,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1748,Z1748⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,27,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3519,(zp false [29,33,39] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 59 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1180,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1180,Z1180⟩,⟨(R u70 Z1987 70),(zp false [17,23] [46] 0 1 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2796,(zp false [17,20,57] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨(R u8 Z360 8),(R (zp true [37,59] [16] 1 0 (by decide)) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1321 26),(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2204,(zp false [51,53] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z2893,(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z931 u90 90),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u15 15) u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1528,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1528,Z1528⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,27,51] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3237 u31 31),(zp false [23,39,51] [] 0 0 (by decide)),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z1039,(R (zp true [19,31,55] [] 0 0 (by decide)) u32 32),Z1039,Z1039⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [37,47,55] [] 0 0 (by decide)) u48 48),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.1,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3613,(zp false [29,53,57] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,(zb 62 4 (by decide)),Z141,Z141⟩,⟨Z1201,(zp true [22,26,28] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2043,(zp false [20,29] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2827,(zp false [17,24,54] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (zp true [14,19,35] [] 0 0 (by decide)) u15 15),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u95 Z1387 95),(R (zp true [26,31,55] [] 0 0 (by decide)) u32 32),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨bk107.1.2.2.1.1,(zp false [3,6,57] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [20,24,53] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z984,(R (zp true [14,35,62] [] 0 0 (by decide)) u15 15),Z984,Z984⟩,⟨(R u95 Z1609 95),(R (zp true [31,37,38] [] 0 0 (by decide)) u32 32),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R (R Z3311 u124 124) u126 126),(zp false [24,27,57] [] 0 0 (by decide)),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z1093,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1093,Z1093⟩,⟨Z1856,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z1856,Z1856⟩,⟨Z2667,(zp false [9,20,53] [] 0 0 (by decide)),Z2667,Z2667⟩,⟨Z3677,(zp false [39,53,54] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 48 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u70 Z1129 70),(zp true [21,26,37] [] 0 0 (by decide)),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1886,(zp false [3,20] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (zp true [26,31] [16] 1 0 (by decide)) u32 32),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R Z1251 u72 72),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u48 48),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2081,(zp false [23,57] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨(R Z2861 u64 64),(zp false [17,39,51] [] 0 0 (by decide)),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [14,21,62] [] 0 0 (by decide)) u15 15),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u12 Z1423 12),(R (zp true [26,47,62] [] 0 0 (by decide)) u48 48),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨bk45.1.2.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3074 u64 64),(zp false [20,51,53] [] 0 0 (by decide)),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1005,(R (R (R (zp true [14,47,59] [] 0 0 (by decide)) u15 15) u48 48) u124 124),Z1005,Z1005⟩,⟨(R u95 Z1658 95),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u48 48) u126 126),(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨bk49.1.2.2.1.1,(zp false [6,20,29] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3437,(R (zp false [27,29,63] [] 0 0 (by decide)) u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 54 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1154,(R (zp true [21,31,35] [] 0 0 (by decide)) u32 32),Z1154,Z1154⟩,⟨(R Z1966 u6 6),(zp false [9,17] [46] 0 1 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2770,(zp false [17,18,27] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z342,(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u48 48),Z342,Z342⟩,⟨(R u26 Z1309 26),(zp true [22,38,41] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2155,(zp false [29,53] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2880,(zp false [18,23,51] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [14,26,55] [] 0 0 (by decide)) u15 15),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u95 Z1496 95),(zp true [28,37,41] [] 0 0 (by decide)),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨bk109.1.2.2.1.1,(zp false [3,23,51] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3176,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),Z3176,Z3176⟩⟩,⟨⟨Z1027,(zp true [19,22,37] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1768,(R (zp true [35,47,55] [] 0 0 (by decide)) u48 48),Z1768,Z1768⟩,⟨bk113.2.1.1.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3531,(zp false [29,33,57] [] 0 0 (by decide)),Z3531,Z3531⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1184,(zp true [21,38,62] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1996,(zp false [17,51] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2809,(zp false [17,23,29] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u26 Z1325 26),(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk43.1.2.2.2.1.1,(zp false [53,54] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,23,24] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z936,(R (R (zp true [14,31,38] [] 0 0 (by decide)) u15 15) u32 32),Z936,Z936⟩,⟨(R u78 Z1559 78),(zp true [28,55,62] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,29,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3242,(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),Z3242,Z3242⟩⟩,⟨⟨Z1044,(zp true [19,35,37] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3635,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R (zp true [14,31] [32] 0 1 (by decide)) u15 15) u32 32),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u8 Z1213 8),(R (zp true [22,26,47] [] 0 0 (by decide)) u48 48),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2048,(zp false [20,51] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2835,(zp false [17,27,39] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u15 15) u48 48),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u95 Z1391 95),(zp true [26,35,41] [] 0 0 (by decide)),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,9,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [20,27,57] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z989,(R (zp true [14,37,55] [] 0 0 (by decide)) u15 15),Z989,Z989⟩,⟨(R u95 Z1613 95),(R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u124 124),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R Z3315 u124 124),(zp false [24,29,54] [] 0 0 (by decide)),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z1097,(R (zp true [19,47,62] [] 0 0 (by decide)) u48 48),Z1097,Z1097⟩,⟨Z1863,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z1863,Z1863⟩,⟨(R Z2676 u124 124),(zp false [9,23,27] [] 0 0 (by decide)),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3686,(zp false [51,53,54] [] 0 0 (by decide)),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 51 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1134,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1134,Z1134⟩,⟨Z1890,(zp false [3,29] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2742,(zp false [9,29,54] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [28,31] [32] 0 1 (by decide)) u32 32),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u26 Z1258 26),(R (zp true [22,31,62] [] 0 0 (by decide)) u32 32),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2089,(zp false [24,57] [46] 0 0 (by decide)),Z2089,Z2089⟩,⟨Z2867,(zp false [17,51,53] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u15 15) u48 48),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u12 Z1433 12),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3078 u64 64),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1009,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u15 15) u126 126),Z1009,Z1009⟩,⟨Z1669,(R (zp true [31,55,62] [] 0 0 (by decide)) u32 32),Z1669,Z1669⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,23,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3491,(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 55 3 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1161,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1161,Z1161⟩,⟨(R u70 Z1973 70),(zp false [9,27] [46] 0 1 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2779,(zp false [17,20,23] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z346,(R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u124 124),Z346,Z346⟩,⟨(R u26 Z1313 26),(zp true [22,41,55] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2178,(R (zp false [29,63] [46] 0 0 (by decide)) u64 64),Z2178,Z2178⟩,⟨Z2884,(zp false [18,27,51] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u15 15) u32 32),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u95 Z1506 95),(zp true [28,37,62] [] 0 0 (by decide)),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨bk109.2.1.2.1.1,(zp false [3,24,29] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3182 u64 64),(zp false [23,29,53] [] 0 0 (by decide)),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1031,(R (zp true [19,26,47] [] 0 0 (by decide)) u48 48),Z1031,Z1031⟩,⟨Z1773,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1773,Z1773⟩,⟨bk49.2.1.2.1.2.1,(zp false [6,29,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3569,(zp false [29,39,54] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 61 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u95 Z1188 95),(zp true [21,41,62] [] 0 0 (by decide)),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2020,(zp false [17,57] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨Z2815,(zp false [17,23,53] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (zp true [47,55] [32] 0 1 (by decide)) u48 48),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R u26 Z1333 26),(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2225 43),(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2942,(zp false [20,23,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z959,(R (R (R (zp true [14,31,59] [] 0 0 (by decide)) u15 15) u32 32) u124 124),Z959,Z959⟩,⟨(R u95 Z1601 95),(R (zp true [31,35,37] [] 0 0 (by decide)) u32 32),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,29,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u95 Z3250 95),(zp false [23,53,54] [] 0 0 (by decide)),(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩,⟨⟨Z1070,(zp true [19,35,55] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1840,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1840,Z1840⟩,⟨Z2646,(zp false [9,17,53] [] 0 0 (by decide)),Z2646,Z2646⟩,⟨Z3653,(zp false [33,51,53] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z177,(R (R (zp true [14,47] [32] 0 1 (by decide)) u15 15) u48 48),Z177,Z177⟩,⟨Z1228,(zp true [22,28,35] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨(R u8 Z2053 8),(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2839,(zp false [17,27,57] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [14,19,62] [] 0 0 (by decide)) u15 15),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1395,(R (zp true [26,37,47] [] 0 0 (by decide)) u48 48),Z1395,Z1395⟩,⟨Z2242,(zp false [3,17,23] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨bk43.2.2.1.2.2.2,(zp false [20,29,51] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z993,(R (zp true [14,38,41] [] 0 0 (by decide)) u15 15),Z993,Z993⟩,⟨(R u95 Z1617 95),(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u48 48),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3321,(zp false [24,39,57] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨Z1104,(zp true [21,22,26] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1870,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z1870,Z1870⟩,⟨(R Z2680 u124 124),(zp false [9,23,57] [] 0 0 (by decide)),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3712,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 51 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1139,(zp true [21,28,37] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨bk109.1.1.2.1.2,(zp false [3,53] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2750,(zp false [9,39,57] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (zp true [31,35] [16] 0 0 (by decide)) u32 32),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1293,(zp true [22,35,55] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R Z2099 u72 72),(zp false [29,33] [40] 1 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2871,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (zp true [14,22,62] [] 0 0 (by decide)) u15 15),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R (zp true [28,31,37] [] 0 0 (by decide)) u32 32),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨bk109.1.2.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk45.2.2.2.2.2.2,(zp false [23,24,53] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z1019,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u15 15) u126 126),Z1019,Z1019⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [35,37,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,23,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3500,(zp false [27,53,54] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 59 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R u95 Z1176 95),(R (zp true [21,31,62] [] 0 0 (by decide)) u32 32),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z1981,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z1981,Z1981⟩,⟨(R Z2785 u126 126),(zp false [17,20,39] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z350 u72 72),(R (zp true [31,62] [32] 0 1 (by decide)) u32 32),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u26 Z1317 26),(R (zp true [22,47,55] [] 0 0 (by decide)) u48 48),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2197,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),Z2197,Z2197⟩,⟨Z2889,(zp false [18,29,51] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨Z906,(R (zp true [14,28,41] [] 0 0 (by decide)) u15 15),Z906,Z906⟩,⟨Z1517,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),Z1517,Z1517⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,24,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R Z3232 u64 64),(zp false [23,33,39] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1035,(zp true [19,28,62] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1779,(zp true [37,38,55] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.2.1.1.1.1,(zp false [6,39,53] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3575,(zp false [29,51,54] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 6 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u95 Z1192 95),(zp true [21,55,62] [] 0 0 (by decide)),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2029,(zp false [20,23] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨Z2820,(zp false [17,24,27] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [47,62] [32] 0 1 (by decide)) u48 48),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1369,(R (zp true [26,31,37] [] 0 0 (by decide)) u32 32),Z1369,Z1369⟩,⟨bk107.2.1.1.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u26 Z2959 26),(zp false [20,23,57] [] 0 0 (by decide)),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z970,(R (zp true [14,35,41] [] 0 0 (by decide)) u15 15),Z970,Z970⟩,⟨(R u95 Z1605 95),(R (zp true [31,35,55] [] 0 0 (by decide)) u32 32),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R Z2483 u80 80),(zp false [3,33,53] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3298,(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),Z3298,Z3298⟩⟩,⟨⟨Z1083,(R (zp true [19,37,47] [] 0 0 (by decide)) u48 48),Z1083,Z1083⟩,⟨Z1849,(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),Z1849,Z1849⟩,⟨Z2651,(zp false [9,20,23] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3671,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (zp true [14,62] [32] 0 1 (by decide)) u15 15),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1234,(R (zp true [22,28,47] [] 0 0 (by decide)) u48 48),Z1234,Z1234⟩,⟨Z2061,(zp false [23,39] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨Z2844,(zp false [17,29,51] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (zp true [14,21,35] [] 0 0 (by decide)) u15 15),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u95 Z1403 95),(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z997,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u15 15) u126 126),Z997,Z997⟩,⟨(R u95 Z1621 95),(R (zp true [31,38,62] [] 0 0 (by decide)) u32 32),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨bk113.1.2.1.1.1,(zp false [6,17,23] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3335,(zp false [24,53,57] [] 0 0 (by decide)),Z3335,Z3335⟩⟩,⟨⟨Z1113,(zp true [21,22,41] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1876,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u124 124),Z1876,Z1876⟩,⟨bk49.2.2.1.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3718,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 44 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1126,(zp true [21,22,62] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1883,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),Z1883,Z1883⟩,⟨bk113.2.2.2.1.1,(zp false [9,27,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [22,31] [16] 1 0 (by decide)) u32 32),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1245,(R (zp true [22,31,37] [] 0 0 (by decide)) u32 32),Z1245,Z1245⟩,⟨Z2077,(zp false [23,53] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨Z2853,(zp false [17,33,39] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R u12 Z589 12),(R (zp true [14,21,55] [] 0 0 (by decide)) u15 15),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u26 Z1417 26),(zp true [26,41,62] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3061,(zp false [20,39,51] [] 0 0 (by decide)),Z3061,Z3061⟩⟩,⟨⟨Z1002,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u15 15) u126 126),Z1002,Z1002⟩,⟨(R u95 Z1653 95),(R (zp true [31,41,62] [] 0 0 (by decide)) u32 32),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u113 Z2521 113),(zp false [6,18,29] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3433,(zp false [27,29,53] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 54 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1149,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1149,Z1149⟩,⟨Z1955,(zp false [6,39] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨Z2760,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Z2760,Z2760⟩⟩,⟨⟨(R u8 Z310 8),(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1305 u90 90),(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [29,53] [40] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2877,(zp false [18,20,53] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u95 Z767 95),(R (zp true [14,26,38] [] 0 0 (by decide)) u15 15),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R Z1489 u31 31),(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u126 126),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,23,29] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [23,27,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1024,(zp true [19,21,62] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1754,(zp true [35,38,55] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.2.2.2.1,(zp false [6,27,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3521,(zp false [29,33,51] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 59 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1181,(zp true [21,37,62] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨(R u70 Z1988 70),(zp false [17,27] [46] 0 1 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2797,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u26 Z1322 26),(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2206,(zp false [51,54] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨bk49.2.2.2.1.1,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z932,(R (zp true [14,28,62] [] 0 0 (by decide)) u15 15),Z932,Z932⟩,⟨(R u26 Z1537 26),(R (zp true [28,47,62] [] 0 0 (by decide)) u48 48),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨bk109.2.1.2.2.1,(zp false [3,27,53] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3238,(zp false [23,39,53] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨Z1040,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1040,Z1040⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [6,57,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3620,(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(zb 62 5 (by decide)),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u8 Z1204 8),(zp true [22,26,37] [] 0 0 (by decide)),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2044,(zp false [20,29] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2830,(zp false [17,24,57] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [14,19,37] [] 0 0 (by decide)) u15 15),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1388,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1388,Z1388⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [20,24,57] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z985,(R (zp true [14,37,38] [] 0 0 (by decide)) u15 15),Z985,Z985⟩,⟨(R u95 Z1610 95),(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R (R Z3312 u124 124) u126 126),(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z1094,(zp true [19,41,55] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1858,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u124 124),Z1858,Z1858⟩,⟨Z2670,(zp false [9,20,57] [] 0 0 (by decide)),Z2670,Z2670⟩,⟨Z3680,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 48 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u70 Z1131 70),(zp true [21,26,38] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1887,(zp false [3,23] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,29,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R Z1252 u72 72),(R (zp true [22,31,55] [] 0 0 (by decide)) u32 32),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2083,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Z2083,Z2083⟩,⟨(R Z2864 u64 64),(zp false [17,39,53] [] 0 0 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u15 15) u32 32),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨bk45.2.1.1.1.1,(zp false [3,18,39] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3075 u64 64),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1006,(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u15 15) u48 48) u126 126),Z1006,Z1006⟩,⟨(R u95 Z1660 95),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u48 48),(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,20,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3439,(zp false [27,33,53] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 55 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1155,(R (zp true [21,31,37] [] 0 0 (by decide)) u32 32),Z1155,Z1155⟩,⟨(R Z1967 u6 6),(zp false [9,20] [40] 1 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2772,(zp false [17,18,29] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z343,(R (zp true [31,55] [16] 1 0 (by decide)) u32 32),Z343,Z343⟩,⟨(R u26 Z1310 26),(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2175,(zp false [29,54] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2881,(zp false [18,23,53] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [14,26,59] [] 0 0 (by decide)) u15 15) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1497,(R (zp true [28,37,47] [] 0 0 (by decide)) u48 48),Z1497,Z1497⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3179 u64 64),(zp false [23,29,33] [] 0 0 (by decide)),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1028,(zp true [19,22,38] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1769,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),Z1769,Z1769⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3545,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 61 0 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R u95 Z1185 95),(R (zp true [21,41,47] [] 0 0 (by decide)) u48 48),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2006,(zp false [17,51] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2810,(zp false [17,23,33] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u26 Z1326 26),(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨bk43.1.2.1.2.2.2,(zp false [53,57] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk113.2.2.2.2.2.1,(zp false [20,23,27] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z941,(R (R (zp true [14,31,41] [] 0 0 (by decide)) u15 15) u32 32),Z941,Z941⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,29,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u95 Z3244 95),(zp false [23,51,53] [] 0 0 (by decide)),(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩,⟨⟨Z1064,(zp true [19,35,38] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨bk107.1.1.2.2.2.1,(zp true [37,55,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2626,(zp false [9,17,27] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3639,(zp false [33,39,53] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (zp true [14,35] [32] 0 1 (by decide)) u15 15),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u8 Z1217 8),(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2049,(zp false [20,53] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z2836,(zp false [17,27,51] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [14,19,55] [] 0 0 (by decide)) u15 15),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u95 Z1392 95),(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),(R u95 Z1392 95),(R u95 Z1392 95)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,9,63] [] 0 0 (by decide)) u64 64),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2999,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z990,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u15 15) u124 124),Z990,Z990⟩,⟨(R u95 Z1614 95),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u126 126),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R (R Z3316 u124 124) u126 126),(zp false [24,29,57] [] 0 0 (by decide)),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z1099,(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),Z1099,Z1099⟩,⟨Z1864,(zp true [41,55,62] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨Z2677,(zp false [9,23,29] [] 0 0 (by decide)),Z2677,Z2677⟩,⟨Z3707,(zp false [51,53,57] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 51 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u70 Z1135 70),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨bk45.1.1.2.2.1,(zp false [3,29] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2746,(zp false [9,29,57] [] 0 0 (by decide)),Z2746,Z2746⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [28,38] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u26 Z1261 26),(zp true [22,35,37] [] 0 0 (by decide)),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2092,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z2092,Z2092⟩,⟨Z2868,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),Z2868,Z2868⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [14,22,55] [] 0 0 (by decide)) u15 15),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1444,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1444,Z1444⟩,⟨(R u45 Z2312 45),(zp false [3,20,29] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Z3105,Z3105⟩⟩,⟨⟨Z1016,(R (zp true [14,55,62] [] 0 0 (by decide)) u15 15),Z1016,Z1016⟩,⟨(R Z1677 u80 80),(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u32 32) u124 124) u126 126),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,23,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3495,(zp false [27,51,53] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 9 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1164,(R (zp true [21,31,55] [] 0 0 (by decide)) u32 32),Z1164,Z1164⟩,⟨(R u70 Z1976 70),(zp false [9,53] [40] 1 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2781 u126 126),(zp false [17,20,24] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u126 126),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u26 Z1314 26),(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2179,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z2179,Z2179⟩,⟨Z2885,(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [14,28,35] [] 0 0 (by decide)) u15 15),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u95 Z1507 95),(zp true [28,38,62] [] 0 0 (by decide)),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2328 109),(zp false [3,24,39] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,(zp false [23,29,54] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨Z1032,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1032,Z1032⟩,⟨Z1774,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1774,Z1774⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3570,(zp false [29,39,57] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 61 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u95 Z1189 95),(R (zp true [21,47,55] [] 0 0 (by decide)) u48 48),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2021,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z2021,Z2021⟩,⟨Z2816,(zp false [17,23,54] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z406,(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u124 124),Z406,Z406⟩,⟨Z1360,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1360,Z1360⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,6,17] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2946,(zp false [20,23,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z960,(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u15 15) u32 32) u126 126),Z960,Z960⟩,⟨(R u95 Z1602 95),(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,29,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u95 Z3252 95),(zp false [23,53,57] [] 0 0 (by decide)),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨Z1072,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1072,Z1072⟩,⟨Z1841,(zp true [38,41,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨Z2647,(zp false [9,17,57] [] 0 0 (by decide)),Z2647,Z2647⟩,⟨Z3654,(zp false [33,51,57] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z183,(R (zp true [14,55] [32] 0 1 (by decide)) u15 15),Z183,Z183⟩,⟨Z1229,(zp true [22,28,37] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2055,(zp false [23,29] [40] 1 0 (by decide)),Z2055,Z2055⟩,⟨Z2840,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),Z2840,Z2840⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [14,21,22] [] 0 0 (by decide)) u15 15),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u95 Z1397 95),(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,17,24] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z994,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u15 15) u48 48),Z994,Z994⟩,⟨(R u95 Z1618 95),(R (zp true [31,38,55] [] 0 0 (by decide)) u32 32),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3322,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),Z3322,Z3322⟩⟩,⟨⟨Z1106,(zp true [21,22,35] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1873,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u126 126),Z1873,Z1873⟩,⟨Z2681,(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩,⟨Z3713,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 53 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u70 Z1140 70),(zp true [21,28,38] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,54] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2754,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (zp true [31,35] [32] 0 0 (by decide)) u32 32),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1296,(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),Z1296,Z1296⟩,⟨(R Z2100 u72 72),(zp false [29,39] [40] 1 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2873,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (zp true [14,26,28] [] 0 0 (by decide)) u15 15),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (zp true [28,31,41] [] 0 0 (by decide)) u32 32),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨bk109.2.1.1.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [23,24,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z1020,(zp true [19,21,26] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [35,37,47] [] 0 0 (by decide)) u48 48),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.1.1,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3501,(zp false [27,53,57] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 59 1 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1177,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1177,Z1177⟩,⟨(R u70 Z1982 70),(zp false [17,20] [40] 1 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2786 u126 126),(zp false [17,20,51] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [35,47] [32] 0 1 (by decide)) u48 48),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u26 Z1318 26),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u124 124),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2201,(zp false [39,51] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z2890,(zp false [18,29,53] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨Z922,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u15 15) u48 48),Z922,Z922⟩,⟨Z1519,(zp true [28,41,62] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,27,29] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R (R Z3234 u31 31) u64 64),(zp false [23,33,51] [] 0 0 (by decide)),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z1036,(R (zp true [19,31,35] [] 0 0 (by decide)) u32 32),Z1036,Z1036⟩,⟨Z1780,(zp true [37,38,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,39,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3579,(zp false [29,51,57] [] 0 0 (by decide)),Z3579,Z3579⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 62 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1193,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1193,Z1193⟩,⟨Z2032,(zp false [20,23] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨Z2821,(zp false [17,24,29] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z455,(R (zp true [14,19,21] [] 0 0 (by decide)) u15 15),Z455,Z455⟩,⟨Z1374,(R (zp true [26,31,38] [] 0 0 (by decide)) u32 32),Z1374,Z1374⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,6,33] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u26 Z2962 26),(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z972,(R (zp true [14,35,55] [] 0 0 (by decide)) u15 15),Z972,Z972⟩,⟨(R u95 Z1606 95),(R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u124 124),(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨(R Z2484 u80 80),(zp false [3,33,57] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3299,(zp false [24,27,29] [] 0 0 (by decide)),Z3299,Z3299⟩⟩,⟨⟨Z1089,(zp true [19,37,55] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1850,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),Z1850,Z1850⟩,⟨Z2652,(zp false [9,20,24] [] 0 0 (by decide)),Z2652,Z2652⟩,⟨Z3672,(zp false [39,51,53] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (zp true [19,31] [16] 1 0 (by decide)) u32 32),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1236,(zp true [22,28,55] [] 0 0 (by decide)),Z1236,Z1236⟩,⟨(R u8 Z2062 8),(zp false [23,39] [46] 0 1 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2846,(zp false [17,29,53] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (zp true [14,21,37] [] 0 0 (by decide)) u15 15),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u95 Z1404 95),(zp true [26,38,62] [] 0 0 (by decide)),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u43 (R u12 Z2251 12) 43),(zp false [3,17,39] [] 0 0 (by decide)),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨bk107.2.2.2.2.2.2,(zp false [20,33,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z998,(R (zp true [14,38,62] [] 0 0 (by decide)) u15 15),Z998,Z998⟩,⟨(R u95 Z1622 95),(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u48 48),(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3337,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z1119 u6 6),(R (zp true [21,22,47] [] 0 0 (by decide)) u48 48),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1879,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u126 126),Z1879,Z1879⟩,⟨bk113.2.2.1.2.1,(zp false [9,24,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 42 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(m.conC 4 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u70 Z1127 70),(R (zp true [21,26,31] [] 0 0 (by decide)) u32 32),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1884,(zp false [3,17] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,27,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (zp true [22,31] [32] 0 1 (by decide)) u32 32),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R Z1248 u72 72),(R (zp true [22,31,38] [] 0 0 (by decide)) u32 32),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2078,(zp false [23,54] [40] 1 0 (by decide)),Z2078,Z2078⟩,⟨Z2856,(zp false [17,33,51] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u15 15) u124 124),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨(R u12 Z1421 12),(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R Z2294 u76 76) u124 124),(zp false [3,18,23] [] 0 0 (by decide)),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3067,(zp false [20,39,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z1003,(R (zp true [14,41,62] [] 0 0 (by decide)) u15 15),Z1003,Z1003⟩,⟨(R u95 Z1655 95),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u48 48),(R u95 Z1655 95),(R u95 Z1655 95)⟩,⟨Z2522,(zp false [6,18,54] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3434,(zp false [27,29,54] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 54 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1151,Z1151⟩,⟨Z1964,(zp false [6,39] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨Z2763,(zp false [17,18,20] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z340,(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),Z340,Z340⟩,⟨Z1306,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),Z1306,Z1306⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [29,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2878,(zp false [18,23,27] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [14,26,41] [] 0 0 (by decide)) u15 15),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u95 Z1493 95),(R (zp true [28,31,62] [] 0 0 (by decide)) u32 32),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨bk109.2.1.1.1.2,(zp false [3,23,33] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨bk109.2.2.1.2.1,(zp false [23,27,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1025,(R (zp true [19,22,31] [] 0 0 (by decide)) u32 32),Z1025,Z1025⟩,⟨Z1755,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z1755,Z1755⟩,⟨bk113.1.2.2.2.1,(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3525,(zp false [29,33,53] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,(zb 59 5 (by decide)),Z88,Z88⟩,⟨(R u95 Z1182 95),(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨(R u70 Z1989 70),(zp false [17,29] [40] 1 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2807,(zp false [17,23,24] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zp true [38,41] [32] 0 1 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u26 Z1323 26),(zp true [22,55,62] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z933 u90 90),(R (R (zp true [14,31,35] [] 0 0 (by decide)) u15 15) u32 32),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u78 Z1548 78),(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,27,57] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3239,(zp false [23,39,54] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨Z1041,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1041,Z1041⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [37,47,62] [] 0 0 (by decide)) u48 48),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,17,20] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3632,(zp false [29,54,57] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (zp true [14,28] [32] 0 1 (by decide)) u15 15),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u8 Z1207 8),(zp true [22,26,38] [] 0 0 (by decide)),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2046,(zp false [20,33] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2833,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),Z2833,Z2833⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [14,19,38] [] 0 0 (by decide)) u15 15),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1389,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1389,Z1389⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,9,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [20,27,29] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z986,(R (zp true [14,37,41] [] 0 0 (by decide)) u15 15),Z986,Z986⟩,⟨(R u95 Z1611 95),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u48 48),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u49 Z2505 49),(zp false [3,39,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3313 u124 124) u126 126),(zp false [24,29,51] [] 0 0 (by decide)),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z1095,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1095,Z1095⟩,⟨Z1859,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1859,Z1859⟩,⟨Z2673,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z2673,Z2673⟩,⟨Z3683,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 48 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1132,(zp true [21,26,41] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1888,(zp false [3,23] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨Z2731,(zp false [9,29,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [26,47] [32] 0 1 (by decide)) u48 48),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1253 u72 72),(R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u124 124),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2086,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),Z2086,Z2086⟩,⟨(R Z2865 u64 64),(zp false [17,39,57] [] 0 0 (by decide)),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [14,22,37] [] 0 0 (by decide)) u15 15),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1428 26),(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3076,(zp false [20,53,54] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z1007,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u15 15) u48 48),Z1007,Z1007⟩,⟨Z1662,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u32 32) u124 124),Z1662,Z1662⟩,⟨bk49.1.2.1.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3488,(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 55 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1158,(R (zp true [21,31,38] [] 0 0 (by decide)) u32 32),Z1158,Z1158⟩,⟨(R Z1969 u6 6),(zp false [9,23] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2773,(zp false [17,18,51] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z344,(R (zp true [31,55] [32] 0 1 (by decide)) u32 32),Z344,Z344⟩,⟨(R u26 Z1311 26),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2176,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),Z2176,Z2176⟩,⟨Z2882,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u15 15) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u95 Z1503 95),(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨bk109.1.2.1.2.1,(zp false [3,23,57] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3180 u64 64),(zp false [23,29,39] [] 0 0 (by decide)),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1029,(R (zp true [19,22,47] [] 0 0 (by decide)) u48 48),Z1029,Z1029⟩,⟨Z1771,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z1771,Z1771⟩,⟨bk113.1.2.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3563,(zp false [29,39,51] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 61 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1186,(zp true [21,41,55] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2017,(zp false [17,53] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨Z2811,(zp false [17,23,39] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨(R u8 Z372 8),(zp true [38,62] [32] 0 1 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1327 26),(R (zp true [26,28,31] [] 0 0 (by decide)) u32 32),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,23,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z957,(R (R (R (zp true [14,31,47] [] 0 0 (by decide)) u15 15) u32 32) u48 48),Z957,Z957⟩,⟨(R u95 Z1599 95),(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,29,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R u95 Z3246 95),(zp false [23,51,54] [] 0 0 (by decide)),(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨Z1065,(zp true [19,35,41] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1833,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1833,Z1833⟩,⟨Z2628,(zp false [9,17,29] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3641,(zp false [33,39,57] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (zp true [14,37] [32] 0 1 (by decide)) u15 15),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1220 8),(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2050,(zp false [20,57] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2837,(zp false [17,27,53] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u15 15) u124 124),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u95 Z1393 95),(zp true [26,35,62] [] 0 0 (by decide)),(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,18] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk43.2.2.2.2.1.2,(zp false [20,29,33] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z991,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u15 15) u126 126),Z991,Z991⟩,⟨(R u95 Z1615 95),(R (zp true [31,37,62] [] 0 0 (by decide)) u32 32),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,53,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3318,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1100,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1100,Z1100⟩,⟨Z1867,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1867,Z1867⟩,⟨(R Z2678 u124 124),(zp false [9,23,39] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3708,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 51 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u70 Z1137 70),(zp true [21,26,62] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨bk109.1.1.2.1.1,(zp false [3,51] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2748,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (zp true [28,47] [32] 0 1 (by decide)) u48 48),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1266,(zp true [22,35,38] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨(R Z2097 u72 72),(zp false [27,53] [40] 1 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2869,(zp false [17,53,54] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (zp true [14,22,59] [] 0 0 (by decide)) u15 15) u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [23,24,27] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z1017,(R (R (R (zp true [14,59,61] [] 0 0 (by decide)) u15 15) u124 124) u126 126),Z1017,Z1017⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,23,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3496,(zp false [27,51,54] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 55 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1167,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1167,Z1167⟩,⟨(R u70 Z1979 70),(zp false [9,57] [46] 0 1 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2782 u126 126),(zp false [17,20,27] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1315 26),(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2180,(zp false [33,53] [40] 1 0 (by decide)),Z2180,Z2180⟩,⟨Z2886,(zp false [18,29,33] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [14,28,37] [] 0 0 (by decide)) u15 15),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1509,(R (zp true [28,41,47] [] 0 0 (by decide)) u48 48),Z1509,Z1509⟩,⟨Z2329,(zp false [3,24,53] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨(R Z3184 u64 64),(zp false [23,29,57] [] 0 0 (by decide)),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1033,(R (zp true [19,28,47] [] 0 0 (by decide)) u48 48),Z1033,Z1033⟩,⟨Z1775,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1775,Z1775⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,33,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3572,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 61 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1190,(R (zp true [21,47,62] [] 0 0 (by decide)) u48 48),Z1190,Z1190⟩,⟨Z2025,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z2025,Z2025⟩,⟨Z2817,(zp false [17,23,57] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1362,(zp true [26,28,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,6,23] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u26 Z2956 26),(zp false [20,23,53] [] 0 0 (by decide)),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z967,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u15 15) u32 32),Z967,Z967⟩,⟨(R u95 Z1603 95),(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2478,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z2478,Z2478⟩,⟨(R u95 Z3255 95),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z1077,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1077,Z1077⟩,⟨Z1843,(R (zp true [38,47,55] [] 0 0 (by decide)) u48 48),Z1843,Z1843⟩,⟨Z2648,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z2648,Z2648⟩,⟨Z3656,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R (zp true [14,59] [32] 0 1 (by decide)) u15 15) u124 124),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1231,(zp true [22,28,38] [] 0 0 (by decide)),Z1231,Z1231⟩,⟨(R u8 Z2056 8),(zp false [23,29] [46] 0 1 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2841,(zp false [17,29,33] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (zp true [14,21,26] [] 0 0 (by decide)) u15 15),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u95 Z1399 95),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,17,27] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk43.2.2.1.2.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z995,(R (zp true [14,38,55] [] 0 0 (by decide)) u15 15),Z995,Z995⟩,⟨(R u95 Z1619 95),(R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u124 124),(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [6,9,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3327,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z3327,Z3327⟩⟩,⟨⟨Z1108,(zp true [21,22,37] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1874,(R (zp true [47,55,62] [] 0 0 (by decide)) u48 48),Z1874,Z1874⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,24,27] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3715,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 53 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u70 Z1141 70),(zp true [21,28,41] [] 0 0 (by decide)),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,57] [46] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2756,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),Z2756,Z2756⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1301 u90 90),(zp true [22,35,62] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2101 u72 72),(zp false [29,39] [46] 0 1 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2874,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R (zp true [14,26,31] [] 0 0 (by decide)) u15 15) u32 32),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u48 48),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [23,24,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1021,(R (zp true [19,21,31] [] 0 0 (by decide)) u32 32),Z1021,Z1021⟩,⟨Z1731,(zp true [35,37,55] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,24,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3506,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 59 2 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1178,(zp true [21,35,62] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R u70 Z1984 70),(zp false [17,20] [46] 0 1 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2787,(zp false [17,20,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (zp true [37,47] [32] 0 1 (by decide)) u48 48),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u26 Z1319 26),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2202,(zp false [39,51] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z2891,(zp false [18,29,54] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨Z925,(R (zp true [14,28,55] [] 0 0 (by decide)) u15 15),Z925,Z925⟩,⟨(R u26 Z1524 26),(R (zp true [28,47,55] [] 0 0 (by decide)) u48 48),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk109.2.2.1.1.1,(zp false [3,27,33] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R (R Z3235 u31 31) u64 64),(zp false [23,33,53] [] 0 0 (by decide)),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z1037,(R (zp true [19,31,37] [] 0 0 (by decide)) u32 32),Z1037,Z1037⟩,⟨Z1781,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1781,Z1781⟩,⟨bk113.2.1.2.2.1,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3591,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 62 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u95 Z1194 95),(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2035,(zp false [20,24] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨Z2822,(zp false [17,24,39] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z459,(R (zp true [14,19,28] [] 0 0 (by decide)) u15 15),Z459,Z459⟩,⟨(R Z1383 u31 31),(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u26 Z2965 26),(zp false [20,24,27] [] 0 0 (by decide)),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z979,(R (R (zp true [14,35,59] [] 0 0 (by decide)) u15 15) u124 124),Z979,Z979⟩,⟨(R u95 Z1607 95),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u126 126),(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨(R Z2485 u80 80),(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3300,(zp false [24,27,53] [] 0 0 (by decide)),Z3300,Z3300⟩⟩,⟨⟨Z1090,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1090,Z1090⟩,⟨Z1851,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1851,Z1851⟩,⟨Z2661,(zp false [9,20,27] [] 0 0 (by decide)),Z2661,Z2661⟩,⟨Z3674,(zp false [39,51,54] [] 0 0 (by decide)),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (zp true [19,47] [32] 0 1 (by decide)) u48 48),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1238,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1238,Z1238⟩,⟨(R u8 Z2065 8),(zp false [23,51] [40] 1 0 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2847,(zp false [17,29,54] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (zp true [14,21,38] [] 0 0 (by decide)) u15 15),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1410,(R (zp true [26,41,47] [] 0 0 (by decide)) u48 48),Z1410,Z1410⟩,⟨(R u43 (R u12 Z2252 12) 43),(zp false [3,17,51] [] 0 0 (by decide)),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨bk107.2.2.2.2.2.1,(zp false [20,33,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z999,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u15 15) u48 48),Z999,Z999⟩,⟨(R u95 Z1623 95),(R (zp true [31,41,55] [] 0 0 (by decide)) u32 32),(R u95 Z1623 95),(R u95 Z1623 95)⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,17,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3339,(zp false [27,29,33] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R Z1121 u6 6),(zp true [21,22,55] [] 0 0 (by decide)),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1880,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1880,Z1880⟩,⟨bk113.2.2.1.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(m.conC 10 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(zp true [21,26,35] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1885,(zp false [3,17] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,27,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(R (zp true [22,47] [32] 0 1 (by decide)) u48 48),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1250 u72 72),(R (zp true [22,31,41] [] 0 0 (by decide)) u32 32),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2080,(zp false [23,57] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨Z2859,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u15 15) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1422,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1422,Z1422⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,18,27] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R Z3073 u64 64),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1004,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u15 15) u48 48),Z1004,Z1004⟩,⟨(R u95 Z1656 95),(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u48 48) u124 124),(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,20,23] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3436,(zp false [27,29,57] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 54 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1152,(zp true [21,28,62] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R Z1965 u6 6),(R (zp false [6,63] [40] 1 0 (by decide)) u64 64),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2764,(zp false [17,18,23] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z341,(R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u48 48),Z341,Z341⟩,⟨(R u26 Z1308 26),(zp true [22,37,62] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [29,53] [46] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2879,(zp false [18,23,29] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [14,26,47] [] 0 0 (by decide)) u15 15) u48 48),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u95 Z1494 95),(zp true [28,35,55] [] 0 0 (by decide)),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R Z3153 u126 126),(zp false [23,27,57] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1026,(zp true [19,22,35] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨Z1756,(zp true [35,41,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3528,(zp false [29,33,54] [] 0 0 (by decide)),Z3528,Z3528⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u95 Z1183 95),(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z1990,(zp false [17,29] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨Z2808,(zp false [17,23,27] [] 0 0 (by decide)),Z2808,Z2808⟩⟩,⟨⟨(R u8 Z363 8),(R (zp true [38,47] [32] 0 1 (by decide)) u48 48),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1324 26),(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk43.2.1.1.1.1,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z934 u90 90),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u15 15) u32 32),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u78 Z1553 78),(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u95 Z3241 95),(zp false [23,39,57] [] 0 0 (by decide)),(R u95 Z3241 95),(R u95 Z3241 95)⟩⟩,⟨⟨Z1042,(R (zp true [19,31,62] [] 0 0 (by decide)) u32 32),Z1042,Z1042⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [37,55,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,17,23] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3633,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R (zp true [14,31] [16] 1 0 (by decide)) u15 15) u32 32),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u8 Z1211 8),(zp true [22,26,41] [] 0 0 (by decide)),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2047,(zp false [20,39] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2834,(zp false [17,27,29] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (zp true [14,19,41] [] 0 0 (by decide)) u15 15),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,(R (zp true [26,31,62] [] 0 0 (by decide)) u32 32),Z1390,Z1390⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [20,27,53] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z988,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u15 15) u48 48),Z988,Z988⟩,⟨(R u95 Z1612 95),(R (zp true [31,37,55] [] 0 0 (by decide)) u32 32),(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R Z3314 u126 126),(zp false [24,29,53] [] 0 0 (by decide)),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z1096,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u124 124),Z1096,Z1096⟩,⟨Z1862,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),Z1862,Z1862⟩,⟨(R Z2675 u124 124),(zp false [9,23,24] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3684,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 48 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u70 Z1133 70),(R (zp true [21,26,47] [] 0 0 (by decide)) u48 48),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1889,(zp false [3,29] [40] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2734,(zp false [9,29,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [28,31] [16] 1 0 (by decide)) u32 32),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u26 Z1255 26),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2087,(zp false [24,54] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨(R Z2866 u64 64),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [14,22,41] [] 0 0 (by decide)) u15 15),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u26 (R u12 Z1429 12) 26),(zp true [26,55,62] [] 0 0 (by decide)),(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R Z3077 u64 64),(zp false [20,53,57] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1008,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u15 15) u124 124),Z1008,Z1008⟩,⟨Z1664,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u32 32) u126 126),Z1664,Z1664⟩,⟨bk49.1.2.2.2.1,(zp false [6,23,24] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3489,(zp false [27,39,57] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 55 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1160,(R (zp true [21,31,41] [] 0 0 (by decide)) u32 32),Z1160,Z1160⟩,⟨Z1970,(zp false [9,23] [46] 0 1 (by decide)),Z1970,Z1970⟩,⟨Z2776,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z2776,Z2776⟩⟩,⟨⟨Z345,(R (R (zp true [31,59] [16] 1 0 (by decide)) u32 32) u124 124),Z345,Z345⟩,⟨(R u26 Z1312 26),(zp true [22,38,62] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2177,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),Z2177,Z2177⟩,⟨Z2883,(zp false [18,27,29] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [14,26,62] [] 0 0 (by decide)) u15 15),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u95 Z1505 95),(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3181 u64 64),(zp false [23,29,51] [] 0 0 (by decide)),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1030,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1030,Z1030⟩,⟨Z1772,(zp true [35,55,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨Z2575,(zp false [6,29,54] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3564,(zp false [29,39,53] [] 0 0 (by decide)),Z3564,Z3564⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 7 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1187,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1187,Z1187⟩,⟨Z2018,(zp false [17,53] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2812,(zp false [17,23,51] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (zp true [41,47] [32] 0 1 (by decide)) u48 48),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u26 Z1330 26),(R (zp true [26,28,47] [] 0 0 (by decide)) u48 48),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,23,33] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z958,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u15 15) u32 32),Z958,Z958⟩,⟨(R u95 Z1600 95),(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,29,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3248,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z3248,Z3248⟩⟩,⟨⟨Z1068,(R (zp true [19,35,47] [] 0 0 (by decide)) u48 48),Z1068,Z1068⟩,⟨Z1837,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z1837,Z1837⟩,⟨Z2645,(zp false [9,17,39] [] 0 0 (by decide)),Z2645,Z2645⟩,⟨Z3652,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (zp true [14,41] [32] 0 1 (by decide)) u15 15),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1223 u32 32),(zp true [22,26,62] [] 0 0 (by decide)),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2052,(zp false [20,57] [46] 0 1 (by decide)),Z2052,Z2052⟩,⟨Z2838,(zp false [17,27,54] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u15 15) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1394,(zp true [26,37,41] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨(R u107 Z2241 107),(zp false [3,17,20] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk43.2.2.2.1.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z992,(R (zp true [14,37,62] [] 0 0 (by decide)) u15 15),Z992,Z992⟩,⟨(R u95 Z1616 95),(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3320,(zp false [24,33,57] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z1102,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1102,Z1102⟩,⟨Z1869,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1869,Z1869⟩,⟨(R Z2679 u124 124),(zp false [9,23,53] [] 0 0 (by decide)),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3710,(zp false [51,54,57] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 51 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u70 Z1138 70),(zp true [21,28,35] [] 0 0 (by decide)),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨bk109.1.1.2.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2749,(R (zp false [9,33,63] [] 0 0 (by decide)) u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1267,(zp true [22,35,41] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R Z2098 u72 72),(zp false [27,57] [46] 0 1 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2870,(zp false [17,53,57] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R (zp true [14,22,61] [] 0 0 (by decide)) u15 15) u126 126),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R (zp true [28,31,35] [] 0 0 (by decide)) u32 32),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [23,24,29] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z1018,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u15 15) u124 124),Z1018,Z1018⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,23,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3498,(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1175,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1175,Z1175⟩,⟨Z1980,(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),Z1980,Z1980⟩,⟨(R Z2784 u126 126),(zp false [17,20,29] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z349 u72 72),(R (zp true [31,62] [16] 1 0 (by decide)) u32 32),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1316 26),(zp true [22,41,62] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2196,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),Z2196,Z2196⟩,⟨Z2888,(zp false [18,29,39] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨(R u26 Z894 26),(R (zp true [14,28,38] [] 0 0 (by decide)) u15 15),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1510,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1510,Z1510⟩,⟨bk45.2.1.2.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3211,(R (zp false [23,29,63] [] 0 0 (by decide)) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z1034,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1034,Z1034⟩,⟨Z1778,(R (zp true [37,38,47] [] 0 0 (by decide)) u48 48),Z1778,Z1778⟩,⟨bk49.2.1.1.2.2.1,(zp false [6,39,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3574,(zp false [29,51,53] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 62 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u95 Z1191 95),(R (zp true [21,55,59] [] 0 0 (by decide)) u124 124),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2026,(zp false [18,20] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2819,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z2819,Z2819⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1368,(R (zp true [26,31,35] [] 0 0 (by decide)) u32 32),Z1368,Z1368⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,6,24] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2958,(zp false [20,23,54] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z968,(R (zp true [14,35,38] [] 0 0 (by decide)) u15 15),Z968,Z968⟩,⟨(R u95 Z1604 95),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u48 48),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨Z2482,(zp false [3,33,39] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨Z3258,(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1082,(zp true [19,35,62] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1847,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1847,Z1847⟩,⟨Z2650,(zp false [9,18,57] [] 0 0 (by decide)),Z2650,Z2650⟩,⟨Z3658,(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (zp true [14,61] [32] 0 1 (by decide)) u15 15) u126 126),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1232,(zp true [22,28,41] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨(R u8 Z2059 8),(zp false [23,33] [40] 1 0 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2843,(zp false [17,29,39] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z568 12),(R (R (zp true [14,21,31] [] 0 0 (by decide)) u15 15) u32 32),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1401,(zp true [26,37,62] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨(R u43 (R u12 Z2246 12) 43),(zp false [3,17,29] [] 0 0 (by decide)),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨bk107.2.2.2.1.1,(zp false [20,29,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z996,(R (R (zp true [14,38,59] [] 0 0 (by decide)) u15 15) u124 124),Z996,Z996⟩,⟨(R u95 Z1620 95),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u126 126),(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨bk113.1.1.2.1.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3328,(zp false [24,53,54] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z1110,(zp true [21,22,38] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1875,(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u124 124) u126 126),Z1875,Z1875⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3716,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 53 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1143,(R (zp true [21,28,47] [] 0 0 (by decide)) u48 48),Z1143,Z1143⟩,⟨Z1939,(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),Z1939,Z1939⟩,⟨Z2757,(zp false [9,53,57] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (zp true [31,37] [16] 1 0 (by decide)) u32 32),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1302 u90 90),(zp true [22,37,41] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [29,51] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2875,(zp false [18,20,23] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [14,26,35] [] 0 0 (by decide)) u15 15),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1466,(R (zp true [28,31,55] [] 0 0 (by decide)) u32 32),Z1466,Z1466⟩,⟨bk109.2.1.1.2.2.1,(zp false [3,23,24] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [23,27,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1022,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1022,Z1022⟩,⟨Z1742,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z1742,Z1742⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [6,24,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3517,(R (zp false [27,57,63] [] 0 0 (by decide)) u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 8 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u95 Z1179 95),(R (zp true [21,37,47] [] 0 0 (by decide)) u48 48),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨(R u70 Z1985 70),(zp false [17,23] [40] 1 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2795,(zp false [17,20,54] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z359 8),(zp true [37,55] [32] 0 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1320 26),(R (zp true [22,47,62] [] 0 0 (by decide)) u48 48),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2203,(zp false [39,53] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z2892,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),Z2892,Z2892⟩⟩,⟨⟨(R Z930 u90 90),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u15 15) u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u26 Z1526 26),(R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u124 124),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,27,39] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R (R Z3236 u31 31) u64 64),(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨Z1038,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1038,Z1038⟩,⟨Z1782,(zp true [37,41,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [6,51,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3593,(zp false [29,53,54] [] 0 0 (by decide)),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z139,(zb 62 3 (by decide)),Z139,Z139⟩,⟨Z1197,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1197,Z1197⟩,⟨Z2038,(zp false [20,27] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2823,(zp false [17,24,53] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R u26 Z469 26),(R (R (zp true [14,19,31] [] 0 0 (by decide)) u15 15) u32 32),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1385 u31 31),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u48 48),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,6,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [20,24,29] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z983,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u15 15) u126 126),Z983,Z983⟩,⟨(R u95 Z1608 95),(R (zp true [31,35,62] [] 0 0 (by decide)) u32 32),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R Z2486 u80 80),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3310,(zp false [24,27,54] [] 0 0 (by decide)),Z3310,Z3310⟩⟩,⟨⟨Z1091,(R (zp true [19,38,47] [] 0 0 (by decide)) u48 48),Z1091,Z1091⟩,⟨Z1853,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z1853,Z1853⟩,⟨Z2664,(zp false [9,20,29] [] 0 0 (by decide)),Z2664,Z2664⟩,⟨Z3675,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zp true [21,37] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1240,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z1240,Z1240⟩,⟨(R u8 Z2068 8),(zp false [23,51] [46] 0 1 (by decide)),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2850,(zp false [17,29,57] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R u12 Z579 12),(R (zp true [14,21,41] [] 0 0 (by decide)) u15 15),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1413,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1413,Z1413⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,17,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,33,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z1000,(R (zp true [14,41,55] [] 0 0 (by decide)) u15 15),Z1000,Z1000⟩,⟨(R u95 Z1624 95),(R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u124 124),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,17,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3395,(zp false [27,29,39] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨Z1122,(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),Z1122,Z1122⟩,⟨Z1881,(R (zp true [55,59,62] [] 0 0 (by decide)) u124 124),Z1881,Z1881⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 42 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
