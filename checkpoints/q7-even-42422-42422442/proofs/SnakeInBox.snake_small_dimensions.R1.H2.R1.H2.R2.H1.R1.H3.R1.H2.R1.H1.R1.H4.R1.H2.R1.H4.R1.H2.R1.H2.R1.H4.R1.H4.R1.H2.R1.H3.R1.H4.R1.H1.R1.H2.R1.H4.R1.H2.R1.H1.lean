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
private def s38482 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1720444884832075870) (lf 8560226090190170095654) (lf 57349)) (node (lf 6862972516324592599178) (lf 1080973874818842696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 55531042054213) (lf 8264961094718503436332) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892515) (lf 9002650693891923230728) (lf 1892515) (lf 1892515))) (node (node (lf 109962438189190) (lf 3522871) (lf 8707746005082144538672) (lf 109962438189190)) (node (lf 16040452263) (lf 112161729380396) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 8265060179407863906358) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 8707800026287440527368) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671546503) (lf 3342697) (lf 8781587031169715273788) (lf 10671546503)) (node (lf 4093943829) (lf 139651667968076) (lf 4093943829) (lf 4093943829)) (node (lf 123709085573321) (lf 1080976068808933452) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090799) (lf 6493992585651732906004) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8486322024707362447522) (lf 16107462768) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1548349) (lf 864777998195752990) (lf 1548349) (lf 1548349)) (node (lf 123159866671304) (lf 950362886877184042) (lf 123159866671304) (lf 123159866671304)) (node (lf 16846315699) (lf 6567833613938326896676) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1597579) (lf 141304358772929) (lf 8707664936990316838954) (lf 1597579)) (node (lf 11068532865974057410602) (lf 116561319788628) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 13893181639) (lf 94566322470956) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 9002749773083725561864) (lf 7852564549) (lf 7852564549))) (node (node (lf 1417349) (lf 3342661) (lf 1153055656837546032) (lf 1417349)) (node (lf 7583703085) (lf 131953073193006) (lf 7583703085) (lf 7583703085)) (node (lf 14832771277) (lf 9372026955618059157562) (lf 14832771277) (lf 14832771277)) (node (lf 16040943819) (lf 8560027918612425900046) (lf 16040943819) (lf 16040943819))) (node (node (lf 1548443) (lf 3391859) (lf 8707908145663846449220) (lf 1548443)) (node (lf 101717107957927) (lf 16107110512) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 131949717815408) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 6789194534027151147028) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26940786647049) (lf 1008895937332641822) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953542831) (lf 8855446048566051340318) (lf 12953542831) (lf 12953542831)) (node (lf 1826971) (lf 1062965522348212272) (lf 1826971) (lf 1826971)) (node (lf 16443539668) (lf 1153019372147982372) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 1613957) (lf 3293449) (lf 8707746001783609655338) (lf 1613957)) (node (lf 15906218149) (lf 95668115193886) (lf 15906218149) (lf 15906218149)) (node (lf 99135754527527676485877828) (lf 7527136368864564609070) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 6567833598545164107784) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 3375445) (lf 1153055656971763762) (lf 783713206178758790)) (node (lf 1080961229026328744) (lf 109963645616186) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 131405666967695) (lf 927847084408291392) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824868412175078228012) (lf 7674638246268285353998) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 352291) (lf 3539325) (lf 1153051262549065832) (lf 352291)) (node (lf 35737953558569) (lf 7600833264370896437278) (lf 35737953558569) (lf 35737953558569)) (node (lf 974937) (lf 1004417075643023374) (lf 974937) (lf 974937)) (node (lf 132507192107217) (lf 1153022669609173012) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101716168335497) (lf 900827139401121836) (lf 101716168335497) (lf 101716168335497)) (node (lf 17114259631) (lf 7379535391378320605224) (lf 17114259631) (lf 17114259631)) (node (lf 15101305037) (lf 1062952873400885308) (lf 15101305037) (lf 15101305037)) (node (lf 66528440393833) (lf 8560172045895129923620) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 10134610055) (lf 3162411) (lf 6936804530807277813808) (lf 10134610055)) (node (lf 11879702699) (lf 102265856147496) (lf 11879702699) (lf 11879702699)) (node (lf 128107668906121) (lf 7822347324439237607470) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 8560117987306438590472) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1204243) (lf 3375457) (lf 9003056044246666379320) (lf 1204243)) (node (lf 4094107699) (lf 12885917760) (lf 4094107699) (lf 4094107699)) (node (lf 62128917192783) (lf 8855365006862502707272) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929839) (lf 7674728318260832927758) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1026915284114751620) (lf 13087719478) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11585104750433446281258) (lf 819742001653530654) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 2023647) (lf 1004399484933111844) (lf 2023647) (lf 2023647)) (node (lf 132506789224625) (lf 6789149506826970382372) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8560118005452542083208) (lf 918841539252813888) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12953559217) (lf 8855337967672552390696) (lf 12953559217) (lf 12953559217)) (node (lf 9445746397716005191888) (lf 140753059340392) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 17114816747) (lf 6567833615037838524454) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358985967) (lf 6567833617236861780010) (lf 77978150488493595035746308)) (node (lf 8633913991695749628042) (lf 927853686511222860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 117111747322053) (lf 837764097012875308) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 9002677715489687502856) (lf 1990851) (lf 1990851))) (node (node (lf 2885902347) (lf 3506491) (lf 8707800048277673082928) (lf 2885902347)) (node (lf 1450033) (lf 131952938975276) (lf 1450033) (lf 1450033)) (node (lf 12249052440094493458500) (lf 9371900852629469298742) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1925227) (lf 8707908112678497615880) (lf 1925227) (lf 1925227))) (node (node (lf 3959676955) (lf 3309933) (lf 8781695117560772362300) (lf 3959676955)) (node (lf 11363716799950966112292) (lf 13825409102) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 132505178579145) (lf 1144027563506499662) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735727) (lf 7674584206371291693076) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1384489) (lf 1335416) (lf 1384489) (lf 1384489)) (node (lf 4094124077) (lf 7600977379558972555294) (lf 4094124077) (lf 4094124077)) (node (lf 680011) (lf 1044951123436044330) (lf 680011) (lf 680011)) (node (lf 8389566579) (lf 7674638258362913259556) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 1409359877) (lf 141304291655872) (lf 8707691958588081111082) (lf 1409359877)) (node (lf 103915460059301) (lf 123158389522528) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893165191) (lf 819750797746552878) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 6936723444023752441864) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3457353) (lf 9002839868166017318962) (lf 1171471)) (node (lf 91882494649641645491191848) (lf 102266795671606) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 15906611405) (lf 7822320312737077985344) (lf 15906611405) (lf 15906611405)) (node (lf 9224444023324234301610) (lf 1153011674090078222) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 120958896783508) (lf 3424633) (lf 1153051260133146692) (lf 120958896783508)) (node (lf 12416639127) (lf 17046683768) (lf 12416639127) (lf 12416639127)) (node (lf 102762974726248130400632900) (lf 950352988990685192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 9002803822876323872788) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 57727112224777) (lf 89620801880094) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953510047) (lf 1080950780041494558) (lf 12953510047) (lf 12953510047)) (node (lf 2056395) (lf 1099000916437008432) (lf 2056395) (lf 2056395)) (node (lf 8121147495) (lf 8707691955289546227748) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1105927) (lf 3359007) (lf 1153035865225297962) (lf 1105927)) (node (lf 26941189349415) (lf 109961766567966) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147973) (lf 8855301942174068244526) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 7674638242969750470664) (lf 16040927463) (lf 16040927463))) (node (node (lf 927837191354310790) (lf 3490133) (lf 8707709980683172020280) (lf 927837191354310790)) (node (lf 3959873587) (lf 123157785346106) (lf 3959873587) (lf 3959873587)) (node (lf 8191291231262545068174) (lf 954868682172563520) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 1153019370671587342) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1400995) (lf 3441023) (lf 1153055660864077932) (lf 1400995)) (node (lf 8120705081) (lf 774706005379743774) (lf 8120705081) (lf 8120705081)) (node (lf 581655) (lf 1004392886789505044) (lf 581655) (lf 581655)) (node (lf 132507192074417) (lf 8781496937186935144468) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 97318121808009) (lf 878307492130979886) (lf 97318121808009) (lf 97318121808009)) (node (lf 1144019870952112302) (lf 7379562412976084877352) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 1810637) (lf 1071972722408276028) (lf 1810637) (lf 1810637)) (node (lf 13872496543863466164280) (lf 9002947946860493013028) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13356032135) (lf 3391789) (lf 8781478938181588418608) (lf 13356032135)) (node (lf 97318524477583) (lf 113260972589096) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262138234951729288) (lf 8855446057362144362542) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820840) (lf 7231970428395444469768) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013723795) (lf 3490145) (lf 1153051259327840312) (lf 12013723795)) (node (lf 4094058533) (lf 116561655005256) (lf 4094058533) (lf 4094058533)) (node (lf 62127843418185) (lf 9371900862525073948744) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856700463) (lf 9002947934765865107470) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 88859811120685952419553314) (lf 12885450816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12685107371) (lf 7822257243650597011486) (lf 12685107371) (lf 12685107371)) (node (lf 2023575) (lf 1044951123033391140) (lf 2023575) (lf 2023575)) (node (lf 8892402629997261095088) (lf 1153012775078117412) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 32438747504683) (lf 1008913531800387648) (lf 32438747504683) (lf 32438747504683)) (node (lf 17248559281) (lf 7600977385056530694184) (lf 17248559281) (lf 17248559281)) (node (lf 1153045214564909264) (lf 140753327775852) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 1144052310303654074) (lf 8707655927592038826022) (lf 1144052310303654074) (lf 1144052310303654074))))) (node (node (node (node (lf 1335429) (lf 17249067247) (lf 7674638261661448142890) (lf 1335429)) (node (lf 59926672416811) (lf 1080976073842098252) (lf 59926672416811) (lf 59926672416811)) (node (lf 125907571875973) (lf 8855355984270085161004) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 6493992579054663139336) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 3408193) (lf 8707908134668730171440) (lf 1400971)) (node (lf 62125695688745) (lf 100067235512366) (lf 62125695688745) (lf 62125695688745)) (node (lf 12249124504285802504260) (lf 1144014369366966326) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7449960491) (lf 1153055654153191432) (lf 7449960491) (lf 7449960491))) (node (node (lf 1269899) (lf 3244399) (lf 9003074060844199149628) (lf 1269899)) (node (lf 31339772796967) (lf 131955623329876) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080978823360118984) (lf 1080980466855444564) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140203773255855) (lf 6494019607249497178132) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 57727112241189) (lf 1335420) (lf 57727112241189) (lf 57727112241189)) (node (lf 8389140541) (lf 8265069173412979130398) (lf 8389140541) (lf 8389140541)) (node (lf 1827037) (lf 140752455024682) (lf 1827037) (lf 1827037)) (node (lf 8121131093) (lf 9002803831672416895012) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 7674692304856976687146) (lf 4630683653)) (node (lf 15906218155) (lf 131954482544752) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874311) (lf 7600896323561772761134) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 6494019600652427411464) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863667727) (lf 3457357) (lf 8781496953679609561138) (lf 43433863667727)) (node (lf 106114751783081) (lf 113261912113206) (lf 106114751783081) (lf 106114751783081)) (node (lf 100949364644900102929465414) (lf 900825486912454720) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930637) (lf 6494019603950962294798) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671546511) (lf 3187075) (lf 8781695128555888640080) (lf 10671546511)) (node (lf 12282388647) (lf 7600815249972386922526) (lf 12282388647) (lf 12282388647)) (node (lf 119311307415701) (lf 1004406080123928584) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722499121) (lf 7674647256766074994708) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 57728185999369) (lf 864783498371137576) (lf 57728185999369) (lf 57728185999369)) (node (lf 17114341535) (lf 1144001175227400222) (lf 17114341535) (lf 17114341535)) (node (lf 1810525) (lf 140752455090226) (lf 1810525) (lf 1810525)) (node (lf 8523800631) (lf 7231970443788607258660) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 9003074050948594499626) (lf 4764803079)) (node (lf 61026184060967) (lf 123155906297886) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311039013061) (lf 7527172397661583638574) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 1153018270757289992) (lf 16577847527) (lf 16577847527))) (node (node (lf 401423) (lf 3424599) (lf 8707746009480191049784) (lf 401423)) (node (lf 133603213631667) (lf 139650460008506) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 1080969471739166784) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 1153022669206519822) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88255274378863047984037892) (lf 10940039198) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565532897448) (lf 8264925058224903012382) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827033) (lf 1004403881905946644) (lf 1827033) (lf 1827033)) (node (lf 141303419347177) (lf 9002947938064399990804) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 128104447385737) (lf 900827140340645946) (lf 128104447385737) (lf 128104447385737)) (node (lf 1144016572148727966) (lf 8265006128515753967656) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 778271) (lf 140752455172156) (lf 778271) (lf 778271)) (node (lf 13872496542763149099064) (lf 8781713118765142343716) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 4899020805) (lf 3244337) (lf 7674692308155511570480) (lf 4899020805)) (node (lf 131403519221903) (lf 11275272232) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302231115) (lf 95665834098734) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205353373736) (lf 8781496930589865377800) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5704425477) (lf 3195235) (lf 7674728343549600366652) (lf 5704425477)) (node (lf 7852154917) (lf 13422788680) (lf 7852154917) (lf 7852154917)) (node (lf 7583965261) (lf 1144024264971583560) (lf 7583965261) (lf 7583965261)) (node (lf 110621361578709332567834702) (lf 9003056021156922195982) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 96218610196615) (lf 13691805772) (lf 96218610196615) (lf 96218610196615)) (node (lf 12550824107) (lf 837756400431480862) (lf 12550824107) (lf 12550824107)) (node (lf 5973385289) (lf 1099000915631702052) (lf 5973385289) (lf 5973385289)) (node (lf 1990771) (lf 6936741473815424745508) (lf 1990771) (lf 1990771))) (node (node (lf 90068884532266470469812234) (lf 107215269625920) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 141300197695665) (lf 8265069178910537269288) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892581) (lf 6051171642093026263048) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675347516) (lf 1153022670817132582) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1335431) (lf 17114783983) (lf 9002803834970951778346) (lf 1335431)) (node (lf 33538393350181) (lf 113262784872526) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412634141899923931268) (lf 954857687056285740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 7231862342004387381256) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3178821) (lf 8781713125362212110384) (lf 11476885643)) (node (lf 35737416605737) (lf 112161863598126) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906480331) (lf 8265096210403906191418) (lf 15906480331) (lf 15906480331)) (node (lf 16846266603) (lf 6493992582353198022670) (lf 16846266603) (lf 16846266603))) (node (node (lf 12550660251) (lf 3441009) (lf 1153055657642852412) (lf 12550660251)) (node (lf 11437233557518980268054) (lf 131956428636256) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 696403) (lf 1080987064193646688) (lf 696403) (lf 696403)) (node (lf 9372026984762365821102) (lf 8707628896098669903892) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 31338833174537) (lf 17047249022) (lf 31338833174537) (lf 31338833174537)) (node (lf 12685107373) (lf 8265096195010743402526) (lf 12685107373) (lf 12685107373)) (node (lf 1810587) (lf 950373882396278832) (lf 1810587) (lf 1810587)) (node (lf 16443654372) (lf 7674647265562168016932) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 11074084997) (lf 3293443) (lf 9002857878166480322602) (lf 11074084997)) (node (lf 12685025453) (lf 139651063988344) (lf 12685025453) (lf 12685025453)) (node (lf 57730333745221) (lf 837765196256067630) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 7674611221371986198536) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 3440975) (lf 1153035865762168882) (lf 96217938911367)) (node (lf 132503030833321) (lf 12214796342) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858300615) (lf 918839885153534016) (lf 114912858300615) (lf 114912858300615)) (node (lf 68726792233005) (lf 8707628892800135020558) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6510092319) (lf 3416479) (lf 1153052360450097232) (lf 6510092319)) (node (lf 9076626847213796245654) (lf 6715389548831227346974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8117540287063797563540) (lf 1071972718918615048) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488242360368) (lf 6936804515414115024916) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 128104447402149) (lf 954870334661230632) (lf 128104447402149) (lf 128104447402149)) (node (lf 12550791327) (lf 7600842277067709333544) (lf 12550791327) (lf 12550791327)) (node (lf 6241820749) (lf 950373883201585212) (lf 6241820749) (lf 6241820749)) (node (lf 17114783975) (lf 8781496945983028166692) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9597689991) (lf 3211559) (lf 6936777509209513541680) (lf 9597689991)) (node (lf 61026049810447) (lf 139648580960286) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595131529) (lf 900815591307804718) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1153019370268934152) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 663561) (lf 3391835) (lf 9002947957855609290808) (lf 663561)) (node (lf 1089973376620322978) (lf 116561118134336) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5436465229) (lf 8265060189303468556360) (lf 5436465229) (lf 5436465229)) (node (lf 1080994218401956012) (lf 8707709957593427836942) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 774711505958748292) (lf 11543273516) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12886417576) (lf 6863008537417445982238) (lf 12886417576) (lf 12886417576)) (node (lf 1728711) (lf 140752454844436) (lf 1728711) (lf 1728711)) (node (lf 141303419347121) (lf 1153051256911921172) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 128105521160329) (lf 1080971125435793466) (lf 128105521160329) (lf 128105521160329)) (node (lf 4362575921) (lf 9371810772940340330536) (lf 4362575921) (lf 4362575921)) (node (lf 1826975) (lf 1044951125986181200) (lf 1826975) (lf 1826975)) (node (lf 8389615675) (lf 1153055656032239652) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 110512261111941) (lf 3359031) (lf 9002857881465015205936) (lf 110512261111941)) (node (lf 11745452175) (lf 100067101294636) (lf 11745452175) (lf 11745452175)) (node (lf 13758980235) (lf 8264979114614571089974) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 8560172030501967134728) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1237015) (lf 3178857) (lf 9002893916859104002108) (lf 1237015)) (node (lf 7852236857) (lf 123158993305676) (lf 7852236857) (lf 7852236857)) (node (lf 7584096337) (lf 954875279242330188) (lf 7584096337) (lf 7584096337)) (node (lf 110621361578709332299202606) (lf 1153051256509267982) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 100617059360903) (lf 15033720928) (lf 100617059360903) (lf 100617059360903)) (node (lf 16845856939) (lf 7822284265248361283614) (lf 16845856939) (lf 16845856939)) (node (lf 8120901705) (lf 950356289807319082) (lf 8120901705) (lf 8120901705)) (node (lf 16846332147) (lf 8707628904894762926116) (lf 16846332147) (lf 16846332147))) (node (node (lf 102815948431499) (lf 918844288233209928) (lf 102815948431499) (lf 102815948431499)) (node (lf 1630403) (lf 1144006672785571880) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 7231763262812585050120) (lf 1876131) (lf 1876131)) (node (lf 14020088509751603462204) (lf 8707709970787567370278) (lf 14020088509751603462204) (lf 14020088509751603462204)))))) (node (node (node (node (node (lf 90117) (lf 1720444884563640414) (lf 1153049059096592422) (lf 90117)) (node (lf 8633913991695816810658) (lf 109964249989192) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 97926681079912863791333380) (lf 819749698234925100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1152999579059339272) (lf 1990891) (lf 1990891))) (node (node (lf 109962438189188) (lf 3359035) (lf 9002893910262034235440) (lf 109962438189188)) (node (lf 131403384938639) (lf 113261241024556) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710789) (lf 918834387863830582) (lf 59928551710789) (lf 59928551710789)) (node (lf 1049465172316979368) (lf 8781587002582412951560) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12282224791) (lf 3178861) (lf 9002947960054632546364) (lf 12282224791)) (node (lf 7852236837) (lf 116562057658446) (lf 7852236837) (lf 7852236837)) (node (lf 132505178595529) (lf 112158508515404) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 6567779561946705330196) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 8486285992611741450374) (lf 16107044931) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362575931) (lf 9371810767442782191646) (lf 4362575931) (lf 4362575931)) (node (lf 761931) (lf 1004406082405629994) (lf 761931) (lf 761931)) (node (lf 9224480056519836713138) (lf 6789194542823244169252) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335443) (lf 141303419248833) (lf 9002812842170206535722) (lf 1335443)) (node (lf 11068532865974057410596) (lf 1144030866671910996) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 15503794375) (lf 1144008871808794668) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 1153011673687425032) (lf 7852564517) (lf 7852564517))) (node (node (lf 1679493) (lf 3375433) (lf 6936804531906789441586) (lf 1679493)) (node (lf 4362477609) (lf 11677925422) (lf 4362477609) (lf 4362477609)) (node (lf 15906513101) (lf 102262903865402) (lf 15906513101) (lf 15906513101)) (node (lf 16040943787) (lf 8707601871202370748430) (lf 16040943787) (lf 16040943787))) (node (node (lf 1548437) (lf 3252619) (lf 9003056050843736145988) (lf 1548437)) (node (lf 101717107957911) (lf 16107143280) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 139646433460344) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 6936768486617095995412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 57727649128485) (lf 1008913529518686238) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953542815) (lf 1008893186003435550) (lf 12953542815) (lf 12953542815)) (node (lf 1728715) (lf 1062972119417978928) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 6936804524210208047140) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 1153029268155433002) (lf 11074183301)) (node (lf 15906349229) (lf 100066161770526) (lf 15906349229) (lf 15906349229)) (node (lf 99135754527527676485877768) (lf 7600923345159537033262) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 6789194527430081380360) (lf 7449927719) (lf 7449927719))) (node (node (lf 927828394254614662) (lf 3391829) (lf 7231970454783723536440) (lf 927828394254614662)) (node (lf 1080969475564880044) (lf 112162668904506) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 113813078204559) (lf 927847084676726848) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623227781164) (lf 8707655914397899292686) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 417827) (lf 3359103) (lf 1153052362060709992) (lf 417827)) (node (lf 66524816023607) (lf 7822194193255813709854) (lf 66524816023607) (lf 66524816023607)) (node (lf 729111) (lf 1098956382189281294) (lf 729111) (lf 729111)) (node (lf 132507192107185) (lf 7231970434992514236436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 128105521160359) (lf 918841537910636588) (lf 128105521160359) (lf 128105521160359)) (node (lf 17114259615) (lf 8264979106917989695528) (lf 17114259615) (lf 17114259615)) (node (lf 1843421) (lf 1062965523153518652) (lf 1843421) (lf 1843421)) (node (lf 66528440295481) (lf 1153029267752779812) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11208351879) (lf 3195179) (lf 7674674293757002055728) (lf 11208351879)) (node (lf 97318524510351) (lf 105564391079976) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443769540) (lf 927837188803641390) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 8781478916191355863048) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3408225) (lf 1153049060304551992) (lf 10134659219)) (node (lf 3825623077) (lf 139650862661696) (lf 3825623077) (lf 3825623077)) (node (lf 6510223439) (lf 8265096218100487585864) (lf 6510223439) (lf 6510223439)) (node (lf 62129856897071) (lf 8560226076996030562318) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1368103) (lf 13087752250) (lf 1368103) (lf 1368103)) (node (lf 11585104750433446281242) (lf 819742001921966110) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1826967) (lf 1004403882979688484) (lf 1826967) (lf 1826967)) (node (lf 141303419117745) (lf 6936723459416915230756) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 8560118009301034123400) (lf 927847087293972544) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 17248559293) (lf 900812292504485928) (lf 17248559293) (lf 17248559293)) (node (lf 1013431976714764496) (lf 140753059438696) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 17114816699) (lf 6789194543922755797030) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1106053) (lf 17249067259) (lf 6789194546121779052586) (lf 1106053)) (node (lf 1417261) (lf 954875282128011340) (lf 1417261) (lf 1417261)) (node (lf 125907840344261) (lf 9371783753541599313964) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 1153002877594271752) (lf 1990819) (lf 1990819))) (node (node (lf 5033517067) (lf 3522875) (lf 8781587024572645507120) (lf 5033517067)) (node (lf 35737416622125) (lf 11543707692) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124497688531386436) (lf 1008906380411404342) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449976939) (lf 1153049057083326472) (lf 7449976939) (lf 7449976939))) (node (node (lf 3959644171) (lf 3342701) (lf 9003056046445689634876) (lf 3959644171)) (node (lf 11363716799950966112276) (lf 13825441870) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 132506252353741) (lf 1008922872817385556) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191861423) (lf 8707601874500905631764) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 26940786663461) (lf 983107) (lf 26940786663461) (lf 26940786663461)) (node (lf 8389107771) (lf 8265060166213724373022) (lf 8389107771) (lf 8389107771)) (node (lf 1007691) (lf 1062965521945559082) (lf 1007691) (lf 1007691)) (node (lf 7852679253) (lf 8560081973902582349860) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2483101701) (lf 1157564758318907584) (lf 9002839863767970807850) (lf 2483101701)) (node (lf 11611234469) (lf 123156242071648) (lf 11611234469) (lf 11611234469)) (node (lf 8486430125394151096454) (lf 819750798014988334) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 7674593206973476683784) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154370575) (lf 3375437) (lf 1153022671622438962) (lf 3154370575)) (node (lf 97318524526761) (lf 105565330604086) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898132676) (lf 8265042170506912530496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 6936723447322287325198) (lf 1941613) (lf 1941613))) (node (node (lf 1302559) (lf 3449251) (lf 1153052359644790852) (lf 1302559)) (node (lf 16577405111) (lf 17046683772) (lf 16577405111) (lf 16577405111)) (node (lf 102762089264516544363790356) (lf 950356287525617672) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 1153018271562596372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31339370061833) (lf 107212987924510) (lf 31339370061833) (lf 31339370061833)) (node (lf 17114341559) (lf 1080950780309930014) (lf 17114341559) (lf 17114341559)) (node (lf 1663131) (lf 140751649767472) (lf 1663131) (lf 1663131)) (node (lf 8121147447) (lf 8781478931584518651940) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 8707908131370195288106) (lf 1006706695)) (node (lf 26941189349391) (lf 112160789856286) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035271) (lf 864786794020339758) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 8560081958509419560968) (lf 16577798375) (lf 16577798375))) (node (node (lf 122889) (lf 3539285) (lf 8781496956978144444472) (lf 122889)) (node (lf 7717969971) (lf 131953878499386) (lf 7717969971) (lf 7717969971)) (node (lf 8781650092566125297806) (lf 954868682440998976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823949) (lf 6936804512115580141582) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1466531) (lf 3473791) (lf 1153055660998295662) (lf 1466531)) (node (lf 8120639529) (lf 774706005648179230) (lf 8120639529) (lf 8120639529)) (node (lf 974871) (lf 950352989795991572) (lf 974871) (lf 974871)) (node (lf 141303419363537) (lf 9002857866071852417044) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 128104984289445) (lf 1080971124630487086) (lf 128104984289445) (lf 128104984289445)) (node (lf 1144019870952112286) (lf 7527136365566029725736) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 794719) (lf 140750105501756) (lf 794719) (lf 794719)) (node (lf 13872496543863466033208) (lf 1153035864822644772) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 7305658333200028598407) (lf 3457325) (lf 9002839867066505691184) (lf 7305658333200028598407)) (node (lf 131403519221927) (lf 116559507521576) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262142083443769480) (lf 1008901982096457774) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 7674692286165279014920) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 9003083065844430651448) (lf 7748434236364146507923)) (node (lf 4094058517) (lf 123158724870216) (lf 4094058517) (lf 4094058517)) (node (lf 5436448841) (lf 8855446071655795523656) (lf 5436448841) (lf 5436448841)) (node (lf 69826438324303) (lf 1153035863346249742) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 88859811084653856798556166) (lf 13087801408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16845873339) (lf 8264979101420431556638) (lf 16845873339) (lf 16845873339)) (node (lf 9076798002143725928598) (lf 1044957720103157796) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818464107209818288) (lf 6494019616045590200356) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 32438613270539) (lf 1080971125838446656) (lf 32438613270539) (lf 32438613270539)) (node (lf 106115557171377) (lf 8265060171711282511912) (lf 106115557171377) (lf 106115557171377)) (node (lf 843877) (lf 140753327874156) (lf 843877) (lf 843877)) (node (lf 68727732084845) (lf 1153018272770555942) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 1597573) (lf 140204578889967) (lf 8560081977201117233194) (lf 1597573)) (node (lf 33538124898341) (lf 112163273244748) (lf 33538124898341) (lf 33538124898341)) (node (lf 125908377247941) (lf 927836089292013612) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 6567779555349635563528) (lf 7315726437) (lf 7315726437))) (node (node (lf 1663115) (lf 3440961) (lf 8781695110963702595632) (lf 1663115)) (node (lf 4362477615) (lf 102266258800686) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082885) (lf 8265006138411358617658) (lf 114912724082885) (lf 114912724082885)) (node (lf 8255266859) (lf 9002677718788222386190) (lf 8255266859) (lf 8255266859))) (node (node (lf 1532059) (lf 3342703) (lf 1153051259596275772) (lf 1532059)) (node (lf 31339772698647) (lf 14228062292) (lf 31339772698647) (lf 31339772698647)) (node (lf 1080987069898670284) (lf 1080980467123880020) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9372026984762366017742) (lf 6567806583544469602324) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 31339370061863) (lf 1015875) (lf 31339370061863) (lf 31339370061863)) (node (lf 68723839311917) (lf 927828392710619166) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810643) (lf 950362887279837232) (lf 1810643) (lf 1810643)) (node (lf 8389566565) (lf 1153018272636338212) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 8560136020396645777450) (lf 4630814725)) (node (lf 103915728511141) (lf 131954482577520) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 7822257252446690033710) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 6789167505832317108232) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 3490125) (lf 9002857882564526833714) (lf 96217938911371)) (node (lf 132503030849705) (lf 116560447045686) (lf 132503030849705) (lf 132503030849705)) (node (lf 100948774286038799349235726) (lf 9371846814931498893376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930605) (lf 6936741461720796839950) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 999886538786652302) (lf 3219847) (lf 1153049061915164752) (lf 999886538786652302)) (node (lf 135801968418983) (lf 8264898036627138740254) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771093) (lf 1044951121154342920) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129454063665) (lf 8707664924895688933396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 97318121824421) (lf 864783491928686632) (lf 97318121824421) (lf 97318121824421)) (node (lf 12550856879) (lf 7084333443002902364200) (lf 12550856879) (lf 12550856879)) (node (lf 6510321749) (lf 1062965522885083192) (lf 6510321749) (lf 6510321749)) (node (lf 7986798647) (lf 7674692301558441803812) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 1153051258388316202) (lf 2617368583)) (node (lf 61026184060943) (lf 131951999451166) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 7600959373956556062766) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 6936777487219280986120) (lf 16040911015) (lf 16040911015))) (node (node (lf 663567) (lf 3473751) (lf 1153029269094957112) (lf 663567)) (node (lf 133602945163411) (lf 109964048269376) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523156041) (lf 105561438748736) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218402152652) (lf 7231970431693979353102) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 95119098552453) (lf 13087522846) (lf 95119098552453) (lf 95119098552453)) (node (lf 12886417590) (lf 783713204634501150) (lf 12886417590) (lf 12886417590)) (node (lf 1777863) (lf 1062965520469164052) (lf 1777863) (lf 1777863)) (node (lf 132507057856721) (lf 1153035863748902932) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101716705222793) (lf 918841538850160698) (lf 101716705222793) (lf 101716705222793)) (node (lf 1581121) (lf 8855301938875533361192) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 1062965523690389572) (lf 1843423) (lf 1843423)) (node (lf 2056315) (lf 9003074047650059616292) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4899282953) (lf 3375413) (lf 8560136023695180660784) (lf 4899282953)) (node (lf 11745452199) (lf 11275305000) (lf 11745452199) (lf 11745452199)) (node (lf 5167996939) (lf 1144009971320455214) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404841) (lf 9002857859474782650376) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14295408787) (lf 3228003) (lf 8560172059089269456956) (lf 14295408787)) (node (lf 7852154901) (lf 139651399532616) (lf 7852154901) (lf 7852154901)) (node (lf 62128917192777) (lf 1144024264971616328) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332567834670) (lf 1153049057485979662) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 127005338443943) (lf 13826023502) (lf 127005338443943) (lf 127005338443943)) (node (lf 12550824091) (lf 7379562407478526738462) (lf 12550824091) (lf 12550824091)) (node (lf 8120901717) (lf 140751649669156) (lf 8120901717) (lf 8120901717)) (node (lf 7852679219) (lf 7231889378995314442276) (lf 7852679219) (lf 7852679219))) (node (node (lf 90068884532267569981440010) (lf 1144019866924613667) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1153027620096901296) (lf 8855364989270316662824) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925349) (lf 6493893499862860808200) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675216444) (lf 7231970444888118886438) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1597575) (lf 9445881521099734106334) (lf 1153018273038991402) (lf 1597575)) (node (lf 59926672416805) (lf 1008922877850550356) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670170696942895236) (lf 8855446056262632734764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 7674584199774221926408) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3195205) (lf 9003074054247129382960) (lf 13624500363)) (node (lf 3288703017) (lf 113261375242286) (lf 3288703017) (lf 3288703017)) (node (lf 121510062301381) (lf 1008908579166224442) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726091) (lf 6789140487533087719438) (lf 15906726091) (lf 15906726091))) (node (node (lf 12550627475) (lf 3457393) (lf 8707800059272789360708) (lf 12550627475)) (node (lf 11437512781245968695318) (lf 15033368672) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1745107) (lf 123153624793184) (lf 1745107) (lf 1745107)) (node (lf 9372026984762097385646) (lf 9002776801278559600660) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 57728185999399) (lf 774708756708950046) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953559213) (lf 8855392005370522796062) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 1004417077924724784) (lf 1827027) (lf 1827027)) (node (lf 16443654356) (lf 8707664933691781955620) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 1153024870108856362) (lf 13221568645)) (node (lf 15906250925) (lf 139651063988348) (lf 15906250925) (lf 15906250925)) (node (lf 57729259970569) (lf 837765196524503086) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 8560054936911655288840) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955783) (lf 3457359) (lf 1153049059901898802) (lf 113810124955783)) (node (lf 132504104607917) (lf 12214829110) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405666967755) (lf 918839885421969472) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630630988) (lf 6567833601843698991118) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 794689) (lf 3441021) (lf 1153055658985029712) (lf 794689)) (node (lf 1515577) (lf 6862963501421172195358) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 140751649439752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312604388730732592) (lf 7674674278363839266836) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 101716705222823) (lf 1008898686447255592) (lf 101716705222823) (lf 101716705222823)) (node (lf 17114292399) (lf 8264925063722461151272) (lf 17114292399) (lf 17114292399)) (node (lf 8389369941) (lf 1004417078730031164) (lf 8389369941) (lf 8389369941)) (node (lf 17114783927) (lf 9002857874867945439268) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10134560903) (lf 3227943) (lf 8707664940288851722288) (lf 10134560903)) (node (lf 61026049777679) (lf 94569274638376) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668971721) (lf 9371846805035894243374) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 6936804508817045258248) (lf 1908841) (lf 1908841))) (node (node (lf 5436219401) (lf 3440987) (lf 1153035866164822072) (lf 5436219401)) (node (lf 1089971177395601554) (lf 123158187999296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412361) (lf 8855355999663247949896) (lf 53331750412361) (lf 53331750412361)) (node (lf 1067481769849749676) (lf 8781496933888400261134) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1026915284316102818) (lf 11678277678) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1531963) (lf 7084369466302363254814) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 950352990869733412) (lf 2023635) (lf 2023635)) (node (lf 132507057660081) (lf 1153055654958497812) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6789194545579406164104) (lf 107214866939962) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4362543153) (lf 7527172394363048755240) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 1044957723055947856) (lf 1843297) (lf 1843297)) (node (lf 8523833459) (lf 6494019617145101828134) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 92368171745412) (lf 3408183) (lf 1153024870511509552) (lf 92368171745412)) (node (lf 16040452267) (lf 102266124582956) (lf 16040452267) (lf 16040452267)) (node (lf 15772278987) (lf 9371783759039157452854) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 8707745983091911983112) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3691241495) (lf 3211625) (lf 1153029269363392572) (lf 3691241495)) (node (lf 3825508373) (lf 131955086458956) (lf 3825508373) (lf 3825508373)) (node (lf 114912858317001) (lf 8855446073854818779212) (lf 114912858317001) (lf 114912858317001)) (node (lf 110621361574202983892762670) (lf 9003083042754686468110) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 127005875364007) (lf 15033172035) (lf 127005875364007) (lf 127005875364007)) (node (lf 102816351084699) (lf 8265006123018195828766) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 1004399485335765034) (lf 15101272277) (lf 15101272277)) (node (lf 16443662515) (lf 8781415881189735350308) (lf 16443662515) (lf 16443662515))) (node (node (lf 129205167038635) (lf 927851487487967304) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663171) (lf 7600842279266732589100) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 7674485120582419595272) (lf 1925351) (lf 1925351)) (node (lf 2089087) (lf 8781496947082539794470) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 90119) (lf 14093884496544902529118) (lf 1153051258119880742) (lf 90119)) (node (lf 8633859947400709554314) (lf 109964250021960) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 9371765739143089799212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 6936642379230459625480) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3391803) (lf 1153029268558086192) (lf 2885804043)) (node (lf 16040452239) (lf 116559775957036) (lf 16040452239) (lf 16040452239)) (node (lf 59928820162629) (lf 8265096208204882935862) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110232232) (lf 9002947931467330224136) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12282159239) (lf 3195245) (lf 1153035866433257532) (lf 12282159239)) (node (lf 7852236821) (lf 123159127523406) (lf 7852236821) (lf 7852236821)) (node (lf 132506252353743) (lf 8855446074954330406990) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058031) (lf 6789140490831622602772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8486322021408760414342) (lf 16107724912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738222026797) (lf 8855337962174994251806) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007709) (lf 950367284923760682) (lf 1007709) (lf 1007709)) (node (lf 2007157) (lf 6936768495413189017636) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 141304291786976) (lf 1153019372550635562) (lf 1597587)) (node (lf 97318390292645) (lf 1080987068958376032) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512007) (lf 1144008871808827436) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 6494001586253917896712) (lf 6778560549) (lf 6778560549))) (node (node (lf 1679533) (lf 3408201) (lf 8707691962986127622194) (lf 1679533)) (node (lf 7583703081) (lf 11677958190) (lf 7583703081) (lf 7583703081)) (node (lf 14832738501) (lf 1144016568390189114) (lf 14832738501) (lf 14832738501)) (node (lf 16846250155) (lf 8781388847497343172622) (lf 16846250155) (lf 16846250155))) (node (node (lf 1810581) (lf 3375481) (lf 1153049061109858372) (lf 1810581)) (node (lf 135802102669491) (lf 139654083887216) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972254741) (lf 950349690455752712) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946225) (lf 7674638249566820237332) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31338833158153) (lf 1080971123556745246) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114341563) (lf 1008893186271871006) (lf 17114341563) (lf 17114341563)) (node (lf 2056403) (lf 1071972721602969648) (lf 2056403) (lf 2056403)) (node (lf 8121147507) (lf 7674674287159932289060) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 8560226092389193351210) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 102265185058846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99135754527527676485861384) (lf 7822284274044454305838) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986798631) (lf 6936768480020026228744) (lf 7986798631) (lf 7986798631))) (node (node (lf 927837190347636870) (lf 3424597) (lf 7674692312553558081592) (lf 927837190347636870)) (node (lf 1080969475564880040) (lf 113262180548666) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 131405532717199) (lf 9371873836529263165504) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057873101) (lf 9002803819577788989454) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1351843) (lf 3383707) (lf 1153055660595642472) (lf 1351843)) (node (lf 66524279136297) (lf 8264916051025648255006) (lf 66524279136297) (lf 66524279136297)) (node (lf 680007) (lf 140747018493966) (lf 680007) (lf 680007)) (node (lf 141303419363561) (lf 7674692292762348781588) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 128104447402121) (lf 927848737165393964) (lf 128104447402121) (lf 128104447402121)) (node (lf 17114194079) (lf 837761897721184296) (lf 17114194079) (lf 17114194079)) (node (lf 14832804045) (lf 1062952873400983612) (lf 14832804045) (lf 14832804045)) (node (lf 66528306077753) (lf 8560226089090658467876) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13355835527) (lf 3244331) (lf 8560118009296671146032) (lf 13355835527)) (node (lf 131403519221931) (lf 109962437656616) (lf 131403519221931) (lf 131403519221931)) (node (lf 7969930299079227113608) (lf 927837189072076846) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 9002839845076273135624) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10403094675) (lf 3440993) (lf 8781713129760258621496) (lf 10403094675)) (node (lf 3825623061) (lf 112163608428616) (lf 3825623061) (lf 3825623061)) (node (lf 7583965263) (lf 954873080219074632) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574799) (lf 8707800029585975410702) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 30239724216359) (lf 12885426211) (lf 30239724216359) (lf 30239724216359)) (node (lf 94905178115550791936065562) (lf 9371765731446508404766) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2023623) (lf 950362886474530852) (lf 2023623) (lf 2023623)) (node (lf 9445818464107210014928) (lf 7674593222366639472676) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8560118009301034107016) (lf 954870336271843392) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12953526449) (lf 900812292772921384) (lf 12953526449) (lf 12953526449)) (node (lf 1153045214564942040) (lf 1071986467847127148) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 16846315707) (lf 6936768496512700645414) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1138821) (lf 141304358953199) (lf 6936768498711723900970) (lf 1138821)) (node (lf 26941055131685) (lf 954875284275494988) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377215173) (lf 7527172396562072010796) (lf 125908377215173) (lf 125908377215173)) (node (lf 1597603) (lf 6125057697579801018376) (lf 1597603) (lf 1597603))) (node (node (lf 1171595) (lf 3350935) (lf 9002947953457562779696) (lf 1171595)) (node (lf 3288719405) (lf 11543740460) (lf 3288719405) (lf 3288719405)) (node (lf 12249124504285802504266) (lf 9371954895824997842998) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315742795) (lf 1153051256106614792) (lf 7315742795) (lf 7315742795))) (node (node (lf 1302683) (lf 3162479) (lf 1153049060572987452) (lf 1302683)) (node (lf 11363716799950965997588) (lf 139651802185806) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 132506252353737) (lf 1008922873085821012) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485263) (lf 9002749779680795328532) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 31338833174565) (lf 1597560) (lf 31338833174565) (lf 31338833174565)) (node (lf 68723570860077) (lf 918821193455861790) (lf 68723570860077) (lf 68723570860077)) (node (lf 1007643) (lf 1098994318964588586) (lf 1007643) (lf 1007643)) (node (lf 68727597867093) (lf 8707655926492527198244) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 4630585349) (lf 1157564758318907584) (lf 1153022671085568042) (lf 4630585349)) (node (lf 130303739125925) (lf 123158389555296) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 7379535394676855488558) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 8560036922513145774088) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301854223) (lf 3391821) (lf 8560136024794692288562) (lf 5301854223)) (node (lf 106114751783085) (lf 109963377180726) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695823) (lf 8855337980866691924032) (lf 1695823) (lf 1695823)) (node (lf 68726792478797) (lf 7674593210272011567118) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10551960965571011592206) (lf 3473785) (lf 1153055658179723332) (lf 10551960965571011592206)) (node (lf 101717107859607) (lf 6420223629252828135454) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 1004399483054063624) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 6789203541226405904404) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 57728186064937) (lf 1144021518340046878) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953444511) (lf 9372026940224896368670) (lf 12953444511) (lf 12953444511)) (node (lf 2056347) (lf 140752455073840) (lf 2056347) (lf 2056347)) (node (lf 8523800691) (lf 9002839860469435924516) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 1153049059365027882) (lf 1543577607)) (node (lf 61026184060971) (lf 113260301500446) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455614601) (lf 864786794288775214) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 8707655911099364409352) (lf 15638257863) (lf 15638257863))) (node (node (lf 3288457225) (lf 3359063) (lf 9002857885863061717048) (lf 3288457225)) (node (lf 7718002739) (lf 12483231802) (lf 7718002739) (lf 7718002739)) (node (lf 8781650092566125265038) (lf 8855446067257749012544) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823917) (lf 8560117990604973473806) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1351717) (lf 3506559) (lf 1351717) (lf 1351717)) (node (lf 66524816023593) (lf 9371720695450234617886) (lf 66524816023593) (lf 66524816023593)) (node (lf 103367511432038938879508502) (lf 950356288330924052) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419363505) (lf 1153024868632461332) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101716168319113) (lf 1008906383028650038) (lf 101716168319113) (lf 101716168319113)) (node (lf 1144019870952046750) (lf 7600923341861002149928) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 778319) (lf 140751649865788) (lf 778319) (lf 778319)) (node (lf 113643491687329514818043960) (lf 8707908128071660404772) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1122313) (lf 3522863) (lf 1153022671488221232) (lf 1122313)) (node (lf 11879702671) (lf 123156577386536) (lf 11879702671) (lf 11879702671)) (node (lf 8560262142083443753096) (lf 9371954891426951331886) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751456828358694338600) (lf 8560136001704948105224) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1220629) (lf 3539297) (lf 1153052358839484472) (lf 1220629)) (node (lf 7852236851) (lf 131954818023496) (lf 7852236851) (lf 7852236851)) (node (lf 62128917192781) (lf 1080973870054113352) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291535) (lf 8707908115977032499214) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 88859811120682653817520134) (lf 13423370312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103916399648939) (lf 8855274911780210950174) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777753) (lf 1062965521542905892) (lf 1777753) (lf 1777753)) (node (lf 9445818464106941382832) (lf 6567806592340562624548) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 90068884532267570048622626) (lf 107215269593152) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 141300197728441) (lf 8855355982071061905448) (lf 141300197728441) (lf 141300197728441)) (node (lf 876647) (lf 140753863868499) (lf 876647) (lf 876647)) (node (lf 68727329366077) (lf 6936804525309719674918) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1138823) (lf 17114816759) (lf 8707655929791062081578) (lf 1138823)) (node (lf 59926403964965) (lf 112163273277516) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172896167502018) (lf 927836089560449068) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 6789140484234552836104) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3522881) (lf 9003056039848619868208) (lf 11476787339)) (node (lf 62126769446959) (lf 105564793733166) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432139) (lf 9371846811632964010042) (lf 14027432139) (lf 14027432139)) (node (lf 7181262891) (lf 1153002877996924942) (lf 7181262891) (lf 7181262891))) (node (node (lf 10671579283) (lf 3375473) (lf 9003083068043453907004) (lf 10671579283)) (node (lf 65424767508519) (lf 14228095060) (lf 65424767508519) (lf 65424767508519)) (node (lf 1080987069898670280) (lf 9372026969911710318676) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372026984762366017710) (lf 6789167512429386874900) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 26940786663433) (lf 1597564) (lf 26940786663433) (lf 26940786663433)) (node (lf 8389107757) (lf 927828392979054622) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 1004406082808283184) (lf 1810635) (lf 1810635)) (node (lf 8389566549) (lf 6789203550022498926628) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1122437) (lf 3227907) (lf 8707709972986590625834) (lf 1122437)) (node (lf 11879686309) (lf 1144046259834699888) (lf 11879686309) (lf 11879686309)) (node (lf 57729796874309) (lf 8264979110216524578862) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 6936741458422261956616) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124955787) (lf 3359055) (lf 1153024870645727282) (lf 113810124955787)) (node (lf 132504104607919) (lf 123157516910646) (lf 132504104607919) (lf 132504104607919)) (node (lf 100949364644900102929465358) (lf 8265060184905422045248) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 7674611224670521081870) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 532511) (lf 3375485) (lf 8781713142954398154832) (lf 532511)) (node (lf 12282290327) (lf 8855193846986918133790) (lf 12282290327) (lf 12282290327)) (node (lf 134704470204565) (lf 1044957718224109576) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510992464) (lf 9002812830075578630164) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 101716168335525) (lf 900827139132686376) (lf 101716168335525) (lf 101716168335525)) (node (lf 12550856863) (lf 7379481348182792060968) (lf 12550856863) (lf 12550856863)) (node (lf 6510321741) (lf 1099000916973879352) (lf 6510321741) (lf 6510321741)) (node (lf 17114783987) (lf 8560136017098110894116) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617434119) (lf 3326245) (lf 1153055656434892842) (lf 2617434119)) (node (lf 25841409253391) (lf 10604183582) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 7822320302841473335342) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 7674647250169005228040) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436219407) (lf 3490135) (lf 8560226100085774745656) (lf 5436219407)) (node (lf 133603213598867) (lf 112163071557696) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412365) (lf 1144019866925072448) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218402152620) (lf 7674692289463813898254) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 125905692598437) (lf 11275624488) (lf 125905692598437) (lf 125905692598437)) (node (lf 12416630952) (lf 783713204902936606) (lf 12416630952) (lf 12416630952)) (node (lf 2023641) (lf 1099000914557960212) (lf 2023641) (lf 2023641)) (node (lf 132507057856689) (lf 1153049057888632852) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 128105521225897) (lf 954870335869190202) (lf 128105521225897) (lf 128105521225897)) (node (lf 35738222010417) (lf 864783495485456424) (lf 35738222010417) (lf 35738222010417)) (node (lf 1827023) (lf 140751649931332) (lf 1827023) (lf 1827023)) (node (lf 8523849851) (lf 1153051257985663012) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9740205152082650513412) (lf 3424565) (lf 8707709976285125509168) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 139649252048936) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893214411) (lf 7527109351664846848054) (lf 13893214411) (lf 13893214411)) (node (lf 128108608430249) (lf 1153024867827154952) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295408773) (lf 3309923) (lf 8707746011679214305340) (lf 14295408773)) (node (lf 4094107685) (lf 113263388508236) (lf 4094107685) (lf 4094107685)) (node (lf 6510223433) (lf 8265069198701746569292) (lf 6510223433) (lf 6510223433)) (node (lf 110620845065368920025317422) (lf 8781713106670514438158) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 100616656707719) (lf 14228676692) (lf 100616656707719) (lf 100616656707719)) (node (lf 16845856947) (lf 7527136360068471586846) (lf 16845856947) (lf 16845856947)) (node (lf 6510288969) (lf 140752454975524) (lf 6510288969) (lf 6510288969)) (node (lf 111830139851395719213236274) (lf 7674611236765148987428) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 102816082665643) (lf 1144019866924638272) (lf 102816082665643) (lf 102816082665643)) (node (lf 565315) (lf 8855446054063609479208) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 6567680476157833232392) (lf 1990885) (lf 1990885)) (node (lf 14020088513050138345532) (lf 7674692302657953431590) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1204363) (lf 141304358904033) (lf 6789203553321033809962) (lf 1204363)) (node (lf 59927477755949) (lf 1080980471888609364) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172895966150788) (lf 1080958476622889004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 8560027915313891016712) (lf 7315693637) (lf 7315693637))) (node (node (lf 1417355) (lf 3227973) (lf 1153051258790969392) (lf 1417355)) (node (lf 4362477613) (lf 116559910174766) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323589) (lf 1008908579434659898) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 6936714440123032567822) (lf 15906726059) (lf 15906726059))) (node (node (lf 12550627467) (lf 3482023) (lf 9002947964452679057476) (lf 12550627467)) (node (lf 11437512781245968597014) (lf 15033401440) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1728707) (lf 1144037459111116896) (lf 1728707) (lf 1728707)) (node (lf 9372022478413690945710) (lf 1153014973027663892) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 57727112241161) (lf 878296495940796446) (lf 57727112241161) (lf 57727112241161)) (node (lf 105565801365676) (lf 954849990474891294) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827019) (lf 1044951123838697520) (lf 1827019) (lf 1827019)) (node (lf 134706416615636) (lf 8781451909986754379812) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1220741) (lf 3514795) (lf 7674728333653995716650) (lf 1220741)) (node (lf 12684992677) (lf 92369580261406) (lf 12684992677) (lf 12684992677)) (node (lf 57729796874249) (lf 9371783754641110941742) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 8707628889501600137224) (lf 7449944167) (lf 7449944167))) (node (node (lf 113811198697607) (lf 3490127) (lf 9003074055346641010738) (lf 113811198697607)) (node (lf 132504104607913) (lf 139650191573046) (lf 132504104607913) (lf 132504104607913)) (node (lf 114912858300559) (lf 8265069192104676802624) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824881924623630630956) (lf 6789194530728616263694) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 303139) (lf 3473789) (lf 8781713156148537688168) (lf 303139)) (node (lf 4362543159) (lf 7379472335485979164702) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 140752454746120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 8707691946493453205524) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 97318121824393) (lf 107213659013160) (lf 97318121824393) (lf 97318121824393)) (node (lf 17114292383) (lf 783718702461075496) (lf 17114292383) (lf 17114292383)) (node (lf 8389369933) (lf 1044951124644003900) (lf 8389369933) (lf 8389369933)) (node (lf 16577781943) (lf 1153024869706203172) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208302727) (lf 3309863) (lf 9002812845468741419056) (lf 11208302727)) (node (lf 11142328842871013425166) (lf 95668786282536) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 119311039013001) (lf 7822338317239982850094) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642343) (lf 7231952413996934955016) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 663601) (lf 3490139) (lf 8707908139066776682552) (lf 663601)) (node (lf 1089973376418857106) (lf 131954281152576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843434569) (lf 918844283200045128) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994217999302828) (lf 9002857862773317533710) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 8412490009117514285188) (lf 13087653934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 33539064487979) (lf 7527091324072197799966) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728663) (lf 1004396186398179364) (lf 1728663) (lf 1728663)) (node (lf 141303419314385) (lf 6272640672762163413028) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 8560118009301034123428) (lf 102265521143866) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1441187618913452080) (lf 7600959370658021179432) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 12986944728738600517712) (lf 1062977069569114216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523833403) (lf 6936741474914936373286) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 109960357789828) (lf 3424567) (lf 7674728336952530599984) (lf 109960357789828)) (node (lf 131403384971407) (lf 105564659515436) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893197963) (lf 8265006136212335362102) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461640) (lf 1153029265873731592) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671546515) (lf 3228009) (lf 8560226102284798001212) (lf 10671546515)) (node (lf 7852204069) (lf 13691191372) (lf 7852204069) (lf 7852204069)) (node (lf 123709085573325) (lf 1008918475039309900) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735787) (lf 1153055654555844622) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 127005338427527) (lf 15033983072) (lf 127005338427527) (lf 127005338427527)) (node (lf 138001260109995) (lf 8855301933377975222302) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 950357389318963242) (lf 14564368585) (lf 14564368585)) (node (lf 16846348531) (lf 9002776810074652622884) (lf 16846348531) (lf 16846348531))) (node (node (lf 102816082649227) (lf 954873085252239432) (lf 102816082649227) (lf 102816082649227)) (node (lf 1613893) (lf 9371729710346070769708) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 8559928836122088685576) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902529118) (lf 1153024869840420902) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 548871) (lf 141304358985975) (lf 1153055656166457382) (lf 548871)) (node (lf 8633913990596238000266) (lf 1144024269602144328) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 97926681115943859833552900) (lf 8855274919476792344620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 7674512142180183867400) (lf 1925283) (lf 1925283))) (node (node (lf 5033287691) (lf 3440955) (lf 8560226095687728234544) (lf 5033287691)) (node (lf 8781442908838841073806) (lf 123156845821996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 954863184882860086) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992018976014504) (lf 1153035862943596552) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 819742003734659206) (lf 3244397) (lf 8707908141265799938108) (lf 819742003734659206)) (node (lf 7852040213) (lf 131955220676686) (lf 7852040213) (lf 7852040213)) (node (lf 123709085556937) (lf 1008919574550937678) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 6936714443421567451156) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8486322024707295297670) (lf 983075) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 68723839311931) (lf 900806794946347038) (lf 68723839311931) (lf 68723839311931)) (node (lf 761883) (lf 950373881993625642) (lf 761883) (lf 761883)) (node (lf 68727597867123) (lf 7231916400593078714404) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 7158066364012550996100) (lf 141304291786944) (lf 6936804527508742930474) (lf 7158066364012550996100)) (node (lf 11879686315) (lf 123156242038880) (lf 11879686315) (lf 11879686315)) (node (lf 15503843527) (lf 6863008546213539004462) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 6789149491433807593480) (lf 15906709733) (lf 15906709733))) (node (node (lf 112161729888388) (lf 3424585) (lf 8781478939281100046386) (lf 112161729888388)) (node (lf 7583834161) (lf 139649654702126) (lf 7583834161) (lf 7583834161)) (node (lf 15906480325) (lf 7600959383852160712768) (lf 15906480325) (lf 15906480325)) (node (lf 15772246187) (lf 9002749776382260445198) (lf 15772246187) (lf 15772246187))) (node (node (lf 1810621) (lf 3408249) (lf 9003074065242245660740) (lf 1810621)) (node (lf 12416639143) (lf 1015928) (lf 12416639143) (lf 12416639143)) (node (lf 64327135043605) (lf 1004392885984198664) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 8707655917696434176020) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 57728185999397) (lf 107212987891742) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953510063) (lf 9371954882630858309662) (lf 12953510063) (lf 12953510063)) (node (lf 1728667) (lf 1098994319367241776) (lf 1728667) (lf 1728667)) (node (lf 8523817079) (lf 8560118002699601379364) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221798021) (lf 3522833) (lf 8707800044979138199594) (lf 13221798021)) (node (lf 1433647) (lf 105563719991326) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 8265006131814288850990) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 7231916385199915925512) (lf 6912794663) (lf 6912794663))) (node (node (lf 927837191354310794) (lf 3473749) (lf 8560136028093227171896) (lf 927837191354310794)) (node (lf 1080969475564863656) (lf 116560715481146) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8781650092566125297862) (lf 8265096213702441074752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 1153018271159943182) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1368227) (lf 3408255) (lf 1153052362329145452) (lf 1368227)) (node (lf 4362543145) (lf 8855211861385427648542) (lf 4362543145) (lf 4362543145)) (node (lf 974919) (lf 140751649488910) (lf 974919) (lf 974919)) (node (lf 132507192074449) (lf 8707709960891962720276) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101716705222821) (lf 1080971124496269356) (lf 101716705222821) (lf 101716705222821)) (node (lf 864793395251757214) (lf 9371783751342576058408) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1810645) (lf 1062972120223285308) (lf 1810645) (lf 1810645)) (node (lf 13872496543863466164312) (lf 8707800041680603316260) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11208417415) (lf 3326251) (lf 8707691961886615994416) (lf 11208417415)) (node (lf 11879702695) (lf 112161460944936) (lf 11879702695) (lf 11879702695)) (node (lf 8560226109437932765320) (lf 9371873826633658515502) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 1153022668803866632) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013707411) (lf 3473761) (lf 9003074058645175894072) (lf 12013707411)) (node (lf 7852204083) (lf 113263120072776) (lf 7852204083) (lf 7852204083)) (node (lf 53331750395977) (lf 954873080487510088) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574767) (lf 8781587005880947834894) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 88858040197222780681601030) (lf 12886237248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685107379) (lf 7084387480700872769566) (lf 12685107379) (lf 12685107379)) (node (lf 1630359) (lf 1004406082002976804) (lf 1630359) (lf 1630359)) (node (lf 9445818464107210014896) (lf 8560036937906308562980) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1400875) (lf 1008911880586788928) (lf 1400875) (lf 1400875)) (node (lf 17248559289) (lf 9371846801737359360040) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564942032) (lf 1099008065611399276) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 16846250171) (lf 8560081975002093977638) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204357) (lf 17249067255) (lf 7231916403891613597738) (lf 1204357)) (node (lf 33538393350187) (lf 1008918479804039244) (lf 33538393350187) (lf 33538393350187)) (node (lf 117111478853765) (lf 8265060173910305767468) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 6272631650169745866760) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1269899) (lf 3375425) (lf 1153035865627951152) (lf 1269899)) (node (lf 3288719401) (lf 139649520484396) (lf 3288719401) (lf 3288719401)) (node (lf 12249124504285601153092) (lf 100063880609846) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315742763) (lf 1153052355618258952) (lf 7315742763) (lf 7315742763))) (node (node (lf 1269907) (lf 3211631) (lf 8781713131959281877052) (lf 1269907)) (node (lf 1499191) (lf 123159530176596) (lf 1499191) (lf 1499191)) (node (lf 1008921229322191048) (lf 9371954912317672259668) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203773452495) (lf 1153011674492731412) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 22542605918217) (lf 1015843) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362575917) (lf 9371864810638310735902) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608356753915930) (lf 1099000916034355242) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389599349) (lf 8781442902787499622436) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 2483200005) (lf 141303352131776) (lf 7231970447087142141994) (lf 2483200005)) (node (lf 12684992683) (lf 1144037461594194016) (lf 12684992683) (lf 12684992683)) (node (lf 57729259987013) (lf 7527109347266800336942) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 1153012773199069192) (lf 16443613413) (lf 16443613413))) (node (node (lf 5301985295) (lf 3440973) (lf 8707709977384637136946) (lf 5301985295)) (node (lf 132503030849709) (lf 112162400469046) (lf 132503030849709) (lf 132503030849709)) (node (lf 61028331806735) (lf 900825486644019264) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722662989) (lf 8560036925811680657422) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10671579279) (lf 3506553) (lf 8707908152260916215888) (lf 10671579279)) (node (lf 135802102669479) (lf 7379454321087469649950) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 950362884595482632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722695729) (lf 6936777493816350752788) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 57727649128457) (lf 864783491727163427) (lf 57727649128457) (lf 57727649128457)) (node (lf 17114341551) (lf 86869741076510) (lf 17114341551) (lf 17114341551)) (node (lf 9224371956932425629850) (lf 1071972721737187378) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7986896951) (lf 1153022670682914852) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 8781713122063677227050) (lf 2617319431)) (node (lf 26941189316623) (lf 116558836432926) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 9371810776238875213870) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 9002803816279254106120) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435940873) (lf 3408215) (lf 1153024871048380472) (lf 5435940873)) (node (lf 102816619585683) (lf 12483264570) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 1008911877701107776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057627309) (lf 9002839848374808018958) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3020234789) (lf 3539327) (lf 3020234789) (lf 3020234789)) (node (lf 106115288719529) (lf 7084333437505344225310) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777875) (lf 1004399483859370004) (lf 1777875) (lf 1777875)) (node (lf 132507191877809) (lf 1153029266679037972) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 128105521160357) (lf 864793393975787578) (lf 128105521160357) (lf 128105521160357)) (node (lf 1144019870683611294) (lf 7822284270745919422504) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 1040479) (lf 140750105600060) (lf 1040479) (lf 1040479)) (node (lf 13872496543862660726840) (lf 1153049058962374692) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4899020807) (lf 3178801) (lf 7231970450385677025328) (lf 4899020807)) (node (lf 16040468655) (lf 131952670539816) (lf 16040468655) (lf 16040468655)) (node (lf 1663051) (lf 1080959576402952238) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 8707709954294892953608) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5704425491) (lf 3162467) (lf 1153055657374416952) (lf 5704425491)) (node (lf 3422855189) (lf 13422755912) (lf 3422855189) (lf 3422855189)) (node (lf 6510223437) (lf 109959485259848) (lf 6510223437) (lf 6510223437)) (node (lf 69826438094895) (lf 8781695092272004923406) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 100617059377319) (lf 13691543628) (lf 100617059377319) (lf 100617059377319)) (node (lf 138001394393267) (lf 837756400163045406) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288981) (lf 1062972118612672548) (lf 6510288981) (lf 6510288981)) (node (lf 9445818463007429755056) (lf 6789167521225479897124) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 90068884478223274941366282) (lf 105564056027200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 141300197728433) (lf 9371864816135868874792) (lf 141300197728433) (lf 141300197728433)) (node (lf 106994141370981130044981282) (lf 140753864646772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675347548) (lf 8560118003799113007142) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204359) (lf 17114816751) (lf 8781442906086034505770) (lf 1204359)) (node (lf 59927477723179) (lf 1144026468625399884) (lf 59927477723179) (lf 59927477723179)) (node (lf 7822338331541218279556) (lf 8855392013067104190508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 6936714436824497684488) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3547567) (lf 1153049059767681072) (lf 13624270987)) (node (lf 7583703087) (lf 109962840309806) (lf 7583703087) (lf 7583703087)) (node (lf 13758980293) (lf 927843786141843514) (lf 13758980293) (lf 13758980293)) (node (lf 16040960235) (lf 6272631653468280750094) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671579275) (lf 3408241) (lf 1153052359107919932) (lf 10671579275)) (node (lf 30239992635415) (lf 139652204838996) (lf 30239992635415) (lf 30239992635415)) (node (lf 1080987069898653896) (lf 116556555026516) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8855513644349823500462) (lf 6936741465019331723284) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 57727649128487) (lf 17046986878) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953559227) (lf 9371873817837565493278) (lf 12953559227) (lf 12953559227)) (node (lf 2056413) (lf 950367285326413872) (lf 2056413) (lf 2056413)) (node (lf 134706416615636) (lf 6936777502612443775012) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 8781496949281563050026) (lf 10000343173)) (node (lf 130304007577765) (lf 13087244408) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 8855274920576303972398) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 7231889363602151653384) (lf 16443547813) (lf 16443547813))) (node (node (lf 113811198697611) (lf 3408207) (lf 9002947954557074407474) (lf 113811198697611)) (node (lf 106114751766697) (lf 131953610063926) (lf 106114751766697) (lf 106114751766697)) (node (lf 100949364644900102929432590) (lf 8855355995265201438784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792429645) (lf 8560054940210190172174) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 794655) (lf 3391869) (lf 1153051260938453072) (lf 794655)) (node (lf 16577388711) (lf 756691606870229022) (lf 16577388711) (lf 16577388711)) (node (lf 9003002018649834406084) (lf 1062965519663857672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510795824) (lf 1153019371074240532) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 92919941079177) (lf 918841537642201128) (lf 92919941079177) (lf 92919941079177)) (node (lf 17114292407) (lf 7527055300772736909352) (lf 17114292407) (lf 17114292407)) (node (lf 8389402717) (lf 950367286131720252) (lf 8389402717) (lf 8389402717)) (node (lf 16577880247) (lf 8707709969688055742500) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 6789203556619568693296) (lf 4765048839)) (node (lf 61026049810471) (lf 10604216350) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906181) (lf 8855337970971087274030) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 9002812823478508863496) (lf 15503777959) (lf 15503777959))) (node (node (lf 401417) (lf 3359067) (lf 8707800052675719594040) (lf 401417)) (node (lf 837769598262853778) (lf 113262583201856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843434573) (lf 7600977402648716738632) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855504637150434525356) (lf 8560136005003482988558) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 125905424130181) (lf 11543085091) (lf 125905424130181) (lf 125905424130181)) (node (lf 105565532897448) (lf 9371729702649489375262) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777815) (lf 140751649538068) (lf 1777815) (lf 1777815)) (node (lf 141303419347153) (lf 9003074038853966594068) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 128104984289417) (lf 1008908582051905594) (lf 128104984289417) (lf 128104984289417)) (node (lf 4362575929) (lf 864783495753891880) (lf 4362575929) (lf 4362575929)) (node (lf 2089183) (lf 140752455237700) (lf 2089183) (lf 2089183)) (node (lf 8389615731) (lf 1153052357497307172) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 110512261111943) (lf 3522869) (lf 8781496952580097933360) (lf 110512261111943)) (node (lf 131403384971431) (lf 95669054717996) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 7822257256844736544822) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388457) (lf 7674728314962298044424) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 116558232961156) (lf 3342691) (lf 8781532987974186729532) (lf 116558232961156)) (node (lf 4094107669) (lf 116561923440716) (lf 4094107669) (lf 4094107669)) (node (lf 7583965257) (lf 8855365009061525962828) (lf 7583965257) (lf 7583965257)) (node (lf 110621361578709332567638062) (lf 9003074035555431710734) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 127004935774343) (lf 15033172003) (lf 127004935774343) (lf 127004935774343)) (node (lf 12550758555) (lf 7600923336363444011038) (lf 12550758555) (lf 12550758555)) (node (lf 8120967257) (lf 950352991003951142) (lf 8120967257) (lf 8120967257)) (node (lf 16577896691) (lf 8560054952304818077732) (lf 16577896691) (lf 16577896691))) (node (node (lf 129204361732267) (lf 1144021520621748288) (lf 129204361732267) (lf 129204361732267)) (node (lf 1614019) (lf 1080956277868068904) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 6936615357632695353352) (lf 1876163) (lf 1876163)) (node (lf 114852565098911132447113276) (lf 8560136018197622521894) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335435) (lf 141304358904001) (lf 6936777505910978658346) (lf 1335435)) (node (lf 59927477723173) (lf 116561319755860) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302198343) (lf 9372026947921477763116) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 8707601867903835865096) (lf 7315693605) (lf 7315693605))) (node (node (lf 1679499) (lf 3293509) (lf 1153052358302613552) (lf 1679499)) (node (lf 62126769446957) (lf 123156980039726) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027432133) (lf 9371954898024021098554) (lf 14027432133) (lf 14027432133)) (node (lf 16846282987) (lf 7674584203072756809742) (lf 16846282987) (lf 16846282987))) (node (node (lf 1269909) (lf 3506545) (lf 1153035866970128452) (lf 1269909)) (node (lf 12416639155) (lf 139653010145376) (lf 12416639155) (lf 12416639155)) (node (lf 1990867) (lf 1144037459111149664) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 6567833605142233874452) (lf 1974385) (lf 1974385))) (node (node (lf 31339370061861) (lf 900827138461597726) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953542839) (lf 954849990743326750) (lf 12953542839) (lf 12953542839)) (node (lf 2056415) (lf 1044957720908464176) (lf 2056415) (lf 2056415)) (node (lf 134706416615636) (lf 9002812838871671652388) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1351813) (lf 3178761) (lf 8560172049193664806954) (lf 1351813)) (node (lf 130304812884133) (lf 94568603549726) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745161) (lf 7379562416274619760686) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 1153014972222357512) (lf 7986815079) (lf 7986815079))) (node (node (lf 113811198828687) (lf 3539279) (lf 1153051258925187122) (lf 113811198828687)) (node (lf 864788446912544936) (lf 105565599039546) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 114912858267791) (lf 8855365002464456196160) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016382146554406048989228) (lf 6936768483318561112078) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 319523) (lf 3506557) (lf 9003074085033454960744) (lf 319523)) (node (lf 8120639543) (lf 7527046288075924013086) (lf 8120639543) (lf 8120639543)) (node (lf 729159) (lf 950373880114577422) (lf 729159) (lf 729159)) (node (lf 141303419363565) (lf 9002839851673342902292) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 128104984289447) (lf 1144006675268616232) (lf 128104984289447) (lf 128104984289447)) (node (lf 12282355871) (lf 9371765736944066543656) (lf 12282355871) (lf 12282355871)) (node (lf 15101305045) (lf 1044957721713770556) (lf 15101305045) (lf 15101305045)) (node (lf 1144050111280365750) (lf 7674728330355460833316) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13355786375) (lf 3326247) (lf 1153019372953288752) (lf 13355786375)) (node (lf 97318524510375) (lf 100066832859176) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035209) (lf 8265060175009817395246) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642341) (lf 7674674271766769500168) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1225023082331226120) (lf 3318163) (lf 8781695115361749106744) (lf 1225023082331226120)) (node (lf 8929061901273685835922) (lf 12885884992) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465225) (lf 918844283468480584) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 1153024868229808142) (lf 1957999) (lf 1957999))) (node (node (lf 1026913085091496068) (lf 12215148598) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11584825526706189451290) (lf 8264961087021922041886) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1827015) (lf 950356289404665892) (lf 1827015) (lf 1827015)) (node (lf 141303419314353) (lf 6494001601647080685604) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 8560081976655523119240) (lf 900827140743299136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12953559225) (lf 8265042157312772997160) (lf 12953559225) (lf 12953559225)) (node (lf 141302345441489) (lf 1071984268823871592) (lf 141302345441489) (lf 141302345441489)) (node (lf 17114816755) (lf 8707628905994274553894) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 900812293645844612) (lf 3506487) (lf 8560172052492199690288) (lf 900812293645844612)) (node (lf 11745419407) (lf 109962706092076) (lf 11745419407) (lf 11745419407)) (node (lf 8634004080183119200394) (lf 9371846809433940754486) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461608) (lf 8560226073697495678984) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12282159251) (lf 3309929) (lf 8707800054874742849596) (lf 12282159251)) (node (lf 7852204053) (lf 13691224140) (lf 7852204053) (lf 7852204053)) (node (lf 132505178595533) (lf 9371954907919625748556) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090831) (lf 6272631656766815633428) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6715398561535624495238) (lf 16107044899) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9224218816401005428890) (lf 864777997927317534) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272265) (lf 950360687853895722) (lf 15101272265) (lf 15101272265)) (node (lf 16577880243) (lf 1153014974101405732) (lf 16577880243) (lf 16577880243))) (node (node (lf 129205167055019) (lf 1008916280780783688) (lf 129205167055019) (lf 129205167055019)) (node (lf 46734412161093) (lf 6863008545114027376684) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 8781289765007005958152) (lf 1892547) (lf 1892547)) (node (lf 1720444884832141406) (lf 1153029267886997542) (lf 1720444884832141406) (lf 1720444884832141406)))))))
set_option maxRecDepth 524288 in
private def p38482 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3952418c007028a055c00388331d0a47a41158e391d02186c8e08e49028a17d43168e7f0e5e08f473582ed060a1fb472a8e0722ce453c48191f7106221848f84863828a011c31c815e9067051431b8157807e057a003c1571caa001c72f82e123f223ca003d1f5045647d48ab81cf1cfe06d471586411d06055c72a81891c7247cc8f882cb10c620cc42c816b000e47ec7408613236547ee12091f5807e055c72a814502c218dc74282ed05e639ac42dc1231c0d20de41b885aa3670f54347886711ef17bc41d88f6a2af470472481450416455c8d98e38a2af082c8e08e49028a024401f81610be618cc1038e81043a0da473548f3828a0b941738e0711e63a12741c1571caa47040a28e83166e06d472f82e105ca0b9c7358e071d0a010c31b823d02c13a0e12391c11c9205148ab8e5f036a38ac128824f1d0637ec351809523a308ac1025157828a0b8417282e71cd6381c742822911e7010c31b816087ab1a3c0f6415782ae381c0a2804307aa05842fa914f0c6e3a1407382dd23a20d9c73543d582ae381c0c491c11c92051410591f51c720f5472f81b5039e47cc7158b371cfe0c3c8f88641229e218443188650bfa180c3b8877b106220cc41b8e8510de2164479861502d621240038dfb0bde1a443478e831d0208fc735828522ae0f6415451578e3e1c544088e8687ab47ec0ab8e07028a0f548a7877b1d0a0be48ab43d5a3f6055416883d5047e39ac17c87991d0947fe36991fd8d321a6c2d743d5a3ea38e48e091f723e2218c419885910c220c444c886f061e47ec0ab8e0707aa455e1cc8e6a87ab3a040aa820b0312470472482f907aa3a14154871f0e5e455c73f8649037238ac8af91a902ce05a421685230a6a000400385eb080a39da8f8c20b23e147ee8fa81571c0e039c0a291c505ae3a1418791f31cbe0be48fcc23d1cd547de1988b36a3e738e41058189238247ca8fac1571c0e039c0a282291cd60dc48f2d1c505ae3a148e8c2f9063e397a0abc1571c72473c114815523e9473e0a291df0be617d431b8e85060a39ac1b682dd003a081a0abd1c11c9205148f2815723670844740803f23a1055e8e7830f23ca47bc74282ff1cbe073c73f81e7238206d459b8e49028a477c2fa815723660b6c240801d014d47be0a286370ef6058400782daa3cb079c0c491c11c92082c0aa91ef1cbe06d40e78e2b166e39fc32091f71d021a3c309872f03da218441888f9120619a48b3878f23c947de11f91f59cd60c148f251cf83ce06248e091cf041647bc72f91f3836a073c7158b371cfe19040b488591066218c8f8c1ed0d1e090474051ef82aa0bfc8f2ce8523bb1dec3cc51cfa39e397c17f91e4a39f079c0c491c11c9205140da81cf1c562cdc73f864102d221644198863007e05843198e810d1e08440f651c1828a08d48e08e5f239e381c17f91dca3db24cc43151eb836647aa8e6c1b3028a097c8f6815d0be217cc8e651ed801600340c185fb040947ae11a91e9828a479e01f8158a3bb3a1431b91dca3cb3a148f1c63723bd47860a28160a3bf05148eec03f02c1476e13682c2a3b30fdc02386390831475e1fb80470c72106a8eac1450c5a056a8e9c93110c147463198160a39f010c11a91c11cbe05140b086371d0a0be40918e6aa39b060c00a8204a39715f48e4c5c70a75471e491889ca38b1dec16e51c1807e47028e1c261040147060e391bf828a05628dec145008e18e40ae51bb920e21464918850a3731a9c04d8206a36f18dc3bd82dd001e05828dac6a3040946ce30886331d021a3c39781ed23631afc8d7c8611262240a8d6c2d705b2003c2fa81608dbb16fc2bd85e28db31b642f986dc90930504029825502d503264a28848818f031c00a80c8a3531dec3ce4ce19c3639ac1808e0699af46a466b8cdb09b2338266bc4f109ca335a1a6c34d0686297a8d5c14b021e044c16e51a989ee13ac26f8cf6a34b46948a251a7809e19040b551a5a2921c848a551a38aa2153c08891a1813616ba8cfc6290f2d2e1604a869d04112cbe494892b11251a1e3438b2f170e198c5c2492d925a22a648e88a8966f38ac72482491c712cd65248a530cc22952343c687166e198459a46878cca199c5d446858d0e17c4342519d8ec60b128cdc2a705262a828ccc5d30a3615ec2b55197832e062c70e51958ba613f423a84c8a327043409951758baa45d28c8c37105be180c104518f8d4a08128c6d18d0e661cc486e518da0ca1cb4833518b86fe11b63f387e50c1d119e236855308cd46261fb85350c6a10728c3c1450c720582350c2470156461234fc6a10d3e16ba8c2ca41015e29328c1c10f0222009a8c0c8e30ce324e4461466f8ce217ac337517f9272238a8bec471091145ee23e84ce917b05140a381e0900f175c2b588070b5d20562eb856b102a16ba41ec83d117945e62ea842108ea13ec26451778ba614048bac421099945ce21085d30a0213228b8c5d30a0e17042f0516f88ea12aa8b6ce251c86066c725471b8d46082238cc71b0bf61c628b5c7bb079945a6100820502261a9435385aea2cf1a3c35e51658c7a1a4437a516382aa19e40ee51618506061a8afc6290cf94576164831aa2b71c9c3919106a2b32b7c19e8ab8a2af3a0c74087251c91455604780930b5d454e30385f322a3010c0b0514f81ce0b6a8a6c13d02a1) (ReplayFast.packedGroup 6 0x4b1620f8442923324a449589189073002446f8838a58706c47115279884249e2464c8eb1191211e44b8846a583251445a52bf8b9e1e9c95f5269829249a295fc6e70e72200c95ed26512294aee2a18541063914de28d8536a49b146c92652b98cce15e4039841f09be110a48dc91d123545b67f381b122d921b644b886ca56f140c8ba52af8f9624de9578936a56b497444852b3a54e1f2a958c46f0b5d1ff62dd87fca55f24e449347fd8faa1e9c28c85730f1a1ff2956c7d90f1e4aae1c587f2a5034a043e352a98a321e3429648c38982031a3fec52d1186232449c88eb124e251c49f87c70ffa1c843f752a78ce2249a952c34907b94a8e3c887caa5431e9c92c51cb8a36472a94fc31b10f70d8c43d88859272221294ec51907fe14a294dc7d524c54a6601a80a690f3251443c52978f1e1fca94ad265124923364a288cd0a994a4e3da87b90c1d472628d91c8a523174c286857f0bc1225644b8894a51f252c45dc91d11754a363c787caa2bb1eac19f915ca51719843589106a51315e433087cea4d7173c93552878aea13cc2ee52858a3e16ba941c64f0d014a062a38442a457146c915527f86063e8243ec92b10f949f63589148a4f7250c153894524f5494e9298942a4f7223c1ee52798e0e131a93bc7e10fbe183a93ac51f0fbe1e0a939c25920ed14ee28d853a8a6f102429b52718c4e1b52937c51b0a6d23a647588e8810710942b540818102002c041526d8fb20e1c3f9526b8dce2002440c8971101495692a88c2a4d31a74102526791c249964a28942a4c7173c3d887fea4c31ec492c525f884211aa92ec939126d231646287f3125624ea185c2c90615229646189391149496e49588c4a4b3173c3ea92510ffe495e49b92559272251a8bfd17f126d212e475884a925f23a4475892ea4a7251444752518faa1fca36ec5d30db905460198150a49f15f42e38538a49b17142048538a49711f48b951b5812209dc8da46558cae19542b54069828e195c03452498c0e17ec02e8182a3ef18d48fb52478c4e19fa922c6290cfd482e0a480912415490e10586d4a47319fc904c5fd0f313956301879890c3218442dc85b1cd521864308e55000e0ba470d485b90c239540038e1b05de216a902c69d01224812742c64f1d09470e04c85ae99c302448e1486199c2218272fc14b241133866708e5f000e386c1b39238a48317d433f523fa35616ba91ec6030da93a1603181869c0f1d54313864f037e19fa430cce11cbe001c70d82fb05fa381c4308e84a477203c3df48618296218291cc2f51cd548de3488259010a07ba91ac2690c9e06fc0ad523380c215aa918c0e705af052c16b522f810a09540f7522b8b7e14ea908c0952455474604880a699c30c7c670922d1d0a001c70d91d1242148b60a5877b05b5227e46f889ea457098c10251d18296001c70d830323a20b6a914c6270da5489e419884ca44b17d430186daa41b126425485ae99c3001c073920d19c1488e211846aa41b0d9c90652218c5e1e6290fc6290f31483618f920ca43b125c2d7521b8d1e1b0290cc64b0c1d485e1f2826d0589481e3909206a42b1094013521387ea149c20252119cd60c1c42d520f829617ec3018187002e0b7a906c14b000e386c16c82d70ef6039c74283071c0d482e1178206a413005400e81870bfa0b7a903c68b0d7948161188206a4071c7c36952018c5247728fdc71f0cfd47e62be856aa3ef14d43d0406980d206128c4c045231147d604680c091fb248c47e411d8d2e1b5208dc11d0236009a8efc62d23bd47ce4a28924a3e3219441b8848a3cf180c38a51e584ea018c10285fb030d0586324874502c147463bd8e84a39f18cc36a51c18d46051404a827d23a146de1e98352826304c406051b38e5219a28d6c6a50b5d455e4918906a2a3082c8ef441d87ee129c20e462187ea188429384069c5705148a8415f828a18b40af4b378c66242e0a2815e91e701942b5485787ee107211fc0690ad50586408871482b3051401f823d02b1056e031818282af18dc0a1c14502b5001e0b0814502ae215c0b08143000e051431b823f1d0a38e411e8e6b06ba0be472a890b1cbd215e8f481618286001c1ad814510ae058472f88f31caa0b3474282ff23590b360a291b682c3215c8f18143000e051474281611caa455c4858e6a82c3073c73f8615036a38ac32088570312050c00391c1028a0b3416482f31c0e010c0b086330c723a0473b83f5236638e459b868f02d217bc42c893311e146ce8a98143000e0d6c0a28091040d455e42b8143000e0d6c8ab8e82a35b381c02180e702c217d416e515790ae050c003835b069e0e72741c1452359242e1ad831f05b20b5c3bd80e71d0a0c14703486181ce471242bc8611caa215c8fc4861845638e40a1800706ba47e241dc83b1215215e0a1800706b6051442b80e71c0e0c1417b8e851cbe1dec18f82d890af050c003835b028a4792419c93110ad050e0a2813f0282050c7158e391caa20cc0da8e5f10c208a473582f705f2381c74280e706e24712430c13f1c5620cc0da8e5f028639540a08e39028a473c703804301ce05842fa863705ba3a141b682f91cd520ce0a0823f1c7120c60a28830847f08ac8f44007828a001c11f88318416479a11fc007028a20c4319815b02be08fc0218e6b1c0e0c141758e8523ba)) (q (ReplayFast.packedGroup 6 0x4ed626693b38aa617829ccd39908c54ec641d86be9287250c47053af8f1a1f2a9d6c00d00f94eae14b86e70e714ea604a80269227025448953a7817e133a9d2c6b10919473e34e91cea7471414385876ca7430244102539f8e164e7627f84caa73701749704c0d89de13d460653998076215a9cbc3fb0b5d4e5638384c6a727154c26353918f2a4aaa9c7d27710354e363d387caa71705bc0ee46758cea19e4307538982e2076a955c7d925554e1e3ea87a70fde1f1c3908804a70b09ac38b53838b9216ba9c0c1a120d94dfe4508854a6fb42142938f2a8e1b1c3c386860ea6f718c420c47cd8f560cfc3e64117822e02d4099442b885615aa9bcc5c3258d4dde056930aa6eb14a497e8490a6e716e48be92fd0a514dc6459894ca54f14a495387c6a6df1f6446a536da5361ec49b5c8d112914da6314920922bd222e1b1888b12814d9e3bc8798a6cb0cfc3e553638842131a9b0c66306961f4299bc6b1266e121a9afc041082d4d76020863508354d6e20f9168816702cc05c8026912f018c44b53598b92460c094516f89fe45ba9abc4b7019a1ce2940c8a711de4a029aac63910ad4d4e2c98128a6a322ec473534f8b1612329a6c05d03b94d2e1fe878524dd4d2628d85af0a72010424b9328a68f4acc29652cfa59e1f2a9a2c04108314d0e96d87eea63b4c744a5534189624a3c402533f811a029a99ec57f0bc54cee08191928d1b1a3446d5339891a4cde2c587eea66b00ec03e533380b201f2996c7d50f4e4cb2041c06101054cc625180a6a65f1f54402454b8a961f2a996c6e510094cae2c58804a653455405349318af624c2993c60f264b11ec37f84c6a6471a2c309866b26431afc98fc8f111f54c7645d84b4a6371f5498cc7a710094c5e01b807ca62b18a48af85fd0f2d22964528528a62700d4053801500f94c463ee930f8f4e1ffa986c69f098a11fa985c41f09654c2633488d911f54a063c6866125014c1e31786d4a60b11dc2d740ff820a03fa981c65b0d561da28c0d1810a514c06456848ca5ff121c97ec8b1118d4bee43c915ca5f312dc9478800907b20f448f52f781fa009a97ac7a725e71f543ff52f1826604641e452df8d621cda93cc557232548be31a84188f4311d4263479b8f4217d43cd52078b86178a8f2c6192299469e2d9878d0bba4604296519781fa03aa46dc83911b546463158418a30f1f1c2a38440a2d311c42585161808a1062670c6e7100525163ea926a927300dc01d85389267017c2b549318b7e178207fc0ff004d24ae0a49168925300fc8c3492382964642490c30525bd2476281927882a318940a8491382924792486c613240d24161138ce0920304fc91748f5832a465a475c19d234d0f560a083d482cf04fc0b34897828e45820b5c13f02d505a609f816883df05040f741f1828207c20f6c14103d907ce0a081f288070fd4201440587ea1012203c3f5080d12ce2e684b28a5b146429645298a3214a2297c5190a5d17762e585dc8fff173c3ff412d8ba204b2400c5cf100120162e78804896f173425b44b18b9a12c225ac5cd0969222e44b888a90ef225c43b48d791d6235a467c8eb119d0026491800891b324cc46c489b9266226a427c933109d23c6499890491632474458486b923a21aa422c91d1089234649588d091df24ac4944875925621d23bac9390ee9234e49c88d2915b24e44564869927221a246ac94511a9220e4a28882911b223448948df911a2402450c88d1141210646f88408bdf24c42f748dd926224323bac9210ee917be47785ee91b723d42f748d991e217ba2c7c8db0b1d235e46e858e91ab235c2c748d391b2163a2a6c8d30a992346468854c919f23542a64835919e1532004c83500114bbe320816d827e05b2943c5cb250d4bb61b882030c060804975c01d05b914de2be85c50a6d200e2e78802a49f146c927462180621882742c1471d0948de0a09236a4230524908415b828e056a8dac1492369464e2ec9192970b05245c251c5829647128c7c149231d45ee2ea917a8e37052438d441587ee105220dc3f708351e0e28f878281d71484075415d828a05720c2c1470309061e0a381868403052410045e78ba6179a2f1c5d30bc517862e985e08307051c0c14181828e06020bfc14702fd14f628d853c8a73146c29c447f87f611fa20bc3f7082d10661fb84188993175426445e98ba617a2215c3f9085508260a482088407052410142078292081a102c1490409132e2ea84ca898f175426344cd8baa1332267c5d5099d206e2eb881a9c37001c70d42dd82960b7216fc14b05bd0b6e0a582da85b3052c16c514f8296453a099c5d90265455e2bf9156a4eb1ed493a52058292481291ac147246946e60a491b8a39b08948e651718afe45c2974c5c30bcb174c2bf85e4a5cf170c2e9857f0a1a178a972c01701ed4b8e94a87caa5c300d403d52d18b6e1f543d392d0a5bf0bfc1838fa2a5af113c2b54da78a4e369a8abc5d325ad22768ab889ca5bb24fc459c8eb11654b6e464893ea5b305947fe52d78b82141c2f152d18aee4b4296ac5c125a713f425552d1a55e1fca929c9270f8d2cbe59783dca3e7494c1ee48b5a3e622d2453c92b114d1f3e3e792cf924a250e4a285cf12861ffa966c7dd24c54b2e290856aa5930d143d587ce8a57146429552c78ba61792892c3ff2249) (q (ReplayFast.packedGroup 6 0x21e449293f69d4f043419d83df025216c49e18b1c90ff03eca00810910fe212c0964e93810e4fd463b839726ea1e6c2d885c927920adc1d080a1013a2a7c9e58ea71d2601641f393c09d2731dc043879b1d2602ac1d18a509d4f021c1cb8c770f364f2c54f83a314a203040558e93a7be3a4c0e683011d4d4f2e54f9079052e034406e80d716323b748818e7300b201f428180c4a7932be458e834f156a1eac19d8a87072a1ae49dec7cb126e1fe297bc10d02512da655d82c9159d235e42088fe919f130428944b588e212d243dc10125ed21d6164887b28011f3636c91488d1b15cc2bc8ae88bd30adc36c43198b824f22186c7d90d621fd2185c57f0a1a17a2043c34f18ee0c34043830b0f221f342b987ab277a170c9ba833b0f36235c43a85b906320ffc29488c110f21a34a008a568d1b0b249ba868c90eb170c2f382c90f2215cc28c87ab277a4dd419d88750d1a1eac52b8aff0ba203ec27e915d161621fc20f88ce91af208446b85bb25c521d62b985e515e216ec9e1431985921e443d585c326ea16e446b85e515e221d41c586b906320e6c53f48d78ae62084444d3c325c521d61648af114920e2c3ec810911161fda3e6d3bd0b864dd419d85730a321eac3c88acf148a174407d87cb124a249c93288cd0ce24a6c56888210bce179456087cd083e13f456247cd8b7614a456083ff15851ece23f85ae8617021c1868c77277a170c9ba834f06162da4164879b173e1e3c346c38b07be0c6609490b3021e0b5a185c3e70b86179457485c318ee4dd456385c3258e15b418680fb010e1eac19d82c902120c6c43f88791096249409680ad16064f6c5888661278e1f32043cb1318ee0c349de85c326ea0cec0434309821e04a2043c51927fa262c4c38acd14aa2c9c16481090ba216ec3ca87d907160d8c4438889110621d443e884b11ae24d4185830906320c6c09687f701e203bc3d787b3010e014c30f868ca78b0e2c7a5430d869e2ae4186834f15654ef62e1810d07be04a2186cc770b860c349bac113072e04a2642c5b907fe4dd2186cc77069e1e6c55d834f15521e441a787d907160c3464283f107d64462642c38b0b860d3c6428a79073604a483c810f05ae42cc06b82ef1ce607347dd4c858716170c10583df025241e4088810f05ae42cc1778fbb007e4fcc8f091110be608441039038861b1e4419d8f4b07d60e6c794830d14f131de63b834f27da4f346428ab327ea03b455a85b30f2214b492d893b157616cc9568aa8990b4f349fa93bd0f360d3c9f6923101da0cec3d593c52796321458a85b727774f0c5634c859a1a3264642878f07164eea9e5c7ab06764f4c58e85b301f61e4429688c110f2457456753c58f564fd49e2940f14ad4f165cf8b9916d24c5e2db93c29923235c49f4c77a79a504463b88210b8617949de879b25ca0d3c9f69231262e4f14521878f148a0b246489412a78b4f34a08878f18ee20842e192c70ada4fb4076834f278a2acc55485bb0a5a496c9e553c58ba203ec97285c318ee20842f29317279a50443c792c70ada1e6c1a793ed246203b474887ab0f1e035ca098ac7158214642dd852d118219c446689272789504e1c582c921660fac82e541198ee20842e185e5279a1e6c972834f27da48c498b8acf15764f1c1648e5707ca035c82e540f8f564f4a642cc99059232129e6c34f15724fb456682c927994f5635c87f4a79b2c9c3cd834f27da48c4589838b0f2a4eea9dec3b118ef4fb41a78c772779324606b8e5698ef0d3c076833b18ee2c549e687ab0f4e32429e6c7910ae64d1c2c293d498ef4fb4076834f06764f343d393d318ee2acc3c78872a81b1e9c9f453d187ce4b1a9e1c78f278531de19d80ed0f4e4f4c9f6834f18ee4fb49e852d18f1e0e2c96853d18f1e4f42a05c20d0436086481a41078426085483a40e381c6041a972c00b25c9502602194078c6e4782a02c661257d500e006801d01ed500607d915ca7eb15dc9fa53ff8f622ae2933d2670bb94ff607d8a54a7f7116c225856aa7f31934325856aa7ef1f2c9fac573161d05060a0820d02a14f5e1098219203549fe9eb93f524fe42d29fac2ed05e23ef29ebcfd927ae44624a1c9430bb94fce319824123c14fbe2d99346a7db00f407b8017003a0e8c1f383e507424fbc593879b01824fb43ca8b12a7df0f9c1d0879b07ca0e8c9f753f18f4e4f4a9f7c03d01ee005c00e80c1278e4fb685080d11df914ae1ff852aa7d74b6c92852cf962a2c5c9e392cea7d31e3c967c7d5259d32263d387ab19114f9e3c887a7268d4f9647485dca7c71f2c49785dca7c31e9c3d58abc91971e9c3d58c8c90ef295409b8b1a861b0e543c785730b7614b4465925b10ee24ec186821b0fed4f7e76280d71c014f761ff9372a7b714142f353d9846249a29ebc2e921814ef659392310f362c4c3ca93bc910322044a753d5965615cc3d392cea7a715cc3c685bb268d4f46076833b10e62b1a9e7c03d01ed21ce18592cd24ca21ca9e6cb170ae61e342dd93470a5a1eac92d8c7b279724ec95653c98a16179a185c38b06154ef69de8b26a78f1e443c78b14a78b10cc3e652e395762c9c5958acf0f5615cc3c892e2a77b2b341c593bca7874abc95653c19d224efe06b90a0a77b2ae416493bb87be42ca971d2e325994ee6210850308d54ede20780f5249d) (ReplayFast.packedGroup 6 0xfcaa7fc2bb07e553f608685aea9f70fec1fc9394a16338947258f8b031e3f9a853c1cb23a93eae2e385389f3b3e748538fab05d2432a853c2e305c23ee27cecf9d214e0bd48584a2393c20ffc4f24a07942e281c1ff8a22a8fb51f43698699103552062b785dca68716ec9a1852ca5bf13c496f54619c4a5184a408fa703563872a40d4611f1516362df853886c314d420d435f86c216341af47f9854252023f8c7f10b0a1fe2a40c6b30e6d2fee05680ab17f5469e2bb91a69b07025435194809acf106c2554d5da9f6359c6c182191ab9359e1078d66a9f736546b082131af54f6604893d907424812a7cc00b29db00540534d6fa9da35bc10c821f1b4535be6b0821d1add10760208631083953de6ba8dd1043236b2a7ac7050e02183aa79cbd5179e1e345eb544d8baa174ca2641838c9e06cc316815d0016060a5cac0af172953c66f58dd1043e35d2696c09127b123ae09f88ea9a4f349c69654efa59e19a26b3c20d1acd53b66e38d950436359aa75c091040153a619394e78c9e0602a72c5d70ba620a2a71c62d03a2538601c815ca9a30714a6854df9082214a6b5c1d70ec20b1a69ac5d70ba61d8c4154d279a4e34d40d08d6a9a4f068c69354dd8c9e536e3a89246a9b3117c03f54d784560a1a0bec5ff02fa009a696cd611a5a06a46cf54d580ba016414354d396f20ffc5b954d18c9e533e02e8184a99b1a3c0f74d27835e349a8d7d1af246d532e3728c64a993194c0c054c780c605faa62c0ad1885530e34586bea98312bc8b254bf806e01faa5ec05d030552ee02e817e9923193c0c14bb98dce1b945dc46938d261a5464887f6a97316842cf85d70bb20f2c1e781f506fd52de02794a2a96b194c0c154b3809e05b2a58c5d50bb20234a4a54af8d2207baa56c729295718f433554a986e20f2aa53c05304b6528aa52c25729451dd63ba8834a947190c0b554a18e3e51f2364c6c90c1d527e04680c2a93b025438d549b82d65266335949791be217aa4ac0590185524e51e9491826e29b2a47c65302b5523617b82fb1f75522e0d181a91c85522604a82750409521e015914ca90b46ec35f548388aa4762a40c27d040917ae2f585ed0d7d3cb6a408f2d06023e52a40c2eb05d23c12506c6ef100104e609c8ad8941728345058026a8ff15a440d865305020cd40c3547d8d2e1b4aa3dc703084e131a642c571190951e60d191e4a8ef15d426d85dca8eb15d42db85dca8e71f74935535189c21b94a3888050a82151c2ee9351096151c64a5894d117623a4258853f0bb951be2ba84f3128551b60488208a1ab00ec31584590831418e86b90630e5e4352a35c137148551a61a5833f14bd519e58d833f156951961328204a8c751847d38f6703323872a30d461031a069471654619cc2063c7f7545f9236239a810c42d0cf9389671281a3032e06bc7064e25a04206a40c88e24a0434084708545da8ba40cc7da820d20e55176a2e820f04323ddaa2ecf8b0426404aa2dc6a32741516607382dea8af41341098fcea8ab06440cb8f84a8a71cf4923545182ca296aa27ca290cc227faa26c4a30a25512e4448ac8a893021c1aa4f7d9efa3f4c1088f90a88f0bc47ad505b84ca1a8c1015021833a3d7a7cdc1c9237d3db67b6902120b608347cd5021842208547c04f6da042402410d8f6ca88b0cfc5485443a88651147cf82ff1e05511617e82fb1e69510e8548f2d060e3e5285dd0ab21821f1485d54418c66050a44bc653112d50fe2df857b258d50f632587bea7ff1fec9f093fea8772b343c78acea87313bc27c8afaa77319ec9dc54378b6a1772a1ac5f90c161e62a19c5b509da1772a18c0bb016a009aa17c50f285b1dbc2608766a857051c0a281dea85317cc38b54278b8e49ba2c4c589284b02b425954238afa4ee2a10c5c726e9507e33987050ed9507604393d18af616fc9e844878b7a121aa0dc58b0961121e3ea86b10af616fc36e84d108e24cb44a388ad24ba121c9a587eea6e311c4372848d26e22012a0cc77b2441505e3cc86350a71505633d846aa82719540c354118a2a493428953fd88fa009a926c57d24994fde34d847ea7e715f423553ef807a010429c53ed8dde107c2389340a7bf035c83d454d896622ec2a653cd807e4fca9e5c7d90fe54f2604680c4a74b13c49d252e38cd64b3e46f8854991304342e4812898ef1f744a14889826e2912043c889074a4f246448791010e4fd463b834f06764f849f792cf157a4fa455d52cf86761f2c4928879074a0e8c1f383df259e296407d879b06360bac88c52cf86761f2c492926501920e841d183e507ce4fa440187ff0b1a1e6c52b8aa5214203ec129812c911331dc64485b32792021c9fa834f06764b3c9f0888915a24fa49714889a7c22222967c34f010e31dc9e493f519120f7c1f3879107624b3c9e58aa88f3b180c3ce53cb8f362aec1c59118a59f16cc19d81370f5629149e18a569913021c9e48c77069e4fd419d8c89074a4f2c58a4c8986763224967515d81f62206966888122b94f2e2db93f515662b1c3d593c2a7932c4c04393c9074621da9e4cb270f361e54566838b07be0f9c88c519785da0c6a63bc0871636021c63b8b0ea03f4dfc2014ea7822a465a749d01f041a416243ac10907161f6443a4c77810e1e447498ac9069e2ad43d593f518ee0cec7538a512802)))) (q (q (ReplayFast.packedGroup 6 0x25ec9f48577074a1ab452c53e98aee16d452287ab067e4f0a9dcc69d040525eead38a4292ef15f49dc42cb826e0b2a35bc4d5286d1ab619f940c859756dc1658b1c863b18cc8f042cb81f61eac18785bd12ee25ecae783a5163e4a6c3ea894712924974477887d28ce1e3c9f487c906360c743f785790596190435b86ad0bde23e4335816507422a7aae7c8751591573643a944aab6f04dcadb5569aad21f2aae5c78f255a571c53d55c98b7a5692ae3c6b9072a1fc2ae2c637121556162e391cb2b09570e3178796ab8340ec80d82191efd56fe21484ceab7b171c2d755bb923a3ef2adbcab5163a56dcadcc3ab163d56de2de95a5073e2b22adac5c7282f505c8e455b38f1a3212ad8c0bd004d56be0f28035269956b612280a6ab574d1429e534da69a0792ad4c1e92075569e2bb878f0b6a0e7c2778a450bba45fc95545458a8a12caad2c78f2a464aaaad1c483128e4bd2ad0d2ab15a156763ec959cab3f1b1c307534da69a01f2ab0d561209556761c693d4ab371ae4246554b8a06552aaccc5b52b2f15dc3d395958fba564e2778942ab2305ec32c558f8faa250a9b2c7ab26c946060de88d380ba01fa241d25d0ce216f42b9878d0a52120c46944e789ce0ffc8c085dcab035604529558d8c6e1e62ac5c4cb099e108428b5523aa4624d2ac4c381072e0e6cac38c070f1e1ae43f855878b7a4ab2241c4830fdd4ce692e88ad0b7a1ae499c5585a3b214f2ac1c33f156d560609b8b18aab72c94aad8b10aaff0e443c7956d2afb24dc3e4557b852a0a7c53b529787224a5aabcc3dd256a1fc2abbc6e9096a20f439b557589e21ba425a883d25bd12d637484b4aae7002c00680c0a4bf15fc280925eaae30a8c14e8a5aa69f245448b9265115a1ffc2c2c585269d55be07980f5004d55b63c786b10fe1247e27886b509221cec459891ea54f15e42dc83ff0f224a9aab5c7a70b7a1f543c786b10f8e55a649b87eeaacf19cc33b9276a79f4f3c09455659f1a041c80a5563a19240a41ae90a499971e3c3c88cca9bcb36846ee87291bc93a8e76c8ea304263ae2ab0d0290f8a4142aafc2070be647827becf7d2abe086c1069050aabf426c10a9018aabb17cc2fd868282fb05f40c2555b8f4e4acaaacd06f20f2149c7915557a1de3d0429390d2aaab11ac232862b10ad554e02c9551806a01fa85cd04921720d7488252a38ae64a8aaa7c947110a0d8a469c5190b72234aaa6c4b5107a1ce2452c5790b7a0ffc3c688a508811f263e485410fa1552e3859362aa931e9c2de878f07224962aa3c7a70dca5516401936fa51e12d29a1c10926dd26ae2b99342935326a44d58026aa8707f40fa80a6a56715e42dc83ff0f224acaaa0c3872a811e762f9879caa831e9c2dc878d24b154fe2bf85010bc554f635886b9168d54ee09a8a56aa73154c2f15537826a28fa295c5b90a5554d6331866114c9463609a813b14a1418e8c69062861b16f4186530d8b2a4c320bec14702f9522e0d3948aaa671ec4670553181fa04caa46c2ff2919041e1068106aa5f4fd458954818b6652021b0c63506c14e6e0de939aa8a71924a29547f80ce51faa32c05b01c53e6e3519464923b00e47cd49058bae24720a8c13d02a11ff60a489048b9f173c3fe458d8af61632a96c6e5283620029fec4cd099610a49fe551ba50e13cc473951792361cea8fcc51b23f14ace95985288963136c20f84b0a61b025c98652af8f4e4abc92853e5823204ca9b8c3f70c1217dc2e3951aa6a31f749a852d5870e0c3289fd0472112083c87f5127a24e44fc17c83031f5144fe864911105fa3eda893d0e71fa60bd488850b18f221e3c51048c58f2a231277dd2db0a593bde9f2893e918b231429649c78b7a4ce24e1c9c30d621ae44e349c394221acc4e14a198cfa389489f4a17854241d2505c947141349743f749fb8d62271626b9370938318242fb879914162614a8b86050bfe170c4e0899521621ac42f288210e262084010812b0036030c4fd878f143228e405689c493f73bdc06883e9213527064ca85c3004204ac00d8a0b0186261430285ff131a1e3c4e091570bca282441080ad142e1c4c3728efa938b1b9477a49c18bee17fc33e80210256006c50580c3130a545c3c79127014a270405689fb138a1984359913e93833bdc77886b30cc22702893c0210256006c061851119ae28240568ee894172614a8b85ff0bee54a433e92d325aa2854893878f14154b562fb85ff2a5219f41fb9521130a42c451b8a05144219841ff879122454b4e1fb83fb25a9282e1fb952100260094010801b0b864b4c50589f90ae619848a291231042281c3d3952b8f8e548c49252d387ee0fec969512787ee0fec96a8a12a1630fdca9089852a2e1ac48588a03143e0ffc3ca9126a1631e3c85855298afe140490350b18bee17fc33e89850d62545c858913eaa4f14a4a92c8c12a47499497a55218af616fc937551f87ee18242fb857b0b7e546aa8ec78d2289546e3cc926eaa331fa42d755178bee181436a9515814a1b4a9a1c78d2685544e2db947511c6544692e92aca26344bc84387252261543ea218f3f05c63c32a86c1c902b9542e09b897ca89f2634858c66112d93896a278a2491eb389485888f51ece0684716550986ee16baa83c4eb19095416a8190290436402aa81c20d042a419aa80c087057a) (q (ReplayFast.packedGroup 6 0x5112ad1c6310d361b4aa7fc1230b8e558c089943f0ba603cc07a851b12f61c7c24092b11caa0fa41cf83a1245a562404e95a1048a0de42d7847f2a7e53faad0c63704564d9c1bf5589a812029cab4801526ce17c4314818703b9558e091943f104215ec9b886dd01e603d428d897b0d621c7c2de812b0902558ca9095892222282c1c58ad0ab131b6431882b7013a1b4c20c860708a61154a488026aac71344410897b0d6216f41668a0b1bdb37b4ad0555b867e2af2a7fd36926994f9ea3483eea1a30b2c4bd86b10b7a43449f38355073e57aa9f3c34f2bb24f9c1d2942594162c7a9f3c12b2b9a31e286bc2b707e54346165848112f61c7c35890d121ae519c2de8a0b2b71435e87492b121dd4346165897b0e3e209486883ab28cd4346165897b0e3e1ac486b90d1104a16f41d295daa1a315f421688250b8e04ac24090d121ce49bc36c95d3081a0e6c36990cd0d3a0eac1d2902b28b2512c1ae90a8a1a306244128523025612048c492b11caa434409190c926c23ea4a048637013a1e643bd83af074a0824ab1536180661894202889f10a60e540a850d78e3e120428b90d7256213c486c50d78e3e120428b90d709d22baa91cc6292471301e313867d17f717ec3694be188762f824bdcc0726c204ac4bd8bfb0676170ca2493e70bca0eacaad8aeca7cf301c9b0812b12f62fecaf4833b01da16f44108b1127ce2c929f8c04301ed2fee9b08c072b4604ac4bd882325ce2fec15d878f2ba12fee095897b0b86208c963854f26c2301c9ed95a30ba61e3c1ef91190256500c972944901863bf41f283a7214224ac5fd820f20a9301e9b095a3025625ec603839b19424fc441083f3056e0eacaf895e321dd4fc69b08c0701da4fc4a7f812b12f6301c1cd8ca128494fc6095897b0736328458893f1164953fe095897b180e0e6cad58ca1904653fa603d3612b4604ac4bd95ef180e2084af884810db2452435c8a88980f1e3c9b0803d01ee04ac4bd80ed2b464d84af795e9180e00f40738ca0980f120436c85bd072e56243c7893f180e232441092a922921ae460b55efab4604ac4bd85c310464f6c2f3812307e60ad43ad87612bea57bc3e2910d2bef1fb48a055ef8256031c8a495ef1df9307e35c8c1eab474d843cd4d15848a0e9c1044ca18902301c08991d106fe1f4cafb4c078b7a17446508d150d72301c08495a29a2b32844d58a0b1a2957de5888a890d7226aaafac12b018e43a476895ef8d722feaaf3c7790fd1573e212807708d155a62e185d3265139562f98e54a6c304ac4bd86dd09a250fc41188212b562c949b09425873e560a9b0c12b12f6170c1cf8ab7253650344a5853f0af222ec576953f160e11c4a1252b1aba648826f6c93f1166170c2e9811f25621232166c7790fd217cc9b342cb859a0b2caf395ef1bda021c19d85c326ea0d541d59360a78b016403d53618f1e1ac42de93610f4e1f54ae495690ae62b1a9b0cb1714ea56842b9893726c137b6afa86b10b8604a408793751bda12049e2882107e6577cafb53c59bda1e3cafd85bd090257e4ae9824105ba573c5058ad1291a4f12505c7d5141557ee24086d90f1e57e68738f5705ee4442afacded09020e6c36c95f4abef1e3c8a455f58f1e1ac41f19148abe72c5c1ff8af2abdf0b2c16695f30b86021c9ba8355075657baaf9d5e70596170c9ba8ded2b5620841d5878f2b0643baaf8c78d1621568e60f95a3182d57be6f695ab8b7a56aaaf6c7ab0f4e2efaaf4c573162152460f1817502e20f42872c2370db143761a58a6c87df419c86e872921c90b2e16586b1059a37b424083ef010e1e6caf483e722925244aef82a5214157ae19d95da87df0b2c35882cd1bda12041f7879b0f9a0fccaef91492bd31e3458747cd87361e3c3e643ef9bda20941d283eeabcf0b343cd55e5844e4742ae5c6350082215a166c2cd0af648ac2c686dd09a250fc41094212b95578e5378345156d57562de849125ba1fba650c7d90faa3282ae5c3fd0f0a37b42de95ab0d621244458893d0fde1f643ea8ad0ab572b2cad28b24859b171c9ba82cb0d62572c16684811bda56ac889812b0716512aad5c5c72baa574c3cc91cb2b55578683690ed0e52438a505ca0b25e9577e11d86d8abbb15442d755db8256512ca4887d90cc655f43f755d9869e21d455a55cb9bda572c41255d7956a0d1453655d58c5e18c429e55cf8f1e3cb4ae755d38bea180c36955cf9f463ce486682ef0c5e47748515563aac6512aae5d42107df2b2443a83ab15690b3616586b11bda12041cb839b0db20fbc7ac82cd07be43a21f7cded09020e6c36c839707020b2c35885bd07de0fb4ae58a87127a0a844358f2720ce0bec11153bf87162b22166c78f05ca0bec8a490bf059a3f526f6c12b0e3e25ec9738823287e170c2f384d126ea4f6c3cd878f2ba604a40888ded010e020474895cf05764efaae7c79b0d1a16f40958481014e572c005893f0186232477e80ad2b9d37b63c783f3057637b2ae9c12b0e3e25ec411943f25ce170c9ed93750bce13443c7839b1bd9574604390a10102035c7484ded8f361a342de8ded2b9624d449f88b31192573c23893432b3629ea9a1c5d12685573e581929d15cd338e2b9857919c5326664c95b78ae650324bdc2cb14a225ec52b55a788e21354377947110054fa6212846a92f7) (ReplayFast.packedGroup 6 0x50962fb85ff0cf918062fc86010cfd4d1e1159408a54f15cc9a351258016029a875c08d11a136c646088c724ca22c4987858b0911120e2e881090fb2120a48fc2351239234602c80c08f9b35d46ac82ef1b610b2e0398a6a81c70b2c07190eb11a21c7c2e18481162a16e43e688210bca2bc433083ff123e2a341cd935f21ae1a1489250d7810e435a48fc2a1123d1f3616580e321d623442e18b2b254e54fc58584f10f994a9e16580e321d62cac3d38b1511a22bc433092a6a6ab011c9aa51258cc24492a00c69d041123462e18b23162a208c97393db0ae616e42f38af1161613441ff8471015a107c25988b70ce21e44294458f91a2163a954c7a70fba1f3a8c8c3a728913af62f985fb0cfd285e22f86849357043c16f47b380860c72071c2cb01c643aca1f83e70b8e50943d98113090250fc41185d30a361e14a9087d30dba13444109465142e0a2459589ab056e0ab45399191154926ae49489ab1519285e3d99465287e1b742688821073e0e845958abb154a0cfc05582970dce551c75e906909822c2a3d9c7852a4215ec8e4942509025184a32943f25520fc419d86dd008a17a441093710ba6285c04e943b16561e9c3ee930f129223bc43e928928022bc455d8455069e1ecc43188f514e54aa63c2942509025184a90857b23925194a1f83e90dba01142f4882126e204ac50b809d292209140a4956f17724aa45398663054a4192a48c0450bd20514a418863292255ba50bd43b151a0e2435a8a16a8cb50fc4118b22a8c31e142bd94db239150963c2857b024647229a6c5f30bea1fa26f6c0e705b92ee69a6807703c926ae35a912681c70b2c875943f07ce038a3d9c147065a0cbc6f6956e897319844d540e3897250fc24083e901c519e6a0491d92a41038e2e3937501e603d41cb8113287e208c410857b0dba174c28d812b073e0e84071809d177254fc33c8a7326d21ecca12946110c65714a9054258ba6146c2f495211caa18a423f8f9da6ce16ba3d9c57b0ba6146ca328455089a15aca90877f8eee1e642f887be8cf303d4089857b26e2174c2e3851b0cf23e740a2822b02aa55bc03b842503c6019c0bb856b23161dfc3df46798ba6146c2f486792a424d9c72a87b29f3b07940ee946500ee504a5dcc57b0ba6146c5dc8f9d269a0204539946126d305fc0c080670ca93e768ec9521245a56825dcc5e926d25482071cb2301ea171c36e85d30a3604ac99480a70fca1f9c1ba801501c63e74a9f8719284a46fc03d817f17725184a1e93faa84b03d4053801f0af64dc428d95890cea5484494845503c93e7607a80a7002a4c4c7ce8685237e05fca308a729f3b03d428d95892a422fe62f491d926992ee65fc8bb91f3912e6a1f83e70971438688890e1213545764408b2aa1c308647e94d158af648ac917858c897350fc1f4943f104212e455d8b2b22ba2b3a3e6c0ad2a8d12e6240857b287e20844118b230dba4dc42e3942501ea048ca6d94ff013a12e4a9085e91a2a26441a5956f14e605d43e681e28973047c25c4d15a1ce41ac39790e0897350fc41086dd0ba6146c1668e550b5e345423f81450c6e12e407f87990eee4662a7fc0f50ba6171c28d848126524744166952112523df454654dba87e208c2e985c70a3656aaa12c57b26e21b742e985c70a361204915858d0c6a509409493ef268a044422387990c161ddc07f856aa84b0f8ca1f533d8c6a4d12954c34b14e5464633192bea1d70b2c58e50dd813608226f6c42523f1343e10c8fd489231a74103448b8916160c24849ab852e4afa4bdd51712791f4ead186310b5e1f9c36947cd8bd2520c22a934c8bd3114c8c8448f8c7238aa165c78f059637b42f4879b12f61ac42de87cd2292208450585c301da123a3e6c4810b7a25ec38f86b10f36048c3e980ed0db2574c68788211356044c118839f14161f32687c5c30e3e1794342953522891f4e2e1897b0d6203b43cd81230fa645244108d0f1355123e2de848e9a1f044c888808721ce4f3c07382e1217926ae35885bd1416343a3e9c4810b7a25ec38f86b1010e048c36c95d3056e0fcc4108a0b21ba044c1cf82310f99123e58b8573255226ac463858b1162123c24683ff09a24cf457947cd81da453c1bf87d30f9943762de86b1141603b4687c6b11a1d43462b992a89a1f2b443ec87cd93562c5a2f4c5bd059603b44bd8ded0bd21ac486887d915921f3419d83a52bb60e7c50588cb27a6343a3e6d5690bd20b2c4bd86b10f9a437487347cdaad217a4165897b0d621c7c2de8481284a0eacaeb90ef10220fa4875906b0e5243843138bfb29b517a66f682cb12f61ac438f80ed090255a42f48825074a53fa2f4c0870f9a0fcc2f49148aad337b43cd54ff95921f64868c9ab161d37b616590d1287e0f9c6f653e7897a16ba6f6c97b0d6253fc09195b91bda548443191269bdb56e428d85c701ea174ca1f88210dba53fc091897b0d621c7c2de84811caa57141f48a0b1bda044c1cf83a12ad2027412283790b5e11fca9f84bb0d0a4f9aab4ce550e3e55a49b385f10c521c549f34ded89a216f41668decab73146c2e385d312f61c7c24095aba562548431895a30da61a64ab1c11f0b5d53fe36e84d10ba603d42e3851b12f61ac438f84812ac6044ca7f952107fa57543e985af22aa029c15b83a1073e568c873909b052e))) (q (ReplayFast.packedGroup 6 0x5a863f1881aad3f18a4ac48682ad370c9cb4d436d801e00341b68229040e180c16e569d8876100a38dc3710e355a6e13f81b502fd5a6616b82d9002e17f40c34f399e723cfc1818f04a4b31e54462854124b159d63538204a62f15dc98b55318032007c06055138b6e58baa24d44906a512d626b84b4a61b16ac986520f8ade59d2671c57719c514ae2b8852a822b0454a9850dd8d4e437272fc33104e60dc472f920f041113ce2799512a6af13949ab53498b8e4d22349c68f0d254a062b89280a7db134c9f652d58b7a4b52631c0ad0156318ab4bc1bf05895a563ca961ead27009400980f6ad23039c9f84413a80e104c8f0568f8fde0be43fa568d8faa1fd2a96c5210a3e0b6a401c8030a8e54b2b45c7d510015a2623a95bead0f006c01083f901821322b0bc5d508ea13fcb0b87a0ad0b0cfc5555683807e55a2b40c5b725594e5e28e9396acff1c1c9ce567d89c6329ab3dd1112072084483c52518b6e4942b3cc79126c959de8bf87f4990f1e3c3c88c86aceb16cc29456738a42147c16f562f8fb21accb17528d86924a32b38c67b08c54e7623a939cacdf433c8748217205959b62ea847509fe51ec8b786cb0d8a4a129cfc475273d59ae88287ed226d56c62518499098d02de05b95b0acd319ac2019667913623eab32c6b305421ceab31c78d0f8d598623a84fb26c5597e2ea947b2509597627f847528f617542109325250a1b2c205916ea50b183c2369284a72b11d427f9394a00339fc7e2818f2001546e330951aa57f0a4495f55a78b6a569a964c6632591596e0b781daacb318c442b434b8696298ab2bd1a101320812b2ac34315690d860228360aca705d4035557baaf62a841458a88aca3223442f564f81c62faa3e7c7a70f9d593602191beac9723c4487564981c62b92b23c195296d5916ab791caac87010cae24d459a8a249c92e956cac83018c0c2563f8c6218bc937563d8f1e4d92b1dc6e9107958e62fd86d4ac6f252447787c6ac330d2cb0c5635a5ea495486856338b762312b18c6070da9587e1ca961eac5f0e343fa523380ca48cab16c75f105d58ae02c8026a75f15cc9d755c98f1a572299bc5bd266d58a64bd87f083e709640f95627893e4d7ab12c59522e531960568c64ac471e349364413882614f2afed5fd11c5271e456925d138d307e3588c1eac43170428585e2ac3f1acc3f8561d80c60302af4d5e90e0e14142ca8597098e159440d561b958a134c560535b89a64d6a868c5bb21a1586633387c8ac2f15642d756158b7649b2b09d61319b6199c5f656138cc619845ed55398b8213f4a9c87a0ac2313f42f1560f839a05622c5c0a50739160e2c58583252d58364468854ac1716dc9f1c57727c520f639c883d096d58260ea8684ac0f207418c560589ca13dc57356038d7216149ea5601923624f2afdc70b0ecd15162a185448fa319842bc88ef0fa2151c94455c989d25722af1c661090535161a58d44aad70ffcab555c98b720ffc33091868a9b11c42a655b3873204a2abbc3912ad955ae2b985b90a512fd61518bf4aad308ac8e8552984164ca28c3c579230d4ad695a83dca77b1eac9de552787fe43e29eac5bd07264f529bbc78f0f223432954c0ab25514a8e47792a2a55302b454d44838f4e04243ee92a9261e251c4a4888511de1f1c17c82e706c5038e07184832ad14d0e2bf85010bc14c068ec95fb0831461e29488c70ce222a44939186890704d42414d458cc61f222a5c6a708fd1516477854a89072b842418add0d6213c42de8d4515ae11c40569577152a151455f83bb15c64cb4372931c8a8b4ab449a92c10a8a4d0a6a2d52915c2120c56e86b109e22b4c9bb8ae109062b7456986610af21ac427885bd0b86174c28d8d45157e044cab58ae30fc60eec2d78a9508de0a5c39d9301122d3516570848315ba2b4c33086b109e216f408492ad126a24f4064891b0e760a5cae48a9515c60f0455580fb01a204b2241d2e70905153626c84b289072b842418abf0b7a2b4c2bc854d07762b8c6a28ad907fe1e34a934d4595c215342418abf07762b8c569896712d612049cc95b315ae351445d894b25e956ce07980f50a0a1c2c9fe80bd016e55ba9bbd5b315b13516275847126ed153656984eb0af2120c55f85c30ba204ac54a80ab2bc62b8c40e95e9076e2b5c0638aab08e2107c6a287ab01f61532af1cad309d615e42de87a70faa4fb43ff8ad7128e141433886dd2bc62b62241d2e70b862b4c27595c915c62074af48ad708e202b420f84b3116e120ca1f8ad886470c8c2b5522b8af648aaaffc57f08421404232521587f24852afed25d0fe157ee3188244aaef13c414b9576abf30ff424555f5aaaa010423253998b8615ec9f78d14a6971404210857f2732497a3e8c8ef114e1f449a58440abe3198439d55ef813a03faaf5c70b0ed157a640e93daabc71e3494e55db8f76206aaecc81d2521575e33d8768abab08347de51a1a34224aa9e9c34327a557463d583430f9557363848286ab3b16f4ace55b98f1a1fcaad5c83910b9568e2d7809308fd568608885aeab1317c4904556981c62b6c095918caa8f43341808fac9e5b3cb47d190a305de3ce2445c88b255554669b893ef230553fe3c787911a25536e0c384270ca6133aa48c655030951962fb85ff0cfd2fee2f88bfaa8c3182430283fb2a31) (q (ReplayFast.packedGroup 6 0x5df601e81289cf30ffc73c577b87562d32bbcc4d12eef170c2f355abab56528abbad43f010d5dce313873d0da95dc61b382d8aedf5abc06345e9893e17a2bb6c62b268952d613594b4aed700a403a57698ad60cbca4857678c7a19ac47c883304ae23aa90ec041243a4ca2bb2c8dd0de95d8e3b1882ea42706749095499908601d2909c641087600b430e96c311d61ad4a4c40318062484abb0c05b00f5526e0c8864100a6526abafc45500f94a0e0df9282a397010420c91cb10ad5d764208074aeb71904895575983a60d62a86c0392a195d5e01d937aaeab19b446bc8d700e95d4e72a86daaea310b403e574f8f020b72ba6c6b32af15d2e4139378ae931894202937fa6fe0542ba3c03500f95d1643d856aae87107c26f84b6a5f31bbc97c559b86860f72a3bc4712b354aee43e92ba991302941ce8c889bbf1c943978ddea657016497044b1a8ee1bbc47092c124ca4cac2585741823216baa38c4df26154f762bc878d27b923162dd8571118912ce9ad84b304a60f7226ac5b509aa51c2b9fc6ef0fba2012b79c4c10e315a7630b969ca92f190c34882572de5400641991d3109217b44804f658abe154c2b3855927f2075c2278680829b05347b2819d200105360a681a9200144ae0b594970cd137ee6fd8ee29d1f3a3c8a1843b225537ee6fd843b1dc138e681e843b1c715cf621d8fbeae77445c81d82571ff94a9e1a487a70f224a9ab1dc5bb25431e3495055c7a3721a748e18206a78711c4246401f8032007c06252fb87060e445b852b98d1e47c294fc51f05b924b63589578924b571c96e959a910f24b495c4589815e58ea2c3c5cd0f5603ec9b289252582162446645458fb21e3c1c8834905921eac2a28587252e4f0c49a854325f515163d58363253e151444349a5826a2692668c0e319a12f4eab88a7d05360a845e955b3822656ca67cc79519f134868588d20812f025c0625739826a2ebeb9c8baf0f2a2e72b9cc78f0f222e7ab09c5d71012455425d85ae9447288c4ef4d0199920ffc6574cddac2629c4680866519b958e62f89638ae6f1e7498357359996334c3ca8cc89a43287c3ca8a369a2353fc69087951a2112ee34f84bb08fd5cce3b182c2a7cf04bc9f3573182260de48d0515bae62456c87e872121fd5cc688091090e5a443a083d7312816041c80657319f0a3edc1088f70ac6f433c7de818d1ff957de3d396372621551eafb91449e7344643e2910c92433ce449095469f2b0c0c7ca572f85da5adab96d72d05ce0bf47cb572d9f460bc4851572b8f1e43bab94c0e7229e0e7c16e57278dfe4d8ab92c0290c2a10ec29384052cce19b2b91c02b2966489c8a6572184662472b8fc03703a64f12b8ec2510de95c6e37780af263a2012b63c6e52d8e4cb2b8cc6e509ca1f5496f891522d34b0493291690a8e2012497c7a7125d305e35c86b1182d58462e0961093f716f44fd4c91837e3242185c82306155c5e4118318ae2b45fca1b5713adb64f3aaa7c2c92a9e4b32b88c3e307c20f7c83654718dde11c4a388a0ca60b4c14307570f838a01fab86c7ab262d222e3ec888aae170e4419e83dcae13444c7de821520755c1ea0192e501895c16365860e901b08141d08206810709c446784c10bbe4f2438c8511101a020a8f8d1f112015c0e40882850e315bfe13a864f02b50b2e1658ae8a5e3121421b8402a4831d849fd868480d3155c196806883e31a3c0f8418588c24b5a034c069030a019c2b5464b84da09bc32550b3a5e20f3a7cfccab09be32f2325c32b03b20d44b7d924103b2192c923875527b20a1a79acf9f21665bfc18182e91e693e7eb818f9f1f760bcc7cb4f9f85d60c147cf57039e063c1c1768f0cadff42cc79782f11e9542ce183830105de42caa1ec015001a01ea920c32b03b25bfc92083509e9f00cc0178f4ea4830cac32581d9075e4904a1e845f0bea1a0a920c32b0c960f9c1d7876b248250f2b80c72529855bfe19581d907ca0d42b7ec72329853d0eb7e802f00663d0ab7ecf0700623ec2b7dc32f29a15be62308080adef116c34256f590be219cb79c16b000a07bab78c70725264e3ab77c57f0bc15bb641193daadd74a3c50648ab91561232b74c0592791486e10a921aa1575ba417d82ef21555ba67a082e31e6d46368c68a47026e2b6ab73d6e72dd23c3c1758fa0add30c041748f36adcf3ef47a682ef21695b9673a843b21f55b8e0108013014d5b8600f8011014d5b7e019884f1136054435a8402adbb11ec26756db802e007406256d98e521cbc8a3560b8f1e1eacb0556d790c6242c31684689a8b1e3c6a256d5812a0822b69c78f2c154a1e0f281dd00ba061a497c5770cc24a1c49787c6ada324fc4749480ad9f00e40af56cd812a0802b65d6cb212e1c9c84756cb8e561ca489956c98ef60b62b63d28f096d04b608480fb025959762e4965cad8b184c320843d0e5a19aab61c61711d65b0620196bf91362162b5ec07309d6001ab5dc5c325ed5ae63528206ad6f5adc7cf90b305ea42a2b5bd6b71f760b8c86656b785c20ba47d656b58bb204349cb56b3904250fab58c10d267e04cab57c4c7099610a406056ad80a6093c0b54f059f063e9c0cb8f608cab3c141798fac8857195421556ab87a60d248ac56a98d4a080aaf9d5f316015a9e7ad90ef05f63f62b52c51b0a3e1e7ab51c6270d05) (ReplayFast.packedGroup 6 0x136c4cf8a29146e287c2708536933f18242fb84b712d631bc41784f30f2e50944cf8e25145a547450d499f8c1217dc25b897312d631bc41784f309b61e5ca12899f140a19846909144933f25cc4b58c6f096e13cc26d84e119c616dc2ee88e324ba348493644db940228c45128a33143a136ca40878d18ae238a279c97309e628045188a251466136c3ec85b728ea238c92e929689e725cc1fb83fb09e628a45018a3709c251d43ec83870b6e238c92e92d50fea284c35585c50a2a12aa279c97d12da13cc4ca44b78ba60d6c28e85c3289e12dc0869460896f31bc4b589a5289e25cc4cf8a031472269c20f84dd18ce1b944a588bb015a12da4cfd44f12e654f44cf89ad0f9f4c4437289491296229c45d891b0f9d54f609a896aa89f31bc2e180210036513cb5a953d078a0312a9ed1930aae202c9bc544f803625cc01080c32a3e18242fb8797284a26544c68953130a25d4056944f0f1a3bc2637c96b12e6008400d953d2bd231bc061881d0c1217dca8f8797132a26344ba89530f1a02b477e4c6f903a008400d93790aae31baaf4c5c30c120d6c30287e92d6a04d44a955c5a4ae5a32acfc13b12d554f64b5813b12f9543e81d907b0422444aa37d2ad1425511603d846498df0f1463754438f1a2792a0dc58d28125482929c7f324ba494a3e7c4e50af2198420f87cea72f0fdc1fc857f0a1a59c29abc2830189314e1d48ab689cf15bc273465598a6510c17382f10ca93e56b5b93571f2a5cb29abd6b705f25cb2962c79524c146ee3ee87d914753eb637780af1bfd31c6081802100360efc637c0c52325319e3ee86e5100131861fb83fb18bb17242554c5b8fc631662e985c302264e5a62bd25d2c2931563ea87a72b25314ea21950f05ca0bbc7d64c5183a25b3a61ec5a50b3e15aa61dc68b0c3e1af48dd948698731a74a444c37815a319a37cccc50dd2313a37bc6f70bda1be2119c23302ad30ce366959e986322344334c2f8f7620b2616d1fd24e100c630a843b006130ae31b91a898530894a864bf9839a5712220d5e9075a2a841d483ad08822a4229bc5b72da24e42220c44117f20e8c1d683b10b6e2a9c54987dd25361ec41c584f9128e51bc4a1925d0ade4aac1868a9d0f0a14da220c4412835309e27c8a978bba238c92e96808a6f2a6429b8a9697f30eb455248ab846e429a243c5732cf111061d68aa5088222ac5fc83ad0762309c6148aa70dba140454c8487153530a6af483ad1541309eaf483ad15420eb41d88aa717f2309c3ec844111560eb497a89470ce2497461490d10b761e3407687f307025aea614cc5d0b8627eca9f8c60888322ac5fc8441184e57a41d683b118ae316c6289311128e497462c838b061922ae22083ad22ae3164613844107620eb48ab8c5b17f257a462b9311128e49746148c550b7658bc4554c29984e11041d883ad22ae316c5fc95e918ae4c444a5891b0dba134427e8c530dca1fe4455c0a514ed17362e6847111aa22aa220c3ad07622a9c22095e907520eb46178ab7185630a497a87a7252a30b2617d5e9075a30c46178c6e9863309c966894911de1ec41d483ad185e31c4a229288985f309c9668c27088216eca9e4c2d8ae21984b3147cfa6ae4b12220c441075a2a72220c3ad07622a9c61395e907520eb43ee8441185631c463785790cc20cfc3e74441984e1f74a1f83e907ce57a41d483ad17f211045504bf9875a2a8a220c6dd09a210b497a85790f4e19844a487cf11de229c3e387852a4248ac1fe80450882107c548834514ba2a6c27e8bf8984f57a41d183a9075a0ec46138c3d186e1ec461d8c3925e625244778c2f185a0cfc9444c2fa2ae30bc35885bd14161e3461986dd090e140461855e9aa2257a4bcac5c32dd957a60869511104657a409997938aae4de2b8dce452e3303446fb55e9abd20eb4b6d951110460f7ca1f85c3279d57a6a88882306320eb42e193792dda155c8c98ca1224b023489293c899430e6c650557994ba01cc54b5511aa220eb41d18a92aa7b495c9c8551187520eb41d8941b15222a9c5528aa3259a16dca888946a8370eb454f53bd827e190c47b535b9c2e06547b1532d8ade250a98cc94b11764d6a8b4c3431515309620f84dd0dca506c98c4c21831a419260ec32b0ad5304660e80e3182130562d784952651304e40e95e8981304ec53e4803a4ca4b0437284e510052d3613882c294ff1f542de86b109e211c437291691155282628686dc938b29fc4e28b4d1411300e1a185730f1a4ef25a6d157150229f42e1953f15060a9c54686b12e322a3c5459537078629e41a1839116971e3cabc4b43a44e521a504d2e71511271653f9157150228241d8857f0b864b9ca9f85e309a227146128c21182a1e9c1d1847118121f74b8d9792938b2a242de83a907621ac45a18c231806304c3ea87b113892d0e1d88a8f150627ee3d387d513f528262bf91572f2a2d2c59f85c325ce4de42de953f16922d1ca9e882116822d34243932d0faa2d0c4a3878d14115e568ab85db1502038c5455793875a29da215c3ab156d08fe11f842aaf23098cb66578f88be145abc6d1bb02a15a76016969caf173fbc0d18fe2af1302bc5a057879fca3afc12a900c9fc33f6c7f2835d1fc15e16290851b0b4e4f3aa64c28129915e0e01b80f6af03140c9b1577f8bfa1a0ab58c10d2d62))))) (q (q (q (ReplayFast.packedGroup 6 0xc448f78d7c891f55344948d5a8307598caa68d5b1b1a060cb3881890366071c0e58d771afe362430a87c5091e36243208d29009e3614016843b2ea959c6aa6964d1ab5060eaa68d5b030635fc0e3967123aa3622b38cd4b2a9a356c0c18d7f038e46f46c285270ab2153cb31865b08d234a46c2843b0a362ba20c1d6631a52352c014954d1ab6146c0c181890366072c6bb8d89009e190430a87c52e4a36148eb842d2ea9060eb318d292a9a356c28d91bd1b0a149c5358199036235dc6c482670305598eaa68d5b123a553411a8d5aac8f1d5c369562f8c825ab2b15c6190322190433553538b4e4d4aaf4c42d010157763a388ceabb70944b23554dabb60c0caa64d878a36361aaa6d54d1b014e4621d9390abb7363428d879aaa9b0c1caa64c198f2a1e3c60c54d9806a01740e294d8ab7b204438c559f88be55426c3c42d087610f46c296271b0d55d631496a4aad7035c694554d8246352a28ec0350a3a1484046962aaa7b54f46b682171ab554f610f82131b1554762a795dcaa23063ca84c643294e53eeb2886f4a5c74b8c8a654e98ec6145aa4ec62f2d49523e2f885f30e29523627a84f919b5522628d95bca00f401c8a2819d1d2151de00d802101814a7649083670ca93d2e2b8929c99b313c427c8cd8898717542ac84c30b5d3c361e395db079924864908f0d291a3c1c17e8f4a9f2b3e54b9696b6a8eb15e4a06546f802e00740604f95ae5e3e52786c921291a0bd417c8f0ca8c3190cb91544f8d22095c0f6516ba2d60f1aa22c3792a1138960de8e24a4331edc90c5439866209fcb4c4c6985260a9c6344c6581563192933c5b70aee499c98d4e818f1a55aa4e5c43b1d0127264e589eb052e27224e5c2a70526272a9f9c43b08094d5e3aa95dea63f0234260806326ad2436309863d121a4c7c33553978e9e233a034c56900d14e4601696c2a7071894b6f45c5852e1712716c0331c5926162de8984a6fb00ccba452f18c3a4bc29b8c33f2e19486e30f921a89cf16d42734f678c4a3d9a638c21118e1473e11691cea61b1a5cbb952d3863e5dc2962c47b2e4d4a3e0ec96f8a4db070ca7451bb8eee487a38dc27b0e353f8e1fd8fe2a36f168c9864bf980722fe28b6c235214d452e12094408a97026c2a550b1813659d284ad4fb0961407e96984b09fdf0a4c1468a7c9fcf09d40ad85fb29112ee60058bb88b8b02bcaba441389ae55320bfc5c5082505f60be817e9fc75a1c2584f7b8b764e421a5c34906953d9e01984069ec32014782d28f2e853bc62e485c710ad38b6312901f02a1389602e94b49c130f2422083d099f3010420e84a727e64dea671c283291d31de30f914c98e3092c04294cc98df3e9c0ce8f6098cf0bbc1798fd898b34df48504c5798ae31648b681ad035638b262ccc571c4e3f8c0d78fee98af315c62c8195032e398262ccc571c8606748324c578326066c0cc8e4a9843315c6108f050326066c7c54c5798ae5e2c0cf81a71fcd315e7b08f5f035a3d9a610c18b03223082601c55d026528e6a1c8b1909e22be24fece651c120b9472b49c18f1e33e24dec851131b187ca43498589b251da4bac27d293925ce177830705f6415cb64906a89c325d451644b7a26644dc39091388963138425884b72a15258e0718a0e896f261425b44e1896e12c4095898d12e6182401085f7003626f44b189f113d23164a8f87e30f2e27943c680e3018627840568efd104e142c77484e109be277a4b1c135096112de25b8962937b04dc258c4b70962258a4b0c51d28c112c64b084b112f925864a983b512a626f42ab896126f231643f183a3104d25864b089bd0aae4de4411896a92c346dc4c68c5b137a155c4b083d313fa209c4e049fdaa3e588400980210b86029c009802501ee56ca4e0c6090bee50fc3cb90b121dd25861a18960937b254c010801b077203149f248b99172252461244b192a612c425b83a312c512c64a984b712c626344b983bd137a04ec4fb87a713e216dc9b8857d13be12c44fe49bd827626344e086090bee1e5c2ed83bd105227944f8878d137a27f61dc89c893830ef409d89f6937b25cc30285ff048e1bbc38e914a8d6f1adc4fe49b98b760e4496249b7835a069c70849b58fc6175c1fd851d02264e0a4d6c5271e8d2616a8f83970226170c01293ce896f12dc4c649758f1a286a2d8c7a70aee31da25bc4b706b625cc304851d004217fc2fb801b0b6204ac4c289ad0ba6170c270951f10465c5c2f38797018613444da946102425b8c15d90d70d0625d24dac35b0756009430482df138125d64da897512da199c4ca878d212a034477849b5936a26e44db93dd1379270630485f72a3e1e5c00994492d2632848f08654930b26144d6d50b0b6126162d889c1096d23a650e878d14651ade3c68a048b63254c25b8973130a0ec408685d906b61474a3085b10b8e1724a8889ad13321e9cb9f8947129a497447493f528de1adc4be49ada37628b450a84d51475269e81b901704323dea4d2d031202208647ba4985896e04342ec835b0a3a170c1d8946092e3029436a44b7ab3e25f425b915712d62634637813512a626544b889852a3e31c41c385bd0d6225d4601896089b7136cb11499f870e16ec2b987d909e71e3492944e187ee004c1fc801b0afe4e5c286944489b724dc9d744b7896e31bc4b5897309e6) (q (ReplayFast.packedGroup 6 0x346e3ca8d1a8da31c1c95b44458cca1112364c6d10d915e7e2f88677250d49ce75f9273201936166c28ebeaf3b125425085aeaf375c9c1225799867a2ad21a0c3411569586eb0d8ac286830d045365797834a3e12bc5c4ed0e6d5dfe08b80bb004d4dbe37784d926de4c6abb9c0af2e85162620f8588aee311ec35452bf8cc64afabaad34f25bd5d2635a8a8c9a27305c35a8d12ab17562c2894f05ae7e1bbc0578f04ae83432410d8fa2ae5f1c9c839572d8dca3d822c4c2970b1112e627b84b8a25716dc3ec838b22555c163629704ad1f085484e55d79a5a3de2a65c4cf09614b7628495d6a4c704243ee838b2a9d465e3778f60a2c3261496e93d482b709fc0ad4e278322389a684c54b288908fe19a8337047d21f63ea87b101f6498c4a3894924ba21f43f787f52d1e465a058c0b125f131ce8b08d090dd231ca8b0c6e72995130e2fc943522c1025e03285590b5e130c04b537fa6fe3d9a610c5d905b60b5ca9687812e812cde6108c5700722cdab93c03f02bd5c960a581451e695c5673a8fbd03524432b86cf2120d60bcc82b434786960d1c538570386964562b7cd6770316063caea540b8b320dfa9ebc20d207126964d2940b04264f5aa05d40b1f651efe3bb87beadbf0c1c82e4f6d8bea5dfa793cf6d1dfe0b9479356d18426403aaeace45042638c2749d5d505de3a4aaeacf23041a3c5a788c21304320c0478855c18aa6155432c5565a06e094c7595381a7023ebc7c981ab1c454e069c08e67033e39429c0c1a52701502e4d2820f1f114f5e818820d20e13de6ae08f792baa41ea7bcd3d7041e3e4a7b5c3f907f6131c2584107820e502c7b5820f043a3de27b5cf8d042e3daaa05c1072816087cab256cf839e4752b61c091040d5aee26396b79b061c2c85884c8ad4f02444064f4b8b723d2ab52d6a51f46409c1069060ad4b5a9480582191edd5a96109820f1f053d767ae8f5f041e3d8ab3bd6771fba08347f256778432084c7ed54f58e1612c4a7a4f2797ee3c9c785cf0b1e0151ee1278fdc8f07182c3db802705a61e0a975d01b0436414a8bfcf7f2a0a3e4a77fd17f1dfe3e0a811c4e907fe122a80ec5770bb93c6e23a947a9e2b00e40db91be9e273c4c78a902b05e64072789cf131e360b948114f1385fe0b9c7894e2b9c5617d46f6436da5d60db48f05505841a08447ea517faa0a3dbc1088fa89e172fdc1088f0aa15742ac8bf8f0eabdb5ae42d7550383563ea2793c1e7041a3c9a7a0d6a71e820bf417f8f0e9e833d041838faea5d717cc2fa92eb040d50160dc91d4a6cb00e48df4f279dfe0bec7888f19842a3c9a77fd50320152fde78c8f1104363bfa5dfc211279a3d625dec80514b5297e27e85e694bb13e439d4805856e2014a498a5d074a0e7c1f483e5055a0aec15b8a71287e29ac3c895ed177a297c5df92f317ed2ef653887912bda297c5df92f319c22ef25dfd43f177e1e6cb3b4a5f8f2215cc4a488ef26ca297a52ec2b7100a0a2415d82ad07d2524c51e8a6114ba29bc97480ab14e2299443f84f7280a297c1d58a74ad3350fc07b517b816a45eab49c4f12809201622083b107520e8c15d82b7051202945378a6114ea297c53386e70fba1ec4402894b12364b7c53951e78bfa479ab43c9150e6d59e60718a7097db13e42778bec9def13e477b5677a1de0cfc5385675a57a4b7ab38c5a9102e133a7d3cfa7034a06ac7c54fa7a0ca06847d35663904e179a907c8e511de238c3388575241e10ec3e3552f89fa17042f3434daa5e0d341a08ab8a2c354848b0922aaad709f402c84c12a99530e39094c2a6471c84991554d812a0312a97ca63069a29c2a57c4c10a214fd630c81a922990ca6194856a8263018409853938b52165c9c985e2a7e354bc9fa856f1635351657c8b191a8a29b294fd4c71dbd47be32091f0a36724846f68f94a2ff3ebc1728fa0a2d313b4b8a830c9b033604714512bacee17726f3c4f90a6d36ce8bf87ee9b1b18ac314926e9a2f15dc2b78d169b1702bc14b8ebe9b13014c320824f225536066c08ff69b0f15eca0b4897912e3ff26c2cfe504b641da6c0c1a91ec535fe290929e92f71ac44bd92d49af309e4b664d778a3e14841b8831f05bd055e12881569a6734cc6ee4d539aa6379c2938dd29ad345a453c4d339bce1f146d9416984a205a2692cd25034606846994d259a4a06bc6b44d5b832e58ba6a5c697260d34a6260874b2e0520fe31e8615035a1f148d941b58ca60a040c34193836e52f20b4c1930622055e321816880630934a574029aa9a356c014803902ae08f4a038d8d02b2048c0e68d4b05fe35fa014d54d1ab6055c41f8d7f0052073c0ac40299b1200a46bc8d29035e55346ad8157107e35fc01f823d1b0e05649e6812323c2501c49481b51b16352c3088d8d1b0a35dc39780310c8235f6b33866a907f055caa68d5b0306352c01f823d280e0bfc6c641579b02169c2d2851f0a42055c1bf82db063e55346ad803f1afe146c29080f705ee352a0abc51f0a420b740ab8d7c891f073c0af4157805235e4ab58d812a9a356c1708157039a35fa0c1c51b0a424fc2014d54d1ab608d40144157aa9a356c17582ed1a96590c6c64029aa9a356c0c181572cc634a4aa68d5b030650246a58029031206cc0e381cb1aee35fc6c4804f0c82123c6c2843b00ea20fc419816d061e) (ReplayFast.packedGroup 6 0x954127903b20f6416c11283e52f7a2012156c2ad17165f3ab24d64915dd5f5e569807314c55f56524807314795f4e52584eb14915f460559578a98b5f4405594c4afa32ddc0578b4e869b0d34be3c357219d3476be3903a99ff33fc0718d1caf9f4634973943f26be43ecbe597cda8fa534abe5d43f26be43ec09a9240af8f311c0f48a7caf8b0d64867519185660d4266ec0d101ae3b7caa98e7497170ab45c585c326f24f6c2bd97c519ba0ad48c883f2af8b4ba49bc857b2f892e2ebe38b8aac9f140c9994b8b980e2e2aac3d64f14e12e2e5b58b8b174e2e8c988894724ba561c5d257c980e62baabe3c2ad19a25f1c60983af19bb031c76f86a119b95f1e97496b32f8b4d7cbe1d24121f533466038a5097232d445c880c719a15d265998b5f16a252ec96c4cd1815e3b7a65bccd1196d59e662080e3189551f656a80e315bd34661a990ce99bb2a640718aa297432e8414b8b50912f0924125824d112d2f8e3ca91188d0f525c7fe42ad855a2f8c66e868716d62e84be1893d12362e9468c8c0f17162e842788877075e2d4414b907b0e76198c4024cdd97c60ab43438c06981f1b646079112980f2be407188768d0f50fc97493790aaa253488986d9180e51f466e90d70c661a1a66ec6d9180e435c66e557d8a2e4412aa0c51319ea139488252419496293c1ff8a489a031e34abe4ccf996a038c6674be3a31a50fc5f1813525d2292c52b8a5514a6293cae48a4897c746345d6d43f17c64ba49af8bac97c72b54a1f92e926be43ec0718d0097c3335c2889104975b534c87d4b9b8b7a5a325b6cb750d622e02156cbe3055a2f8483d943f0b864ba42f38b6d1736301c886872924812e6e2e192e92cf2179a5b6cafb2e922df45d68bab17522db4aa08b9aae93038c5905679a22641ec3929241a22e52bc872c0d11dbd2f861568be317c2577c8894687a21a020434397152cf12f862e192c70aae1554a1f92e926be43ec2f38c1721ca08d4be286b12e9237346e88081248239d4b8a8be122195f16ba48dcd1ba202049208e752e2a443421d8be4a1cb4394ba4c2ab079943966e68dd12482337666e910c97c70ab44a6911321ca41ec36c943f21ae4ba49af8c070102443473a868719ba5b940d780e317c5439636c943f21ae439440292e9180e0204b8a494da87e4ba49af90fb182e435c4a6808119db41ec06b8e74982f5d2457d8c1707fe33b435c8c1707fe2712ba4d7492e5a2a32ba4c6b10d662a024a6c805287e435c974884b81021a1411a9714855b46341568b1f28962c64aef907b07e65d241d38ab5259a251c4a6925d10965f0c068812caf872e941868b8aae932c641e8834f054a524a156c2ad231946b686e91ac855b444c6078b1f16325d2483d82ad100a0f9454f86e7222e08d4bded0cf1f7a58dc0d28e251ce95d2606e80d10e4a441476f88cf222d34665d086b11715303e6078d192e9233f260dc6132eb5303ebde8c1b0d62303a91ecafd26222b0a78cc5f524793c2e35287e889e71e9c3ea84f298932b3c3ea8c4897ef3c2c5fb820d1e31534ea698b74af832b643c68adeaf7f11dc40657bd8d661ae467d572dae5a2c8c35c8afaae5b1acc35a8afea5b74b6c74056198f2a4f1c59355459f6e0b8c85752898d723212624cac11596229c5624c37815630da621cc490dce1b946214c49997e1bbc6244ca58faa1f646524887910e586245cc6ef09b202bcaa248a78cc215e427b87a72e5a22e420f8739114e033422147c78af24a2433082e70f8d5eee411943e8feb58043fa57b987ce0fa483057b78f364462b75d6eb096905d60ba81deaf3f062c7de52c982aa5e7a44bd117112e3b7a670c7a719c24a5496457b5a0be0bbc7c954df805601d4a6f93f4af671a44027864304ae5ec60b596510de52f0e0f48c7902ca2f0abd7c7c520e557c63c68b2ea7f74fec33e47398cc21ce2a38d35f223d137626e95f0965f0d0c59795d088df11bca3857ad89ca19842c456298f1a198427b918707fa12ac3559628984b5c1425544db8f560d0c26d47398dca1ce448a92c124ca309253ac07314e92436390890c89b716ec26d571d8c865c72b91c18f2e45553e3ee954e8977168c25d53fd9ed64ff21a3c3d3068d530e30994c2869b0f4c1a657ab87e258b29f9c61727e5588e2dd9622a7bb1c9c9ee57858b265e12034c55d00d15b160ce96c4a74f0fe49d353f580564fd26a5c73f1a954bc601692f0ad37018cb4d45e9808217a2962c503258946de2ce91b6918709c44615767813a1b62041c74f010524962de892491af00bc46b5753833a5d9a9f3c5d527cd12ee2ca84baa9371864a4d54c18c5e5d4a9eec25929810536036814c89a7134c9ee53238c7a4c8a45acd13116a4a32993c7bd264d485690a846aa64f15943db9326af5312bc12d9508af4f02a42a657739252506a5a9cc6316a602bc5c94d8d9b1a19f2bb8c6ef2ee507ee37f81fb2ee15e9625f856a9a2711c468953a78bee18249d354cb87f20feca65530b820a05d419c4d1389a64c2a60bcd13182e2a32445c2e511152fd61538bf4a6331d3c882530588da4c12506c6ef26322832b1fc51b2c7e47fabd1c4c909615e2e358978aad0f47f436a53a7a9ea0fec9d384b097fb0a4c14e8bfc9007139437288032d0d5896b129342af4313f43d046818c561a029f5d3eb0a59))) (q (ReplayFast.packedGroup 6 0x20473a835b1f7a263442691d303e2021476f85e727b606d406383b5069918ee31d86d9222625341638bd320f518ee425863b03ea091c1ad823b2076082c88983d510ca2144974820b010239d411a8fbd131a1a14b8a463b8c760b0483d86d917a62534889463b8c76212e83d92e919b918ee16292e9109620122a3c28f0b8604040898dcd1ba22c142a382b3174218ec5bd8a7d175a543c7bc91fd18012eb66e88dcd0b862eb2607c21b1f7a00fcaa14c018c661b6a5d6c27904f6342428293b4972314140614975a22641ec81d950f07aa219442889751f7a4c4c01f8e75014e03345c2c08d1dbd25d64c68b848a8f151c2e18bad0c762e445d0897514fa14142f08553264a300436d86770c661db4a2d8f789803543cb5b876a972318ec2e18dcd1ba22e445fac09112552e4631d8bad20f62e44a8793cd1ef12e461e98fef14ed18ee2e192910a8e18eca1f90d717212eb62a382bd0c762eb2582c28f02022c141d0863b0a8e2eb25e1cffd0d1654225a2c34914a92c161478b05168a2e86bba83f2968b2c1483d8101051e151c5bd8b45169e0a5c5be4b45996e0a5cb3c4b0582020a3c2a385c3168a2dec5828b7b02020a3c5a28547172350fc9af97cd21f52dee080863b051d2d460e481cb0fc12d1697482b7287e4d7c87d86d9182e444a582d34312eb031ca628ede8c77151c31d4687ac92292231dd2e92f95151e0c485c302264de4bbb83bd0aae15ec2bf83b502524d7c1d193e50772023401e9333014e151c28296db01ed151e1058e7521f60d6c6e68dd10a225bcc05d84bd222e511481d80d720f608d43438fbd0c4a0544426885523a6237ca278ffd2d2e061c886863b2dca19aa147c28f02020ed42a34897926e4a5a323c42d0a1d151e147810107462b6cbcc8d1880af191c02b816a8547356c7fe428f82020a8c8c683a112ea41ec1478897199e0a4c2a3489796a20a4c5bd428f92ea301c1cf8b5120f6225c81d828f16660a345a28b9102260de46e890d701a20374a448edf097a44124bac975056a46324bad18d057a25d4603839f16662d7cba481651cea3ff4065929e92eb2d442a3cc5f01c631aa19eccb5198e0ffc65542a382020a8c8c642ad97ea33341528bd085470e848c68c0f16320a8c83d8c0717410a8e15b8805074a0e7c54f8b1f156a1b9c0b2911729923ff2080c33d055a043408093792eee170c97385570af614140949193007a4ccc73a971304da4f7a0dac2bb0ec20ae411a971514c504061568101077e040412382ad067a06d483d854712ea02fc142827904fe445c81d82a31ff925d676f81b50fbb034483d4547875a2b6a151c6910c860a8c14e80dd01ae5bd48828e7511be143c216845508be43ec886861729590d0610580a6836b0acc15a8adb06825f1a080c1b5067a0ab42a3907b0202037406b91051cea016401a964f2791151e156833d036a2f0c144897515f22b2458f87dd0a8e300464982b92f224b622a3c0a928c2151c5824c01959202d496285030412441481d80d903d239d46008a868a8f22e42a392f898030ae49954bc3855a0cf40da8101a67604025c2d3131ce925d608083a9188e30d4635894f112a4a92080c3c9178641ec2208897207604045c289750ece445c7428c6c82033b7c080919297870f2415d82bd18d25b34a63903b1ffa2a7c5e19451180131a66e68dd11dbe464c2ab844126d23ff412a97d8836b0ab41e182ad078a0ab419e83b118d231f483d8293153d04060808253049e445c0da8ffca8c3036493dd6e91ce931f663e8a9f159249ec15c96cd25b356a4543527b956a531c96c8a6c9a3b15cc5974c93810229b4be48e7498fb3b7c8c98a9f0ace15a463e87072ce2206a63ec0af160931a66238c6920f6225c06b80d1207639d476f96d512ea01642fd9117030e31b61288ffc98d3311c6498c6918da0ae4b668d1c98db31f462394c725b22f42634cedf015e032c65e8e750e0e1ff49cd973a97c3082c16347e1adca443219ec2ad1b9a043419e93792eee170c2ab857b0afe04a4099803d011a4ccc5f094af014e39d405f93e7222e082c3f08b8b18d20f2418780d720f60b1411a823b03123ef4889861f28c23ff41938331219e0b8c85a4c698752110486b94c72e752e2e35296d48fc304342e18129007a4de42ab8133011a5ddc053820b0afe52bc88b8dcd17c24f9c05d80bf095a4ccc73a87fb07620f0c3f096d520761a4406b907b058a08d411d868703123ef488997b3131a3ff4426818711ba18ec378468784160b1411a823b03123ef4889898d0e422134886883323a65a5c343433daa820ab458c97cf17160cf46348adb077e2c6cb2a8ac9156a2c7c93d92cc98d30cf45c5810d0792040c6344c3598da30d49888c6a98d304cc54f88cf222e1b9c58f433d97160f14a3f8ccd19f631a483d82c505860f0c1058ab7067a433cbed842d09d655f2bedc18903aa074c0e381bb221a39d47de8ffd0c32521c967962aa8ff5f3c5c583c5153e0f0ca3f88cf15b6445c54f834d18d241ec58d9655219e07540dd910d2e761c845c29112a8ff145c210810d1dbe04ccb38947f1ffa093c12a907b2fb31ff481d4b8b9716550628991052a8233ec26c8d04aa83144c88284f12a812e2e5c597cf947244125c5cb19076204341d48b1f08821b9c88b84c11dbe04cc08081b51ffa) (q (ReplayFast.packedGroup 6 0x17438f8747095a3b7c7fe911718e230c4b8e4185a22641ec2ed8185220a1cc401a95692076543c3478193085a0a3c886876f0c26115c5f681b71ff90a3e882907b222643540e890fb17da12143b58c6909c62edc3858be88327176c0c291050eea1dbc14781d109ea2f6a0c2d07b006a55a4a878185085a117c2ba90e4830b00d4ab4903b20f6444c28b850f095a25d476f818518e244343b388650e061c2c41b81930545061638f81d129c6567c3a3822b00ba445cb9d8bc280a341ec0258dcd1ba23ef40288189033e068c0c590cf221a3ff402e94d12df60cb40c2955080a3444c83d8fbd0096040402885ed0cdd1f7606a8ede8cdf41ec31fc0dd220917b6216821b0c3e134422a845f21f644340a8937d0e5e2154a40883b11be2394335866f11de17b431f86bd234e0bec9d74051a22641ec7de821b00a24414225876f0eeb13bca46444ba1aa43ec24284f51c5901462ed85170a1e444c01a907b1f7a12b4028844b0fba3b7a028c71f043643543a390fb222e0544345884d11ba5c747fe805d2e1d012e025803f00a208d43ba87c1831246fa3bace75222645b48868235007e5794053903b011a1a3c76f877523d63ff412a92130f5b24a487d477594b606cc315d1ef1ff91126067910480a3012c01f8e75020241ec0288189035e057c8864051807e014410591d12a1d01a610591de80a341ec73a85db0892013483d8e7500d210b40288575a2264434309907b0e5e00fc04680a7045640ec34784571ffa4c7c88b8767295a18f4126851311f212b4bb244578492190433588df2de901a683d80691ce9112ea178516889341ec73a9113009a41ec73a80510bb639d4224845b089610b42f490fb005a00fcaee911708ae3ff40dc96d688af013caed975d10b91126028862d007e145c28795dd0e3e12b488b868b00ea3ff40dc890a80eb576cb28971c809739d4080804b27bd01a628b850f285a01460668ede809b036c882404b9f7a39d48898069042a40ec0259715031e06947fe90cf04be49b2025d1131f7a01a410a903b0122082c7cd91170c3e39d42ed804d085a014488295e5007a3d3403a910d18d6235c0258edf2dce098c9764075abca010487d842d01223e6c88b87610896144c2568075216253ac16184cf074655ca03ac68b048e098c12f8edf1ffa5444a53938310b1014610a903b0416134402880cf1dbd01460488f9b2422098c35393632249013688980911f36445c345861f005604f42ed8dcb1b9e01d488295e50a2e143c01e80410e3e1d842568f4d21f644341fa8457087618f447c88fb11ae17bc46e889b009a01443788307080a1eb43ed82ef0ade1dd203ac0911f3601d487d834d8082579203ac34d222e444c39184d1090a4bc45ed8cdb11421d9442195e50c5600f47a640699f7a187c73a85db08924414034898d00ea213442a85e90082237441d88df221a579481d8575085a25322bac68f220a176c91785170a1e446438f874f095a459c88b85b70fd618f463586690de215d43e0894280d33ef473a8dcd1ba20624b8a818f034a1d847fe90cf0a26145c32796f700d210842b5832f04ce4da203ad0fb220a187c73a85db02a2214c42a884111be115c28b842d00ea028401e8a5b1e9a18ac886894d98d6445c9cb894c98d71c84a55462b837e3ff4027976a80eb43ec88285db1cea187c0a8885511be115c28b842d00ea443488285db01963b7c04693970276029c88b88050e422b7203ac15110a6210401580751ffa48d44a64075809e01d222bc71f0ec21d3c8869117087652aa224cfbd1cea37346e884d118d643ec0208c6d03125c540c781a52eda18ac22b84491ffa433caaa864f00d247e4197867f26d2524415794ec98db010430f8e75131a215441d86d789de13e4af286d70d7d31ae7de861f1cea10dc24292f11c5a227c0c49715031e06944848ffd219e5bf432791170e9209aca738321248a49fa634c24b04923b7c7fe81b719c5317e1058928986b18cc34e822d0db5305e31982372a19303e105891c98031d044674bf5a72e389476f8ffd175b06448008ba1909a054218ec20b06392c1621a840292eb00e402c942d03a201fa36bc68f207518ee10586d8851f4414889876f090a0a3a2a3c63126890d3621e8437221a0a3ebb690fa83fb1b5c34e8f78836b39d47de9715031e189c9418ffc832b06448864101851e170c08085470c764a440408e75032a06d40fe907b12ea296c1a6914b1ef2044c2e1977d2a8525d60d081ab035e3ef486796cf22190d36889907b048e0d6c52d8c0f12e907f60fe875b2eed07f60da85c32522020473a8113222607f41a682671ff90d360c7819d1f7a45b488641fd9cea296c0fe903b042a3ef48ea91bd221a5b945f286b917b507f652d82b5048e1c7c6e68dd103fe07f412f826304ca3ff476f91170d16542425684af08fe44142d7876106fa443485a921321f646f47de82e32f8906d6157834c832b0a3c2a385c3020218ec94880811cea06d4582907b032a296c5bd8d2d22963de25bdcdcd1ba22fd4a874b058b864a440408e75057e5bb4892894d81963b7a0cac1a1032a06bc7de8ffd221a193c425c62d0d0506d6080828f0a8e18ec0da834da0f6170c9488cdc836b08ec15d85c3252202040da82351cea3ef40d297c4836b089c11a911320760aec10585c32522) (ReplayFast.packedGroup 6 0x12bcbb289028503075c3b08a1682af3ef430f9117000a012c0ab903b05023ff4b9d804f031e190c5a1816a850300ac30f8481246a06fc76f923710ca219c8e3883b2dfa486c882849f21f63d9c2018795085a5a7c88c41578c3e001402584811b9a374411381571ffa063ca43884d10aa20cc41d94b7294e5bf41238edf220a061685896cd094251120abc005044e06fc12f8a5b29ce069419390ce800b0014337405791f223ec419889b02d600042014055886a526a026c20b261900160808055220a444c0c2910d0c2641ec397800519da012c240804d00ae3ff40cb864102ae082ca878d830fb9055e06a81411dbe470481d4057a22641ec0db8ce30ca63b7ca5e82772076543c02b404d830a0154882907b22264434397800519da012c88b868b009a082ca878f151ffa065c12881931dbe172413c8b7a809b444c88b868b00aa0614882907b221a1cbc67680050096120402694c3120623740ab8ffd032e5c7426f932282af00e40db93c480ab06140028ced0096444c88684810942127c24a805502ae082c140950e82af184c83d872f0902055c7fe81970c82050481d822b050309eca2d4157836e194c14094bc80ab43ec889910d0c2641ec39780391b96373c88b87670d160c547fe80550416543c5bd8157039a46fa0abc091222e41ec7fe8251221a065c6e68dd1219e09e476f8d892a12511479c84ad040e4d1c3ce941b282101561288197027e18f434583f50c261cbc99194c3087210bc4818907106623742f788fd02ae05ac37987af0fb619a402a936b261d0c5601c805d036e01ea0f7c20b237d06160028c5119d9059e02c807e82831a3c12493b12de9001683d80050c7d015e34791b118e101363ee9104800b444c83d8fbd0436187c676804b0902127c87d8033000a443439781a318ee4dfc42a85231076237c2f586c30cd21e34bdb40059f7a00cc889907b0436187c6e58dcf0cb653647fe818b18ee38b49bf884d10aa15c441991d310765c0488b8141207609141248a5b299a015c0ec8005009a433a0a0c4d100da372c6e780912ad63b7c12780532d5a015c0b386450886228c46683170e3642d2080c4a300950226b72969d2cce31aa026c68f0c3a213442988551066474c44f883b02ce53341ea84070d820c541898089011616ec3ec858e8097040402581410476013401a80a7011a061488280d31dbd06160a0804d006a06120a0d3cd028107162568646828301340f7910520f600d40a080a7011a1f720a0c04d03de44147de907b006a082c118809d20760504886873303460cbc21681c521f60fdc20e86311de215d42468ffc8aeb068c124844a891b051c02e91832ade04a2225c6190c8258ac47c88fb1066213c0b5800122990cbe0d1975721f610d40e240038062000c8a64141846240ec10590d521f6050488b873d065e0624a29432f8eea10b486a81c521f5050601a8dcd1ba20504216844f08c207140c4819f0316433c7fe96fb2ec215aa0e2c4ef1c59050601a81410312062c03f805d1ff905060a0884d1066474ca4b92371ffa3b7c0e2955283df3ef483d80350bb607bc8e8903b065e445c3a086d883df176c0fe910d03461344355820b046240ec19791170e82233c28b8edf085a1154125808521f605049be8e2d109a16cca4091d311c607bc456869509190cbe0fe910d0c32068c197842d08aa52b487d88fb109e0502197c24d03fa443439481a30a1e5d5c25690fb22ca58340a041fd8ea65e3a026d3cd0099064e2579508830b08ec3ad9767014d01367de8193221a1864b8a8185220a39d4026823b1b9a37440fe8467008218c477893290d321b6a0fec43d0bb61dd42a38cd90e8643ec88b863d0cd623ec44d84ef2d39064e9ab804c830b01343ad95de80a3517ca19404da79a39d483d804d1cea41ec7de85db00a244340c2842d03264fd41058f7923a202446968491001e00f47a696e7060e44641d9922c832718640d0885511be0334a568edf1802445a0c2cfbd0c3239d483d81a10a2e1d0488b854721f65b94a5688f911f620cc4278151019a082c7bc8edf1872576c7fe40519f7a41ec313875300a2082c0fe40518bd243ec31285db0ea6145c21684d103421aaca43937d1c5a21342d994811066474c47180cd115a3b7c2468c0108e6445c01895db20763ff413a8d2c809704040258051123e444c7de8193065e176c7de8185220a062401a95e52076085430f90d521f600cc242844b085a100c44f89090dad112e86a90fb090a00d4af2903b0d1e1dd4aa9871f0e923b7c35f91af222d06160c2832fa21a06449cd8ffc85470cbc2b54193a22600d4af2903b042a187c2ed82a3220a112c886872d0aea10b40c98bed0eca38947fe962b11f623c436b41938546441401a95e52076085434781bd1ffa19040c98a388aeb44348829113006a579481d868f181a1dd415c87652aa638943158ede854700d4af2903b042a187c3478185221a0a8c216845521f62fd40a8911708bb215446f8c6a8547061488680352bca40ec28b874f222e18f40c9955300fe3b7c02e91f11ff9064e01a95e5207606f415c8ffd014e47c45c241858ec25e3a028c04b222604042ed907b00a2061431f8189006a37346e895692076064c8868197035a3ff4867805d051f5d8403f844d08ba5da20c9c68f08be567c28b850f2aa6)))) (q (q (ReplayFast.packedGroup 6 0x396a361c0d72e311b06ab2824d04963b6a35dce6d019a3b5a34ac21b220d1a0606a8fb2851f017401a828e8cdf37dc06a8e6a8ca7194c70b81af1f69194e0d181a11cd9012e0258e168c8b4d6c0d0818b1c5118fe21685108c57037487f45ed8c4a00cc20196672c551126bc684488bd7034476d458f8c7a190c7fb449b81a23b62249c5c912550cbe1979070891b0c8491644598c3e52144c644498c3e5c0220cc42d083110e613a961c87ab036c7d9432f819e3afa0c2c0db019a3b520abc64329f652da080c14908da5ae2044c0cb1d7d012e0668e9c800b001404481570202305c11b86331cea429c886804b031206740ae8ffd001652d2025c00502ae04040258c171cea1204253916d229643ec88681b316a200b4b4e8ffd1142013ca4c4101811200140ab804b1f7a04040c481851cea38947fe819128a644320dac0352ec106167de86970e8601b40c79715036a3ff4324923522f24e12080c1570112001402581011cea061481d8e251ffa3ef411d83d51dbe4c348868641065e5afc42443d584761a5c3a1827121d62d341d8948f0da9040608080d9220906160ab8089000a099469641018202055e04480050096444c0ab910d030a3ef411a83d5123a39d21eac1851f7a08d424083d51ffa112421c910488930b1c81d8481093e43ec9c88255085e3b7a21cd6c511f6226cb4e87ac885f09c43a788c32de60ec416143d584d606cc6718edf019e4c641604185858e40ec3478481042a061473a8e251ffa06447128ffd0c820b1c81d82150d1e184c8f88edf04e201649e484c1220a1cb435f8903120e20cc42888fd18ee19a4000802f25de3d3419f971f219d0616309848127ea214c42a889f10765a7435f90fb0e5a127c88241578112001402581571ffa19243a49113090245b47de82c720761a3c10a83d503125ef40c78e7508723b7c0298085120221940c2842f21f50616019818488731d2490b43d5a2da3ef4163903b042a19243a483d51dbe4004426898d02a239d487d81d7085f116434043d58e9209c41ea910501b239d40eb8bbd05890f56138916d1f7a19243a48481093e130487d87171c5a17cc81042c784ca1a8c1404157811200143a4804b04d606fc05282c08113001402591170112055c60b8e75058e44341ea8ffd033a18f473a84810946129c88290fb2dca1c9c30b8d7d2d390f56002808902ae06cc8a542c7800a022445581578112445c0258fbd02ae44341638ffd0946129c197910521f6227c393843511fe58aa197c6190902128c253910521f600cc58242c7a22e055c886863d1f7a1864044800500961204163903b0946129c88290fb0e4e00cc21a84031132227c46e88ff27ba19ac76f832f2e290b1e217808882af3ef40ab8089222e001402584810eaa189c7038ffd07aa5cec25184a70952441487d84431cea3d940eb87a1058e0b04b1b826d1dbe12bc2f3843888871894019818f009e10dcb6094a288732fcc27c8bf0885f001412f8d2c858f0f9416343d5800a02243aa81570d3a49c20c2d1c7027a0fd47b380090a46038407797831e99055e044823b00090226002804b2226055c1058089030a40ec10a95ba832704fc390863d0d16528cbad885911e223643c386ba830b172410580911b9a3744130892a8113055c10591172226001402584811cea06140c9903b007e45b488686130e420f543e0808887ab45b488691bd093e06cc8828ffd062f10f4ba941939cea444c3458005009612048e68ffd062e44343098721033a02246e68dd103250c5e8538004830b39d40ab820b222e444c3458005009612046e68dd11f7a187c10a903b07aa3ff40c78185221a1c840448193893e0c5c88297a91dbd061688b8643031e444c0ab82152076082c345804b030a3b7c12d94a710b210bc87d849f220a1c8c0c9442f9136444c30f813d0d1612041fa8f6711b2148c3c58771233e44620c2c005009637446e6831704c642c40c28c5c862f098c0488316830b098c0c243d5a226055c7de82152076024430f8e750416445c002804b090237346e8825f07aa4434b8a8317011339d404490fa87ab055c1059113042a40ec048800504be08142fd85f3246a06fc76f867f0ec2112218bc4a51255055e88b91130d160014025848102ae443431e87212986240c48391d311ba471c18b83d51cea10bc21c903b2e7648dc37a8edf095a016413693c88873072461482250c6e18e488c90fb0c4259347a6442f807207248e6903b246e4f1476f43d5862e445c02584812986241c8e388fd120620cc0028dcd1ba25a7487d83d51ffa0674b6288eb294e4414123973b1dbe124c24d8225288a5b321eac005036608d48de4317a22e012c24094c3120e214448191d3106600147de93f51cea0c5c81d92371dbe0cbc7fe8191292d0cbe13481bd00b24f24b309552862f012c24094c3120e21447de93f51cea23f448188330e420c5c7fe81912c56529c0a8842d1dbe43ec02c9334862f3ef49fa8e75000a06f412f92490503089c9d0415782ae45b40024157a226445c002804b02ae39d40eb8fbd0c3e1a2c240828120760c5c76f923710ce20ecb7e86bf220a1c7c50b43178c3e0164aa9959f085a116488290fb2dfa00cc44e840285033ef430f868b090237346e8822701221724495824704c6097c76f8ffd0c860a0488287232dfa) (q (ReplayFast.packedGroup 6 0xcec1a596ab047e078a742d54928ea2b92703c68d1b9f0d243d38d810b7a064c9dd4d8183262bda66dc7a70dba1a346c0454d903a2cac654814d06924b9c411838119b6142c28287571b9e0e645678af115fe2c2c988841f1296253c45d88950a9a03441ee4dcf86920e7454683b506a6373cbb983691dfd373e1a48d898f4e362266dc3490f4e4b9c36e8cdb1a3236265788b1525662bfa68cc3990b15336e36e8349151a0a7466d8b1499531f2c40e89b28f971f2ca9d48c98b7a2bda3e5c1350faa1e9c97383810f961b74285954914951f2e1a4868d0f1e1f2c493925d1962293a448c5730f1a16ec9f5414d9046053456f814d0ec6207441183810a531b745718ae12c762b62237d47d148d05360a6874d103a208c2378b2917aa4b9c11c8b2715de09b4551828907022a2c29483dd073a0ed4b5545298faa223c44892c124ba5dc49ea8b092a722bf2237c763029a1d643a6881d1952170c2f1855325ce1b7434680a905120e0468c8b2b15e62c5c6c4878d0b7624d449f92c111923a042948b0107fa5e84255846f1619362658b878d2c462cbc56883b51579346697386dd0d1a1e9c68c8d81a5ea35f64a488ef2519346614486dd162a0d2466dc7a707020f749518892995332a43b1814d0ebe1d643a68cdb0572031cab9925f2a6e04d4a9d86dd2a725f4c5259241082e1ae488d4cdb9952208c11c82be995309b40a649b3826a29620a6c7630e9a2074411814d056626cc6544cb18b7656e2654cadf15c62f3c3d392e7135e53145708a9515a62b5c3ea9196979f170c93c85e29367053415987630e9a20742e189b3135e178c2ab919301b2032c09a8ee7149a29043778a589367170c3b1814d05661d3440e89af0bc6155c8c98135149a29047d68a58829b1d8c3af814d1366170c97385e30aae464c5ea8bcf187304d451e4bd5826a29525e7c86101a604d46fe8667149126be4d784cc9367208c531876310461d343af814d25ce218461c89b3179e2f5261cc0d31bf92f5665784eb19712f3e9ce89b3195e137c66049b38cce2b4a4d7c4cb0aa61f6e2ca85e284672ddc5c186ef169d05ae0398aee829b05343b192e70b86178c2ab9193026a5f520a6c2390ec61d7c40e882307020534119964d237a48ac23387db02d62f5c5ea8bd9179e2f242bc85bb09e505ae61c8073195232cc0b58cae8fb71f6ca798bc9087a10ec88e47db80e606c46548cb3195e32c40c9c5bb0f1a15cc957416b8b7615cc279414d8472208c3b1875f0eb205ac5318a7d057e064c067912f1f8a053410a825f2089064e7508eed031e0854757825f1d6d05ae411874d0eb21d8c11c8a7d1a320afc123863d1b0226cc4d78bd719b618644ba8d7d1dca1a2c10a86b91d6a097c756804f02d6484c0c988591dc23ba446c86350fb535f621e8bc922ee2f3426c91571795336e3b18cdb1af936060d489751afb036474f4d198ec61d3466d80d91dcd336e3b1897488bb186422e93f48ee71dcc9844cc796f6331a196c5f119b50a8e19682a299bb18cc12086da99b717ec36d4cd9805a4fca667c23110e133368178f170a4e40e20fcc149216607e41e440e981d20b5a663d0fd1cd610ec8784cb787f20fecbd14cab8b924dd244cc015275921c6048929890df090404693308c8b004401180f6855322643228fe480070934154887110de21448e980028daf1ddcac646c18d8249ca329c6d720e641840d88e44865f194c7c28e45035241ca0c2c185065e3912649c1b908be00e4469425384a637da63ec25b0d161f02638ced904223aca361c6132d8a1a3c9904089ae361b0c0444c6d931a4b3cb624c69885a145a62ec0d921fd24ce02d893298a34a3cbb093f884930924bc34c3980e632c244cc64511323e12614d1c70c41204e0c78e748d3f1a7c32888130e25305e2938f48981b04dc5294c01a04e432410a8fa297eb22ac06c8b5097e73fd4818825722012fc617e910297d313dc66c4bdd80c655324a6cbb5015e2f72475c8eb129a431c0c68fb497870f148c64bbd9f72085481b4bb780c64f225c2c2bd057647a25bdcb7b21e610f47344b7b886a10dc7364b5589d613bc5ef49099212441a5a8ce171cde085471a4b43960a3e5c1728f06960b0b8c17d8f2e929b253447548ab915643fa52dca5b1f6a385c0d88fa294b7296c0d281a71cd90d1e1a5834715bd296e86381a91cb525d606580d310c125360cd81911f4524a611a803f056646fa479c8f31b01247ea44879e923b206cb5096a89147228c7fc49099f6a085481948f391e606440ce8e16920731945aa49019d3a085475948ff8c3206a4a7793f491e73ed4736818f1fed23ae7fb8f63034e3fb2466c35303c122ae81882151f65228e7b182151fb9227605597d49133063c72241f983f221ea42ec211204d080e1058202909755c47f7829b176521262f885f322de1c72421c5d92e89210643d9192849708aca2d424984963acc1248eaa8497092ca3d483b821a4f3a324c649109519bea44879a830b061433747eb8ae64dca3eed3790af61e6a3edc7710f310ce607f83388f83190cbd847af807e02948df47ad81861cf44794787853a27aa32cc5530aaa19649c74439812a10e2098c09504f204c23b2d2e901011d1e34597a88e7b0184061471b807e123a38bd1d3292d1b5e36b8e6d0356431a36bc1af035a) (ReplayFast.packedGroup 6 0x43ba3dcc78d0b764ebc49b93ca8f5317040778a5e8b172cac5678b2315e21f3c585423f81de50fa07cc7a71e0903be11f80f90b860f8c07785db0b16207456e8ae108de2b541b2953f15ae17141e28a948b1708fc07c83e301de176c23787cb0f5108fe07c85c307c603bc11f889315be2b74441858b0af624e48ab807d26662b4c02f86ed0cc246543dd87b915ae381c1a98d8d015a3b322c5c3e30b160f8c07c80ef047e2b7420083810732310c53e48c980be4652449c7a9047f03e41f18381103a08fc56f48838802291a349c5bb119110068ab836481f303e45ea85db01f21a4c3e488830802170c1c081351496246427885bd0d6255b4a9f893f149a22cc9e147c9912e2c9a349c88301f21a4c20085c301de0e0446a813517aa455c3e48a45168a2cd43ec85451962250452787bb0af624e444948d581f254ea449c6ed00f9220e200887901f31a4c077836522ae220c1de83c32d560e0415380f9131623544498acc91ab1ac41538b4a81f303e459348838d260f0c1de8401156e2e6c2008b228d271ea4200c401103a1a4c4d947cba5ce0d923d4c3e3104d1e9609a8b928d271e943498bd48f4b03bc1b292e714191a4e34987fb07c61f2c41346ed80b6017c8cc469387c61fec4138401a5ce03bc1b2c36500365d1a1b2d7471132002c00c805910810c6eae2929a81e303c45ba410b8cc257da078cb7316fe57245bc40ef87c624b418d810b0dda0f0c703408b8f1e1f642bc866109ee14642dd8f7b2c66461c9298935127603c417280ef08021ea43d2888311aa4a041b2806f0d26022c46d4c4395c20a843598d008f8f29640718b0086c71f5462483631492229c52643638f4e1f543c781092622251c4a4888524ba23bc1b1961f0f8e2712608c7f52b0639dc19f8abd155a2ac4445c7d5114d1fd65908b2915162c9c5848c11188513ce27994ff14a62c945658b11112204242dd888a89e71a342798ac7149e2c5caf18ae889e716ec34684dd09e61fd459a44dd95a22a3c5868af31ef60a84359960109b91fd63c685bb0fea173c084888a9cef0cfc55d4e07ad0a45626c0cabf259a2aaa496c10b0dda0f0c1f1831b077a0d4c1ce8d1d125a042c1f186ed077a162a68ed7350f3608e466d410b87c60c6c0858add06360f8c3768d1d02262b843f183990ba6048c6c0857b2691360653e82a10d660e046804d1d86360f8c1ce80a51a33176c2374d018bb62b7c23797c122ae1fc4569893d09ee1984a8b4cb19a0232c2621c6b310051be662186f890fb16f443e46ed87c61bb266dce6501ae41aa654d25d196130461508a8a96d316ecb1447f98f1a2bda3fac7d514f62b1c56286b30b761fd43fc4893a56a0c3218dc31b07a6042c41383bd073a02941e9810b0636209c1e183bd073a0d4c2e18b690f36224ca9f812317fb12c41e1809d014208f432a814b05ae0f14b6d884091272da43cd83d302160c6c41383c32d560ef41ce83531126170c091810d0786090c11c823d0caa54b416b80e905b20f1409985f50bfa1f7cb6d867d27ce418a5b4c3d302160c6c41383bd073a24b66c081231259262e57e8ac30a8a2aba496d3b70dba15eca8f851b245656d42c6809d286a1ed422388429233292c5a28a55166a55fa18dc92d06360f4c08588930b161f268ab83d307322da4a9b9605026a2d1452a8b350f1e1f2448c9664925b0c6c4498381054e04d45ea8a4b168a1e3c49648939126262c18d83d30216209c1e18ab715122c841cc854515952e6e5658545164115262a48b20970f30445a3498b87a6082c1ce898b0216224c1de8b2496d3044c2e1847509fa5844a9c9663101254724c5c3d30216262a506c3d313171fec41347f98dca13943fc49878d622e6a4a0c135148523de3778b069127042c43cc13514a50c6e18d8b2686530cac19447898f222c5a2a4ca5301c62bea18dc3d30216209c3c483810bb62c8c44b80f987862aec3d58aff0692170c15384f111ee0ef45b483dd112a15ec4478893117e21e43e8831b15e203e42a4953f23265e9c58548f7a78e347458a489795fe038c52b47898f12225c1de953a912f0f4c2c547938f364f1c5b490a88f130f4c376c10b104d1bae285901f0a531cfc7b5410b8216208c56f810b103a208c571810b103a208c294854d87022b8456a85bd0a9a29f41cc95a5157d153635c9523173514a61c0823f8a1614a2085c81d047e042c594414d826a2e1a085c8970a9a08fc0a6882325ce1f541c0898b130e2bbc4a084d10a16141457e8b090b7a458420f847115160e645668a0d15460efc55c93ff25360b24aa792612682251c08587890f261bb4375888524ba23dc1af8b9b10ce53324a0d2e715de1b74589894126be2bf427583ff1cee035c83e49418dba2c4c68c89b9073a0ed455c4897847e2f522a6c23f164d12ce3ea87a7112e4a3211fc23f0a9a32a4973814d103a208c5fe84d10a16141458084b3073224965478b0d0f1e11c449244b396020e042de834915a22bcc5868545255a107c2388abd126a25041df92c1112a12cc5534bfd86924b9c36e878f0f36336c1cc83b507720d4c5fe906a99b70e7468c8b0106972b445798b1725b63dea11fc54d19524b9c0a688230702336c28585050eba177c11f83b52d560d2c6c0c12327310d2e6c085bd0f1e064c9308ab2847f174c703851b1d0a))) (q (ReplayFast.packedGroup 6 0x2ac426a8aae847f154411f46f98e3e1be218bc727062d1fae23c97be851f0704147444b8322112a3e7c03b2ebd15d610685748f975aac70347b985ea2c123d4c20b10951e463098c6a8f070414b2941fb8fce07ea39cc3e32f711b96045882e8977167425d46d984ea2f72306c269176d06d60e981b48a8f129c2a345e58c1a4e9a2e8cf111d25162627b85888b9b02bc9b7458b8c121e0a04bc55f012d1466b3b8f5c89e7062459b44dd8b7e361a059c0bf096202ca215c29714b9100614b8aa482131724b0b40f182762b82077c08b231903262db8ef72a25022e064808b01de176c078839b2d660ec43cd81090db210045468c19170e45243588a80880303c41cd808b02121b6407780c92d661e6c200842b0d72452426dc795278e2c4a215c40101de03c4064810901164ba4bbb84d12d662c9c9e3972d15e2321458a440181de03c41cd80c90212022c36c96b30f362bfc4e0972d229108fe2a7892b2d52468a084c0f101925acc3cd80ef07620e6c60983af018e04245468a7718323bf405597888213032460980f1076203bc1d780c72eee1344b59879b072e4ba404584db085608fc34986b908022b1c5898b030fb204249e380ad1a861732200c0ef01e24ba406496b32eee13441cb842b0d72022c34983b1047e14642008791190a2b0457387d90212173226dc0c901e20ec41cb808b15fe2bf45258ac310ea0eac557423f94aa293452797d324821e443f540f99d2a3b241778ea881e308fc0788adf01f22f54078c0f909ba022c2ed84db09e62b5457080e301e22df2279c08b2a7604d448c887889b703bc97440f981de022c07c85c3011603241de80ef07865ddc26e92e90a224de42a7855723264f9c3ef82d906a60e741b284db0f3603bc1a4972b0f25137627984dd0b0f2f5456f44dd89e603bc3cd858706a61374b9a87ca89bb03bc2ed84dd011615322c3c4f301de0324609879b01160f0406385872e6a531477e45879826031c3cd85db0a9a54ec3c780e3230a3bf22a6c135149513ce0648c130f3603bc9bc83bd07860f142ab839d06a6464cb838bfc89bb5aac3cd80e3175e43ba26dce071a3905360a68cae86c70ffc569434b832238ba064c0ef287e0d8c1a580c901160e6c57e8a8b1626100635c80ef0b86179c26892e92c3232145774363964e0d2e2008363019203bc59592e9072e0d2a200c36301920e04200839b162a548c2de87d52d1a1fcc35c8c1888030d8c2ed80e306c616e4064838125420e6c5468a57075239dc220828d2e210d8e0458b01011603241c0839715ee2bfc3ea86930f1a1fcc49a9265247904b628297768193032456f80c915c6022c2a640c98192022c07780f995fa4de42bd857f26be1e6c5898aef07fe586489640c981f2170c04580ef287e17940648b0106962caa064c0ef0b8650fc2f2868d01160e046e785c301de50fc2f2808b019103e6077943f01f2022c1cc977725d229f4b9a84d115aa2b8456c928915a503e6077943f01f22f545948b13076a2c9c4dc8ab881f303bca1f808b07325ddc974879b0d1a032434980f90a0a1b643c784b32292307c58040f9811603bca1f92e901925ddc268839901f2249458040f981de50fc045869325d21a3425940c986923624595408b8b8203bc20085e709fa1344a1f839b072e5c5c8b8838101f20ec41b1842b01162c4c5848a55159a2a2c2dd8795015a1f6435987f7126a032409683ab1571022e1d880ef287e1e6c1c084db0ba24f1c26e8a85138a29ec4ab89590cc21f64084808a89bb0a841f090a089b72cd45278a3f2cca5804b4a442b8762295c5858b27159e02b443f83ab15750d8e5918b211596294c43a842a81f3170407784010bce13f4a1f839b072e5c5c8b8838101f2136c3fa858b06c6137458b44db87360ea46088441052e5c4207ccb2316422c945838aed15962c4407c8193154213cc1df8c108803100426d86e50e72291c3d48ad701de45c456985d115be198427b896512d20e045708587157e04243ec823f15b2022e0458cb08b0f03bc8b88ad3083e2b7c2bc83b7047e332c2c38aaa8e731b94077917108022b4c56f84db2eee13f456b83c52f5a2a52372c4db08022b7c57180ef22e22b4c57087d5114e1ea456b44db81de100418c8adc88031ee420084db17aa03bc8b887b90802136c37286610e7254ec09a84db148a1f3c11f8a4e8f9f1f641c08b4519611ce607783b7047e1e6cb5583532e7243ba26dc0ef22e25ddc9bc83c3077a13f42ab856d0af6464c26d83c501520a9c1c0873915622c2458595f116051ce615383810e722a8c3749743117e2254b5583dc8e731984bd68a93154a2a7454887ab133d136e5788aef155a2b0426d8ae888031ee415380ef22e20e0420087390dca04d42e08a5514ae293427e847512622da45274739854e03bc8b884e50dca04d452c873914a91b9609a8a4888031ee4077917107025ddc9bc840109fa155c2bd91930dca2c245858b0d2c762c0a372c3810f9e02a4153871f0dca02948ed46e5883e134438f8e510246127c842843b107a425c372931518b22c5a3e7caf315e22bbcb1d8ae88f731f3c07783810f7204d407788828f735ddc9bc83c3077a142c2bd8ab716462c845658b110f560d0c3dc48838632294a3e7c38101de5ddc9bc850b0af62c8c5928b112c762c823e5d4491c0e) (q (ReplayFast.packedGroup 6 0xcfc2a143f1821a17642e3896101e64f8444483f1157a257c3ea889709a90fc62db857707e21f544a184ef26e22b0a1f8d37115a10aee1f8946b057604dc19f892c85770aec1f8c0a519a10aeea35813714ae0cfc1d28a9082cb0e6c07d88cb0a6e0aec15b8805104a16c41d180a50882121c0b2893707e105963cd946921de344464381650f1114de465839b01f6029444383a30a6e121e2438b1a8a6f24941f88acd162614dc57e4925a7e222243cd8ac5160a26cc51c955a910f232c2d8c0a50b62249444388768b6325045938e77026e2ebc2d848cb91960e6c07d83a51291232e1cd80fb07e60e941d8881f014a334449c8a5c890f1e6c9bb88cb1916343464e8d1f259a4a5424348cb91961a4c506838b255a433449a833f24ca4bcc6464a0d993e28f464c43f187e2345c6918ca3191e340c3d89594936716dc2bb8c7b18aa31d249cc939136604dc5b149b3867e28344d949398f360fc42bb8ac5156e13e454b8938958b1e3c2db8ac492931e6c11a8a60910f25244434b33826e2eba582c78f281a43341c58c7a958b1eac19f8ac495cf4ddc68d8d0a94bb04dc52e8b6e92934bd44a488ef15ce038c5af848717312b9e640848715ed25061f88137175e25043ea8ae716c22e345ce87b109de4cb2573c7d50aee4bd43d38949128623bc277938d067e2d724a0cbb116ca2e3c3d5833f12812b1683580dd27c529be8d6820894d71cb48394a619f2a48c44904a5f9bde37542938d5694a301dc9f44a3d98f20cfc64d4a39aa465a024cfcfcf21c60694745498b8dce4eac95e932e82cb0594a998ce1257625224b4d48f099d255e3d3878d2a55249667f8ba6912f50c442045b194aa292c52c87a709b713bc2da93e287e316d42d98af6869f2bf45898aef0cca39e207dc39b01f60d3c1d880a5124a0fc426d85b111132cac5938acf163a566457f45b189b60ea419d85b107ce00122d8d3bf071616c42778ac28a6f13bc29b43f187e20d3a2d8cacd2c162aa21a7c5b101f60d3c53987d109b7208cbba434f81f616c426d83ab069e0aec1cd8925067622242e196ed10464b1c3b2856d074e031c44b838b0111225e5e2940d178d22262d884db069e222405289569113176ca4944db81f60e6c492833b06aa021c44b84db11125eec5d18ba716d6150c5af44db8b8e207cb59830912d22dac26d8b5e92d3512c26d946a912f262c1aa808701f624944b497bb112d25a619d888992d222224c5c355010e5acc4928137133d225e5648b1f24c62ad22d8c5b1164e16c452b85b1014a04dc44b48a59ca2034470145b1914a03ec15d839b014a16c40c4898b0716294418588230eca5f5473a498b8312301c4118765071633b22d8c33b0b620eac4b4c5db10ee04dc9688a58914b03ec49289690b865bb418588232e2e2b14560961b159a50fc561841f0cce22945634969924a512a49cc13716b1136e164838b216903ee49c84db164e0e6c07d892509b60ec44c5838b159916c60c4835489b724e407d84db014a24941d88b1d159e2bfc51c8b2b0b6a16c226dc4db127303ec1d4941d06a9136e492839b01f602941d4833b0762262c1c58a3927c25b4c56443f187520d5207dc3f1164e0fc407d834f14e224e41f8839b124a2b3459082a527a20e2c3cd8b1309b62b9c440493987e221da49bcacd16422c4c6f38b1a910f2e940718cfc87e303ec49b83f1069e29cc59182a50cc6176c44b915715e20204342807314bd0fc649b80fb069e0e6c492833b110e294c5228a3d0fb20e2c49c866307e232c446dd43f149d221e49b85db01f60d3c1cd892501c6236c2bd943f07e2221c4b48939014a299a4b4c5db014a152249cc663054a1e3c1c58968910f2984561878f22ae584456088871589236e49b85db01c603ec1a7892506761e6c49c87d914d62c442a48a6f0716455c46d8cb094d71f642ed80e3069e0cec5828a6b14ce0e2c8ab953519612c161cd82a5278e0e2c88c8ae787e241e249cc0a5158524de3e880fb069e249449b8ac9071602946a24937924a15dc2db944b026e309c52947d192722c7207dd44927a221dca248925067603ec55b89372d661b74268857b0bb6171c5548a43157a038c9888aaf1292455c3e88aac926f03ec49b946b16bd24de49b80fb95ce5124b598925067603ec5228a570a86296207dd4492d66176c49280fb01c62c148ae8ace960b21d45618ad122ae1ab42bc8ac095231eac5484ae7924a267c09b8a4526e2295a4cfc99f15912a4698b944a94bf3a2c1f88e4a861348c418482d694bb2c9c09b8ba91bce2e72506d3710f5604dc5d78bab173e13e42d993e2936704dc5b8499f963a294455a88751635262e412800491030e2c5f145439102150ca064969a0f248e4839496581ce5a623e3c7c7165125667488e7d0a4e382a492c925073e0d524abd5871665250627793e2927304dc52b4937826e2ad2492d41d124921f65938b2110fa2bf2492c3a310ee2494528833b074a2494496c57714ae503452c4925826e038c492487d8d6221f2492c0a515f1246616d8f9491b7199c57648d59a5a12aa453c6970e250d16331834521c5224e39c90ce907b30cc0fd883c91070a9414b8bb2888b01cc222487f81da58d2425c72121151ed62aa87b5282d20f60aa860e8fef140c23347f5958a2c2c9b88b088fe73ce486744d59522) (ReplayFast.packedGroup 6 0x94010801b026e0ec44d4494181565b8a49cd395014d24de5148963134524b6a9784b087b724b41ec83db219124b683a83d720cd249610f8f9291ef1d6c3a18f6a9197542c4a948b9821a0e8c4b04897896213fc3858f6a90e73e047c882f31e0103262b780c88f0f0a843c347f58fea543c80d821721391eae23b91fd0955042e0858c090b7f1eac2df810b0752225c60283a3181621cc611489787621eae085813702162d2444b8b390f562cec439d37115191eae5a4889716721eac19f810b151a5b4c27784f509f2138c4394897821604ec53e85bf2ef522263f181130bae0dfc1dd9730910f0d4c0f1417f807e478c0bf95848b7f16fc4438a7d021628fc1d18a7b151a28e454548878276042a439c1131682266c59e899d168e597459f45bf826e042e5438a8d151616fc08580ed2c6a221a085c873151e042c543808b0b8604a40868a3e82172a1c4448a7d0b864dd454580e315025c5c5438a8d151616fc3c68897138a2a240858a7a912f2a1c4e285791515222e1c890ce91132a2c5438a8d0b7e16ec2b984b3110f2a3c439ca8710e629f4a9b85c301160ef408683c3025235a40768a8b151a16fc868940f24b62ffc43ec93b2c4521ce54396b310420e945428a8d01161e6c4408a7a909716dcac745bf950a27142df96b30b7e212c5468a7d147e0ef41e18a7b0a8a29e22dfc42d109621cc51f8a890b7e5eec53e45bf8af616fc546808b021a4de41b286dd2c4204a43b180f5267e0e44044487390962a342bd871f0cc213dc51f8a8f0f4e262c53b83ad2e95212e2bd8a8d0bb604d453e80e32d662714540961110962a3c4458a82909704d453e97bb151114fe144853f0a85201610e8211206640e43e290268feb543c107821d20a51ee6b8487b91faa085c7bf47b98426087c829479389ca137c65647899d16063c801477f8e421c8c89947759aea378c0d48d3c8b9f5b2c84f91430e6644e22d8c5b1210e424439190928b6316c43968727213116c642590888a8744c43958731227914fe3948733226914de10b8e96898741e47dd94eb27ad12e6a758106890f5d048304483820e0f04a75441f84ca098ca6544018542546a1cdce770f250d3e52a9635149d0ce60a294350ca90bde007802501ce0ce2175d7d12fa90aee79687b905ee0b8478142b791ee2a820b5c2ed20ad03ee3ba84008157029415d80ab01f6176c1d487c881f705ac05280fb0576328405583a707520eac1cf8a5314b2292c522834f148105ae05580fb05760e9c65085db07520bac15b8805014a15240b586850d0e0204332807307d23a2a0b5c5c30bb64ba42bf953f1042178c0b584d10faa0e6c07192bf15310e6e5518c6316125bac57e42eb815603ec15d83a71942176c1d4839f075602941cd85490d0e1f1c20f85790cc2120c175439b81f60e6c05583a9057632841d3839f075602942e185db2a7e031c0b58549083e038c1758af515320e2c6c5441f95462b341a78afc85770aec05583a910ed10065f48ceb09d633ea1f8c0a12bdd0d3ea3986e7052e59d2058c41f09be02c215dc0ab014a0aec1d5839f11110aee05280ab0752334405583a9014a0aec1cf85b7026e292c52c959714890aee1d580aa82cb04dc52540ab81f60594650839b0b86027405582bb014a043409480a115722adc1f88aad069e2aec55795c915650fc61d885c32a7e2ac455d8aaf13f62af215dc0ab1572059405585db014a290c0718aae815703ec0b28ca1015602941d682bb164e0ec43d583f116462a945958af115fe1004b4943f18b8654fc5528b2b161622e457f434faa3e1b7426180f3112e144215dc16501560eb41d880a501f6328415d834f15de2c845518b2915fa13dc35882970dce1ec4baa434f8b8654fc5848b211546171457e42bb873605942e180ab021a04a407680a1075a0ec4052809d01f6328415d834f07460fc41a28aca87e3121c2de85cf0d6213c41f892cd1416251c3c288ad0a6e2ba425c8a9c890f2bec54c84b915c90d3e5798b01132e2664592816b2b9221ec420977f01e62c5a15dc39b0b86043409480ed075a0ec405280fb194215fca9f83a30bc613440b5834507e105ae5808b25154e171458640ab815605942ed80a50f9102ae0b280a502d603ec65085db0f8e02ac43e8a54815702940b285db02d602ac34385790bb61ab43e340ab814a05942ed816b0f8e170c2bf953f0bc6134415d80ed01560bac1a2c78f067e21ca175cac301c62912055c5db0f8e1ec407d8ca10a920e8424380e30d5a2a6457a853f01565b1a15dc1650b8615fc2f184d12a7e02942ed80fb194205ac1cd809d0ba64dd409485a7021e0aec915924f088e028425887c705ae50d4ac48e550efe0cfc01387130f5a47e42a18f2d00ce0fc411a94d685770e6c2e18129021e4dd407d82d70f364f1c19f90a9219a0bac79f416b81f632842ed839b2d66208497482bb21ae1d949af86850a920d140b5834e8a6f15ec36e926f09a257e226ac2970dce5e2a1f8c7b115962a4c1f88ac2890f294c5258a4107e30a5c358934f0dce4b7a15dc0fb100a0fca0b2c39b02ca171c15d83f10bb20294086809d02520e8c05080f3076225842208b1b13122ae459493ff15fa2104a1895a70fe90fc643b82bb82ca171c1cd82bb014a04341d6809d02520e8c05083b107e22c7455a8b1f1592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13642718cfa8a53139427884f919e913fe68284ef19ed0b8e75380b280470b8c011896689cf16dc2bb84b28673083478740a5814a042a011c13b0046091419c8a2b026a26841de83c313ae27342a28a268673008c045824505c605140a594351f2a0d4c09a83c312a1008e171802312cd091617189668047091419c8023026a2542270c383069247cc9884023804600441cc969909c21b743b182e3104d1386011810d0b86022c9e74339945e091414482e313ce0ce451583910faa0f744479265261e289a258c8291ef1107e63394471e1d09160a4814512f2022c083808b0c1617e42e182450af61e643229724848b181c2fc85e3048a4b1a15dc2bb16850ce61a48a26848b128cb234107848a041c08542e385c60f7c0a5812306711006091865485c702ac2df860b029205140a582e3020e10041f392211f2910060a4814501563de42df42e3815616fc1f482e3072a2642171c0ab0b7e05240a2814b1f7a42d481d8f7905c608341f2889287f7041c1fcc3e90f710fde0098187002a018c420409d813a042a1ccc5c301164bda0b0c5f128510326009814927510096836902d042243a2010d4572219006e1cc810a8027004ca8f897d027625ac00d80132a3e25f200dc5db1196004c2e386050c120e8c1d887e92d69004e69084b101920084009801b0b864d0c03e85f70bfe009433e86090f2e0fdc8a28e91225a10ec4b64021819212c401081610a0a14a20b0c02107f217dc3029514804303242588605203e009401094250a02139c0b08f6a804300841e98025104e032480f808b0c1217dc3cb84b126960fec2008a011406281435886b718b644441c389d08803032480f802500420f4c41383fb18b6265401080c901160fdc2008387083e1ac494590f507fe287a20fc0c9011618242fb879707ee28744239526880327644ed95c913a90fee2fb80c909624d2c010808b0c121e5c50a85b3142628444fc866122160e1c62d89d2804b12c406485051ed61c2c7f1808b004a170c41d43f987f25b8a010c02113e202ac1fd83f9819218142fb901f07f21b521fdc021128227c2010c02107f6032405586050bee1b5480f96e287f70084064882307f50086010944313d90fee064812d09610fe637583188043032404586090bee1e5c25883f707f610041fc85051ed61c2c01085c10dd6407c46a911920aa1b3c3a1810b041e4282010c4b1019214147b5870b011618242fb87970c0a00844f080ab0b7e208c10286db2232415410b914887f310041fc841f1282278220fc0c9096218142fb85c1203e13f436a80ab2cc50fe606484b107f21384bd08811083d138620080c90c1217dc3cb860513c21b4c05588211386452220fc92d01911006240840109c2139c4a0841e89cf17dc30286d30192022c25883f700260fec01095ff0a0245cc9a58f6b04e209f4a3281d12b5913862fb84810c0a100436980c90c121e5c25883f7128227ac20f86b12bfe4d2c4e4946503ae426a20fc9ed13ca277cae489ea880303242588c130a0a3dac36f8401083e208c4f689e513ee277c98d92551d01107e20084b10192141424086090bee1e5c1fb8605225a44ec24291490db602ac5114401a5ce032625883fb0192100420f84e113e227b44f289e10f1a139c4ef85e5120a5e0441486df09fd179606484e113e227b44f2878d083e278430485f70f2e1814369882f24fa27aa2d9c7f9142513fe20f84010c1217dc3cb84b107ee44b427f913b24ce140c50344ff89de1002028c0512f15138609d8400883f107c44b895d014a042c14684b1083e13fc6308d211171107e30285f712e23484064882f0c1217dc3cb9149002617dc052810b0f0e4284161841f20aa08548f08fd88803032430485f70f2e28a451684e1080216cc512882f0bca02948a486b30215179606489e90b6628941538a2909c218242fb8797105e4284302823b0da916ce06484010b9228a427089e909620fdc052889722de042c4ae828b117110060648a1b145213844f486090bee1e5c25883f707f624dc50784010bca257414988b90b6623a44148905212a27fca7483ff210523a625883f7225a12141ff913b0a0627fa45cc0c90c1217dc3cb88b911ee428245cc8290eae42522d9c0c90c1217dc3cb9149213620a43b190948803283c51484e1145a032430485f70f2e181451286d3105e49f2064c0c90b6628a427080ab0c1217dc3cb84b10c0a17fc4a084010daa318427d8a18880312c41fc84008b6728b405585bf09620fe435986b9144a283c200d3951171032605586050bee24bc36a85b30b7e032441284011386250a200c6050bee1b5430487970962318426884fb080224e2423c8e9146110063598a351462287450087a724ce23a4a40920f0dbe238c47694cb24ba211c0549251043a037a064c0ab0c0a17dc49786d50b6616fc258894118c226d426884fb01921acc5188a1d13b252043ec838d1952238a064c5b7019228c450e89d911d252043ec8db28193100450f80c913b510062db85770bba238c92e9513080227424a4c7c52135250e30485f70f2e24e66909148925f02ac258801307f2008449c892e8b6716cc4a1892f8156004c01080a7117312c42ea84ff112e172465b88b928ed16ce4a18a3b144216cc51b80ab096218142fb86d51466250463084fb140a348449749438026) (ReplayFast.packedGroup 6 0xd7c56e835b0ff62c641cc80ed12fe0f244d985b9254e2c824c0c5212db612fc421497f96320e6401e835f15ba26041df8ab712fe027442080b301e62c444dc8b2292ff2c641cc803d03d62bec1af8add152e2f3c26892cd128e22b492e9603164507ae1ad835f15ba26044c1897f110a2c64045839922ae029401e809f15da0d941c2829d108228cc548900d1c8a07ac0f4806f00e601c455080b304fe0a1407080e71fc256ac83b488595720d7e59187fb02560d7c1d18c0c86bf02ac565838d158a2adc9668947110a498c1648a5306be0eb40f48aa0958b0ea452987fb026a2b7409b812a93671fec5628b19025626cc5884ae58732040c8c980f301ea02348cc8065004d2b1655c83a918192ae609d8adc9367209ca1f420b841626ca557c20b2d85267e105899e8a53082c294436d84160db208ec20b0239247e10592249113082c48f417f841605fa053c20b014d120e10588888217082c24140138026042a261c20b09852a66964810a907b20f408540ab8156042a196c20b06592a5e105933e847f082c11f4a918416476a547c20b2c712a3610594f8923b082c48e4871841621c2545c20b29c110be105842e83f307e408547eb84161faa544c20b1e31124e10584928203082c08041fb83f6042a543c20b2ee51b26364810a950b082cb434a83841649a2540d79b021529f6105936494f7082cb674a7984165aea53bc20b2835297610591e29487082c7154a3f8416595a51ec20b280928ee1058f149473082cae34a37841649c251ac20b29d528ce1058d789463082c6a54a2f84163f9a516c20b17a5124610584909457082c616497192e2042a514c20b2c99289e1059124944b082c60a4a2384165302510c20b2a19287e105921c943b082cb584a1b84162d3250cc20b2e6d2856ad9810a901b082c4064a1384165cca508c20b2d71283e10596a8941b082cb664a07841642c2502c20b2dc1280e10594069403082c98349ff841655ea4fdd301021527e610591a08cf3082c33c49f784164ee24f8c20b23a127b6105955e93d7082ca7149e9841635aa4f2c20b23a92786a5c810a93bf082ca2d49db8416416a4ecc20b1b05275e105944093ab082ca0449d384164c4a4e8c20b25d9244e1058912939b082c90849c9841646d24e2c20b237924ae10591b88db7082c74146cf8416463a366c20b22a50906120810a846f08dc085415382a6042a363c20b23c1090e121810a847b08f4085422b8456042a117c22f021508d611a810a847308e4085423b8476042a118c23102150286050810a845b08b408542298452042a112c2250215089e113810a83ef07dc08541438416050a0aec20b02b90afe10582be8583082c160420184160802161c20b05851ab6363810a85730ae408542af855e042a2dfc6cf0215152610586da840f082c1034205841608120aac155021514b68b1810a873b1b340854345841624aa15bc20b07390aae155810a83eb07d4085412b963204ac5908a53164a2c8c629839907462b2c076834482572c642e1812b0bc615b436e80ab0b7e2c845928b2316221ab42dd878d26ea03b4a92852c82572c8c0958b19164227142a484fd056e2c92356cb11159616ec3c6838d2622495c9e542b78f4e1f542bc86ad156e2c1c0568f61074e0ada4e2cb190a92141c576433f90223b7a0c9c395067e064a4e1c0291386083c1068d649387364c1098d5e935b55646668211135a43d24dac4670a1220ba3d9c1c7010e0f9c105817f04161ecc8a996c30fe926ce01e811f241a4ca24d4d0c90f8a441a4d0c9a9134242424d4c20f043a412a496c92d1352085cb3d97af20c126a680c900b0f8a404a4d1d43d1081268610b90128e2f20cc38b499f8122124ca7c499d8be623a24cdc1252ac50fc687f8fb3043641c2009c01307e102de00980b6907b004c41e4999802650c20fcc01303f1196600986588203004c08048438026210a420c0131081265600993049323004c993498b80263092364c0130d9125f6009970492f3004c90c4971802630ca43dc01310f525b6009964492d7004cb784967802659b24b1c01325092586009965e92bf004cab3495d802655ba07fc01301fd046e009811a8ceb004c33a495380264d62386c0130e19254600992929293004c93b49438026460a236c01308d92506009918a8c1f004c30740278026009a49cc4711e960ffc35c92fe856f0adc5924665aa6a2bbc3328a70926f0da41b38f26925f083cab0492da1222524833491f8bf258c2482c9051f9a084c8254905843e085c7bb48f7933e23dc0d381a91ccd23de9618fae8d2b23dc7da869520e523de47b8219043e424247bcfcd043a3e2a476c20f1c1d23a605596a69197085c80748b99f763f4c10e8f90897302ac25c85be912f3a6c76783031d95224e18190ee911f223c5f88fb2911f0bd417c8fc887f3041c05583f90b7d211e31791a8907738b489647f981162b9a33ec3e30cf91e1e6cb8da71a991bae6a78d61060e36a236acd491ae21ade17f8d628cfb02ac78c9221279a19160918f408c1708d40d981428c130d9c75346058712512a2ffc5ff0c0a429417990e68c0b17fc17f82e5217917fe7ab8f3305ce3cf22fbcab70d6a1acc64145e585fe3df2053cd7f014e4ca400e974e8b6717cc301891e8a5346e40488121024e57b227fc52909fe)) (q (ReplayFast.packedGroup 6 0x2e520bdc6a1255229020aec06b004d007e3d7971706b2007c2859717014a0574b10857f010215ec0bd8279068e1e6c045838f112e396c06790c482f70d1c3cd80812e6a5f5c732415dae2e142c04580a506b25ddc0ae8759068e2df20aed717003e142c052817b02ba0ecc30a417b877e2f3c13c826d0c29057604580a52c4215fc040857b2e2e17042858b73014605745fa8aaf125617cc6b3415d813e5c5c04580a52c4215fc5b980810a1612440ae8e171c6a08340b68e4482bb027c045801f014a1244b10857f0a8e5c5c5b9815d0102142cbeb86c1134a212414c832f1f0a5a8cb7c817b0795212604580db20de10dc53246c18a1605b63ac977682bb588400f857b0aaa5c5c0458709103a0eec1e0881b06ae1f7c3cd91b2803f58842bf80810aa65c5c2e0850b0116581cbbb80a5057e028c5b5815d020e269439f95b10c2a1d4400f83b502da2d74197461581160d5cb8196a489875b6c5a3416d94ca30e426f8bcc82bb27140a1914b1092057200fc0a52e2e0afc045850b0b8258842bf8b6b01465ddcb0380810aa6153c38f85d3020e51744d286c50a8e1cfcad886c107322f3c10596db2792007c5a383c92bce012428c88f5061e19040b6885f11be130c30a8b7b886a10f471b82131c3118565e08be5070e2f22261cb7b0986185433546c1857e02040638b730d820cbc5bd8bb496bb02041a3835916ba0e3cbeb4b7d98022df47b7821f20512df610982171f512de61be8f0a96e72dcc5708385159d2dce1c9838d157d2dc65b88d5f1ada08746b24b7196e2086410f8da096e3370c10d8d9296df54f40148dc3042a35925b5c5d30122124c2a7962096d339d474887ed1d192d9e3a285e6819359843a291708177032405d8b630a0a022c2e18b670b5651bc36e93ce96cf174c2828b63019202542e18b67044e2da25a4cb49098d2da62e9850516c6032404a85c316ce029405d90eb2d0610e4b5793db0e8a077c47a8c3896cf281c1a2855914f103265b185050192281c4ef84ca96cb14144d740c981920d3e2a98505240d032628284c90b2a178c282857b099216545b190dd232a02ec60985db142a03b43e38135069e54ea05dc3d316c6141404585d30b862f3c1cc85e3012a02ec01e86dd0a9e154c1a280c90f364c9411580e704120ed41a98f9496c714143858279135d2d8610c8df096b72d6c8444b5f92ba3452169d1b314c20b4c7ca4b5d9c2a08647214b4d96ba2d7c5a68e1096bf086c10e8e1696bb393470f82191cdd2d6e10f8f8896b32f242758bca969b087c7224b4b8a0a1d44bbb47db8fb6131a5a4c553240d08b6248822c83e71a4404281f2968f02340318026968b00b443c4b439b3a367c2d744bb8ede12ec3b34b419caa152259fc1cd14f92cf64288c76967710047ca48c9ae8e01644644b3996b60edc5b34b37a0ca1c8483440e9820603a259ac7810fd12cce70e81ad1c292c964a896a0833f067c72545338a661e6a591c08b0bae20a43e6487390e62c8c78f82f11e512c8e17796de96433f3c7aa830722892c467bf8f1d060e4152583c77b25a52bee7c98f2b060e4282576c06328252b9e7d387b103523e0a4fec717109923362ec94fc9097212c7848fc905fe3e92425c84b1ea20bf479d484b85f60c1c86c47f9af6a3caa2b7c03700f5107e20f8fa10ade43023d8c1af1f4d15a62b48fc91f320bcc78445698ad242dc1778f508c133f2c89d83071ea515be1838f368ad30bc41838f3086d702cc42040f187c203c4077428b96661fe2078c23901e20f8457d40f184720af415b82bd0566049c2ec802304720ed42b791930aae15742b38569077a0dac8aa8843014603c435c828b02762b52078c0f1051515be11c808d0ade0d0401f803505662a341da82bd15ce18243d89589030d1ec61da88cc8c1308e42b7808d068200fc1da82bd06a64a722b7c609076a0acc573802301460ef41b389992dd2183415e82b30472233452e81c702fe2bb40788b050ade1e544fe813b15562b8c3d880d910952c1609d8ad895db08e4145c08b163a2b6c1458ab495cf08e4573916d04722bb41f0823915f70adc1dc82c295db07543af82bd056e0ed430490ab245a3d02573c08b231a0af40f486b30fa12b763cd87f921dd2b2e05b939e910b47f431885488517022c54f8b1f05162212562c1231e552ae60918f58954303ac0134a5381ea146c4ae884100ca210a0fcc10d0bb24374a448b8b0266040c0fc49ff8c2619040ce866a93731a8c10349b38c66490a4c1c6a304091ece319811c8b6302ac3d983f28a8721ec099453f8b6214fc397854282bb260c0ae862d0ed1260e319815d0b7d25fe62f84aa90f3185c21a863d2cd10d7e795905f05e642820f5c08b105107a60f480ab15ba2c8c1af8a5303d62c941e183bd17362ada43ac4a32eed07a6591835f14a607a40458b1910ea2b74629839715964dc4590487583d2022c43c41e990ea0d7c52981eb164a25fc56e83c5077a2a844ff8acb03d228d4161900c92ff0d7c52981eb07622c9243ac35f14a621d4591838d07262b2c1d18adc90f304ec58c4875964602ac1c88adc86bf0d7c43a8ab703d60eac5924875964207ac592835f16460e9443a8aca86bf04d456e41eb86be2b7443c8b2306be2b740f58acb0772466c1da8ab7110b4a6c4a788952e1507ae44281eb15f6) (q (ReplayFast.packedGroup 6 0x1cc3338e4b0ea629ec5a642cb810e29ca0c0c4d1010e02ac349818116d201cc1658a6714d21e3449c4181810e1aac0c080730596299c3c69506830302ac1ca8e748193208cbdd80870eca5ddcbca829911220cec185801f0156022c44b889d05d62da43a9832d1cea0e3456083a1073e031c0c0914b019223d44a642eb81560b2c3c695b705d60ebc57942eb818e55e4175828d1d89227615a875b018e2da4abc889d05961e3477e489786162bc244ace9901963842448d7bb0f3521e654380aa8403281c50791c3040121be00e800f06811fae3f58f78909302ac4fb84b8901b084c75847ff81fe4b2c01347eba79a1fd23e4c1a91ae51ec64a181288f5f152c9fb81068f4b14ac97e90228daf270c9e680b08d8304a401e89f08d432a3497044c3828e130a2e6c5cd16651a1e39388788a5314a411742f7803a0bda33cc2b91531111627b84448c2b51b408345cd85121ec22ddc7eb0155161e05589e08b071e045bc436d828e2d1a0fdc6ad03f508a61b682288ae700fc437456d9446090a285c80d0155052e0a5877b0c1d0506108814088af065c22b4003841a000a1eec1d918a107e60c985db03f22f54071954914ad0b3e2cb940a83f3064c00f81f915ee176c57e83492b6e1f220fcca09003e07e457e83490bb61a1ca3a87c88327007c1cc92e701da0a640c98319103a07e416783dd0d26142c6788ce50faa0e4492c450b87ba0b3c0fc8319103a0a640c992e7003e142c57b954919d1142e1cc80ed0f1a43442b9867124b6249c49d95d12c2a58d464a83b518fd0f7616781f90632207414c8193073203b4973801f19de339c66f8cf30b724a9a167c2cf03f20c645938399103a007c58a80ed15fe16e4275852b07fe36c459542cf83f20c6440e829903260e6400f83dd059e03b4868925b1276231c45886932c6a2c0427583ff0b061222167c01f073200f40fc84b301520c642e1879b07ba207414c819301da4b9c086808b06ca4f3c16780e70a0a02ec28583b506fe0d4c3e593930e9a1e5466d450b994a0e4446244b38046500c42041f98632207414c8399007a170c973801f0116174c2bd86dd0a0a1d5c3b1802309660d044ae884114a602e40fc89fb020e1b5ca9041f98a3634240fc44b3811602740488679020d0f7618c829903264b9c04583dd013a02341c98bcf0ec60d9404443dd863220741ee8399007a007c57e8b1313122ca42bd86dd01e6210452987d50a0a02cc3d18b0927da2a8a1eec319103a0a640c98579073200f400f83dd0af61b7428280231082294c05487a309664bd458088b5161912ce2bc8d7c87bb15e434984b3162d0c6614c819325ce170c00f943f258e179c9ed855709a2464c054831907ba2bdc2858b03162a344c34988b7117e22ec4568895129645f497a95f3077a0f141e18ac7153a2acc1c382932b35142ea1f83dd25ce2ba21eec3190532064c1ee839901da4b9c28590d12c6a496c49d962315e60ef4560450ba5ce2bc21eec3190b864b1c2ab8399232602a42f384d127b60a640c980ed07ba14ac1ff85b91182231c92d92c1116224ec68984890b062c2a1eec39901da007c1ee90d12c6a496c580893b077a588c56143dd803e2bfa18cc01f25ce170c9ed943f0b864b1c2ab919301522c4c1cc80ed15de0b3e57e852b11824b046898b088533170c00f808b0156208cbc98a1c83272b7c1cc80ed15c2064cb1a801f15aa4b9c00f8399007a2b840c98523082e1e3414c82cf09d60ffc18c8cc50a0a1e6c88e431998262b5a167ccb31826329a14cc19325ce134c569419383262b64a1f881d15c5064e56c8399007a4b9c00f86dd01e6141401192f5128e252c45688bb15ae2b542e68985013a210405480b31a2630fa00fc0a50a161b74b03801f2e2e0a6456c8ae115be2b8c0c98abf071a224407683988327142c36e9607003e5c5c14c8ad915c22b7c57183b503262aaa14cd6210ada455c28586dd2c0e007cb8b80a5053a0e3c1cc80ed05320ed4167831916522c5c55e93e127a50c663ea93ff0ffe253c44a87cb07b90b3e5938abb278e2cba14cc299164e2cac2708ace85330a645668ad12c762b1a14cc0ed05322ca458b878d2c4616ec77d42998fb203b42708aef118a2c4a119d5d51c2103265b08df2816300a4058820f042e3682058cd930422370a056c2cf06a5007e0568319003e46542a99620803f007c3859538803f023428580b1119211d42e0976f2ae654c4a37874d0e7e1d145a3916f003e029462f81de816311d4285857f22f21084aa580c921d611aa056c50b011602c4119801f056602b42c392e7014a0a741c99071053229322c3c0ad2e2e291a056c2330a165c5c2c380b1003e0acc30a87d50f4e04d436e92e715ae2b64569868d015a16ec3c68f610dbe282c98189568c2b04d4b03971715c5161eb8b85868533137c5244233aa760a62058c23301620a66b8b8ae0846702c4a9d414d8532240a058c0a50162142c18c88232c0e022c0a6861514b2185406387d50f4e08cc1c98a4d09be05ec76a4233a98a08cc7b08b768c2b10b409a94c50c2905360a6813525ce29220a6c0b10632208ca6288232c0e4b9c30a40b18a160c644119607011602c4973814c816302c41c88b53018e3b5426f87a4816333546608b7f18961f54058461595c62a5456b8ad30faa1e9c8cb429998ca) (ReplayFast.packedGroup 6 0x1d943aa8759029e0abc159814300aa097e867902d04263eba02ac2af0566050c3ad8759048e1c7c131825f0d3a152425390d321b63b447f890e300aa3eba3d8cfb30ec63ef2196cbbd06591d9615a82b32e05053e0a782b505660d1a387cfcf1ed2067471146599f3e13d4b3e414f85660ad4157870f0eca1ec404588291f5e053c32c47b185660ad4157835107660ada179d0bf05e63d623b2c2b302b11c3e15782b507760ada32cc08b0c17298c09d8a6c8363066c0d88e0c8c0b0fa450944b9a20e4e4487a42038156022c3d8407384060f94039420384060eac0c3808b074a0ebc25c43ab807e1812101c07307ca01cc055820310f200fc170c08703dd080e2f98187011623a40834073920a01cc04585f30406061c17087b901550b8601f8073287e0eac1d78187011617cc10183a5076202ac2e1977705c20d044378111279d0b863168637015613f436d80ab0116182c3f987df2176085c17682e12055182e0638b531dbe3bf41768ec884070e9405583af0405061e43a856c80e7008c0c3801f0ada0ebc6098073074a0ec4055808b16a6031c51a853726f2252c1f9418781160fcc0c385c10e1e1d94305916d0cb24b1a3b2c8170ec91f7eb3791490f8a45023b2c1870e1e02ac51085930b820ec42eb83af258e179c16088c303661d9401f894314491c3e0c385c1123a02ac04585e709461ee20c3d3790a9e155c2bf857b129a1f7c05583af07565ddc2eb8511151a274c160870f030e4fec0f047df81160e9440d83ab0fbe1e5c530494d92964de248ec3a50156276c1d7891c9297153c05585d70c1645b401f86590682170c40b915485770aec796493ba0de391483993911fc924e61c88383159d247e30a86a38d461a5c08349098102031ca6297d71bed24162aa93789207007c0f4490180b2009a476c5a71266250a2e5c5cb26d9164e11a8c0f007e146c29080f70b2608d48b6803f279a146c05391d726a623b45018dd31bba34dc699843b15dd23b607881588b2708d40e3859302b2169c51481288f0f169c2d2837f04c20a020a0c6130c82050233ac51b083a02c22d1ca51004d029e0538c5f014e146c05293548b3723b46f44183813a009a053c5590a9e060c053916d046a303c234415d8a4203da053d3cd007e24040a2859b0a3615642ae85930a9e05740558a5d10624544043862d08d21474b4180290dae4dd48c987870116029c57b85ff0d721f420aed3cd007e24040a285a50b46147c2ac854f120611a423296d70cf618b433a81b922a208ac354815d119e13041cc8285018d057604e815c92072404481823d26a5240eb4181450a3a157436b919301dd24060a285210a9e029401f883122a218b4ae789008f0f354c108878691db08746d5486b9f5e3f643e28fce904b24840738f948c0b1b1c055456d8ada0f9430247f19c3a084c71d46058ada0f9c9e68605024600f405589f11ef1174611982190ba11e066b982191b551816055856d279a1814437891f14463cd418f82da8c0b0f7c2b645d191da38422b6d3cd0156247c3c0856d07030e0449045cd8052083c6cc456d8ada0e5c055891f279a048c32a886f05b913ce18e897e82971734ac4814a844706c44db414b87d202ac11189030b9a270c6ae814b059b18bc9109367241a247a0a5c3e90156088c48182cd0eae26943a888230b9a18bc51889c31aba16642d6820b0f02120425386c502961744a2e811309e618147dc8fb11e861a1a3c0c62f168202aa166c3e90156088c48185cd0c76128c4d284a714021a6454782cd1462270c6ae820b14321634926915f28ba560436ac7330e4e1b52375c80b10491b564d3907704263e3a2e6c3e90156088c4e18d5d12060f9c28cc0ab12423e54092820b0f025ca2279c18928ba1814197945525c2017428c4381ae523e521b9c37506e64832166c4a90c75088e05583e912060fb433e881f0ea20e5c04583810d561f4443b878f0fe224f4435808b0fa221dc3c780230702048409182cd044613cc2b1c0a3120113ce2b6891f05ba1952111c6ab1772524c0a784f3044601742e642cd803a003c29083410d961b1436a865501d60b342b1920c8dab477459a920d0dd61b541068d8e92070fa41f181069203027c01344278992132c213874d0e29232636080d30a6d23167448e6d042e38ea460c72716891ec654685c30f6122ee2f99150916f134427f917501f522d65f68b1909e22faa455c429017a132244ec69d2485225e2ed88210255224650885ae82bb15742ac852102b91d962a9855700d514de7518901043e14da360c8ab0d82085c10f8f748d83411c1098fc68d27383c10b8e1e8a6f14dc7514377872a1f42185c37726f2154c045977725d2170c03980ab0a220c2c31d8106861702ac18588e904f609e4b6e437780e602ac045863b020e27c404885c3008200f42c69375040e1e741f380ab0c76041c4f8803d12410cb6827910f04263f42185ca3502261b02175cc37172e02bc5ab42cb84da47d214cc2610f710606503944504010326055808b0f7101ce055808b003e208c03983f3056a170c9bc97770eb603240c083f8847f241448441818d820ddc11f40c99046022c0398b8507e501ce44897bb010e0c2c411801f01160a64bca97770eca03240c082b50ec222740638a73029a01cc3338dfc830302ac0c082cb0536)))) (q (q (ReplayFast.packedGroup 6 0x2d3447481991046225c75e8695129a29c418591570cc9066604b83e9029609540b580ab169a524c0d581a5043e08747c181991ebe0ec444a41a5834a0684a8141a5a0ce06947c643b1815628cc1cf891284ab02ac0b588bb11d1092669b821d1a5d05ae124809707d20f9c0b583a9075a052c08380ab04aa20c403481e284ab041c01f891907ee17c48a8424f8eba1452124c16b07d2025c0a58107062a0d94055814b07d2025c08389eb07ce05ac1d1844107520ec41d6810d007e24642628115108204cc124809f0aae159c127821d042e1b5c7588fdb04b6405c12a874b18be118a12ac3e90156479c16f9009062217da127c3e9012e05ac2208249029602ac12a820f1d72093c7ef44c5807e0ad4b7485c908ea13ec279425582d60fa404b814b08820eb4083803f015640547f4825504ae3b0c84c82b52dd234a426285c909e51ce6808821720e105ae04b83e907ce05ac0a5885d01551b5e1f480ab0e72085c80545198dae146242ec877020e00fc501806910091ce605580972192217439c48738fa221dc3c682e190e6293a0b5c14b07d2025c08380ab05c22a1c0b5808714510eae1078e3c82d7052c1f48097020e00fc17083ab015627541f480970156208c44b82a102d614621d5c0ab0d8e17d4b9442e18b860fa404b814b020e04a417083ab0bea46aa170c09702960fa4083803f1232080c05588b905c2041c01f8919040602ac45c879b05c925ce49b89a1043a085c3969010926f24dc3988a6a926f43f43979070925f037483a492da0ea441c394910e900b24b436b8805125e26a245cc6dd093e29da28cd67b0a32426a36bd67b043a083c8284519842e40620a5d3d90ada128c24c84a9094e0fa405580970146052c2ec810d0dae0e8c27987ab241a0f9c1d895e70a31052e9ec814a90e704dc587414ba79a052a410c5c911a91fde03191f486fb48141be920c8bff17fc2b685c90bfe4f642b684a3094e1fdc1f480ab012e35740a589c30f560e8c1d88b3524191fde055837b021a052a1bdc5ad0b42169c2cc837b14711ed68d5812901ce4f3a32ac65521c11b963f18a108d6f0c141838fb68cab22e410f821b20f117fe1f48097020e0dc42ff41ab890e06acbcb45ff87d2025c08380ab10922abc30183a705b10f8e72a8aae85cb0b942ff409787c6025c077458180720c72200c5d52f49090e4188a5d038e03c42ff4097812e090c1a942d78276298a121c08b078620a20f5c68f08ad06c6011836a812f022c04b882881d3518c0d381b0812f03a409186e50b8e043428d85d9004607ac04587b510160f141de881122aa0adc6448243014208e4420887b0ed2025c9f391f90a1d03a61de86e50f360adc2c084010786090c0f580e905ae464c00b801d001e0f1440880c5278a4ccc28186548b030adc3cd85810801195615c87688b0303a415b82430dca008c0f5808b0786464c91882d905ae0f144078811191217d400e800f2db6215c3fb85811302195233ec4290235195611c87688bcb3984a458e148a531b640ef42e585ca0844789447f83a60afa039c82100e508a68ee90aa83d707ac1f18529045255d42f293671caa1e6c2e3808b1052175c011808b02420284091809d014a16bc23f918d1d4e15a64cc8840845307ac1f185290452022c417875d047a048c2b480dd10e5100611e84008bcb048c314862d07c607ac04586552f5620bc439875d01ba15a2294c52900d2048c09083e303d6022caba8229056e2c8c41482cd076e0d4c49b452980d207ac091865507c6022c15b882907db0edc1a94367822617244ca422987c625ca0f5d20103d60fb41cb8d7f06ce08a409186b70a510d9e0f5867d07d20fb4055920100d217920f5c1eb06ce0ada4c4c75f03aa2f824b9c08b2c5907ae0f5884b863e0d4a0f5d20103d6006c045962d105e1d7409180ef07861f2c11e884b01ba25ca35bc6b71b6a35c417d8d548d6f1adc17e83071aa11ade35b8d488bcb048c2f249739f0625cc79045e58bca3bfa172c2e52e1917962f28bf68cfb0fb43a8867c930b4a7416c865492ff1d7cb044957863e52a24a7c055105d25361118ae685cb253417f82e520b9253679482e71e3d252e1dd9204925309e408a42bf857e01545f0491d824603c23f4c6990fd1188e311862522450bc61788e171c420bb470942f185e2395c1818e5285e30ba41788e7282d705ac17c82e720b105ae0b59060923305140a4810687e3128c31d421987e22d6c10e82191f8d1e4e3c98cbf09ee329a005c5c7001603d44614905816e56fc01348c9813e2572461d51902510156494805490f35f5c0fc8a7515e521d676c84851da51a4e05b93fc856b00fc54b414f97be13bc5ed4055856a053c02a83bf2319053e15a8193029e007c2ed846f003e154e2ed82b383f21f1a157cb510d26087c1098e3c82db15542a99590829f0abc0a782b505660f041ab970304c22df43ad816c8ecb2fbc2758be686a3209448c425f9b9a35cc10f8de880ab09841a88055056a0accb81814f055e0acc4188b7c80ab01540a782af0eb218cc3b2825e86a30ad48c842999caa0d44530405580aa0a643b1826104da0abc1598143029e232240bc0d30d81196632c87f3870a0e4c64b84e319390a6615780550566050c0a78298869b127c1a64055856a0acc1a880548fbf0e141c989dc80ab) (q (ReplayFast.packedGroup 6 0x6c0ac8091001e05fe01e892101de3cd2091c12302b3006c1fd413981b20aba094c873200e524a093c01b0251048e02a82810c060f9400d83808243005c007895310dd03e62cc85a702260802078cfd7043e451a077c31f06e203a616f8603040d025ea69833d06c604e2012c0e90049021e57385e4804b518c0128e271c2900960d48c6e80370094055801b01de025c091817f02b24f340ed8087045e0a2c1d486db0485025e0778025012e048c7a080f907d6035c57d40ef804a02ac04b80ef0246049c09080f107d60f442b6862f293a506424c87cd1f3903c601281230156025c855941907a20f8401240ef8f0a00940ed80aa804b048c077823d0049022e21d904c804b03bc11c8025012e022c07880d71c4503c604580f1059a0ada045c0f101160adc04b8b070ff10b360458025012e2c1c06b8354856f009404b93c08117006c15b808a83b7025c52e8159279a0b34262408b803600940118097011608e411e812127023d0485596c9231a004c099943903b6182a117c01b045e025c81682ff05fa0b9c78e8f7f14864092078c0f101de08f2078c0ef0f0a025c11c812315f6035c07c40ef856e006e09180f101de006c089822f012e3c746ab8d591e1e08547ac812723fa0b942a4920d06de1f943cc841e85cb025c077801b045e3c740788f0f042a3d642fa862f083e4b4c7a040f181e203bc04b812302b24f3448e8f5881e3048c07880ef003608bc04b8f1d177e3caa078c0ef003608bc04b81231e3a0ce479540ef81e21e6c17280f101da0e5c04b80ef076a0d4c3e59557160a2b72077c39701dd0b96076801b072e317c1d342cd923a4522078c0ed0036044c04b851b0b8e03c429d853d0aa2317c20f836f143d03c628d80ed0036044c1cb8097011629741728fab0aa20b341e8918d057e0ed407883530f9643a2172c01b14ba171c28d8113072e18d48ee93671646287a121c243012e0d7c262821105e508a643d93e481f3009404b8e231c160c1c74840258246025c01280f91e8242ac1f98239006a0b9400d91c5002e025c1fb807d073e14b411443f3804a0b941f983d1057e247401283f307f2025c7ea82fb15710fce091802501f2025c1f943f9804a03e41178097205a3ebc10a83f921d10fce1f98f40804b03e41178097047a5c849e68025047a4f34b908a5d098a0bfc285848f2e42025c562450b847a4f34b908a5d098a0bfc04b8ab8891f08f49e6972114ba131417f822f012e08440918f1c85cb02ac07c848f14ba5c849e684c501564f34b908a5d045e048c0bf839705ca1b6c1d4828a898b08bc04b905522920844850448f8156123c1f083d0891f03e404b83f987f218bc091822887f3025c32240f9ac1e03e405583eb07a215b42518123012e0fe4247820d01ba3f2a247c09715f650643fc43f981f2583c05583eb07a20484091822f012e00a46c882cd16210f46117809722fe0f4497540f987f22c1c04580972c1e00d4091802307ee46340e98ea70ff2110406880f8888300d4046890087f3048cb0783a681f3025c07c43f78046022c8c693c513450fcea0c90aa87c7017464843df84b248dc2578c310ded0f46117809722fe5414b4743a7812e107c4258f4085f30be48a191410e4a425a1b4c0ab231908be11783a706d20ada1d3c3970246482c51a85f30c0639548a883df074e26121cfc0ab0046022c00d80a1024602748c6884106da50e475343559cb20bbc70542f9adb24274390872f213d010e021848e856341c4b979076840717e430386d31231061e24f804113e1050e00f886e825702744ae88c281cb1b3410240c98c5e227204dc09b015603241c4839501ca0d541cf8ace81cb050c0c3409b8136052ca1f808b010e03943cd8f9481cb022c0a5943f010e170c3da877b030d026e055809b22a103260a5809b01564544072812b0191061e055809b22a2052c0458f95124200f44b2414382961f72095c0910a16052ca1f80ab0f36026c8a8808b0c060e041f2814b287e026c055808b07e6021c0a180e5020e024428585fb0d4604ac3b3876b0a1a1a0a095c08b0d4601cc05585db02563af434a96d920f503960a581868137052c055809b150e080c5148087008601cc2ed83e30256022c31b86330c5a17cc2f885d32d320fcc00b801d0a42039428582b10e2a4694bbb886f2f3a13f49a680c5074605ecb3782f91dbd080e04d802307a200fc10143d180e6022c04d80ab150e17d401185c1258e155401f87b507324dd441889530b62021c98582b107a10f8e045809b01562a1c05595011061026e04d856d004617c42fa83e30296170405583f10bcd026e2e1808b2f0a022c2e9809b07f10f9eb9e8e1a87c725f42b642f3812e0bca1d8d13722661cbc847430b939e0e344f74255829620a20d5c92b11210696a228890830335bc5b88492813717cc2858099013602ac0c094450b5e0ebc9a6414b87ce052a0cccde51bbe36743908da482d700e4501414b82d606640a5803901562674363414b82d6025c1f4814b11d21a9c35280ab16e235bc2ff899b057506660b5809702960fa412a80ab16e235bc0cc803d13e2049408f85bb0b5e1a9447441998332025c12a85ff034a0aeca108086834b025c12a85ff02d63cd41f180aa833305ac04b83e904aa06641d683a3109106661f3816b012e052c1f482550156) (ReplayFast.packedGroup 6 0x41d412880ab00da041c01d84d11b86371c06b8e6f00b243acb7484bd012a12843e78c410b86171c09290f5188e31346228f470a4e1494afe9436825f006c017810704f201b208cc01b00da00bc0838279003601b401d808d020e41d46e18dc7141a1b3c4cf91f502325e7443880d71cdd025604a812f288a29ba017c01b044200bc737803b00da3edc17980ab03e6089c4268855206a237c38b8ff9028e018c91a860d220e186431e835503760ae488983630cda5d8c00d90c9015614041a48ad286c7006c046842d087643d424f8041082e2d7c28b43558036467488942f380360cf4147ca1322250886136806c80ff127c0208a96805f006c036825900360cf401d806d1f6e5c7c0e9847f1e8e00bc03f871f058a09a41318ff9206a1c5c50b884d23ca441a03fc01b1f6e01b4b8f8f47005e0cf423f803b00fe10b422f91070c3218f4971407f83a6554a01dc01b00da3edc36f90ff044239bc02c828f06aa0d8c19e971f03a60bcc23f8f47220e456c01786190c7a479442a88df0cd610b421a807f007643d21b1c01b06bf24bc87f435583124caa179c01b2e3e3d1c6e18dc7006a0f74889875f248a1adc88842dda0ea441c91a8ff8851f006c03682211cde0966864801b1f6e551417d80231e8e039c2204221803631720f9c01b27ea054488385e921e906d614790c8831b035487f406d803601b424d907480db006c76c8fb71b86371c0368e6f006a07cc1139035246e21944288837031a43fc0da825904423fe4a6c9181051e441c22a90c90c3243d40d380332299096600d8189037a0bca110c01b294e064450b9106836b006c3b19112831b006c0f98ed9044e40d491b8867111a0964348806d1cde12bc9ee9107031a1c7c02a86f507c6190c7fc418d803601b473781f3044e40d476c923710ce22349ee910703ae219441b833d006a3edc6e18dc7058a444c0c6864f29a24604227846105464914893418d80363b646e18dc71ff2529c0c690c9036a4a3c4bf864b25ad07ce00d86df00da39bc19e82891db23edc6e08dc5057e11fc0f98189037a075c86490ff22b63fe488397a900a6096c30c86890d225d6ca4d9035044215e43e1843105022abc434883500aa0c4c1d98ab683e7006c0368e6f1db23edc09e89e9057e11fc8838189037a432430c863d1ff2529c42c91ed06aa21c44378a8d206a1f3c34881f321ea0d6c1fa88d90ee20b74aa24355803643247db8dc31b8e125489382fb2a8a3d1c073877b05ba0dd44cd406d80da006c76c80cb1cdd0cf600d82fe86730afc17fc3e922250bcea538ff8840f0eec10342e7803606bc0d0910713ca3eda172c7430eb2206a166c01b07a60d4c44542b7803635744e1820a8517006c28f89c302921a743074243803627541218d5d13860b3414582b6859b1a6434d899a856f006c4ea82431386357431785490932266c3bc80230c1d0a2e2fe9220848734b434e862f0192152424c84a90486252c00f82548487482400d8aaf023e05244ea94f712c508f600d8fcb220a084c824414f96aa053c27a8bea83df006c258414d803620ac7bc40ad803602b44124123803631c475f41218036277c3dc402d803600fc9e68a5d03de01a43638c5f0312442c88385f30c2243cc0908c0f0366006c7368ff7005a032c76b402d803600b406c90fd024622841fa8a97139a10bc24090332212101c347878b2779048e00d804f10be032c76b89cd085e40cca5291088243006c034812121fa03748394121803601a49e6910720e608448198091007e27b452e910b1b7a36fc1a085c9022628943f18583215a006c83980d71cda0b9c59f90c680af190402b866a81df052c41740e98246053407780e900aa0afc3af87630216027c05185c9024205241408a35140e1b3c2f9811311aa547441485d7034a522429085a30835048600d80ef01d21d8c02a86c1024204e600d80d901a60abcb7485368243006c07780e90e9a1d8c360810b013e015423a97812d5e006c06c8365055d042e00d80e90216579454b853701de1d8c40b410b803603a4077876300aa00d40858a3502721b02085c01b024603a401e89211e6a00d40068a8d01de1d8c02a814d1052175c1de80c1024235dc085412180361b0415780cf0a6d03a600d80ef029a048c0838d6f16e220a4074810b8036044c04886e506e20eec4fc81251e6903a600d81070122048c077814d10521b945b88d6f123224ac085899b1e6a048407440ef847a05340918bc3003608f4121810701222dc46b7812304f209ec3b580ef02260de41b8979d1e6a00f41a040ef80360244508892b02fe266c4908957022a03ba121c055047b076c51a837102fd08e600d94f082ff006c93f415986e23cd20a6c1592ef2007c2e18159252250fc9af85d302fe01540a6823915ee076c04889f1068a00f452f414d8036170c2e98055029a1b042f080910a9e0d120a6c01b0326007c546805523ea170c2e98505029a14dc0488d47068908e62e181590ba61ae40bf805503b602446f4834483b7006c3dc417f8036007c4378107012205fc4f841598326048c00f85db08de207400f81930aa5048e00d81590122048c6b78b7103b627c42e484930472047c1d081aa8473006c0ac81db13e2048c2e48b711ade024479a8239155e06ac30191aa847305640ed8cab13e108be168944883b7))) (q (ReplayFast.packedGroup 6 0x41dc0ef8e710986033476d41678036046403680850212041c48c80830312175c017867b12be059c052854b2eda05a46e491011f72445487b899b090a305c9bf4169803619ec0428109014a5db404181070a9624644af80910312175c38f802f02d205ac8378db721e2266c06a8f3510ea031cb6d83c3124505ae00d867b014a5db40b58485220636e44cd83071e8905ae00d8fb3090a3ec20b4c01b0d1605a47dd8d651f663ec430d899b2dfa3c1c614890682d3006c30f86bf120e214463b81511e8636dc4cd41678036093c2f4850f20f63ef488b90fb09021122097c3bd0411046600d8083010a041c08480a50a9602442eb8e5504121f8c089866e8213006c08380910bae03a450381090409021615c80e90232006c15c80e9057a020c0c4806d0bae1fec38f802f0f722dbc3a697630ebe0cb4360823f0d16184c31e8085090204bc157843d11821e4447c88dd0de212bc29b80c70c1a04342e48131062e40bc4058a1e8263006c451412f803600bc3458189037a5ba429b97a91145021600d863d005e1a2c0c48a270a6e12bcbd486f1122223f43c8842d087a10d499e82af037a3fca041c01b00da1c1c041967f010a0af415c80e9140a21bc08c87b90a6e5d8c9fe803500361b0406782ae8233175c0488281140e042636780f90b65021600d806d01060214083809102120e941de918c82131c1c10490dd0d4a5b7426585650852206c3ae81df03ca0c9ca6d40858036041c048967f0da21c1c01a88710212082404296dc8213006c055810712320fb40fd83b70e0e1b4433c8b2506e22cec3cc85fd250e1d742668085885201f2041c01b011a020c15c8919020e021408483bd11a1042608c82b90212077a08cc3bd087104260fd808d0e0e175c339867712d62544307875d077a147c8fa976f06e204c4214859524ea15ac2998a14810b006c04182b9020e02ac04687071716437404290eb0fee5dbc0ef875d1e19021600d80830572041cb6a90dd1716006c1e18603057224642eb80a1021a2664a4485210f3a266c16c8f348107006c38384ad03121fec38f802f0106283419681070f721a2c3b1875f0d8208fc31e86f1122223f43c8842d087a0abc01a93328107023438387e3077a55cc1a08113021101ce12887c080db01b409a85c32bb2064c52481931826007c0418b8909d601ca041c4df00e7006c40e91050b86576400f943f2c4e5f0a036c0730326007c68c40318296209a017c01b006241d424d801b00da00c483a802f221e130406b82852dd239ba036c01b06be00c600d82ff006100ee0e3803a8073043c0134031803600bc887803100723b6406990ff0e9e09bc1614039803600c4017910f0072286a018c01b005e443c01880398e9a444a018c01b00623fe4017910f007239bc03690ff01a63b6411a8271058a074c12c406d803608d47db802f221e0b1c81a806d1db2020c040801b08be11548838bad21e9020e00d8fb70312074c80090c9109a449c17d81511e8e43d422a836080db016413884c1279100e600d802f221e370c6e380d9019643fc76c874f014a233ca57808325d100c600d802f221e38947378031263e0682018c01b005e443c7128c5d1cdd00be00d802f21fe00c403680d91cdd00c600d90750c5600be00d802f1cde04bc06b9074805f006c097907509361b7c01780390061015e30b8056807302ac01c81450882023415a93332cc252541d696da806300bc01c80312666006c09786df005e059c0e8892d220e02147fc803120ea05a481a824d0d220464216845502d5059e00d80851ff200c402c812f20ea05a481a824d0d2200bc01c81190dbe059cacf842d08aa441c496816ba1ea185c02b845709020ad2042c315005d00c600d812f02d240d4017803920ea046476c808502d63fe40db88d3192610b422a910721ea185ca5688f923a628ec018416b80363b6483a90350d22046401786df02c6190cb56828723e2217c3d489eb11be073488390c9107e29748884169805e08ac00d802f007204bc83a89eb220e06340e681b721923fe40c78ed902d6444441f88f9106605a48578371146505ae0b5802e831f006c0178d5b10be237c41f8a032221063653e802e825f006c017818d044a063c73781c9025d063e19e801b005e06340c782630343032c76c418f844a006c147418d803640d400d802f031a0ce411a418d803600bc01f806d1cde072c0d98ff904ae006c0658ed9011a08d41a0807f090212e2036c02f039201b208cc119031201b40174119803606240179075023239bc0d782e7220e08ac5404119803600bc83a81191db2062418a80811ff2065c883845f031904be19e82be8233006c017818900da41d40978119220d04be00d81ad032e4324b4d8ff882335c9c017406d867a00ee15f8234805f006c7db806d007600bc08c8e6f00b2006c0c48dc31b8e567c8838191034e06d47fc4119803606a40d0818f05b900be00d802f020e00ec0368dc31b8e046409781bb1ff207cc050836c83e71b6425e87f71cbe02540928ea68377006c097811900da07cc73781bb21d507ce00d802f20ea00ec7db95db244e07ca0ddc01b005e0464097806d123241d40dd83db04a2190c083803b1f6e370c6e3805908825ba425684bd012a1f3c09290f51d4e05441b8831f109a5b5470488dd0d121fec37d41bb8036) (q (ReplayFast.packedGroup 6 0x6c81942bd803640ea154c01b20710a6600d900c851f006c71a4285803637da12cc01b20c1094e00d8e5a849f006c75f424d80364412121c01b2219088600d8ffc8437006c8674209803639d20fdc01b223107ce00d8ede83a3006c83d41c5843600ba0ddc395071232720d7c14b035d06d600d8a350f7106be0d780ab072a00120d7cacf029602ac1c48004834f4b849958019108106860d083ab1c99068610b821d1c610656359802e83230874492418f84862cea0c5cec3042e3ac20b4c01b21fa41141098fc482c711e4ad04159813e028c1b541218036128c083411980360c9c19882ba822b1d3413795bc810b09b408a408380363de4902808313e200f4042862f02b102260c98b90810b006c7bc80830d3a1522041c01b0b7e575c7bc9205093253dc25480830d961b140a484a30109020e00d85bf1ef253dc044808302130dec1be4085a83e0212044c01b0f023732042c11312c5020e00d89d724fe090cb7340538096014c21b8e3f041e3942029d085041e410a025d08f041e4122000c06d005e1fec02581190002001440f805300e7006c044405380361c7cb16874d2ec60afc0d0801b057e06540298e711bee39ac1ef81fa80a7006c15f81a927ea215446f80531db63b5421e879080a7006c02980cf2201014e15f93f5109a2374345863d0de602bc378400580360012000c01b000204640b3804b00da1fec38f805300e61d3440f9763034e020c7558ffb1fea0f7c1138fdc8107175ca5d94bd0f7617c42fe86570036017419a832706620aec59d94bf23f21e5a039c01b1ffa52ec02e8327066215bc15d40538036059c00081190096014c0428eaa80a7006ca5d9249076e1852000c01b0232059c3fd871f005e05a404181090242063c000805301a241da000c01b1db63afc345864300e6094400041218036059c08480ab0232012c383891f077a0cfca628135165a02bc59840838036058c08c81670ff61c7c017818b03223b7c041910d0242190416392b92075064600d818b0232059c025806d0ff61c7c017874d103e5d8c0d381950c82063c0c88edb044e4ae481b41918036014c76a82271d66095c5dd84f50895063e00d8e9d00a63ee20b4c1690316063c3a6801b00da062c0c7811902ce012c3fd871f034e02acbb18195032206863d88e9d1f720f7c104419580363b5c88490fd07be089c819418f803606520c5c01b0232059c02587fb0e3e1d7c3b08749222e3b7c88281a707be06ea0b4c12f031e1d1400d812f031e1d740b3810902c604643fd871f005e062c7c28d8520ee41c430f81690902121486a906e8317006c0c586811d39063e00d979f20f504be00d945520e6062c7da41198036059c02581190342058c0c78107011a04bc0c6418f82ce04640d0804b035e063c00d81631f7a58dc0c8971f221a3d34183911924025b9a0d7c01b02c623cc3af88131f7906560ca8fbc8343006c08c816700960684083808d025e0634b7f832e834304640b3804b036a063e00d875f265606bc47941198036059c025802f0232063c0d380ab034206d48ce875f265606bc7b18ffb1fea3fdc714843d08b906d600d8ffd035f531c03183c30595069e00d82bf103e1ee41d28a348343006c0c7811900da1fec38f802f034206bc26887630ec21ec488b8e75221a1a2c4c68459109a215424088dd11be069c0e289fe835f006c0d0818f02321fec38f802f03a21d7c0d781b50d1601243e0825703e608261138f7083e7006c34587c104ae07cc0fdc2271c6907ce00d868b0f82095c4c68459109a23740d384d9044e40c20e8c01b222e39d4bd981bb844e40ea0dac01b0342063c08c81670ff61c7c01793c9044e12b40d781a71222243c41b91ed292e40c47b8903318da38d20d7c01b1f7244048848c6d1ce1069e34581a68343012c995418f803604640b3804b005e1c1c3a687490e9e338c7de8121221a44147fe8c6d24f5046600d81670232006c0b3810703420234084804b0ff61c7c017812f031e06bc06391f5095a01240da907701ae39c20dac01b0d16190c03986f11c8a26f448841af877a006c046810702ce08241e1804b021202ac14c41a78c861bc20d0c01b011a059c083804b034204beb7488d12aa64b1409741a18342531c1e184388343006c7f280d71c5104663838119123d063e00d87fb0e3e3ef47c28e17009e01cc7dc874b07a901ce3458072831b006c15441698d16190c35f964b0de5059e03683af1785012e00d804b00aa041c13c801b009601540838709048e1fec017827302ce17ac83b41678036062438f868b02ce3afc74e8eab0436190c3e080018de6000459e891082cf006c0c4871f00a602160688fe48107006c88b8edf1ffa014e0298c7c8097006c0418085020e0424025891f014a152c00d87e30bae20441b88dcd13365b9a08cc3bd018d012e00d8083010a041c0b3818f0ed204640368109012224640c487fb0e3e00bc05080a50a1e10b40b4818d08aa0684025801b0d76006c30f868b0c7a1e4447c88fb11ba213c379948704a5068600d8f8520e61174722418d803610b4017818d1f0a41bc8398151259e1e420c6c0d10036063474e418fadd214a20c6c01b1dae3b4c76e890d02d71e549be41698036062488490771f7205a4b74807708aa3b6c01390f7104a05440e0884d1ff620ccb1741698036) (ReplayFast.packedGroup 6 0x1332117c5051262007c9a58ccf02ce1ab411d85050eda1c0c01a8931003e4d2c040807d2b5e0c6400c860f05ca08bc36642e581364e8c100cc130799059e00f89d28273154489d40998136125c2d685ab0b4e166400f88cd2319023e02a808f092e026c2d685ab0b4e166446681130799023e24b808f094e051400081130615023e04c84970b5a023c31886c512a20b92047c167011e1c1c04d8497093e026402a85ad0b56169c2cc801f119a031c0898c5f0c1a000429b87f32989023e0b38497011e127c04c80550b5a16ac2d38599119a5abc62f81390c19059e04c8055092e03e62d080f88133125c1008167138a129c083849f01321bf43b4955d08121e740744201894e1a8a0b3c4970b5a16ac2d085a70b32129436286fd0d524b7429a820118be010424f82190136007c0b38659021e2b2a29ac113092d129624b8099094e081e62f8106813316b42d085a70b3228fc04c82068617026c3ef830a892f317c25380e9094a125c29a8126892f129c07484970c6a1de43cf44978136129c24b849f00821294a8e87cf0ab2148428d87dd0cea19140a4809101d20afc013935d00ee50523eec51b014e475a3e7c497094a007c2d7809b0bb24632095c5c702551f0e04d88788f730e4c01747b580d2041a112c09b057e089237bc6f70f53119c1644787a2ae0b2235cc47526c60b222e0c09b003e1702338d55d1eda193c316860e87a318ec1c986b885930b2433883bd0f710b2656087c307a21e1c164838715e10f463c3834315dd0b263dc87a915d60e641ad87c30f6a0d4c91882c907a10d4e04d83528f9b026c1a982588f731ee452447c38f6a2ab23dcc1350f0d19c63388af28f6b19c45798787026a0f0c52447b18d6200ba3c0c6b307261bec017467181362bc43c087fb0f62209ca1f878715de04d43384195814a128c0ca47818f021e1a3d8c78703f21e023d7c1f903d11ea609d87868f2f0e34017478781362b4a3c0c13b15d5060e05081828e73026c2e183c32cc51a3604d882f000919c63468ae914921e341cc80ed2c6a434457986710786249cae88aac8d731ae401745c18b82598a38ac365067210dc23c4709832e0cfa0d1c12f06ea068c27546fb8eae0fc237bc5650a4a10f42e886c0831f044c4d5411982320cc4193818e8deb2abc08346f392520daa378c3d5060e07ea368c6d10d9d1b6e801843b1ffd1b6604d8a628daf21041b446d592862a82369c277020d1b4618183011eb51b3e7ec83f7060a3c3a1b8c3711856211c08346cd8226142a363c09d017e0284420468792062bfa2cdc03d1081071604d918c8107020c0c8c59b032207141fb41918322343a2cdc1d10322427212fc0330d0d08e60ed823904be0e8e048849286ef3a7c10f8ee4835f1b1c017418b8b360e9a0a5cdad07b608746f540ab8316093a04dc09b029602ac0d783a306ee0012363c2430e42106a158c0911176081200dc01b05611b0600d8cc68d7f006c4b946bb803624da124c01b0491060600d81808d6f006c39c451980361462101c01b040504ae00d812a8d4f006c3da400b8036002a196c01b06591a9600d888a8cab006c32a46a38036246234ac01b0da91a4600d878686a3006c1a84681803623ca33cc01b10490bc600d82f08cef006c48f4233803608ca2e8c01b0ba119d600d8b7084bf006c12f466f803624ea336c01b0ce919ae00d87b08ccb006c484465780363cd2329c01b0d45192e00d88ea8c8b006c5b740b1803602c2315c01b11890abe00d82ae8c37006c5b4461780362df230ac01b0f5d061600d81848c23006c5a642d380360b4a11fc01b047d183600d86c0859f006c167460b80361faa2ffc01b138517de00d88048bd7006c3f04219803608622f2c01b1359178600d8a5a8b77006c34a4021803600822d9c01b2169120e00d84828b63006c44745a380361fd22c7c01b2365121e00d84868b0f006c440430980360c222c1c01b17e515e600d8652865f006c197456f8036163a2b6c01b1ef1159600d89a48aaf006cbc245558036456a2a9c01b2dcd154600d966a8577006c15d4537803614da2a5c01b279d152600d90b88a77006c6ae452d803644fa294c01b0b0d149e00d8d6e8a4b006ca2e45178036185228ac01b12a5142e00d894089d7006c7b144c580363fda261c01b220512e600d90f88963006c76944af8036430a24dc01b21f5123e00d8e6888ff006c8174479803641ba22ec01b1fe5116600d90f0889f006c76a444b803643da224c01b1b9110e600d91008863006c83b442f803639c220fc01b2211106e00d9116880f006c76d43fb8036432a1fcc01b1ff50fde00d8fbc87e7006c7dc43ed80363dc21f5c01b1f610fa600d8e16820f006c08343e580363c8a1f1c01b1b250f8600d8d9487bf006c6dd43dd803636e21edc01b1ba10f5600d8f4c87a7006c70243d18036428a1d7c01b1ca50eb600d8f448757006c69743a98036372a1d3c01b1b990e9600d8d308743006c82c439f803643f21cbc01b1cd90e2600d90728703006c863437f803641e21bec01b1ce50dee00d90cc86eb006c7f2436f80363e121b2c01b20e10d8e00d8ff486c3006c7d9435f80363aaa1aac01b1fd90cfe00d8e28867b006c86243398036391219ac01b1dad0c5600d8e9c85ff006c1bf42f3803640c2173c01b1d650b7600d8fdc8597))))) (q (q (q (ReplayFast.packedGroup 6 0x255212cc2c5010a0daa127c6b1084d06b652b86b11495068e16b8a6c83374b8402e81a3049e066c1ac864a8337020401a943d034e07148ab86a125c201740d1932b049e08d40d6819b06b209620d6c38901a20cd20cdc1ad03360dd212cc38104b2065c1aa424f849e0202230d1570dba57d222fc721085e032c203415b872e032c19a412f82b61fd40978072855b10ec23c412f8fea452c970808100ba068c097824f88be1184a1e8035034e481c0e241a3a87a00d40d386d8825f04bc0d184c482b7056c3fa914b26560cbca6e818c82b74cac127815b083a129c02086311de21b6428d85d9021a47fa0adc24f22960ab4251867f04621c5406b83e9091e0a3c0a8884d01ae2fec0ad46d998721b620adc15b1a520cfc38b842e8e2b0ab4251867f0462093c3fa914b06de11e414c8151109a2fec0ad8d2906ea1c5c218467f849e18ea156c7f5049e1c5416484670c4e0ab4052879f08470d9406c8338855b1c541648467055a1194211867e855b15fc45a82d7055a0d923fac2bf04751c5638a87f381ba035c42d424f849e1d643f980dd01b24cac19c47f3849e1d643ab836501ae4cac42d424f8eb21d5c12780dd01a2113a127c36501a6093a3dcc4af067a10d41c046ff86ca0e2421a84788d83044401f811313d914163928721071111f6217844b0876107a22ec33f08ba10ec262424b88f2232c840417d88ce1b041644173884e0e341e4407780ee0b220b6c031287d057e21082c882ab0f1c002412d813216fa08dc6b30f7102ee2bf82c8815b0e642e185d30a3615eca1f880b101e4554529409badde0b2203ed2e70591000e00f85db000602ec0c9846e8007141436e879b00fa000c083809b057204b43a680551826141404e80a103265abc0a185a90b560bfc056835901ee4a7204dc07d000603a203ec5c3028a000c6098505003e057c03e809b023608d43b481930dfe46dc87587f724be050c089896102aa0d6462b817c82370154af5409b80fa007c15a407d82be14140a28003003e05b40b987690e161bfc03e803f04962a341a0811b08fa492c44c896123b2061431b8a770a320e3c338407d832601f204bc09b012d00ee04d803a829b026c0a641ef813607ba056c09b01591fae04d894e85af026c16b47e7813626223f2c09b16e51f8604d88828f27026c3c94665813619923efc09b16711f6e04d9702868f026c1a347cf81365d8a3e5c09b13691e7e04d8a2c8f3b026c548476581361f2a3a2c09b1b011be604d86f888df026c237470781362db2156c09b05591c0e04d96628dfb026c8b546f7813630ba354c09b2eb119f604d8a1a8ce3026cb9a4667813634d232cc09b29c9193604d89e28c93026c5e84645813627d2312c09b13e5183e04d89b08bfb026c4f342bf81360afa162c09b05890b0e04d82c28bcf026c5ba45d1813632d22ccc09b15ad165604d8b768b17026c65e455181362b622a5c09b199114d604d8cc2899b026c66944cb813632ea263c09b17ad129604d8bd8892f026c56a447b81362b7a213c09b15c10f3e04d8ada879b026c55543cb81362b8a1e4c09b157d0d6604d8358878f026c416435781360f221a7c09b18810c2e04d8c4685ef026c54a42e581362d3a16ac09b17010b4604d8b828467026c523422f81360d5a106c09b079d080604d83c682a7026c1e540d58136313a03ec15f000614140b987690dfe05b40a280d502aa054c03e84c90cfa258203ec16d02be000c28281730ed21c0c0a280d5107a0554236870b182616ac125807c8373026c02d8067110d03560af850501aa10842bf886308c5035604d82c902e6057c2828c13003e020406a817d0cce5af465c81f9160105f604d8c130a0a007c3e180070eca07e45ac40d58a0a304c3e18e4b1bfa035473f41738a0a304c0b6805502e6164c00f85d3007e54a411a41738b521f9c2648427276505b60b6850516ca1d342f3416d82be000c28287690e16304c5e7814282bf14140a28c13003e18b40af953f02da05cc2d485ab08f605f4339860f179e5a0c03e809b0a0a2f3c100417d8c5a1a0c324864d099905ce28284cb09921d149d9416d8a0a2d9c282815f011a1b740c9946f2ede16ac2a5415f8c5a00fc0af867b1215057e5b1870b00aa05140af8287037219c20afc09b003e2d8c3858505028a00fc349862d182602fc54b810f02be19cc0e781b902da0f2c4c882f7024d05b60a2850b05aa20f20b3c2330ba20fa4106828e80072d2c001414381360f3203ec09b05fe0b441e740038a0a5ddc39f875900fa497c282801f0a8e000c0a186f719ba1a6c5a4414396c634b2001c07d0e7e1d6460985050482050c0468167069e131c2ca85a90b5602840c986dd045e049c001816d12e24b943cd858a82db57040b687f68007026c117850500fa497c36e819301421cfc60987590482059c0a1808d0462151c00189712b8605ccae0835700c619e40be40038136064c92f8c130e3e17f41a981e52c825c0c3e188f51c2a390c7318e5d1c6630e43128002845f141439f834f0fb505ce0ef81730fed059e04d8147285623d44d881f9137d050e282873f135d01f6282803502861cfc03e81430e7e059c1ce801f0a0a1b749a54167806a007c0b38a97256d050e282801f1262050c117934b02ce09020a1c5f9073a050c220962502cd01f603e93330852) (q (ReplayFast.packedGroup 6 0x7e41238113144a1b940c689e50c5a040433980310412035c0e8418d833619ba015c61101ae096c33a8527020e063412883e5005606741b7845b03860c1c32a41c384a2193c3148e5f0d06070c15d425b8cea149c083818d04a20f94015819d030e3eac1384251812204940398275068900ae0178107031a2724218868b033a061c23c83f506de187c308802b027a02440c285bb065e18f43c888f911f617bc44d8cd908061e2c240865510de0d0401e83e505de0bec1d0848d090d06360ce8107030e063416481850122149c33a8251024a01cc13c834484a30dbc1f282ef060e0e849008654831b18441ba804f031a00bc1b7861f033a041c0c38479012210b41288341007a4edc1f288d704b61ad4b15838904e30dbc183865505de18a48d483a084b700ac20188a1293109460ce85090a0e1a32112c59d09e507ae19c8211051d05960b28af8833705f40cd80d707560e940f584a109461254017861104220a3ca2281f981221b040d541eb8c76079e017861104225a0c147419b853605f406b83ab074a08240368757005e1844108803f051e27c4048849304ea01ca0adc5090591055e0e882090106033415a81f2829f091c30282c3029e2a343ad874f0bd6088420d81db0592096c0488503018a07ca0a7c5090bd60b220a0c10b00da050411a86fb005e0b0c0ad826f08bd0506036810b046a0b0c12382710ae601fc017802d0e4210bc1fc92130895042e08580730ae600bc69480758a0a10c4397841e80db01b43b1810b00da1d8c03a85d30006177c039808d0102064c04481e306a61cf40328557183901d6036876300e602340a08075094212540ab80d707560e94147822b0d8216bc372825480eb050403687630eae00bc3a5871f2d0601d421680d7029d050603687630eae00bc3a5871f06720dd4218819b2d060a6412b814083371d8c24f819a830b0ce4156838882af01b424f8509059211743a5847d04a212043ab802f0ec61c7c0f3814103f1036e10880da829f0ce419f8397051e184c10881ea80eb0b248ec850f08ba11f4256868b0ade01d419c828f04a25c7444682112de901d60ab807504ae0a620a0c68b009e1f043fd825481b7184c22b406d80da05f40c28041011a053c9e681450c721da406d91d926aa508c2be846b242a159c212810f01e65b6c075896d0ef653d206dc17d279a00bc38f8481013208ac0fc80db07120dd41b286c30531036e06d8363073e050417941f986720cfc1cb8141051d053e036810b83be0202036c74d0eb201b415f802f021610b416b806d005e036415f871f06c610e41cf86130f225d4c47d82f3109e08944c6866a821701b415f80a503f201b40be8417029e24c4085414f82fa07e420b806d057e01543a682270dba053c42d85832af107e6020817c8217053c126406d82fa0ae4047806d008247649bd922f01d101b60be82b9011e01b49aa841d2b96042a036c57d08d6157c528922302fa103c206851b0572023c50295e506823bc44a1915512922214973817d057201b412a81da80db317c15c400180aa1c7c19d82e9000205f4036874d0eb200bc17382bf011e07849aa91d912ee15f42168a5105d6289c0fc8285019e101a175c85b06c610e41cf87910c2623e4ba9883305e6529caa6844e85cf000403682b901010b5e19f8397085e1e4447c8717044e0a3a036c2d70411000603682e90676015438f84d10ec61d6c3a7824304120884017841b0c82184c00082b903c20b9c3c8975311f20af441994b3062227442d942e7885a17ac04791d8800300bc309864104120ea438f82bf05ce10fc21982350cd6000447f8c3b2e460d0c18986490b961292173c2bf0c26082438f9753044e0af2036c06d00f90a16067835f066a184c18b80412bca0b9a0fcc33f085e216c3a3828480db01b4174876302fa007c19d842d23b207841a3406d8006007c174833b00aa170c18c9291018e0b2417691d903c219940fc806d0f860bac14242ed8bd60ba63af82090ebe1d8416bc0d9049909660118259007a009c073807305ae590c1748327019639041768e4e864f0ba475d82ed1d890ba606b80d11c020bb46fa42d780e60b5c06b80d11be20ba46fa42d7912a0b5c06582e91c810b5e1748eba84b30054048808d013a4b84418816700e6032c06b880d1129069e38684ce828f051c39887230861051e0a38364832f033c17341478e4a10e2097c85b01a60a12040c259028e04bc16b80a1013a065c04081a725ce07120cbc147084604bc12c82d7013a065c3b180550ebe08d42f08681098a216c0698285064e531a262c0d906c206a41cf44238db2064c0d14197832e06763f98422832f01cc3ae819d01ae0e5c26281a30af20cbc0cb969b067d131606b819301121b640318708833b0ce40ce806d0a1a1f0a0cec389067201cc0d18579065e0674b4d837485af0afc54686a100e6023415a8611020e035c06c8a2f06ca063404481a284b3051c00f81c5014a028c04f82bf0132069c0cd829b053a0b5c324419b867211e406c83650a121d7412c82c8828f066c0a380a5057e1e7c19c80d906ca127c23c868d22ae0b24342825988760e220a3c12f005e051c127c1e9035b093c24b41478062066c0a3812f005e07a4b9682a7014202740d683c304b213120d6c135035913163ed87cc828f051c0a286010d02) (ReplayFast.packedGroup 6 0x7608386990be617ec145869b0a76266c03d80650ca6180c303801d05be025c2208287299e070415d409780f6194c06c401d820e1a6434d85f30bf60a2c29d899b0c0e005c00e800f0a2a0d0203dc113077601ec04485c303dd01ee089807b0776041c1dc85f30bf6181c366835b0d12180c12389710142025c2e385c3024a3bc41e3837105c22c443678afb03da3d3c06e80d710ca18244ac885103fa51e459040bd81ae423a04bc5fb0c0e180c2f986cd00ca453c50a4089820e1a6434d85fb0be60a2c29d85ae80f7041c34c85c9014a0adc093406587660f0404480bd00ca172405287030299019608380bd0ca6181c31d809d0142004c032828702f205bc03d40658c0e02f4083863b0026028404e86990d36194c301806529aa147422094b11286266ca4486d52b860c7c1694065817a041c31d80a10112181c1e086990d36194c1df809703061a4c03280eb19ae13fc2bf846081d7067408386990d36218406b8d9b1b323e244cd83011e49025e00b810f293e17545a4936329120f1c0aa80fb28e2423c1ec8097092d02f604481070ca6180c30385fb0d5a25f408c80bd0ac903663f28100817b21bc06c844102cd022608380890d5a1d5c2b64089820e128c30383c10d321a6c32983f1289a027405080130112266c1df80eb050e02f44a186d50b5e0c7c09485c3271607f4b2d4129a5c204a205ec0bd0a26144401892e88253513430383f10026065c34c869b133602844a186d5291216bc42385c3078e04a2075c607020e0fc400980a1013a5134329816f01d6053a044c607020e0fc404483c10ca6148428d8183077e535436c9389063e4b940188552811302240c641978bf6491a044c1070782194c35680890233041c08c82868113041c2518a8d011a02240f7418d8312041c329860707e2513404e80a10026053c075818d29aa4b820c6c1890bf6491c47a40eb8c06181c34c869b02f20db44a185212912266cae180eb06420b4a0a7c01301420a1c0bc807b86621b5403d8258810f021c1118fa7033e38720a0c0ef032104fe08380910dea08141dd8255032104f608982fe825f38e410b89cb223503a674484372241033e21e84351cf6085c71b407588ce0b246fd843d086a37e201dc075005d00b636d8e2e805741f421d90868003000434680e90056033c8b6817d029e18dc53b803b0902141c164802d032e5a4409f403b819e03a453b8001007e21bc07b818c805b033c01580e922da00ec15f81b300020b0c123813d005e04bc0a7802d0c6e05040c4845d00de10ec60d87c50971000601580e900020afa0a7d15101d1050609e814f005603a4067916d02fa0afc0d98189028206ba0cbc13d005e053c01580e9019e45b415f81b3031200ec247842f04a60e5c1be83d30c3a15bc39087c50c42599c334413f827a00bc0a7802b01d2033c8b682bf0366062401d848f085e094c19f839706fa0ebc1fa861d0ade1a2c390813f0f8a1dca0c6c02b019e03a48b6817d029e00fc54b83410126562c2e18145151a250c093413d8056033c074916d0279053e01580cf01d245b40be874f04de0b0a097c381095e484c1aa40e9819e00ac074812f04d6053c0be874f0585053e1358749037e0b02097c14f025d061e06c82ae829f00ac07482c70e920634157867d030d04be01580e9019e05f43a783f1019e05f4015814f01d20b1c01782af047e04c490983eb042a11fa074c02b0202065c02a812f01d239541404197820200ac13082c2827b04bc0f34101827a04bc08080cf032e079c1d283ab025e00ac15f863b03aa12a41298a370d32082c17d83d2832f04f40978101019e00ac0cb817d03360afc16181d5037e091c31d848105f6070a0cdc13d019e065c0be8627025e066c06c83df07ba113c1d6808d007a0d04254811f1509066e054819a832f04f4251812f0c7504f608080cf005600bc157832d042a11fc15e81970c0a061c12382bf03120fd401782150c3e1a2c09e82690262013c9098643294608fc42c87e711b2185c3b882fd243e0aa20cbc02f042a00ac06782af057a11fc0be82f30ebe12140cb9235058604c4123844282030fa41f98101030e04040f5802b0f3a1d7c0ed41eb819e0fac080802f0c3a0fb41f4802b02fa08fc268843b0e425d4c275866b04ce0b0a080c0cf07d204bc08081e787e205f2080c0d902020d820e3c35b1bd9070e19e84af07f6110c1aa418d8c4e0472097c0cf00561d6c3aa817c800306240d981c7039601b400040cf8056063404782c3093e033c131812f03370364065844e819f317c0c6849f019e0abc06c860c831b317c0c640018002086a0c6c041152e27c406782af030f032c29b4157805e1554163860d0e5a08fa091c5a50b3e16b454240cf8056129c067863b0eb61d5467c40cf8a8e129c01584250842111c31d80550eb24f240f9824d019e082203fc469059100ae0ce802b094601fc1f8802a8203128c3a9863a80ff1d5c0ab402b80e6048c015818d0386040451e807f030a0b240ce82b50a0e1f2c002407f833a01fc0394123805606340e18101147a06740cd807f093e061c09180cd03cd070e1f180d70491063601583e100d2317c0cd4101805600bc08081eb00e6035c0348375053200ac15a8481033a01fc0c68257086234a40e84101805600fc0ce8091030e5a0c24085c90926))) (q (ReplayFast.packedGroup 6 0x6c399872b083d005e3dd82548007218c0c480470c721f740a28ef1014a4d5420c8241045608d404e80bd0e3e092400182d30ede520c1388325040a04ac03e931f017e005c1928dad03a2427484b901b1ca23fac91989ff0c261a3c320865111f223ec46f883311e25bd4a5986bd048e0c3c1c580c718420654086850a817f035c7468e3f1d16036c717407d817e2292001c0030c72011c0528419017a01f40a2809d0dad000e4318639008e029420c80bd0492027411a80cd032607b400180c302e2031a066c8630c72011c0528419017a092411a9355040a1f740a280cd290604ac03181e303720954147c7bb06a506e691985d704a903361248205028a04ac0fe8077051d02f60dc80ef037202f40f482350482029417c8381119e03321c0c1e706460ec2066c1b9017a07a412080a50706033401783810646520c89b40cd8e5e1cc48998ef3290603347454383837207a411a80a503a20c8c8479483017e39421c0cef9019a3a321bdd53b084d06e60528639008e1064176863910c6011c0529355083208d405e8205028a0944a1f8031025606e440791988217042c98f8072817b18e402380a5083209a486a82ed03d208d4077868d064602f4003432389e213e467e83910ba105c60fe807702e20c8a1bbc2cf03290dc602a81e886d308dc8e78c350eb6023a0cdc19b0f510d8e3668194833f07b40f4419b833e066a1b0c0ef0b9d0d7e00d839f0e5210e21aac4f7050d0d3e17a889286630cc43d4434baea20a021a3d0e921c61c8487643438fda0c0c7c6433f9dce3b8c3908ee4828f051c017433d800607a219dc1f503290ce61da8194866b18cc545418d8b321ba417b412f87160e0c26682d501c6132a067c0cf025e0572074c18d01d21ea2198c4f702f10cbe1ca838f0a690cb60f4807f09ee31a40bc4327832a24e41c58426864b0be43b381e886470a3c3d481df040a4d52190c3bd03290c6638183c6862f17041e34313852e0d3a188c7e304a90bf63b781e885f709240f442f38ea2020a177c3830716131a176c5c30176178a06dc68f01b50bae1db819485bf14fc3b481e88137170c40e81ed01350b5e05d81eb0bc50aee3dd85d70ffd0a7e23a82d6832b0f2416f819503d2176c0c9801f148a2b0c0718acc832b2b3c38f83c907220bb40ca8acd28760d2414f8ac30d620aec01782eb25620d4c1bd429f87922b341a4943b07220a7c05241958b860f241c8871f05de2b0c0ca870285df0f2456885bd0d62261c18d8935155249944a28a93026a0efc52242ed85be0f22175c3c9159a04ec0528ac301c60f0c52242e98b7e07a2173c7e500010b8e052841885bf04ec56442d981764de216bc15f0991055e0ab81e6812b09e404a418195060602169c5ab09750a7e14f974c812f136404b42cb8b4223b206dc72f01b50b261bb844e837304140dc40f181e2106a084c10904610b0635586be857b06a4a6f42258b220892091c597024501d632d8074857712041e842b783261ce20d0c1a10001058e2e48162856b297408342b38b9a0f720b7c04102dd0abe30c8622855b0a9c3f0400b8022002a154c42d08290a662168416851f11ac164428b88c60b22143c46505910a1620782c8850313ec16442718a060b22134c4530591096e22a82c884b310241644253889a0b22128c4470591092633d82c880f301e41644223881a0b2210dc40b0591082e20882c88413114416442058afa0b220fec425059107e609e83b7229d05e60bc8e8683ef1c3c3c481a9069507ce38f80ee83df197437187348267266409941ed8a1a0b220f5c5070591079e35d802e838704d423741c187de2cdc392872f21bd06fe1928322835f2684017838904220b2a053c9eb0ab2029c014851d09920b240d7829d041e1e4c1ee41af8b4e16946cb8d99086a2d0a029c0530001067e71c8435087a38da0cdd045207e10dc71d402b88ce0b240cd819f005639220cfc435087a391a0cdc46703360b220cec435087621820cdd0871c9610dc83f41978aca149421a86ff2da23e1a0c7c49d2cb1023e02a808f140e20820c6c00102d2119c1648e3904260f9a0bcd1330876447a097c12f000105be24f885682cf4504746843b22510576822912f042e0e7a074c00101d2057421b8fc1042640fa0aec7f1000103a65bd8000819f0004067862b01d210dc10b903e82a70e14000404b809609320a7c6b70a59053628082c8825307dc00e41198bb60acc2374101912a035c0688df081f703ec06b80cb1d8903ee70080d11c9d036636786d10de102fe06b80cb1d8d025e23886ef2e7e02bc98e407b80aa57ea032c0552b9900763038107003a194c05f80970d3253540c185210d36019403d80d90b5e170c0e280fb0c0e180c083801d0ca602fc34c94d50306148434d806500f60364050899b05b20b8a07dc5fb0c0e180c083801d12e2194c05f80970d3253540c185210d36019403d86c901b216bc2e1958b116e03bc075ceeb01a2423a06cc5d90bae054a05fc60300f6019405f9459020e007408f80a10d321a6c294899b2912057205fc01d0c0e17ec30181070d9225c434d865301b2170c05f958b116e21844ba80d71d8102fe06c80fb0bf6181c3018107003a25c42e186c9017e13fc28980ea81f703642e1801d06d103663018065024e063c03283530575025e01a94d51285) (q (ReplayFast.packedGroup 6 0x170c963809d03da07ac2e98251000601eca00823b02da146cb1f8203025602d40868200816b04142b587bb0061013e17285e70b8a165201dc00b041200142e1809d029a07b40f585d304b6000c01d807b0476013a03dc1132c7e1072027c631032a50040b6851b23fe04340638073070e0dea01dc00b041200142e192c7013a07b40f4814d03d6174c134825104b6000c0278615020e00ec036819907ae07041948d0904020434537406d8cee1c640b08113101252240b7403b821600ea027c557009d018e1c387b0809f002c00281ed041202740f4814d03d609a4128825b0006018c2a6806702f6031c1538135149a290425a86e9117e3bbc6ff8ea510da0af4027825c80cf170c08a92c680c7170c96385d3073204340228031002f202c40795a30c0e210a002c017034601ec00582590446146c134825104b60824001800500460d4c0098063057205d409540638a2617540df856b0dee1edc3cc817e800b002c03d825904b6000c13481e50572144c2ea88bd03c20a14111851b04a2082400285ab021e047c4a1836d2396019c3c181770ad61ddc0d387be800b002c03d825904b6000c13481e50572144c2ea88bd03c202742e382850a3601b41288209000a12f4031836d0b5e257406080fd1d4e30f41998aec800b002c03d825904b6000c13481e5057222f410482510b8e04ac093878323121d94077800480f702d403d80a50f3602e4036800b04b6134400183fd02ca0b841bd85b9016e00bc24588af24b602fc29783011fa502fe3ca837a816f1ac40f482710ec6031c03987ed01f501ee0b785f50f36000c03d86a7024a036203dc06d017e040416280b5001609a4128825b0412000c05b80c7097a17540b7809d044e17cc060806300c2078403d86fd0aae100203dc1130d220b3c40a807a816f02fc05b806d017e040416280b50016094412d8209025201040b7809d0bf208040a18783057504a603680bf0202044c005825102de089c17f85a92ce225a2080c0bf0172002c134825b093e144c0d481e9098203bc17c40bf816a01b400b800b04b6000c138816f018e18d405f8129020102fe09480bf00e504a615c9492816b000c005826900da02e405a816f0be617c413881290a2e0ef438e81548253005c05a82b90345046618f914e816b02d40528512816b05bc086800b0bf2082c05a855d0a4204ca05ac00b041617e40368251041202d4a47809d1032210a05ac0030016082412d825104d201b405c80ef0c6a082c05a85f9021a45ec2a140b58bf217d426080b5064a210c162811901b2453c0bf411986560cdc0f040b981720464005827101dd046620e823b00160a1428d80b904e207a42ea849d0c6201b400b826904b6000c11885c700fa04a408c836d021e47fa08cc1df055a406c84b8e511f263fac84f89fd27e902e6020818f0a3601b4001800b0412096c134849d0a261d6c3ab8041031e01f406385d90d5a1c7c118808d0b8e043406295a30032018c91981df0efa25c43de822f0fb63fc48718faf205a15d4836406d817209e405c800b04b6000c08c826900da05c613981de82ab0954192406d8232127c005825b0372144c0b880b90232127c0dc851302aa002c00b81f50082063c0ca826904b60c94139806c837304640aa800b002e02e40fa8041031e0654134827103d206e4177803a837309ec05c41558172089c00582690006096c00b815503be068a0aac00b02aa096c05c8275035303bc03e41558016096405c801704d2096c00181f502aa0154118832503ea065413981df00db0bbc036415584ca09dc13e81df02aa05c63a5807c82ab0654289871105de05520b6c41d020d04a646793970e82041a05cc0b90233005c15581a2819b0c0c7ea40b98172000c08386310252127c005825b2c8e01f205cc003002e002c134825b04fe077c05c860f027626ea05cc0030016082412d8107083a09a413f81df0256005c05c9492816f127c2894017802e0624005826904b6000c077835911ed0176151822e802f02dc0c4800b04d2094412d82090006005c02a8359010d005e0c4805d0ec6021c69380171a4a36746af81a91a5501760c4805c817f0c0c07d40b7801609a412d800311ea1f3c0fb405d91ee1dd400b8de10f9234ea002c005069e3eba00bc2a326d1002e005800300ba029432380cd017a005c04e80bf0bea0e7431a85c7020e17a428d85d5288a0b4c12a83b706a60d4203dc3290419005e066800b014a191c02e80030082027405f85f10be617d42fc839d020e145c37980410e16036c2f4807b0b8e146c0ca85d5024e14c4079895d016e1f441c580731266005c91d40db8b56043c48240cd80ba1d8c00587610572000caf4835911ee068a02ec00b014a31a2005c05d0c62127420c82a90af6002a02ec05d0c6a02fe02082e280bb017405ec041014a0a6202ec0a50af6472402284190bea017405e863f01e6008c28d8003069a060ca1f8429017e00c43f181f8817f174c2c7832906a502f63b1943e80bb127c0208299287e01740c9881d02310176001849f00820a642bd84190c6a4724a1f811f0d4602744ae80f30a3617d42f485c303d218fc2b480bf2c2600ec02e80bd07760c9a02ed5e900ba1bb414781dc817f127c020816d053102f60f4837b017a035c15682f102ea0b6a05ec3910686093c84d404786be) (ReplayFast.packedGroup 6 0x6561888194825b04b40f4422d8e3e0cb2047c08f03d104f609e819482831c7c0a041bb86b606ea032c06503d1048e38f812284570d9c0ca422986b61bd204cc09903d1020e04181e884471c7c346421786e60652106c229032906d61ad81b481931c7c064420b8e3e22720d5c35b035508261ad87e484071c7c101420186b61fa20ffc35b0459064e0c981e883f31c7c3d941f78e3e26ca0fac35b137107b61ad8aae83d71c7c31d41e5942a065208ec71f0239078e38f888883c3120c0ca41df86b60c220eec35b2ce5073638f8a8e83830d6c1cd41bf86b61d120dcc71f058906c638f8a8883531c7c9fd41a7931607a20d1c71f2c7d068653c81e883331c7c381418f8e3e28da0c5c35b0df9060e38f91fe83034e7c0f4417786b612420bac71f239d05ce38f8a2a82e31c7c914416f83d2259c0ca416d92c606520b3d39d03d1058638f8bfa82b7065438f87d282b31c7cae941558e3e4ac20a9c71f2bbd052e8b781e882870d6c902413386b61ff2094c46d0329048638f8718823f07fc0ca41158d8a07a2089c81d03d1042e3af81e8820b1d640f441018e9a07a207ec74303d103ee39f81e881f31c040f440e58e0a07a2060c71f0e2502c63b581e881571b2c0f4408b8eaa07a2043c75103d101ee089819480631c7c01840558e3e0f1a024c35b06ad00fe1dd819480330ee40ca4015aa8e090a006c015001a5d42008c01900225d4200fc07b003e028c04f805509461a8c01f8049021a1bcc1e285430b460f1c077815a8093021c051809f00aa128c24a84a100922abc50889ed0c06149c33a923f1336395432b40498946021c3f2802f00f6028c02a803f048e048403481af056a20c451d8b3f06f6184c0c480b50bee1accbad81e900925d440ad407b810e0b9a00fc08705ce07ac051809f00aa128c351975100b2210404384a3003e07a40ca807b06f5021e0518055094600fc089808b01ca27ac05585d3003e07ac27e9751010e07a41dc85d3018202c2043c4a100aa00fc2ad80870d3e0de4a6a40b18162019a060c1e90542177c06040b1816209ec0cc40ab807e0eec08980ab0946015407c979d04aa052a07cc4a300aa09540c540878ab6021a055c08b01460154251803f0fc60de405585a302b61d2ca6a975081df0164ba840e580aa128c24a84a10242149c33a9444811700fc1dc808a8183427405fc6b306f5022e000805b872a0dea02ac03f048e015415f81e900b605142c981b3181e072c24f84a1094602dc05f81130116049c4ea80c10cce0f1c3f1979c81830004240837b0d66551c30d91292722401205fc001032a02e61c6837a816f02140ac408b807e0ee41bd805b0226174c2c9979d0fc607ac01f80550946127c60782bf039607a4359803102cd016e251805b007e01540f481db00620eec0ca807b078a0dea03dc6b30f2d016e130803f807e0b0c3ad8763047200fc161809902b61d843b1875b0b26303c0008167042e016c03d808b0876375c1d1408b9a7a0e8a03dcde30745016e821808b1c7d00fe03d805b007e01ee090809100f5016e158831d00b6000405881a1093e02fc12580b701720e4c0a981e9032a044c06082171af65e743f180ab09fa1c6463990168183016c0d0849f000202fc12580b903d202c46d1979d0fc602ac27e871918e6426205fc49f0542083c10e81e90172410205bc49f00b606840588001049602e405b80bf0ba65e740898172817f03bc2d140b982b610ec2d1875d035d02de24f824b00b606840f480b703d613f421d82f70b12166205bc6eb0b4502ae1e385a280b7172404f84a300f6016c2d380b101ca049a02dc4a3013e01ec4f580ab064a016c0ad81eb01dd016e05184a30d465d4402d805f015602dc05c809f108201ec4f58325093e1724af481cd017e049c08980f9032a050c10087bb14060dec165853d0a320e342ef85e505c102fe04f807b01ca027c03d89d5023e128c19284950b9217dc1bd8877003e177c0f4880705421acc3c086f9213102e614096892ea102de05196e900b20d2a055c09f00f627ac2518983035e02ac26096e88157128c04f89830d46028c42080b7003e07ac27e81e90cc20a845a980aa816f027c4c184a30b461d2c40883c6816b00bc1ba821105b9021e2b0979c80f70604090402581760092036c76f066a020a035c35b25f60e2c16a406792665d42030c0050db901764ba833e809f173c01dc76d03d100961b081e88017146c030923327f225444bc87be800b000c005825b04d200ec0278025013a0014351810700821bcc0b886d8800b00ec1558005004a027436c8399010a01140d84025809e00ec005826904b6000c012805d04de23d202ec26b0da50096001800b04d2096c02e8189004a00142e982510412019c194822e80cf000c005825b04d2017447a803b04da09442ae85210a3601ac0b785f9030501760c48005009e002c0f681e90ba609a4128825b0412000c033819900ba021a033c2670075013e005800503d618c401d8003083a08c411d943f003a591a01dc00b041200142e192c703da00ec018800b000a053410485c3258e0e640f58045021a02742e982510aae005a01dc07b0076002c10480050b864b1c04e814d03da07ac2e9800300da019c063804f03d101b606381e90c2a01b4027c37b009e4aa4127818d1de901ee0058209000a)))) (q (q (ReplayFast.packedGroup 6 0xdc40d892210b6100ae01282bf003e0044013819d03a60ff41b884f7000e099401585550f7203242d8402b804a00440a480b700b5009e012801106e213dc012801104c2008600f860d094e3efc81e821308b1004601282bf000e007c1218099002205f40e4808f0072028c01080272ea210d402c80d30961009e012824300220afc00f8099000e05f40e481bd011e00b40108039013e120403b80d3004e17b4015402d8442041409840218042041411f402b893611fc0828215005d009e00f831507ee031408086b88023009412182bf003e023c01581d30392004403b80230146027c01385150cf223243cd4011803e0094121808f057e00ac0e48039002200b201cc23d020a1832016c5c90132240c27a84df037601ec0b7812880570094121890301320afc003801f0f5203a40cd80cf036603f40828179005a3a3c27a8257153d009600f8025000e027c481802b00722a0c0bb8047007600fc12a40478056009404f803902ee01ec54181150156008c02585c901f603946d6849902d900e601c802b803e0094003890300560b7c17e881104a900ae0128099000e007c025802b0b02009402580470132240c003801f0902020c29d85ff0a4a159407d8053071a01ec0ca920c80a711e4040836f0862062412f404b804a240c00f829d009605140a486a30bfa020c2b280fb09ea138c35c864c8097011c0128099000e007c025839502f9012e14e802512060f3c051805f00d2012c0238053003e027c02c80c300320e340598521021a17242ec81ab00ae03749e6856480af0a3414d80250132001c00f848105be06bc0178283042202d402b847e809701a414d801f004a240c00380a3009601b4032801929250196023838d0101012e034805f053a027c03b8943004e148406e809f0b92012c03285d903560062032c1370465012e0128903003e012c2b281b700ca0952034c29d051a0bda02fc06909ea017c068801f008e0e542274069803e0094029805f053a240c2c584df01a235040128903003e027c2e4844f1a7e087410781bb1dca3ad403d84990349017e02c80a32ea1014e14e828d004a240c02980a300be0c2c077818080bf17240128099003e11d412581a70a3e028c029814b0baa027c27a80ef0302059c1a280fb0095011e0128903008e2c72029c01f0b92009404c805e808f007c0128099008e172427a805300bf11d435c815f0342052c07d860a80a7011c271813b0a69011e00f802512060dec023908f06ca014c190825480a70e142134047853a109a012c2a1008e13dc00f8025029e024400382df03ea277c00c80bf2111011e0238025040e007c003802503ce0a84023814f0582139484e805302be0cba023c0250073007c003821705bd00961508007003e07342538499005600e40a18d2d008e017c45580690516009401f81e880d3007c1508007094e00e4064817509ee1bfc84683031f11011e00f82a1000e129c0158035007202440f180272ea200e434e8d2d0286129c0e68007003e011c1458025007e276414f80c0808f001c00f85210072050c34e84a9039a157c0af810903c2030411c804e8073007c1508007094e00ac01a84a903c60734023856d032e14ec2ff85650a4a1a5402981fd02be07a4404915500724832029c007003e099c0f94047803e0a8400384a7005600d424c84a90362078c0e681f703f218cc11280a70f56011c115810d0171013685081d10fda4272003c0a5000e0afc0eb82490099001e0038053009a029400f97770542007c0e8908f09f206ea003c08700a601a405285c90112001c27b82d6800f09a4150801f0aca3b044f580cb000d02260f98052810f014c0458069014a09a40f18089010d022e2e985d700a9022600f854f0ab219b4159851d06a9021e03480530c4e029409181e3023a1724026801f02e6058c087810d010e1e842148562810f030c02c80b9000101a60528053009a007c04f87b503ea08240a34053809a007c2e4808b00a6021c0528099095611dc034822880a7022c00f80530162042c07c80a503da168a029c08b003e04b404482e9013e07fc4f5805305f6452a085c01f016202944ef85a28117022c1b8810b22da06d4052404d814a172408f804d1206007c04c818f010e12ac23b8069027d063e0348082823f013400f808b021645b4052808f03b5022612d82e8809b029408f84f709ca007c02682690112063c0a3821784f6277a0c7c01f031e27640e5c29f065d063e00f86b9065d022602684f709ca007c15f82c703ae1ae41978000809b01343da82bf0396075c0c3404d89ee139427c801f0952013435c8089057e075c16b80010253341c1c9858a8113189c0f181cd0252063c24c84a9094e13dc00f807b01460d8c044951d044a085c4f58559050d047e00f80a50542047c6cd8d99043215940a781450c5a06c40e6822a8433029410c82698c4e082a10cc0a5003e047c0348218823f007c15f81cb023e09a411e411f803e090c15f81d710c2072c08f8263031e032c16442698486007c01f823084cf02ec145401f803e029203fc1fd00fd09761ad832683d31c7c45340258e3e0092036c06d03d1096e17981e884b31c7c63442518e3e18fa053c71f014d026e04d81e8849f1c7c289424b9e3607a2124c35b05cd090e38f82c284731c7c18c42318e3e0c5a117c71f2041) (q (ReplayFast.packedGroup 6 0x640aa80e7026e5a6404f402583f60fdc3ca8307014e0f54a1f80f306d60592007c00b004a45240fd811f022a048c313869d001d00960058043023e045409186270d3a003c1ed83a7279a05fc1fb91ab060e04fc1ea81c70049003e011838b06c60c7c8a782db0da2003c0e7890a808700bc18183051faa010c7ac406180c25482034c15f029a099a012c11906ed002e012862900160754ac48068801705b4012862902261e6cac491bb2aea171c0348177039e081408393ef0122002c2e9835301fe054c36e400b80ba1e6c01286292b1205dc10285c700d2073c9f78113020e02440c381d91caa05b403e812b001617642ea8279018d00961ac802523ee14cc01181130f3604bc02e807703361aa40bc40778306063c0af817517f2074c03b8191025504be012879b06a603cc089803d0bb65a6401883c305d604bc017819d03260552012c1a102261e6c2e3802514ba05040cf807b024d00963cd8113034201741ac80250336074c0bc863523ba4d9c0b88199027900960c78005004904f60cd82270a9204f20d0c5d30b861e6c26e851b0af614e43bc91550082178a058c62f0161067e15f81d3049101060028041030d0676017800701660dea098c0c3018203f495e813080230d1c008406380c60042003c0070a99005e00380168337001c1c080108333001c1918010832f07bc0084195a74a00420c9c0070385063e003825900210636008800704a1061e003834083070044003824e83030044003831282fb0634008417b800e0a620bcc331002105de117801082eb001c1168010825f001c0974141828200420b2c00702c905ce00381ad002105c6111801082df001cad1401b803600420b6c011000e080a0b4c7a50021059e00381eb00210146028801082c713540084161888a00420aec42b0021056e00389c082b3001c2374157837200420aac0070e0e00420a9c1a90021053e40180108297004400381a282930664008414792f600420a2c0071601050e8b48010827f0044003818282632514008412dab920042094ca7f0021048e003817100210486a8d8010823f00440038160823b55dc008411b800e056c0084115800e056400841138022001c0aa410f800e054c008410babc20042084c5c500210416209801082034d4400840fda5be004207dd2d5002103e60088007294103c6186801081df51cc00840e9a66e0042072d38700210376935801081a7048400840d18dc20042067c65f0021032e331801081930a9400840c3854e0042060c6e7002102fe357801081731ad400840b78e5e004205ac6b3002102ce35880108163001c90180108157001c57c40a7800e2bda052c00715f9028e003896e813f001c2e8409b8e62004204cc4d70021023e274801081171ccc00840898e5a0042043c4ed0021020e278801080f313e4008407581820042036c737002101a68fd801080cb13dc008405f8cc2004202ec1f30021016e003849680af001c57f40558dd20042029c2910021012e14a8010808f0a5c00840318062004201dc73b002100e6003801103d6046a012c2051f55008607985688023008401280390f1e004201cc02d004100960108025005b04ec23d4025800e009401087a7005a109c57f834909b500b600380250f4e00842bb85b709ce1f54ac98496805704342ec8c031335004609d8426800300440008395084d0096003802b0796109c010849709de16d4012847b0aee1e3c2ee88e324ba4aac190402b82760086015802116360f3c01283bf07860ce454f8b1f05261382015c021163a0084a3383cf004a00ac1908255059900ae0108b1b156a15141e7402786fe035c1be4025838a008600385db03260084012846f0f5e1f1c04d811309be0934015803f070e009c593402b800e009401081930bb611bc3d787c70136137c089833d018e05ec77540278326176c52b80e30d0d00960038193067a176c526802715e900860c9833d0bb600940108a4d004f038c5844021800e00940108193067a04d45c44025800e00840c9854d004a00843d7819f0326295452c811314ae134c46d4025826a008600381930bb611ba00fc395000100461c78000800f0294012801106e2009c00381b103c60afc010807700f207240e985630a2a03cc07395c31675001e01282bf00420724013801106e2001c00f87870056183413287eb096d00ae01380250f0e007c15f8021039200441b8800702ae139427c81bb0056076c01f8054805700940138011003e098c0e54021804e00940088371000e007c3d4821b00560084132820b0f0e07cc25b80f10efe1c9c8a040218056009c00f80070f520ff401084a7030d00ae00f8027000e317c3d44027804a00441b882bf000e007c27b8027039200ac131826506d20172015c025057e009c0e48007003e00ac62f80ce8057007c0088025057e009c0e489750056129c13680748057009415f802703920004008837109ee001c00f802b02ba129c254833104720f14016402b804a0afc01381c900220dc427b8007003e098c4ba8ee2804f0094008837109ee001c00f80271bb20e7c6ed81691f8a087c899912f04620424254814303c1009e012801106e213dc00f802b0c1a12a411e8239078a009c016c01106f60e3401f4027803e0044013819d004a0dc427b802b0c1a0afc0e983fd000e1ee400f80250022) (ReplayFast.packedGroup 6 0x9c01583ff00220e1c11d84788023004c00380190036007c01c8005004e00ac05980110026007c2e1803903c900ae0018029802604d45274027802600e404e801f0b86174c2bd858d01ea008c06d814a8037004c01c8005023e007c36f80f90d2e18bca908027003600a458b80070026030c07e891524ca5a2a014c7110319009e00380130dbe007c0a680c301fa01d401f891724ba03ea00dc00700261b7c05983ff018603f448b88ad091500660098003026a2902001c0070006004c00380270106030c08685d90072170c04e80a100320c841c38063028e043c32d816d03a2006c1f18543101647f49f3816e8033001c0098039014202741cc80b3005204c40158017005a00644ad8021153900b60038013005200ac2e181490072028404e80c3021a0e1c0318115021e08040b683e327ce150a015c007002604c406180b3029e16f454d83bf00322ac41c3831a8053001c0098039014202742de80b300522c342388109032a2a9c4588019127a03ea014c9970732005c0108b16804f004c0038083018600e405986df01fa245448b9265115a497407d8321003e170c00c809d0292028406984c10b0a08344008996803f000c00340178732004600380ed02d20042009c00708f6004c013801e8027007c00983cb0466005c1cc80ed002200a401180ac8053001c01484cd0a9602cc0b44029800e109c0968550804f176c0714017802e007c2ed8158802f007c2e185d3021a0e6401e8027002a4de44058029232600ac2ae85670126005a014c01f004e00549bc8811101e0f1419083c30ba65ba404680c5246607740168daf1a72112406b835d1b4a04cc014402d803e009c1e2817c802b0e641e2803d0af60052013c5c3029200c40c682d8803f001c00184268027001c00f8083004e154400983cf026e520411988e124ca03bc0df83bf05ed004e00380270aa2109c00987950065009e0138159000e009c1e78037005a03cc07a8245003e0efc572933b05ee1e8c4cc80970b31009e01b802d01e603d4122801f026e009c11985990206045c2b44037879a00dc003801f0ff606fc4a3925d005a03cc07a824500920dac04e959d084d00de00f823324c60dea016c5c7024e04440868233026e0f3c36e80410b19009e00385b508e2040200fc01f004e109a009c4270022004c2cc4027800e000c2ed801902b1007e003801f011e109c17b81730faa0304023806d122a499406e401f804e004400f4027800e109c17b81090b31007e003842705ee0f3c060804702c6014448a854124ca4cba009c129000d00460a682ec800f015c00880ab014602940038013014e02b4018943e80270e64076805b10fe43440a2925b10fa0c82008c13b00b5001e003805a801f01fc0624003801e0f3c001801100ba0d2435240119636003e09b800f005a0044009801f0b7a021c80e88e324ba2384932857711ca23bc0728019023a0c8406a401f8f1e00b2009c087005a15dc059912a802316f4043802d203a238c92e801100d603c2008c5bd010e00b480e88e511de238c92e88e124ca15dc007813b0b7a0b9401f82d10f1e0392007c02d0166021c2de901d11ce246c007819711c6000c02e8013008e03f40ae816302421b7c068865b019e0044190813b0166007c3c289c6803f1894322925d115a16f4059878f267203a43f790a122921f5c11b85ef174221aa008c65b0b7a021c80e88e324ba15dc05987d9028656743f787850f1a1f14008810b21b608dc002886b26c2434a009c0870b7a4074473891b11ca15dc0b1813b05a2004c0358142802723bc2bb963d0fbd003e02980cb0075000e0058003003e004c007803900c2017200fc28f0061004e00180430026177c02e40138006003c021839100160174018835906a60f0c00981d903aa009c3c78bd48027170c2ab8039000a0e4432c8023003e049c050801312860b2c2b5804500fd007e01c809d0786155c00283910cb2008c9728037003e01140a687ad00e600f4026401f813a007c15d4037804a00dc12982ba809b03dc087819d010a0052022c567018606340c284bf021e464c0ce4043801e0e44001813b00160174018835305da0f0c0328193175e130a007c003001e017201ac04502f500ce0599506803f007c0504025806a019a00ad7070965003e2ed800306a600c41e181588007010c0018167072a00ba001c0430016000c007810f0029003e00180430016003c00ac02f019a4522007c00b001e000c0268015225a126c1818fc2802b002c0078003009a013c06180151f9e3f64045805f1f950056005800f0006013400a804f01920454157803302a2214c44f8025080a148c06c81250d4e05fa012c0a100ca0364ba892e500b200940754015801e000c0058015009f074485083031f25005600a804d8c62001407c804e802b030c0058179004a035c3388e908007003c005800304820052001c00b008608d400193cd2292013404580c30272017e01286708087003c00586ab016a005405b804d046a002c00786ab002a1aac0448139016a001401280b300860d640ad818910763f62021c0b300be0292012d4272a42063c102400f8016003c35580b501660094026809b0272001438d8107018603240c0833b0716161c1fb937f093500968b681d5001e02d40ab809d014202cc011800b02fe00941c583910da2))) (q (ReplayFast.packedGroup 4 0x59c00f802e805b01e401b802c800f14ac0034045820a001a021c3ff000d01062398006807f16e400340038006263a009c0c3002500ee05f8006807302e400340378132001a019c489000d00b60018d068057000c4c9402980062c52013c003161500960018aa4803f0e3c009401d8022053400c401b80060dea005c013049a423c1c782351f960bd418190db001644ea008c00306f6000c00880190b860adc36e81df06a60704593401180220066009800302762c72008c5c306420522001c0130722004c003801b00f6007c2e180110212020c00c804b0ba6000c01c80b3005e07441f183650bbe47f408d81e5026a052c09180ed149a00a40b480688037001c009801f0022042404180190096091c2e98003070e04d40a381d107c60d9432d85df0036062c5268069004a061200cc007002602cc01c823b0031006e009801f0072001436e80bd05d900460038083000e004c00880b300330e4401740118026006400d83870022007c2e1803f0291006e0098011021e030c1b24011803200440098039000a006c19d93cd021e007405880270722004a013c013003e170c05d810f279a4b1c01c80c301020dbc23c837f031205aa00dc0070026007c0a680030b7a03ec49f88b3032a11c409a8a4c8023063400980070032006c01c80050186) (q (ReplayFast.packedGroup 3 0x8c001802b00320e6401e80ed0b8604342ec8047000a01940088001006a00a401f80170ae2010c00380390076231c04e88a9108a22c42b4854302c200cc0708521015212f402080df012a01bc0388009107221944299487001a08d423c800b201d003601c8f7307d6002e12e81f08003008c00c8399007a0014010809d001a0002002c01b005a0014005801f003a008c1cc809d2dd2166a002c02d004a00b400580130176007c00e80270046006c057805507320114176809d0b36196c002800e805b002c05d85c3258e00c41e2801a8017017400e8183005a00bc144800a805f0074016801303060174847401f8072) (ReplayFast.packedGroup 1 0x7c00d80010032170c00283c50292063401186c68003009400d80050032170c000818d0bc600540a440018036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38482 : (runProg 6 (evenMask 217) (s38482,get4 s38482 0) p38482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h64 h70 h76 h78 h90 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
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
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u80 := (R u16 Z777 16)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38482 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3235 u31 31) u64 64),Z7552,(R u1 Z3 1)⟩,⟨Z1089,Z4608,Z1089,Z1089⟩,⟨Z1745,Z5449,Z1745,Z1745⟩,⟨(R u113 Z2514 113),Z6746,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3579,Z7669,(R (R Z192 u72 72) u76 76)⟩,⟨(R u95 Z1192 95),(R (R Z4958 u12 12) u76 76),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z1943,Z5682,Z1943,Z1943⟩,⟨Z2677,Z6870,Z2677,Z2677⟩⟩,⟨⟨(R u107 Z556 107),Z3800,Z7784,(R u107 Z556 107)⟩,⟨(R u26 Z1324 26),(R (R Z5035 u12 12) u76 76),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2080,(R Z5832 u124 124),Z2080,Z2080⟩,⟨Z2817,Z7190,Z2817,Z2817⟩⟩,⟨⟨Z984,(R (R Z4106 u12 12) u76 76),Z984,Z984⟩,⟨Z1519,(R Z5275 u126 126),Z1519,Z1519⟩,⟨(R (R Z2294 u76 76) u124 124),Z6414,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u113 Z2937 113),Z7423,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3300,Z7584,(R u65 Z30 65)⟩,⟨(R Z1119 u6 6),(R Z4688 u126 126),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u107 Z1815 107),(R (R Z5506 u124 124) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z6791,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3641,(R Z7687 u64 64),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u8 Z1217 8),(R (R Z4975 u12 12) u76 76),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u70 Z1984 70),Z5749,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2719 113),Z7077,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3835,Z7823,(R u78 (R u70 Z705 70) 78)⟩,⟨Z1388,(R (R (R Z5051 u12 12) u76 76) u124 124),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5869 u124 124) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,Z7228,Z2841,Z2841⟩⟩,⟨⟨Z1001,Z4234,Z1001,Z1001⟩,⟨(R u95 Z1600 95),Z5303,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u109 Z2321 109),Z6478,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7443 u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3357,Z7614,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1140 70),(R (R Z4923 u12 12) u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1858,Z5543,Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z6818,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3707,(R Z7732 u64 64),(R Z347 u72 72)⟩,⟨(R Z1250 u72 72),(R (R Z5003 u12 12) u76 76),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2032,(R Z5771 u124 124),Z2032,Z2032⟩,⟨Z2759,Z7112,Z2759,Z2759⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3879,(R Z7845 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1418,Z5215,Z1418,Z1418⟩,⟨(R u43 Z2213 43),Z6148,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2869,(R Z7256 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z1023,Z4336,Z1023,Z1023⟩,⟨(R u95 Z1616 95),Z5364,(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u109 Z2357 109),Z6585,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3054,Z7469,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3517,Z7643,(R u65 Z125 65)⟩,⟨(R u95 Z1176 95),(R (R Z4941 u12 12) u76 76),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z1883,Z5566,Z1883,Z1883⟩,⟨Z2645,Z6843,Z2645,Z2645⟩⟩,⟨⟨Z406,Z3758,Z7761,Z406⟩,⟨(R u26 Z1308 26),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2057,Z5798,Z2057,Z2057⟩,⟨Z2791,Z7152,Z2791,Z2791⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4076 u12 12) u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1488 u31 31),(R Z5255 u124 124),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u107 Z2236 107),Z6304,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2885,Z7401,Z2885,Z2885⟩⟩,⟨⟨Z1039,Z4560,Z1039,Z1039⟩,⟨(R u95 Z1653 95),Z5386,(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨Z2482,(R Z6686 u64 64),Z2482,Z2482⟩,⟨(R u109 Z3145 109),Z7501,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3239,Z7567,(R u1 Z18 1)⟩,⟨Z1094,Z4624,Z1094,Z1094⟩,⟨Z1768,(R Z5462 u126 126),Z1768,Z1768⟩,⟨(R u113 Z2518 113),Z6762,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3595,Z7674,(R u1 Z211 1)⟩,⟨Z1201,(R (R Z4962 u12 12) u76 76),Z1201,Z1201⟩,⟨(R Z1965 u6 6),Z5697,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2681,Z6874,Z2681,Z2681⟩⟩,⟨⟨(R u45 Z634 45),Z3816,Z7788,(R u45 Z634 45)⟩,⟨(R u26 Z1329 26),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2087,(R Z5852 u126 126),Z2087,Z2087⟩,⟨Z2822,Z7196,Z2822,Z2822⟩⟩,⟨⟨Z989,(R (R (R Z4110 u12 12) u76 76) u124 124),Z989,Z989⟩,⟨(R u26 Z1524 26),Z5285,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2306 45),Z6430,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u26 Z2953 26),Z7428,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3313 u124 124) u126 126),Z7593,(R u1 Z37 1)⟩,⟨Z1126,(R Z4700 u124 124),Z1126,Z1126⟩,⟨(R u107 Z1828 107),(R Z5529 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),Z6797,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3656,Z7695,Z300⟩,⟨Z1223,(R (R Z4991 u12 12) u76 76),Z1223,Z1223⟩,⟨(R u70 Z1989 70),Z5755,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2731,(R Z7081 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3860,(R Z7829 u64 64),(R (R u78 Z720 78) u80 80)⟩,⟨(R u95 Z1392 95),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u95 Z1392 95),(R u95 Z1392 95)⟩,⟨Z2176,Z5978,Z2176,Z2176⟩,⟨Z2847,Z7236,Z2847,Z2847⟩⟩,⟨⟨Z1005,(R Z4246 u126 126),Z1005,Z1005⟩,⟨(R u95 Z1604 95),(R Z5307 u124 124),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u109 Z2325 109),Z6488,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3007 43),Z7449,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨Z88,Z3460,(R Z7622 u64 64),Z88⟩,⟨Z1149,(R (R Z4928 u12 12) u76 76),Z1149,Z1149⟩,⟨Z1866,Z5547,Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z6823,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3713,Z7737,(R Z351 u72 72)⟩,⟨(R u26 Z1255 26),(R (R Z5007 u12 12) u76 76),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2044,(R Z5776 u124 124),Z2044,Z2044⟩,⟨Z2770,(R Z7127 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3883,(R Z7851 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u26 Z1426 26),(R Z5219 u124 124),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2223 43),Z6176,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2873,Z7262,Z2873,Z2873⟩⟩,⟨⟨Z1027,Z4384,Z1027,Z1027⟩,⟨(R u95 Z1620 95),Z5373,(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6590,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3074 u64 64),Z7477,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3528,Z7649,(R u65 Z130 65)⟩,⟨Z1180,(R (R Z4945 u12 12) u76 76),Z1180,Z1180⟩,⟨Z1887,Z5577,Z1887,Z1887⟩,⟨Z2650,Z6849,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z446 65),Z3762,(R Z7765 u64 64),(R u65 Z446 65)⟩,⟨(R u26 Z1312 26),(R (R Z5023 u12 12) u76 76),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2061,Z5806,Z2061,Z2061⟩,⟨Z2797,Z7161,Z2797,Z2797⟩⟩,⟨⟨Z958,(R (R Z4083 u12 12) u76 76),Z958,Z958⟩,⟨(R u95 Z1494 95),Z5262,(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u107 Z2240 107),Z6330,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2889,(R Z7410 u64 64),Z2889,Z2889⟩⟩,⟨⟨Z1044,Z4572,Z1044,Z1044⟩,⟨(R u95 Z1660 95),Z5390,(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨(R Z2486 u80 80),(R Z6698 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R Z3153 u126 126),Z7508,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u95 Z3246 95),Z7572,(R u65 Z22 65)⟩,⟨Z1099,Z4636,Z1099,Z1099⟩,⟨Z1773,Z5484,Z1773,Z1773⟩,⟨Z2522,Z6781,Z2522,Z2522⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3615,Z7678,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1208,(R (R Z4967 u12 12) u76 76),Z1208,Z1208⟩,⟨(R Z1969 u6 6),(R Z5707 u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u49 Z2694 49),(R Z6883 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3821,Z7792,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1362,(R (R Z5043 u12 12) u76 76),Z1362,Z1362⟩,⟨(R Z2098 u72 72),(R Z5857 u124 124),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2833,Z7215,Z2833,Z2833⟩⟩,⟨⟨Z993,(R (R (R Z4114 u12 12) u76 76) u126 126),Z993,Z993⟩,⟨(R u26 Z1532 26),Z5293,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2313 109),(R Z6448 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u26 Z2962 26),Z7432,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,Z7599,(R u1 Z44 1)⟩,⟨(R u70 Z1131 70),(R Z4712 u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1843,Z5535,Z1843,Z1843⟩,⟨(R u113 Z2554 113),Z6806,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z320,Z3675,Z7702,Z320⟩,⟨Z1232,(R (R Z4995 u12 12) u76 76),Z1232,Z1232⟩,⟨Z2017,(R Z5759 u126 126),Z2017,Z2017⟩,⟨Z2748,Z7095,Z2748,Z2748⟩⟩,⟨⟨(R u95 Z767 95),Z3866,Z7834,(R u95 Z767 95)⟩,⟨(R u95 Z1397 95),Z5201,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨Z2196,Z5996,Z2196,Z2196⟩,⟨Z2856,Z7242,Z2856,Z2856⟩⟩,⟨⟨Z1009,Z4274,Z1009,Z1009⟩,⟨(R u95 Z1608 95),(R Z5311 u124 124),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨Z2329,(R Z6532 u64 64),Z2329,Z2329⟩,⟨(R u43 Z3018 43),Z7454,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,Z7628,(R u1 Z92 1)⟩,⟨Z1155,(R (R Z4932 u12 12) u76 76),Z1155,Z1155⟩,⟨Z1874,Z5551,Z1874,Z1874⟩,⟨(R u113 Z2612 113),(R Z6828 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3719,Z7750,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1293,(R (R Z5011 u12 12) u76 76),Z1293,Z1293⟩,⟨Z2049,(R Z5783 u124 124),Z2049,Z2049⟩,⟨Z2779,(R Z7136 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z906,(R (R Z4054 u12 12) u76 76),Z906,Z906⟩,⟨(R (R Z1461 u90 90) u124 124),Z5230,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2227 107),Z6196,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2877,Z7281,Z2877,Z2877⟩⟩,⟨⟨Z1031,Z4520,Z1031,Z1031⟩,⟨(R u95 Z1624 95),Z5377,(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6600 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3078 u64 64),Z7483,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3547,Z7654,(R u8 Z154 8)⟩,⟨Z1184,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1184,Z1184⟩,⟨(R u45 Z1892 45),(R (R Z5584 u124 124) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2654,Z6853,Z2654,Z2654⟩⟩,⟨⟨(R u26 Z479 26),Z3767,Z7776,(R u26 Z479 26)⟩,⟨(R u26 Z1316 26),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u8 Z2065 8),(R Z5815 u124 124),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2808,Z7165,Z2808,Z2808⟩⟩,⟨⟨Z968,(R (R Z4092 u12 12) u76 76),Z968,Z968⟩,⟨(R u95 Z1503 95),(R Z5266 u126 126),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u43 Z2244 43),Z6344,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2893,Z7414,Z2893,Z2893⟩⟩,⟨⟨Z1067,(R Z4584 u126 126),Z1067,Z1067⟩,⟨Z1669,Z5398,Z1669,Z1669⟩,⟨(R u113 Z2506 113),Z6733,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3180 u64 64),(R Z7530 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u95 Z3255 95),Z7576,(R u65 Z26 65)⟩,⟨Z1106,(R Z4664 u124 124),Z1106,Z1106⟩,⟨Z1780,(R Z5496 u124 124),Z1780,Z1780⟩,⟨(R u49 Z2526 49),Z6786,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3632,Z7682,(R u65 Z237 65)⟩,⟨Z1212,(R (R Z4971 u12 12) u76 76),Z1212,Z1212⟩,⟨(R u70 Z1979 70),Z5738,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2712 113),Z7070,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 Z660 109),Z3828,(R Z7796 u64 64),(R u109 Z660 109)⟩,⟨(R Z1381 u31 31),(R (R Z5047 u12 12) u76 76),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5864 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2837,Z7223,Z2837,Z2837⟩⟩,⟨⟨Z997,(R (R Z4120 u12 12) u76 76),Z997,Z997⟩,⟨(R u78 Z1553 78),Z5298,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2317 109),Z6470,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7438,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,Z7603,(R u65 Z64 65)⟩,⟨(R u70 Z1135 70),(R Z4728 u124 124),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1851,(R Z5539 u124 124),Z1851,Z1851⟩,⟨(R u113 Z2558 113),Z6812,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,Z3683,(R Z7722 u64 64),Z343⟩,⟨Z1240,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1240,Z1240⟩,⟨Z2023,(R Z5765 u124 124),Z2023,Z2023⟩,⟨Z2754,Z7103,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z787 16),Z3875,(R Z7841 u64 64),(R u16 Z787 16)⟩,⟨Z1410,Z5210,Z1410,Z1410⟩,⟨Z2203,Z6018,Z2203,Z2203⟩,⟨(R Z2865 u64 64),Z7248,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z1019,Z4292,Z1019,Z1019⟩,⟨(R u95 Z1612 95),Z5333,(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u45 Z2334 45),Z6578,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3042 107),Z7458,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,Z7634,(R u65 Z115 65)⟩,⟨Z1164,(R (R Z4936 u12 12) u76 76),Z1164,Z1164⟩,⟨Z1879,(R Z5557 u126 126),Z1879,Z1879⟩,⟨Z2626,(R Z6838 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3735,Z7757,(R u16 (R u8 Z371 8) 16)⟩,⟨(R Z1302 u90 90),(R (R Z5015 u12 12) u76 76),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2053 8),Z5791,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2784 u126 126),Z7141,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4063 u12 12) u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z5247,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2232 107),(R Z6232 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2881,(R Z7289 u64 64),Z2881,Z2881⟩⟩,⟨⟨Z1035,Z4540,Z1035,Z1035⟩,⟨(R u16 Z1639 16),Z5381,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6654,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3115 45),(R Z7488 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z183,Z3572,Z7658,Z183⟩,⟨(R u95 Z1188 95),(R (R Z4954 u12 12) u76 76),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨(R u109 Z1925 109),Z5658,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2670,Z6864,Z2670,Z2670⟩⟩,⟨⟨Z512,Z3793,Z7780,Z512⟩,⟨(R u26 Z1320 26),(R (R Z5031 u12 12) u76 76),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u8 Z2069 8),(R Z5825 u124 124),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2812,(R Z7169 u64 64),Z2812,Z2812⟩⟩,⟨⟨Z979,(R (R Z4102 u12 12) u76 76),Z979,Z979⟩,⟨(R u95 Z1507 95),Z5271,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u43 Z2250 43),Z6402,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2924 113),Z7419,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1076,Z4592,Z1076,Z1076⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5417 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),Z6741,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3184 u64 64),Z7535,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3236 u31 31) u64 64),(R Z7560 u64 64),(R u1 Z4 1)⟩,⟨Z1090,(R Z4612 u124 124),Z1090,Z1090⟩,⟨Z1754,(R Z5451 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z6747 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3589,Z7671,(R (R Z193 u72 72) u76 76)⟩,⟨Z1193,(R (R Z4959 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1949,(R Z5685 u126 126),Z1949,Z1949⟩,⟨(R Z2678 u124 124),Z6871,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u107 Z557 107),Z3810,Z7785,(R u107 Z557 107)⟩,⟨(R u26 Z1325 26),(R (R Z5036 u12 12) u76 76),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2081,(R (R Z5835 u124 124) u126 126),Z2081,Z2081⟩,⟨Z2819,Z7191,Z2819,Z2819⟩⟩,⟨⟨Z985,(R (R Z4107 u12 12) u76 76),Z985,Z985⟩,⟨(R u26 Z1520 26),Z5276,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2299 45),Z6416,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2942,Z7424,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3310,Z7586,(R u65 Z31 65)⟩,⟨(R Z1121 u6 6),Z4692,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u107 Z1818 107),(R Z5507 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),(R Z6792 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3652,Z7688,(R u78 (R u70 Z291 70) 78)⟩,⟨(R u8 Z1218 8),(R (R (R Z4976 u12 12) u76 76) u124 124),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u70 Z1985 70),(R (R Z5750 u124 124) u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2720 113),Z7078,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3854,Z7825,(R u78 (R u70 Z714 70) 78)⟩,⟨Z1389,(R (R (R Z5052 u12 12) u76 76) u126 126),Z1389,Z1389⟩,⟨Z2155,(R (R Z5872 u124 124) u126 126),Z2155,Z2155⟩,⟨Z2843,Z7229,Z2843,Z2843⟩⟩,⟨⟨Z1002,Z4236,Z1002,Z1002⟩,⟨(R u95 Z1601 95),(R Z5304 u124 124),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 Z2322 109),Z6480,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,Z7444,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,(R Z7617 u64 64),(R u65 Z69 65)⟩,⟨(R u70 Z1141 70),(R (R Z4925 u12 12) u76 76),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1862,Z5544,Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z6819,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3708,Z7734,(R Z348 u72 72)⟩,⟨(R Z1251 u72 72),(R (R Z5004 u12 12) u76 76),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2035,(R Z5772 u126 126),Z2035,Z2035⟩,⟨Z2760,Z7114,Z2760,Z2760⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3880,(R Z7847 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1420,Z5216,Z1420,Z1420⟩,⟨(R u43 Z2214 43),Z6161,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2870,Z7258,Z2870,Z2870⟩⟩,⟨⟨Z1024,Z4340,Z1024,Z1024⟩,⟨(R u95 Z1617 95),Z5368,(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6586,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3061,(R Z7473 u64 64),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3519,Z7646,(R u65 Z126 65)⟩,⟨Z1177,(R (R Z4942 u12 12) u76 76),Z1177,Z1177⟩,⟨Z1884,(R Z5569 u124 124),Z1884,Z1884⟩,⟨Z2646,Z6845,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R Z7762 u64 64),(R u65 Z434 65)⟩,⟨(R u26 Z1309 26),(R (R Z5020 u12 12) u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u8 Z2058 8),Z5802,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2794,Z7158,Z2794,Z2794⟩⟩,⟨⟨Z936,(R (R Z4080 u12 12) u76 76),Z936,Z936⟩,⟨(R Z1489 u31 31),(R Z5256 u126 126),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u107 Z2237 107),Z6312,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2886,Z7402,Z2886,Z2886⟩⟩,⟨⟨Z1040,Z4562,Z1040,Z1040⟩,⟨(R u95 Z1655 95),(R Z5387 u124 124),(R u95 Z1655 95),(R u95 Z1655 95)⟩,⟨(R Z2483 u80 80),(R Z6688 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u109 Z3147 109),Z7502,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u95 Z3241 95),Z7568,(R u65 Z19 65)⟩,⟨Z1095,Z4626,Z1095,Z1095⟩,⟨Z1769,Z5463,Z1769,Z1769⟩,⟨(R u113 Z2519 113),(R Z6763 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3596,Z7675,(R u1 Z213 1)⟩,⟨Z1203,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1203,Z1203⟩,⟨(R Z1966 u6 6),(R Z5700 u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u49 Z2682 49),(R Z6877 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u45 Z638 45),Z3817,Z7789,(R u45 Z638 45)⟩,⟨(R u26 Z1330 26),(R (R (R Z5040 u12 12) u76 76) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2089,(R Z5854 u124 124),Z2089,Z2089⟩,⟨Z2823,Z7198,Z2823,Z2823⟩⟩,⟨⟨Z990,(R (R (R Z4111 u12 12) u76 76) u124 124),Z990,Z990⟩,⟨(R u26 Z1526 26),Z5287,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u45 Z2309 45),Z6434,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u26 Z2956 26),Z7429,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3314 u126 126),Z7595,(R u1 Z38 1)⟩,⟨(R u70 Z1127 70),(R Z4702 u126 126),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1833,(R Z5530 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z6800,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3671,(R Z7696 u64 64),(R u8 Z308 8)⟩,⟨Z1228,(R (R Z4992 u12 12) u76 76),Z1228,Z1228⟩,⟨Z1990,Z5756,Z1990,Z1990⟩,⟨Z2734,Z7086,Z2734,Z2734⟩⟩,⟨⟨Z724,Z3861,(R Z7831 u64 64),Z724⟩,⟨(R u95 Z1393 95),(R (R (R Z5056 u12 12) u76 76) u126 126),(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨Z2177,Z5982,Z2177,Z2177⟩,⟨Z2850,(R Z7237 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z1006,(R Z4248 u126 126),Z1006,Z1006⟩,⟨(R u95 Z1605 95),(R Z5308 u126 126),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u109 Z2326 109),(R Z6490 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3009 43),Z7450,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,Z7623,(R u1 Z89 1)⟩,⟨Z1151,(R (R Z4929 u12 12) u76 76),Z1151,Z1151⟩,⟨Z1869,(R Z5548 u124 124),Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z6824,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3715,Z7738,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u26 Z1258 26),(R (R Z5008 u12 12) u76 76),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2046,(R Z5777 u126 126),Z2046,Z2046⟩,⟨Z2772,Z7128,Z2772,Z2772⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3884,(R Z7852 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u26 Z1428 26),(R Z5220 u126 126),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2224 43),Z6182,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2874,Z7263,Z2874,Z2874⟩⟩,⟨⟨Z1028,Z4408,Z1028,Z1028⟩,⟨(R u95 Z1621 95),Z5374,(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6597 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3075 u64 64),(R Z7478 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3531,Z7650,Z139⟩,⟨Z1181,(R (R Z4946 u12 12) u76 76),Z1181,Z1181⟩,⟨Z1888,(R Z5578 u124 124),Z1888,Z1888⟩,⟨Z2651,Z6850,Z2651,Z2651⟩⟩,⟨⟨Z455,Z3763,Z7766,Z455⟩,⟨(R u26 Z1313 26),(R (R Z5024 u12 12) u76 76),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u8 Z2062 8),Z5807,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2801,(R Z7162 u64 64),Z2801,Z2801⟩⟩,⟨⟨Z959,(R (R Z4084 u12 12) u76 76),Z959,Z959⟩,⟨(R u95 Z1496 95),Z5263,(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u107 Z2241 107),Z6332,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2890,Z7411,Z2890,Z2890⟩⟩,⟨⟨Z1050,Z4576,Z1050,Z1050⟩,⟨Z1662,Z5392,Z1662,Z1662⟩,⟨(R u49 Z2490 49),(R Z6700 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3163,(R Z7511 u64 64),Z3163,Z3163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3248,Z7573,(R u65 Z23 65)⟩,⟨Z1100,(R Z4640 u124 124),Z1100,Z1100⟩,⟨Z1774,(R Z5491 u124 124),Z1774,Z1774⟩,⟨(R u49 Z2523 49),Z6782,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3616,Z7679,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u8 Z1209 8),(R (R Z4968 u12 12) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1970,Z5712,Z1970,Z1970⟩,⟨(R u49 Z2699 49),Z7051,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3825,(R Z7793 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1368,(R (R (R Z5044 u12 12) u76 76) u124 124),Z1368,Z1368⟩,⟨(R Z2099 u72 72),(R Z5858 u126 126),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2834,Z7216,Z2834,Z2834⟩⟩,⟨⟨Z994,(R (R (R Z4115 u12 12) u76 76) u126 126),Z994,Z994⟩,⟨Z1534,(R Z5295 u124 124),Z1534,Z1534⟩,⟨(R u109 Z2314 109),Z6458,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u26 Z2964 26),(R Z7433 u64 64),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3320,Z7600,(R u1 Z45 1)⟩,⟨Z1132,(R Z4716 u126 126),Z1132,Z1132⟩,⟨Z1847,Z5536,Z1847,Z1847⟩,⟨(R u113 Z2555 113),Z6808,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z3677,Z7703,Z340⟩,⟨Z1234,(R (R Z4996 u12 12) u76 76),Z1234,Z1234⟩,⟨Z2018,Z5760,Z2018,Z2018⟩,⟨Z2749,Z7098,Z2749,Z2749⟩⟩,⟨⟨(R Z772 u80 80),Z3868,(R Z7836 u64 64),(R Z772 u80 80)⟩,⟨Z1401,Z5203,Z1401,Z1401⟩,⟨Z2197,Z6010,Z2197,Z2197⟩,⟨Z2859,Z7244,Z2859,Z2859⟩⟩,⟨⟨Z1016,Z4275,Z1016,Z1016⟩,⟨(R u95 Z1609 95),Z5330,(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u45 Z2330 45),Z6554,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3019 43),Z7455,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R Z7629 u64 64),(R u1 Z100 1)⟩,⟨Z1158,(R (R Z4933 u12 12) u76 76),Z1158,Z1158⟩,⟨Z1875,Z5552,Z1875,Z1875⟩,⟨(R u113 Z2614 113),Z6830,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3721,(R Z7753 u64 64),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1296,(R (R Z5012 u12 12) u76 76),Z1296,Z1296⟩,⟨Z2050,(R (R Z5786 u124 124) u126 126),Z2050,Z2050⟩,⟨(R Z2781 u126 126),Z7138,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z921,(R (R Z4056 u12 12) u76 76),Z921,Z921⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R Z5232 u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2228 107),Z6218,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2878,(R Z7282 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z1032,Z4524,Z1032,Z1032⟩,⟨Z1625,Z5378,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6638,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3105,Z7484,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3563,Z7655,(R u8 Z160 8)⟩,⟨(R u95 Z1185 95),(R (R (R Z4950 u12 12) u76 76) u126 126),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨(R u45 Z1899 45),(R Z5586 u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2661,Z6854,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z492 78),Z3769,Z7777,(R u78 Z492 78)⟩,⟨(R u26 Z1317 26),(R (R Z5028 u12 12) u76 76),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2066,(R Z5816 u126 126),Z2066,Z2066⟩,⟨Z2809,(R Z7166 u64 64),Z2809,Z2809⟩⟩,⟨⟨Z969,(R (R Z4096 u12 12) u76 76),Z969,Z969⟩,⟨(R u95 Z1504 95),Z5268,(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u43 Z2245 43),(R Z6346 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u49 Z2902 49),Z7416,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1068,Z4585,Z1068,Z1068⟩,⟨(R Z1677 u80 80),Z5399,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2507 113),Z6736,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3181 u64 64),Z7532,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3258,(R Z7577 u64 64),(R u65 Z27 65)⟩,⟨Z1108,Z4676,Z1108,Z1108⟩,⟨Z1781,Z5499,Z1781,Z1781⟩,⟨(R u49 Z2527 49),Z6787,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3633,Z7683,(R u65 Z239 65)⟩,⟨(R u8 Z1213 8),(R (R Z4972 u12 12) u76 76),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1980,(R Z5744 u124 124),Z1980,Z1980⟩,⟨(R u113 Z2713 113),Z7072,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 Z663 109),Z3829,Z7819,(R u109 Z663 109)⟩,⟨(R Z1383 u31 31),(R (R (R Z5048 u12 12) u76 76) u124 124),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5866 u124 124) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2838,Z7225,Z2838,Z2838⟩⟩,⟨⟨Z998,Z4194,Z998,Z998⟩,⟨(R u78 Z1559 78),Z5299,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2318 109),Z6472,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7440,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,(R Z7604 u64 64),(R u65 Z65 65)⟩,⟨(R u70 Z1137 70),(R Z4732 u126 126),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1853,(R Z5540 u126 126),Z1853,Z1853⟩,⟨Z2575,Z6813,Z2575,Z2575⟩⟩,⟨⟨Z344,Z3684,(R Z7726 u64 64),Z344⟩,⟨Z1242,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1242,Z1242⟩,⟨Z2025,(R Z5766 u126 126),Z2025,Z2025⟩,⟨Z2755,Z7107,Z2755,Z2755⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z3876,(R Z7842 u64 64),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1413,Z5211,Z1413,Z1413⟩,⟨Z2204,(R Z6026 u64 64),Z2204,Z2204⟩,⟨(R Z2866 u64 64),Z7251,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z1020,Z4294,Z1020,Z1020⟩,⟨(R u95 Z1613 95),Z5335,(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u45 Z2335 45),Z6580,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3044 107),Z7459,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3501,Z7639,(R u65 Z116 65)⟩,⟨Z1167,(R (R Z4937 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1880,Z5558,Z1880,Z1880⟩,⟨Z2628,Z6839,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z372 8),Z3737,(R Z7758 u64 64),(R u8 Z372 8)⟩,⟨(R Z1304 u90 90),(R (R Z5016 u12 12) u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2054,Z5792,Z2054,Z2054⟩,⟨(R Z2785 u126 126),Z7142,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4066 u12 12) u76 76),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1466,Z5248,Z1466,Z1466⟩,⟨(R u107 Z2233 107),Z6298,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2882,(R Z7292 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z1036,(R Z4544 u124 124),Z1036,Z1036⟩,⟨(R u16 Z1642 16),Z5382,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2435,Z6656,Z2435,Z2435⟩,⟨(R u45 Z3117 45),Z7489,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3574,(R Z7659 u64 64),(R (R Z188 u72 72) u76 76)⟩,⟨(R u95 Z1189 95),(R (R Z4955 u12 12) u76 76),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨(R u109 Z1930 109),Z5662,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,Z6865,Z2673,Z2673⟩⟩,⟨⟨(R u43 Z531 43),Z3794,(R Z7781 u64 64),(R u43 Z531 43)⟩,⟨(R u26 Z1321 26),(R (R Z5032 u12 12) u76 76),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2076,Z5828,Z2076,Z2076⟩,⟨Z2813,Z7170,Z2813,Z2813⟩⟩,⟨⟨Z980,(R (R Z4103 u12 12) u76 76),Z980,Z980⟩,⟨Z1509,Z5272,Z1509,Z1509⟩,⟨(R u107 Z2269 107),Z6404,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2928 113),Z7420,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1077,Z4596,Z1077,Z1077⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5424,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z6742,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3211,Z7536,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3237 u31 31),(R Z7563 u64 64),(R u1 Z8 1)⟩,⟨Z1091,(R Z4616 u126 126),Z1091,Z1091⟩,⟨Z1755,Z5453,Z1755,Z1755⟩,⟨(R u113 Z2516 113),Z6755,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3591,(R Z7672 u64 64),(R u1 Z206 1)⟩,⟨(R u95 Z1194 95),(R (R Z4960 u12 12) u76 76),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z1955,Z5693,Z1955,Z1955⟩,⟨(R Z2679 u124 124),Z6872,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),Z3811,(R Z7786 u64 64),(R u107 Z558 107)⟩,⟨(R u26 Z1326 26),(R (R Z5037 u12 12) u76 76),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2083,Z5843,Z2083,Z2083⟩,⟨Z2820,Z7192,Z2820,Z2820⟩⟩,⟨⟨Z986,(R (R Z4108 u12 12) u76 76),Z986,Z986⟩,⟨Z1521,Z5281,Z1521,Z1521⟩,⟨(R u45 Z2300 45),Z6422,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2946,Z7425,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3311 u124 124) u126 126),(R Z7587 u64 64),(R u65 Z32 65)⟩,⟨Z1122,Z4696,Z1122,Z1122⟩,⟨(R u107 Z1819 107),(R Z5508 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z6794,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3653,Z7693,(R u78 (R u70 Z293 70) 78)⟩,⟨(R u8 Z1220 8),(R (R (R Z4977 u12 12) u76 76) u126 126),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u70 Z1987 70),(R Z5751 u124 124),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u113 Z2725 113),Z7079,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3858,(R Z7826 u64 64),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1390,(R (R Z5053 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2170,Z5970,Z2170,Z2170⟩,⟨Z2844,Z7232,Z2844,Z2844⟩⟩,⟨⟨Z1003,Z4240,Z1003,Z1003⟩,⟨(R u95 Z1602 95),(R Z5305 u126 126),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 Z2323 109),Z6482,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3002 43),Z7447,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,Z7618,(R u65 Z70 65)⟩,⟨Z1143,(R (R Z4926 u12 12) u76 76),Z1143,Z1143⟩,⟨Z1863,Z5545,Z1863,Z1863⟩,⟨(R u49 Z2590 49),Z6820,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3710,Z7735,(R Z349 u72 72)⟩,⟨(R Z1252 u72 72),(R (R Z5005 u12 12) u76 76),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2038,Z5773,Z2038,Z2038⟩,⟨Z2763,Z7116,Z2763,Z2763⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3881,(R Z7848 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1422,Z5217,Z1422,Z1422⟩,⟨(R u43 Z2216 43),(R Z6165 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2871,Z7259,Z2871,Z2871⟩⟩,⟨⟨Z1025,Z4344,Z1025,Z1025⟩,⟨(R u95 Z1618 95),(R Z5370 u124 124),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R u109 Z2360 109),Z6587,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3067,Z7474,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,Z7647,(R u65 Z127 65)⟩,⟨Z1178,(R (R Z4943 u12 12) u76 76),Z1178,Z1178⟩,⟨Z1885,(R Z5570 u126 126),Z1885,Z1885⟩,⟨Z2647,Z6846,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z437 65),Z3760,Z7763,(R u65 Z437 65)⟩,⟨(R u26 Z1310 26),(R (R Z5021 u12 12) u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u8 Z2059 8),(R Z5804 u124 124),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2795,Z7159,Z2795,Z2795⟩⟩,⟨⟨Z941,(R (R Z4081 u12 12) u76 76),Z941,Z941⟩,⟨Z1491,Z5257,Z1491,Z1491⟩,⟨(R u107 Z2238 107),Z6314,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2887,Z7405,Z2887,Z2887⟩⟩,⟨⟨Z1041,Z4568,Z1041,Z1041⟩,⟨(R u95 Z1656 95),(R Z5388 u126 126),(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨(R Z2484 u80 80),Z6690,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R u109 Z3150 109),Z7503,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3242,Z7569,(R u65 Z20 65)⟩,⟨Z1096,Z4628,Z1096,Z1096⟩,⟨Z1771,Z5473,Z1771,Z1771⟩,⟨(R u113 Z2520 113),Z6779,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3613,Z7676,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u8 Z1204 8),(R (R (R Z4964 u12 12) u76 76) u126 126),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1967 u6 6),Z5701,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u49 Z2687 49),(R Z6880 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3818,(R Z7790 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1333 26),(R (R Z5041 u12 12) u76 76),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2092,(R Z5855 u126 126),Z2092,Z2092⟩,⟨Z2827,Z7200,Z2827,Z2827⟩⟩,⟨⟨Z991,(R (R (R Z4112 u12 12) u76 76) u124 124),Z991,Z991⟩,⟨Z1528,(R Z5289 u124 124),Z1528,Z1528⟩,⟨(R u45 Z2311 45),Z6442,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2958,Z7430,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3315 u124 124),(R Z7596 u64 64),(R u1 Z39 1)⟩,⟨Z1128,(R Z4704 u126 126),Z1128,Z1128⟩,⟨Z1837,Z5533,Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z6801,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3672,Z7700,(R u8 Z309 8)⟩,⟨Z1229,(R (R Z4993 u12 12) u76 76),Z1229,Z1229⟩,⟨Z1996,Z5757,Z1996,Z1996⟩,⟨Z2742,Z7089,Z2742,Z2742⟩⟩,⟨⟨(R Z750 u31 31),Z3862,(R Z7832 u64 64),(R Z750 u31 31)⟩,⟨Z1394,Z5194,Z1394,Z1394⟩,⟨Z2178,Z5984,Z2178,Z2178⟩,⟨Z2852,Z7238,Z2852,Z2852⟩⟩,⟨⟨Z1007,Z4252,Z1007,Z1007⟩,⟨(R u95 Z1606 95),Z5309,(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨(R u109 Z2327 109),(R Z6492 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3011 43),Z7451,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R Z7626 u64 64),(R u1 Z90 1)⟩,⟨Z1152,(R (R Z4930 u12 12) u76 76),Z1152,Z1152⟩,⟨Z1870,(R Z5549 u126 126),Z1870,Z1870⟩,⟨(R u113 Z2604 113),Z6825,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3716,Z7739,(R u8 Z359 8)⟩,⟨(R u26 Z1261 26),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2047,Z5779,Z2047,Z2047⟩,⟨Z2773,Z7132,Z2773,Z2773⟩⟩,⟨⟨Z883,Z3885,Z883,Z883⟩,⟨Z1431,Z5221,Z1431,Z1431⟩,⟨(R u43 Z2225 43),Z6186,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2875,(R Z7264 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z1029,Z4494,Z1029,Z1029⟩,⟨(R u95 Z1622 95),Z5375,(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6598 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3076,Z7479,Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z141,Z3543,(R Z7651 u64 64),Z141⟩,⟨(R u95 Z1182 95),(R (R Z4947 u12 12) u76 76),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z1889,Z5580,Z1889,Z1889⟩,⟨Z2652,Z6851,Z2652,Z2652⟩⟩,⟨⟨Z459,Z3764,(R Z7767 u64 64),Z459⟩,⟨(R u26 Z1314 26),(R (R Z5025 u12 12) u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2063,(R Z5812 u126 126),Z2063,Z2063⟩,⟨Z2804,Z7163,Z2804,Z2804⟩⟩,⟨⟨Z960,(R (R Z4088 u12 12) u76 76),Z960,Z960⟩,⟨Z1497,Z5264,Z1497,Z1497⟩,⟨Z2242,Z6334,Z2242,Z2242⟩,⟨Z2891,Z7412,Z2891,Z2891⟩⟩,⟨⟨Z1064,(R Z4580 u124 124),Z1064,Z1064⟩,⟨Z1664,Z5393,Z1664,Z1664⟩,⟨(R u49 Z2495 49),(R Z6709 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3176,Z7522,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z3250 95),Z7574,(R u65 Z24 65)⟩,⟨Z1102,(R Z4644 u126 126),Z1102,Z1102⟩,⟨Z1778,(R Z5492 u126 126),Z1778,Z1778⟩,⟨(R u49 Z2524 49),Z6783,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3619,Z7680,(R u65 Z232 65)⟩,⟨Z1210,(R (R Z4969 u12 12) u76 76),Z1210,Z1210⟩,⟨(R u70 Z1973 70),Z5724,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u49 Z2700 49),(R Z7052 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u109 Z657 109),Z3826,Z7794,(R u109 Z657 109)⟩,⟨Z1369,(R (R (R Z5045 u12 12) u76 76) u126 126),Z1369,Z1369⟩,⟨(R Z2100 u72 72),Z5859,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2835,Z7217,Z2835,Z2835⟩⟩,⟨⟨Z995,(R (R (R Z4116 u12 12) u76 76) u126 126),Z995,Z995⟩,⟨(R u26 Z1537 26),(R Z5296 u126 126),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2315 109),Z6460,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u26 Z2965 26),Z7434,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3321,Z7601,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1133 70),Z4720,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1849,Z5537,Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z6809,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z341,Z3680,(R Z7704 u64 64),Z341⟩,⟨Z1236,(R (R Z4997 u12 12) u76 76),Z1236,Z1236⟩,⟨Z2020,Z5763,Z2020,Z2020⟩,⟨Z2750,Z7101,Z2750,Z2750⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3873,Z7837,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u95 Z1403 95),Z5204,(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨Z2201,Z6012,Z2201,Z2201⟩,⟨(R Z2861 u64 64),Z7246,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z1017,Z4280,Z1017,Z1017⟩,⟨(R u95 Z1610 95),Z5331,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u45 Z2331 45),Z6564,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3037 107),Z7456,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R Z7632 u64 64),(R u1 Z102 1)⟩,⟨Z1160,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1160,Z1160⟩,⟨Z1876,Z5553,Z1876,Z1876⟩,⟨(R u113 Z2616 113),Z6833,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3722,Z7754,(R u8 Z363 8)⟩,⟨Z1299,(R (R Z5013 u12 12) u76 76),Z1299,Z1299⟩,⟨Z2051,(R Z5787 u124 124),Z2051,Z2051⟩,⟨(R Z2782 u126 126),Z7139,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z922,(R (R Z4058 u12 12) u76 76),Z922,Z922⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R Z5233 u126 126),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2229 107),Z6228,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2879,(R Z7286 u64 64),Z2879,Z2879⟩⟩,⟨⟨Z1033,Z4532,Z1033,Z1033⟩,⟨Z1636,(R Z5379 u124 124),Z1636,Z1636⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6650 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3108 45),(R Z7485 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3566,Z7656,(R Z165 u12 12)⟩,⟨Z1186,(R (R Z4951 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u109 Z1918 109),Z5655,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2664,(R Z6855 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z503 78),Z3773,Z7778,(R u78 Z503 78)⟩,⟨(R u26 Z1318 26),(R (R Z5029 u12 12) u76 76),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u8 Z2067 8),Z5818,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2810,Z7167,Z2810,Z2810⟩⟩,⟨⟨Z970,(R (R Z4100 u12 12) u76 76),Z970,Z970⟩,⟨(R u95 Z1505 95),Z5269,(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u43 Z2247 43),(R Z6348 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2916,Z7417,Z2916,Z2916⟩⟩,⟨⟨Z1070,Z4587,Z1070,Z1070⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5408,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),Z6737,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3182 u64 64),Z7533,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3298,Z7578,(R u65 Z28 65)⟩,⟨Z1110,Z4680,Z1110,Z1110⟩,⟨Z1782,(R Z5503 u124 124),Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z6788,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3635,(R Z7684 u64 64),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u8 Z1215 8),(R (R Z4973 u12 12) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1981,(R Z5745 u126 126),Z1981,Z1981⟩,⟨(R u113 Z2714 113),Z7073,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 Z664 109),Z3830,Z7821,(R u109 Z664 109)⟩,⟨(R Z1385 u31 31),(R (R (R Z5049 u12 12) u76 76) u126 126),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5867 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2839,(R Z7226 u64 64),Z2839,Z2839⟩⟩,⟨⟨Z999,Z4196,Z999,Z999⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5300 u124 124),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2319 109),Z6474,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7441,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3337,Z7612,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1138 70),(R (R Z4921 u12 12) u76 76),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1856,Z5541,Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z6814,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z345,Z3686,Z7728,Z345⟩,⟨Z1245,(R (R Z5001 u12 12) u76 76),Z1245,Z1245⟩,⟨Z2026,Z5769,Z2026,Z2026⟩,⟨Z2756,Z7108,Z2756,Z2756⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3877,Z7843,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1414 26),Z5213,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2206,(R Z6028 u64 64),Z2206,Z2206⟩,⟨Z2867,Z7253,Z2867,Z2867⟩⟩,⟨⟨Z1021,(R Z4308 u126 126),Z1021,Z1021⟩,⟨(R u95 Z1614 95),(R Z5338 u126 126),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u45 Z2337 45),Z6582,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3045 107),(R Z7460 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3505,Z7641,(R u65 Z117 65)⟩,⟨(R Z1173 u31 31),(R (R Z4938 u12 12) u76 76),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1881,Z5560,Z1881,Z1881⟩,⟨Z2633,Z6841,Z2633,Z2633⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3739,Z7759,(R u16 (R u8 Z373 8) 16)⟩,⟨(R Z1305 u90 90),(R (R Z5017 u12 12) u76 76),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2055,(R Z5793 u124 124),Z2055,Z2055⟩,⟨(R Z2786 u126 126),Z7143,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z932,(R (R Z4068 u12 12) u76 76),Z932,Z932⟩,⟨Z1471,Z5250,Z1471,Z1471⟩,⟨(R u107 Z2234 107),Z6300,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2883,Z7398,Z2883,Z2883⟩⟩,⟨⟨Z1037,(R Z4546 u126 126),Z1037,Z1037⟩,⟨(R (R Z1647 u31 31) u64 64),Z5383,(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R Z2456 u64 64),Z6674,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3121 45),Z7492,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3575,Z7667,(R (R Z189 u72 72) u76 76)⟩,⟨Z1190,(R (R Z4956 u12 12) u76 76),Z1190,Z1190⟩,⟨(R u109 Z1931 109),Z5667,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2675 u124 124),(R Z6868 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),Z3795,Z7782,(R u107 Z551 107)⟩,⟨(R u26 Z1322 26),(R (R (R Z5033 u12 12) u76 76) u124 124),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2077,(R Z5830 u126 126),Z2077,Z2077⟩,⟨Z2815,(R Z7172 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z981,(R (R Z4104 u12 12) u76 76),Z981,Z981⟩,⟨Z1510,Z5273,Z1510,Z1510⟩,⟨(R u107 Z2270 107),Z6406,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2930 113),Z7421,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z1082,Z4600,Z1082,Z1082⟩,⟨Z1731,Z5430,Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z6743,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3232 u64 64),(R Z7538 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3238,(R Z7566 u64 64),(R u1 Z11 1)⟩,⟨Z1093,Z4620,Z1093,Z1093⟩,⟨Z1756,Z5460,Z1756,Z1756⟩,⟨(R u113 Z2517 113),Z6758,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3593,Z7673,(R u1 Z207 1)⟩,⟨Z1197,(R (R Z4961 u12 12) u76 76),Z1197,Z1197⟩,⟨Z1964,(R Z5696 u126 126),Z1964,Z1964⟩,⟨(R Z2680 u124 124),(R Z6873 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),Z3813,Z7787,(R Z559 u76 76)⟩,⟨(R u26 Z1327 26),(R (R Z5038 u12 12) u76 76),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2086,(R Z5845 u126 126),Z2086,Z2086⟩,⟨Z2821,Z7193,Z2821,Z2821⟩⟩,⟨⟨Z988,(R (R (R Z4109 u12 12) u76 76) u124 124),Z988,Z988⟩,⟨Z1523,(R Z5282 u124 124),Z1523,Z1523⟩,⟨(R u45 Z2301 45),Z6426,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2947,Z7427,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3312 u124 124) u126 126),Z7588,(R u65 Z34 65)⟩,⟨(R u70 Z1124 70),(R Z4698 u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u107 Z1827 107),Z5521,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z6796,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3654,Z7694,(R (R u70 Z296 70) u72 72)⟩,⟨(R u8 Z1221 8),(R (R Z4978 u12 12) u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u70 Z1988 70),Z5754,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2726 113),Z7080,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3859,Z7828,(R u78 (R u70 Z717 70) 78)⟩,⟨(R u95 Z1391 95),(R (R (R (R Z5054 u12 12) u76 76) u124 124) u126 126),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨Z2175,Z5972,Z2175,Z2175⟩,⟨Z2846,Z7234,Z2846,Z2846⟩⟩,⟨⟨Z1004,(R Z4244 u124 124),Z1004,Z1004⟩,⟨(R u95 Z1603 95),Z5306,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u109 Z2324 109),Z6486,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3005 43),Z7448,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,Z7619,(R u65 Z71 65)⟩,⟨Z1148,(R (R Z4927 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1864,Z5546,Z1864,Z1864⟩,⟨(R u49 Z2591 49),Z6822,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z350 u72 72),Z3712,Z7736,(R Z350 u72 72)⟩,⟨(R Z1253 u72 72),(R (R Z5006 u12 12) u76 76),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2043,Z5774,Z2043,Z2043⟩,⟨Z2764,(R Z7117 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3882,(R Z7850 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u26 Z1424 26),Z5218,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2222 43),(R Z6166 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2872,Z7261,Z2872,Z2872⟩⟩,⟨⟨Z1026,Z4356,Z1026,Z1026⟩,⟨(R u95 Z1619 95),Z5372,(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6588,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3073 u64 64),Z7475,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,Z7648,(R u65 Z128 65)⟩,⟨(R u95 Z1179 95),(R (R Z4944 u12 12) u76 76),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z1886,Z5571,Z1886,Z1886⟩,⟨Z2648,(R Z6847 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z440 65),Z3761,Z7764,(R u65 Z440 65)⟩,⟨(R u26 Z1311 26),(R (R Z5022 u12 12) u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2060,(R Z5805 u126 126),Z2060,Z2060⟩,⟨Z2796,Z7160,Z2796,Z2796⟩⟩,⟨⟨Z957,(R (R Z4082 u12 12) u76 76),Z957,Z957⟩,⟨(R u95 Z1493 95),Z5258,(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u107 Z2239 107),Z6316,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2888,Z7406,Z2888,Z2888⟩⟩,⟨⟨Z1042,Z4570,Z1042,Z1042⟩,⟨(R u95 Z1658 95),Z5389,(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨(R Z2485 u80 80),Z6694,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R u109 Z3151 109),Z7507,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u95 Z3244 95),Z7571,(R u65 Z21 65)⟩,⟨Z1097,Z4632,Z1097,Z1097⟩,⟨Z1772,Z5483,Z1772,Z1772⟩,⟨(R u113 Z2521 113),Z6780,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3614,(R Z7677 u64 64),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u8 Z1207 8),(R (R Z4965 u12 12) u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z1968 u6 6),(R (R Z5705 u124 124) u126 126),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u49 Z2688 49),(R Z6882 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3820,Z7791,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1360,(R (R Z5042 u12 12) u76 76),Z1360,Z1360⟩,⟨(R Z2097 u72 72),Z5856,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2830,(R Z7201 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z992,(R (R (R Z4113 u12 12) u76 76) u126 126),Z992,Z992⟩,⟨(R u26 Z1530 26),Z5291,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2312 45),Z6444,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u26 Z2959 26),Z7431,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3316 u124 124) u126 126),Z7598,(R u1 Z43 1)⟩,⟨(R u70 Z1129 70),Z4706,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1840,Z5534,Z1840,Z1840⟩,⟨(R u113 Z2553 113),(R Z6805 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3674,Z7701,(R u8 Z310 8)⟩,⟨Z1231,(R (R Z4994 u12 12) u76 76),Z1231,Z1231⟩,⟨Z2006,(R Z5758 u124 124),Z2006,Z2006⟩,⟨Z2746,Z7090,Z2746,Z2746⟩⟩,⟨⟨(R u95 Z764 95),Z3863,Z7833,(R u95 Z764 95)⟩,⟨Z1395,Z5199,Z1395,Z1395⟩,⟨Z2180,Z5994,Z2180,Z2180⟩,⟨Z2853,Z7239,Z2853,Z2853⟩⟩,⟨⟨Z1008,Z4273,Z1008,Z1008⟩,⟨(R u95 Z1607 95),(R (R Z5310 u124 124) u126 126),(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨(R u109 Z2328 109),Z6522,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u43 Z3015 43),(R Z7452 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,Z7627,(R u1 Z91 1)⟩,⟨Z1154,(R (R Z4931 u12 12) u76 76),Z1154,Z1154⟩,⟨Z1873,Z5550,Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z6827,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3718,(R Z7740 u64 64),(R u8 Z360 8)⟩,⟨Z1292,(R (R (R Z5010 u12 12) u76 76) u126 126),Z1292,Z1292⟩,⟨Z2048,(R Z5780 u124 124),Z2048,Z2048⟩,⟨Z2776,Z7135,Z2776,Z2776⟩⟩,⟨⟨(R u26 Z894 26),Z3886,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1444,Z5225,Z1444,Z1444⟩,⟨(R u107 Z2226 107),Z6188,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2876,(R Z7277 u64 64),Z2876,Z2876⟩⟩,⟨⟨Z1030,Z4514,Z1030,Z1030⟩,⟨(R u95 Z1623 95),Z5376,(R u95 Z1623 95),(R u95 Z1623 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6599 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3077 u64 64),(R Z7482 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3545,Z7653,(R u8 Z148 8)⟩,⟨(R u95 Z1183 95),(R (R Z4948 u12 12) u76 76),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z1890,(R Z5582 u126 126),Z1890,Z1890⟩,⟨Z2653,Z6852,Z2653,Z2653⟩⟩,⟨⟨(R u26 Z469 26),Z3765,(R Z7768 u64 64),(R u26 Z469 26)⟩,⟨(R u26 Z1315 26),(R (R (R Z5026 u12 12) u76 76) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2064 8),(R (R Z5814 u124 124) u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2807,Z7164,Z2807,Z2807⟩⟩,⟨⟨Z967,(R (R Z4090 u12 12) u76 76),Z967,Z967⟩,⟨Z1499,(R Z5265 u124 124),Z1499,Z1499⟩,⟨(R u43 Z2243 43),Z6336,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2892,Z7413,Z2892,Z2892⟩⟩,⟨⟨Z1065,(R Z4582 u126 126),Z1065,Z1065⟩,⟨Z1666,Z5396,Z1666,Z1666⟩,⟨(R u49 Z2505 49),(R Z6710 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3179 u64 64),Z7526,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z3252 95),Z7575,(R u65 Z25 65)⟩,⟨Z1104,Z4648,Z1104,Z1104⟩,⟨Z1779,Z5495,Z1779,Z1779⟩,⟨(R u49 Z2525 49),Z6784,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,(R Z7681 u64 64),(R u65 Z233 65)⟩,⟨(R u8 Z1211 8),(R (R Z4970 u12 12) u76 76),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u70 Z1976 70),(R Z5736 u126 126),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2708 113),Z7069,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3827,(R Z7795 u64 64),(R u109 Z659 109)⟩,⟨Z1374,(R (R Z5046 u12 12) u76 76),Z1374,Z1374⟩,⟨(R Z2101 u72 72),(R (R Z5860 u124 124) u126 126),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2836,Z7218,Z2836,Z2836⟩⟩,⟨⟨Z996,(R (R Z4118 u12 12) u76 76),Z996,Z996⟩,⟨(R u78 Z1548 78),Z5297,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2316 109),Z6466,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7435,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3322,Z7602,(R u65 Z63 65)⟩,⟨Z1134,(R (R Z4724 u124 124) u126 126),Z1134,Z1134⟩,⟨Z1850,Z5538,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6811,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z342,Z3682,Z7721,Z342⟩,⟨Z1238,(R (R Z4998 u12 12) u76 76),Z1238,Z1238⟩,⟨Z2021,Z5764,Z2021,Z2021⟩,⟨Z2751,Z7102,Z2751,Z2751⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3874,(R Z7839 u64 64),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u95 Z1404 95),(R Z5205 u124 124),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨Z2202,Z6014,Z2202,Z2202⟩,⟨(R Z2864 u64 64),(R Z7247 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z1018,Z4284,Z1018,Z1018⟩,⟨(R u95 Z1611 95),Z5332,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u45 Z2332 45),Z6574,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3041 107),Z7457,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,Z7633,(R u1 Z104 1)⟩,⟨Z1161,(R (R (R Z4935 u12 12) u76 76) u126 126),Z1161,Z1161⟩,⟨Z1877,Z5555,Z1877,Z1877⟩,⟨(R u113 Z2617 113),Z6837,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3733,Z7755,(R u16 (R u8 Z370 8) 16)⟩,⟨(R Z1301 u90 90),(R (R Z5014 u12 12) u76 76),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2052,Z5789,Z2052,Z2052⟩,⟨Z2783,Z7140,Z2783,Z2783⟩⟩,⟨⟨Z925,(R (R Z4061 u12 12) u76 76),Z925,Z925⟩,⟨(R (R Z1464 u76 76) u124 124),Z5234,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u107 Z2230 107),(R Z6230 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2880,Z7288,Z2880,Z2880⟩⟩,⟨⟨Z1034,Z4534,Z1034,Z1034⟩,⟨(R u16 Z1637 16),(R Z5380 u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6652 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3111 45),(R Z7487 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨Z177,Z3570,Z7657,Z177⟩,⟨Z1187,(R (R Z4952 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u109 Z1924 109),Z5657,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2667,Z6863,Z2667,Z2667⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3774,Z7779,(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1319 26),(R (R Z5030 u12 12) u76 76),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u8 Z2068 8),Z5819,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2811,Z7168,Z2811,Z2811⟩⟩,⟨⟨Z972,(R (R Z4101 u12 12) u76 76),Z972,Z972⟩,⟨(R u95 Z1506 95),Z5270,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u43 Z2248 43),Z6350,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2921 113),Z7418,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1072,Z4588,Z1072,Z1072⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5413 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z6739,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3183,Z7534,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3299,Z7579,(R u65 Z29 65)⟩,⟨Z1113,(R Z4684 u124 124),Z1113,Z1113⟩,⟨(R u43 Z1789 43),Z5505,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),Z6789,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3639,(R Z7686 u64 64),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1216,(R (R Z4974 u12 12) u76 76),Z1216,Z1216⟩,⟨(R u70 Z1982 70),Z5746,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2718 113),Z7076,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3831,(R Z7822 u64 64),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u95 Z1387 95),(R (R Z5050 u12 12) u76 76),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5868 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,Z7227,Z2840,Z2840⟩⟩,⟨⟨Z1000,Z4220,Z1000,Z1000⟩,⟨(R u95 Z1599 95),(R Z5301 u126 126),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u109 Z2320 109),Z6476,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7442,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3351,Z7613,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1139,(R (R Z4922 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1857,Z5542,Z1857,Z1857⟩,⟨(R u49 Z2577 49),(R Z6817 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z346,Z3688,(R Z7729 u64 64),Z346⟩,⟨(R Z1248 u72 72),(R (R Z5002 u12 12) u76 76),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2029,Z5770,Z2029,Z2029⟩,⟨Z2757,Z7109,Z2757,Z2757⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3878,Z7844,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1417 26),Z5214,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2212 43),Z6146,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2868,Z7255,Z2868,Z2868⟩⟩,⟨⟨Z1022,Z4310,Z1022,Z1022⟩,⟨(R u95 Z1615 95),Z5362,(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u109 Z2356 109),Z6584,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3047 u124 124),Z7468,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,(R Z7642 u64 64),(R u65 Z118 65)⟩,⟨Z1175,(R (R Z4940 u12 12) u76 76),Z1175,Z1175⟩,⟨Z1882,Z5561,Z1882,Z1882⟩,⟨Z2639,Z6842,Z2639,Z2639⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3756,Z7760,(R u8 (R Z376 u6 6) 8)⟩,⟨Z1306,(R (R (R Z5018 u12 12) u76 76) u124 124),Z1306,Z1306⟩,⟨(R u8 Z2056 8),(R Z5794 u126 126),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2787,(R Z7144 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4074 u12 12) u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1487 u31 31),Z5253,(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u107 Z2235 107),Z6302,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2884,Z7399,Z2884,Z2884⟩⟩,⟨⟨Z1038,Z4556,Z1038,Z1038⟩,⟨(R u95 Z1652 95),Z5385,(R u95 Z1652 95),(R u95 Z1652 95)⟩,⟨Z2478,Z6678,Z2478,Z2478⟩,⟨(R u109 Z3143 109),Z7497,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3578,Z7668,(R Z190 u72 72)⟩,⟨(R u95 Z1191 95),(R (R Z4957 u12 12) u76 76),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z1939,Z5679,Z1939,Z1939⟩,⟨(R Z2676 u124 124),Z6869,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u107 Z554 107),Z3799,Z7783,(R u107 Z554 107)⟩,⟨(R u26 Z1323 26),(R (R (R Z5034 u12 12) u76 76) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2078,Z5831,Z2078,Z2078⟩,⟨Z2816,Z7189,Z2816,Z2816⟩⟩,⟨⟨Z983,(R (R Z4105 u12 12) u76 76),Z983,Z983⟩,⟨Z1517,(R Z5274 u124 124),Z1517,Z1517⟩,⟨(R u107 Z2273 107),Z6410,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u113 Z2934 113),(R Z7422 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1083,Z4604,Z1083,Z1083⟩,⟨Z1742,Z5443,Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z6745,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7551 u64 64),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38482 ok38482)
