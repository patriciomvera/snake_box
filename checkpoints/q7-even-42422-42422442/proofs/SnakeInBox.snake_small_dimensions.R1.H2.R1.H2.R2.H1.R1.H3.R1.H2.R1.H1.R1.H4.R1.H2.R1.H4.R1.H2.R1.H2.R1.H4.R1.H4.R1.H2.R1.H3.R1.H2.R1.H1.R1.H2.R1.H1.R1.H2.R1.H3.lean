import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s37168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 1044926379994841126) (lf 57349)) (node (lf 303139) (lf 9150359758868735950864) (lf 303139) (lf 303139)) (node (lf 140200551833759) (lf 9371954882630858309662) (lf 140200551833759) (lf 140200551833759)) (node (lf 1597603) (lf 1826976) (lf 1597603) (lf 1597603))) (node (node (lf 84122371432581) (lf 3342703) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 86871619387416) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 9150485875051465343020) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 107761266884616) (lf 16040943819) (lf 16040943819))) (node (node (lf 927828394321764486) (lf 819744752982736926) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 64325524299827) (lf 139648178307096) (lf 64325524299827) (lf 64325524299827)) (node (lf 1990867) (lf 109963242962996) (lf 1990867) (lf 1990867)) (node (lf 16712130803) (lf 855771899660582926) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330573011789929414664) (lf 1008919577168183374) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524279119913) (lf 1117009263874179100) (lf 66524279119913) (lf 66524279119913)) (node (lf 679963) (lf 8265096218100487585864) (lf 679963) (lf 679963)) (node (lf 3293455) (lf 1044925284241702948) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3408201) (lf 103366038880306) (lf 1597587)) (node (lf 125905692598437) (lf 7084369458605781860368) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 9371756729744811786280) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 14966734898) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 8264916047727113371672) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480325) (lf 918833285130780718) (lf 15906480325) (lf 15906480325)) (node (lf 1957999) (lf 6936642381429482881036) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 1144021519011135528) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995749) (lf 819747494782369820) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002017000365523092) (lf 7379562420672666271798) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643491687329514818043960) (lf 765699907515662356) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 972865490711134344) (lf 1144050655733727352) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12684976283) (lf 774706000413687838) (lf 12684976283) (lf 12684976283)) (node (lf 2056395) (lf 9150593980134220103758) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 15973220462) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 130854501072956) (lf 10000375941)) (node (lf 127005875314855) (lf 109960827043856) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377182341) (lf 7822320299542938452008) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 1062972119552196658) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 734173610880778264) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026049810471) (lf 98966247473176) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040714443) (lf 1144019866924613678) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 9002749775282748817420) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840614172431630340) (lf 1144021519816441908) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 109955994992668) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 9371873831031705026614) (lf 2023647) (lf 2023647)) (node (lf 2089087) (lf 8781388850795878055956) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663780156267462668) (lf 900799095143366672) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738221977645) (lf 7600869293167915466782) (lf 35738221977645) (lf 35738221977645)) (node (lf 794719) (lf 630578720192692232) (lf 794719) (lf 794719)) (node (lf 3162407) (lf 93469494558756) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 1098976173398360114) (lf 11208351879)) (node (lf 57728185999397) (lf 774702701744455704) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101460469257547055112) (lf 9372062974519473537064) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136904835899561) (lf 747685508200841224) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43431850270731) (lf 100066497314844) (lf 43431850270731) (lf 43431850270731)) (node (lf 92487031301390908245950482) (lf 7822320290746845429784) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101173961) (lf 17046683694) (lf 15101173961) (lf 15101173961)) (node (lf 136905641320661) (lf 846753699786588172) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080579607) (lf 12886237248) (lf 2080579607) (lf 2080579607)) (node (lf 1107989974220062870) (lf 12214255644) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901657) (lf 112163071557696) (lf 8120901657) (lf 8120901657)) (node (lf 3162371) (lf 8707664924895688933396) (lf 3162371) (lf 3162371))) (node (node (lf 88521357598865) (lf 9371657637358869921808) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738356146207) (lf 8265006123018195828766) (lf 35738356146207) (lf 35738356146207)) (node (lf 942183) (lf 1004392886386851854) (lf 942183) (lf 942183)) (node (lf 3227955) (lf 1044925280483213348) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 97867943788586) (lf 1138821)) (node (lf 1351843) (lf 864770297587679248) (lf 1351843) (lf 1351843)) (node (lf 4362592317) (lf 819747494782418984) (lf 4362592317) (lf 4362592317)) (node (lf 7047258181) (lf 116011094507580) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261243017) (lf 3228021) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 7084306412609045069848) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 9371864818334892130348) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 846751500763332616) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1224988445433233416) (lf 918841536971112478) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33538930286629) (lf 819741997224149020) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632900) (lf 9371864822732938641460) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 91268994875406) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560971784) (lf 14228676692) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524816023577) (lf 1144037459110920220) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608356753915930) (lf 136352864600136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3457297) (lf 91270202982438) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 134152364916786) (lf 1409359877)) (node (lf 125906229502117) (lf 9150404794865009737744) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 8264961092519480180776) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 14966816828) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 107212047613968) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 810731499300438040) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906480269) (lf 12080021550) (lf 15906480269) (lf 15906480269)) (node (lf 13503516619794991923246) (lf 9002677717688710758412) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3422724115) (lf 107214597963822) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 11274616860) (lf 134702322573477) (lf 134702322573477)) (node (lf 680007) (lf 8265006136212335362102) (lf 680007) (lf 680007)) (node (lf 136905708437736) (lf 846764700808478740) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1946378259) (lf 6198790635077291409424) (lf 1946378259) (lf 1946378259)) (node (lf 16845889715) (lf 9150359766565317345310) (lf 16845889715) (lf 16845889715)) (node (lf 1810525) (lf 9372062995410194464846) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 103364830920760) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 129755123646526) (lf 13221666949)) (node (lf 1035927981128999074) (lf 112159850332176) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412670170696942895236) (lf 9150503887250951602216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 720652915320127496) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835723) (lf 864780748853870616) (lf 112711552835723) (lf 112711552835723)) (node (lf 61027123585063) (lf 7527091320773662916632) (lf 61027123585063) (lf 61027123585063)) (node (lf 113813078204559) (lf 1008918473160097838) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 7010528436916257636364) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136283283) (lf 954863187500105782) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 136347495284764) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023575) (lf 123157516910646) (lf 2023575) (lf 2023575)) (node (lf 115457101795695841518534718) (lf 97866467393556) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399830) (lf 1116971880478375952) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11658630518499183001628) (lf 7379517371482252951582) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1843423) (lf 1004380791624548364) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 103365099356196) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1044938474622779448) (lf 1122313)) (node (lf 128104447402149) (lf 954846689523630104) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012103) (lf 11543101484) (lf 15638012103) (lf 15638012103)) (node (lf 136904835670185) (lf 738665109437841416) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 43433863553039) (lf 112163272884252) (lf 43433863553039) (lf 43433863553039)) (node (lf 12148170899) (lf 9150503878454858579992) (lf 12148170899) (lf 12148170899)) (node (lf 15101173905) (lf 8264961099116549947444) (lf 15101173905) (lf 15101173905)) (node (lf 136905641205941) (lf 1098955282677432332) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671562903) (lf 918844288233209928) (lf 10671562903) (lf 10671562903)) (node (lf 31339772813337) (lf 954868679756480540) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368537) (lf 113262583201856) (lf 14564368537) (lf 14564368537)) (node (lf 3285391) (lf 882786895388934164) (lf 3285391) (lf 3285391))) (node (node (lf 123705863954577) (lf 7527028265980833103888) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216672815) (lf 109961766567966) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990885) (lf 1004406080526581774) (lf 1990885) (lf 1990885)) (node (lf 3506485) (lf 8707718976887310499876) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 107763548586026) (lf 1138823)) (node (lf 1351717) (lf 9664053264) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 1116985074618056744) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315693605) (lf 122606552809508) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793297612932) (lf 3424633) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124898317) (lf 7822176175558769311768) (lf 33538124898317) (lf 33538124898317)) (node (lf 12249124504285601153092) (lf 8265096202707324796972) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429720636300764741676) (lf 720654015100207116) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 79724190736521) (lf 13087522846) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 927828389891653660) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 9371873829932193398836) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781943) (lf 9529917454) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954912905) (lf 15033172003) (lf 88520954912905) (lf 88520954912905)) (node (lf 94300641436780481642561560) (lf 6641584558137745408030) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2056413) (lf 9371873843126332932172) (lf 2056413) (lf 2056413)) (node (lf 3293461) (lf 11409817642) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3408207) (lf 15570108472) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 7527136352371890192400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412128261) (lf 7379562412976084877352) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 15571083368) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 878307490117713936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 10200924184) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 1116992771199516718) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 87970325921804) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 116559171977262) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 918828887084204060) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777875) (lf 109963377180726) (lf 1777875) (lf 1777875)) (node (lf 136905574121688) (lf 1062937482922655764) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1302683) (lf 7822104113566684741648) (lf 1302683) (lf 1302683)) (node (lf 16845791403) (lf 864777994169073694) (lf 16845791403) (lf 16845791403)) (node (lf 6241820749) (lf 9371954912317672259668) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 1044938478381236284) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 129755526299716) (lf 1006706695)) (node (lf 1384489) (lf 9371873810140984098832) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 113260972589096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 7010393326728413020168) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112711552835717) (lf 954852741401444376) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142328850567594852390) (lf 9150404799263056248856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13893214409) (lf 1117005965339246638) (lf 13893214409) (lf 13893214409)) (node (lf 9224480056519836713138) (lf 104463000387596) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283269) (lf 12215148598) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407757334) (lf 864790088797028380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 7527172407557188288576) (lf 5973385289) (lf 5973385289)) (node (lf 1148555359906676926) (lf 107762072190996) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 105014166282395) (lf 6346391609265000529936) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953559213) (lf 8264961087021922041886) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 14966423564) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 129753378816036) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40134926082057) (lf 3309929) (lf 8781505966376422457404) (lf 40134926082057)) (node (lf 127554691580068) (lf 6346391613663047041048) (lf 127554691580068) (lf 127554691580068)) (node (lf 13490495625) (lf 98967589650476) (lf 13490495625) (lf 13490495625)) (node (lf 7315742763) (lf 747672308692598792) (lf 7315742763) (lf 7315742763))) (node (node (lf 87420906365063) (lf 286748) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 113259898847256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1646737) (lf 7379562419573154644020) (lf 1646737) (lf 1646737)) (node (lf 1117027414004498612) (lf 8707718963693170966540) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12282159251) (lf 13423370312) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 918844280247222300) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885001) (lf 123158187999296) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 1098959680723943444) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454617) (lf 92368640737296) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575583) (lf 9371864810638310735902) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 122606285127700) (lf 1990887) (lf 1990887)) (node (lf 3473719) (lf 103365233573926) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 7010609518202224869418) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 8264952072126085890064) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624304800) (lf 7600869298665473605672) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906709733) (lf 14966636582) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723173) (lf 9371702677753190219800) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980237) (lf 123156845821996) (lf 13758980237) (lf 13758980237)) (node (lf 15906676909) (lf 720657313635139596) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956873) (lf 1008898686447255592) (lf 9731956873) (lf 9731956873)) (node (lf 64325524299797) (lf 10603446300) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406084) (lf 123157382692916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121131065) (lf 855761998687174670) (lf 8121131065) (lf 8121131065))) (node (node (lf 720660063086346376) (lf 1144037461594194016) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16845889725) (lf 7527028273677414498334) (lf 16845889725) (lf 16845889725)) (node (lf 1826971) (lf 136353133035596) (lf 1826971) (lf 1826971)) (node (lf 3473689) (lf 12751994942) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 104466221613116) (lf 9463472261)) (node (lf 56628540203047) (lf 9371810759746200797200) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747322053) (lf 9150449844055423057960) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 16376291444) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 10939924496) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 7527082313574408159256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322848423038629232654) (lf 954868679756480558) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1958125) (lf 90169349013516) (lf 1958125) (lf 1958125))) (node (node (lf 29139004497941) (lf 1597486) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319574676) (lf 11543085084) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777815) (lf 9371864823832450269238) (lf 1777815) (lf 1777815)) (node (lf 17114816747) (lf 738671706507608084) (lf 17114816747) (lf 17114816747))) (node (node (lf 10478020865789331144716) (lf 756683904920027152) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1126004373065121946) (lf 10603577374) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 15101305037) (lf 9372063005305799114848) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 91270471270436) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 134156257230956) (lf 9597689991)) (node (lf 31338833174537) (lf 9371954874934276915216) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 9150593959243499175976) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 639585917635510280) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891648401546) (lf 13087473688) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466419) (lf 7600923333064909127704) (lf 1466419) (lf 1466419)) (node (lf 1695945) (lf 1117015860944044078) (lf 1695945) (lf 1695945)) (node (lf 13724918087124272316468) (lf 130851279847436) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 7822230218758660702340) (lf 918841539252813888) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855784546461073558) (lf 864791188308672540) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120967257) (lf 9150485886046581620800) (lf 8120967257) (lf 8120967257)) (node (lf 8523817025) (lf 134150351650836) (lf 8523817025) (lf 8523817025))) (node (node (lf 8191210140627843104918) (lf 7526983229984559317008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 7379562407478526738462) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 1062972117002059788) (lf 15101272225) (lf 15101272225)) (node (lf 3457327) (lf 6936777502612443775012) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869320014209028) (lf 3244397) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 7379409281792660979736) (lf 1400875) (lf 1400875)) (node (lf 15638012041) (lf 100067101294636) (lf 15638012041) (lf 15638012041)) (node (lf 16846266603) (lf 97865662087176) (lf 16846266603) (lf 16846266603))) (node (node (lf 711647915559436422) (lf 139651063988252) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638579221) (lf 123155503644696) (lf 31339638579221) (lf 31339638579221)) (node (lf 942163) (lf 9150449850652492824628) (lf 942163) (lf 942163)) (node (lf 2023543) (lf 10738581518) (lf 2023543) (lf 2023543))) (node (node (lf 6715326495144419672198) (lf 1144026463994478627) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542185) (lf 1117004865827602460) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 112163608428616) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 11007164452) (lf 3211529) (lf 3211529))) (node (node (lf 1008911880453079192) (lf 7379472327789397770256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 140200686117023) (lf 9371873817837565493278) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925315) (lf 1099000914557960212) (lf 1925315) (lf 1925315)) (node (lf 3195197) (lf 130853024677926) (lf 3195197) (lf 3195197)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 7010609516003201613862) (lf 90119)) (node (lf 319523) (lf 94567664025616) (lf 319523) (lf 319523)) (node (lf 1144019871287656606) (lf 136350046027806) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8929278100447367282850) (lf 122607493185586) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001325701) (lf 3482023) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772000427) (lf 9371657641756916432920) (lf 15772000427) (lf 15772000427)) (node (lf 15772278987) (lf 109962706092076) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 127552476479496) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394254614662) (lf 878301993499017246) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 29140480991253) (lf 756691601501437980) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 7822338320538517733428) (lf 1728659) (lf 1728659)) (node (lf 17114800375) (lf 882793497424855054) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573028832560988180) (lf 13826023502) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524279119897) (lf 14227767324) (lf 66524279119897) (lf 66524279119897)) (node (lf 1007691) (lf 116561655005256) (lf 1007691) (lf 1007691)) (node (lf 3375377) (lf 1098968479770247204) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 107764085456946) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 7379517363785671557136) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 7084369471799921393704) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1728568) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3211649) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 9150359763266782461976) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758931085) (lf 927840484519739438) (lf 13758931085) (lf 13758931085)) (node (lf 69826438324303) (lf 7010429357724455305228) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805715081) (lf 11544059948) (lf 10805715081) (lf 10805715081)) (node (lf 103915996995733) (lf 864783491727163420) (lf 103915996995733) (lf 103915996995733)) (node (lf 729159) (lf 7527136373262611120182) (lf 729159) (lf 729159)) (node (lf 136905775554793) (lf 10738630676) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972865490711117960) (lf 17046986878) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 16845873323) (lf 6715389548831227346974) (lf 16845873323) (lf 16845873323)) (node (lf 1663131) (lf 123159127523406) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 16375873652) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 134153036005436) (lf 11074117765)) (node (lf 127004935774343) (lf 9371846788543219826704) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172896167502018) (lf 8265042157312772997160) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 127557509644344) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 878294296514854936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637770743823) (lf 9371756720948718764056) (lf 34637770743823) (lf 34637770743823)) (node (lf 16040714439) (lf 927851479636181038) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 91268860657676) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840616371454885892) (lf 878307492667850806) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638441930803) (lf 112155286683676) (lf 34638441930803) (lf 34638441930803)) (node (lf 1826967) (lf 116560447045686) (lf 1826967) (lf 1826967)) (node (lf 8523833455) (lf 9002749779680795328532) (lf 8523833455) (lf 8523833455))) (node (node (lf 10478164998020038557708) (lf 918813493921284112) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738221977629) (lf 9150395795362336374814) (lf 35738221977629) (lf 35738221977629)) (node (lf 778319) (lf 950340894362599432) (lf 778319) (lf 778319)) (node (lf 3211559) (lf 7010528450110397169700) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 9002857882564526833714) (lf 13355835527)) (node (lf 57727112224777) (lf 810731499300290584) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098123534344) (lf 139649252048936) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16712016073) (lf 10738532360) (lf 16712016073) (lf 16712016073))) (node (node (lf 43431850270727) (lf 107214597963804) (lf 43431850270727) (lf 43431850270727)) (node (lf 11289920812058490978322) (lf 8265042148516679974936) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1679561) (lf 7084369478396991160372) (lf 1679561) (lf 1679561)) (node (lf 136905641320629) (lf 855760899175546892) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3691192343) (lf 13087801408) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 1144014369366392860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 7822347334334842257472) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 9002812830075578630164) (lf 3187075) (lf 3187075))) (node (node (lf 106113677910169) (lf 6641584550441164013584) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823350956079) (lf 9150449838557864919070) (lf 69823350956079) (lf 69823350956079)) (node (lf 106994141370981130044981282) (lf 14966439950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309875) (lf 1098968476816965668) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 11408965674) (lf 1204357)) (node (lf 1368227) (lf 918813493921431568) (lf 1368227) (lf 1368227)) (node (lf 4362592313) (lf 864783491727212584) (lf 4362592313) (lf 4362592313)) (node (lf 7047258149) (lf 1004396186398179364) (lf 7047258149) (lf 7047258149))) (node (node (lf 6198790635083801870468) (lf 3277173) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124898341) (lf 7379454317788934766616) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 7822347323339725979692) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1044909887320424456) (lf 1941613) (lf 1941613))) (node (node (lf 149534722342924) (lf 954870333990141982) (lf 149534722342924) (lf 149534722342924)) (node (lf 33538930286613) (lf 864777994168942620) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762089264516544363790356) (lf 7822347327737772490804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 747675607227482126) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954929301) (lf 1144030866671910996) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524279021593) (lf 16643981340) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827037) (lf 9372062992111659581512) (lf 1827037) (lf 1827037)) (node (lf 3490065) (lf 846768000148668454) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 12616958008) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 100065222246416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 9150404808059149271080) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 14966833214) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 878294295977984016) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 864774695634190360) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 1144013269854748718) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718443) (lf 747685508469276684) (lf 17114718443) (lf 17114718443))) (node (node (lf 3422773267) (lf 107215269134382) (lf 3422773267) (lf 3422773267)) (node (lf 134702322573461) (lf 1144006672784883740) (lf 134702322573461) (lf 134702322573461)) (node (lf 581655) (lf 9150449851752004452406) (lf 581655) (lf 581655)) (node (lf 136905708437720) (lf 855771900063236116) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1946378251) (lf 6346364587667236257808) (lf 1946378251) (lf 1946378251)) (node (lf 12819194011) (lf 94568603549726) (lf 12819194011) (lf 12819194011)) (node (lf 6510321749) (lf 139651802185806) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 107762877497400) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3473751) (lf 130854635290686) (lf 13221798021)) (node (lf 1035920284480454790) (lf 9371864802941729341456) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172895966150788) (lf 112161460944936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196222757368004680) (lf 76974940848136) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 95117487743109) (lf 878307490654584856) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049777679) (lf 7600878297068635340824) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 13690830894) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 97865930522636) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 954870335600754742) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 376860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002143725928598) (lf 9371954895824997842998) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 140204578824383) (lf 9932570644) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10551960982613777399822) (lf 9663905808) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1423172670715232300) (lf 7527091324072197799966) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1827023) (lf 1004392886252634124) (lf 1827023) (lf 1827023)) (node (lf 3162411) (lf 104464611000356) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3178857) (lf 1098981670956531768) (lf 22541666230281)) (node (lf 128104447402121) (lf 10200776728) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512009) (lf 1144008871808188460) (lf 13490512009) (lf 13490512009)) (node (lf 9150634525732254580904) (lf 6936714436824497684488) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43433863667727) (lf 116559171977244) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308936883) (lf 112160387203096) (lf 16308936883) (lf 16308936883)) (node (lf 1679505) (lf 9150404814656219037748) (lf 1679505) (lf 1679505)) (node (lf 136905641074869) (lf 7231970430594467725324) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10268893319) (lf 954873085252239432) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136309) (lf 1008911876090232860) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272265) (lf 8265096213702441074752) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 1044916484390191124) (lf 3293443) (lf 3293443))) (node (node (lf 123708011454623) (lf 7822176171160722800656) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216672799) (lf 9371846796239801221150) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876163) (lf 1044957718626762766) (lf 1876163) (lf 1876163)) (node (lf 3522869) (lf 93469628776486) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 127554758180906) (lf 1204359)) (node (lf 29140078370853) (lf 1143993478645399568) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624304800) (lf 11274666024) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852564549) (lf 1004406082002976804) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793767399558) (lf 3449251) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723179) (lf 8264898033328603856920) (lf 59927477723179) (lf 59927477723179)) (node (lf 12249052438445024641036) (lf 9150539918246993887276) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726093) (lf 78074720927756) (lf 15906726093) (lf 15906726093))) (node (node (lf 88520417992845) (lf 1144021518340046878) (lf 88520417992845) (lf 88520417992845)) (node (lf 64325255864341) (lf 954849988058529820) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771093) (lf 116560312827956) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372063017957968363702) (lf 103363622961166) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 119307817394325) (lf 15033720928) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819341491) (lf 6715371534432717832222) (lf 12819341491) (lf 12819341491)) (node (lf 1810587) (lf 116561923440716) (lf 1810587) (lf 1810587)) (node (lf 3375385) (lf 11946688562) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 15838576696) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 7600923328666862616592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 7600923341861002149928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 15839420524) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 900827137522073616) (lf 1155085) (lf 1155085)) (node (lf 846771849111306380) (lf 6715425574329711493144) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 12214255662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 846764700271607820) (lf 17114718415) (lf 17114718415))) (node (node (lf 7748434236364146507923) (lf 123156241842222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 927836086473162780) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827033) (lf 9371846809433940754486) (lf 1827033) (lf 1827033)) (node (lf 8523833459) (lf 1098966279941685268) (lf 8523833459) (lf 8523833459))) (node (node (lf 1269907) (lf 83572547584016) (lf 1269907) (lf 1269907)) (node (lf 855787295240175770) (lf 954849988058660894) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820701) (lf 136353669906516) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 1098981673909780540) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 129757942218856) (lf 2617319431)) (node (lf 31338833174565) (lf 116557896908816) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 9371873823335123632168) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757367775272) (lf 7231754255613330292744) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 774698310208405636) (lf 954870333587488792) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11142328842320922066958) (lf 100065759117336) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15101190349) (lf 13825065006) (lf 15101190349) (lf 15101190349)) (node (lf 2007157) (lf 107761535320076) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 13087719478) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841255) (lf 918833285130780700) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901717) (lf 7600959383852160712768) (lf 8120901717) (lf 8120901717)) (node (lf 1148553160883421374) (lf 127553281785876) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 105014166282391) (lf 711647909048991760) (lf 105014166282391) (lf 105014166282391)) (node (lf 12685058221) (lf 9150404802561591132190) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 76971384438796) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326251) (lf 130852890460196) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79790579942186610048679940) (lf 3342697) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1044928033423917192) (lf 6641539518842936737816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502109321) (lf 7379517379178834346028) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960523) (lf 8560036922513145774088) (lf 7449960523) (lf 7449960523))) (node (node (lf 113810124972175) (lf 1335324) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 9371873814539030609944) (lf 1482805) (lf 1482805)) (node (lf 1843345) (lf 7527136372163099492404) (lf 1843345) (lf 1843345)) (node (lf 1117027414004367540) (lf 9003056020057410568204) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10671546503) (lf 1144024269602144328) (lf 10671546503) (lf 10671546503)) (node (lf 31339772715033) (lf 13422362652) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564270233) (lf 9371954901322555981888) (lf 14564270233) (lf 14564270233)) (node (lf 3514795) (lf 9002857866071852417044) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454609) (lf 9371702673355143708688) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114341567) (lf 8265069173412979130398) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 14161182740) (lf 1892547) (lf 1892547)) (node (lf 3506487) (lf 104464745218086) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 8781496949281563050026) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 9150395787665754980368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953567392) (lf 8264952085320225423400) (lf 12953567392) (lf 12953567392)) (node (lf 16443580645) (lf 14161362986) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 3359103) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 7527046284777389129752) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 136350985551916) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 81373255860236) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715087) (lf 1008913530189774888) (lf 10805715087) (lf 10805715087)) (node (lf 64324987297813) (lf 1144001175226662940) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 9371954894725486215220) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306077753) (lf 1062927584633225230) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7969714099905612644488) (lf 1144037463741677664) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685041835) (lf 8264898036627138740254) (lf 12685041835) (lf 12685041835)) (node (lf 1728715) (lf 139651667968076) (lf 1728715) (lf 1728715)) (node (lf 3490073) (lf 13154648132) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 107764756545596) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 7527172381168909221904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 105564391079976) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 16376389748) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143965709) (lf 13087408144) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763625100) (lf 7600869289869380583448) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920488879339945998) (lf 1008911876090232878) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1958121) (lf 6567779557548658819084) (lf 1958121) (lf 1958121))) (node (node (lf 46731190542357) (lf 139651063988270) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098977826827436180) (lf 1144008871808172060) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728711) (lf 8265069186607118663734) (lf 1728711) (lf 1728711)) (node (lf 2089211) (lf 6936714443421567451156) (lf 2089211) (lf 2089211))) (node (node (lf 10478164980977407000588) (lf 774698303697944592) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126003272882405530) (lf 1144001175226794014) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 14832804045) (lf 139653010145376) (lf 14832804045) (lf 14832804045)) (node (lf 3260709) (lf 747687701855387684) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 134156391448686) (lf 10134560903)) (node (lf 57728185999399) (lf 136349106503696) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 123156577386536) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915945) (lf 6936615357632695353352) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 918828891447050372) (lf 1144021517937393688) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 63225610002451) (lf 7822284261949826400280) (lf 63225610002451) (lf 63225610002451)) (node (lf 1843407) (lf 15033172014) (lf 1843407) (lf 1843407)) (node (lf 13724918087124272185396) (lf 134149814779916) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 954862087049461892) (lf 954868685058244672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974220161190) (lf 918834384642424860) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288921) (lf 109964048269376) (lf 6510288921) (lf 6510288921)) (node (lf 8523620417) (lf 801722101290909716) (lf 8523620417) (lf 8523620417))) (node (node (lf 8191210140627843104910) (lf 8264852992934283558928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356211759) (lf 7527136360068471586846) (lf 35738356211759) (lf 35738356211759)) (node (lf 1013431976714764448) (lf 1098994316951322636) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506479) (lf 9002812838871671652388) (lf 3506479) (lf 3506479)))) (node (node (node (lf 84122371432583) (lf 3260781) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 7526983234382605828120) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262138234951729288) (lf 9371765739143089799212) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 9127264264) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600770206283894702214) (lf 756694358199435294) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325255864371) (lf 9371954879332323426328) (lf 64325255864371) (lf 64325255864371)) (node (lf 679955) (lf 105565196386356) (lf 679955) (lf 679955)) (node (lf 8523817079) (lf 801728704132038670) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 1144026463994478659) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 13690830876) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007709) (lf 9150512912042392404040) (lf 1007709) (lf 1007709)) (node (lf 3260681) (lf 801730904363253796) (lf 3260681) (lf 3260681))) (node (node (lf 1008911880453079184) (lf 7527046280379342618640) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12819292319) (lf 116558836432926) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 122606553661476) (lf 1925283) (lf 1925283)) (node (lf 3244349) (lf 134151559610406) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 8560136018197622521894) (lf 77978150488493595035746308)) (node (lf 352291) (lf 9371720687753653223440) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 139648580960286) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 14161281080) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001391241) (lf 3178869) (lf 92919001391241) (lf 92919001391241)) (node (lf 15771984011) (lf 756688303369289752) (lf 15771984011) (lf 15771984011)) (node (lf 13893197963) (lf 9150503889449974857772) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 129751499767816) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187857) (lf 864780749256523806) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 86864505847836) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 9150503893848021368884) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 1071944681774759950) (lf 16712130791) (lf 16712130791))) (node (node (lf 84628054252196339615170568) (lf 1008922877850550356) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953443865) (lf 1144030862041055260) (lf 35737953443865) (lf 35737953443865)) (node (lf 614427) (lf 9371900862525073948744) (lf 614427) (lf 614427)) (node (lf 3408145) (lf 11141382182) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3457353) (lf 127555295051826) (lf 1089541)) (node (lf 125906229469349) (lf 7527091316375616405520) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 7379517376979811090472) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1826872) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3277185) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 94568200896536) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906611405) (lf 1008905279020367918) (lf 15906611405) (lf 15906611405)) (node (lf 69826438094895) (lf 7231790286609372577804) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 720655664502898824) (lf 13087637548) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702859460787) (lf 900812289282998300) (lf 134702859460787) (lf 134702859460787)) (node (lf 974937) (lf 7600923349557583544374) (lf 974937) (lf 974937)) (node (lf 136905641238745) (lf 801728704534691860) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269787) (lf 17047249022) (lf 1269787) (lf 1269787)) (node (lf 12819259563) (lf 7527046288075924013086) (lf 12819259563) (lf 12819259563)) (node (lf 2056347) (lf 9371954909019137376334) (lf 2056347) (lf 2056347)) (node (lf 3473693) (lf 97867272749106) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 107764890763326) (lf 13221601413)) (node (lf 127005875298439) (lf 8265060158517142978576) (lf 127005875298439) (lf 127005875298439)) (node (lf 7822338331541218279556) (lf 109962437656616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 1004410481660166204) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743115) (lf 107212584632344) (lf 95117487743115) (lf 95117487743115)) (node (lf 61027123585067) (lf 7084369463003828371480) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893165199) (lf 1008916274136809518) (lf 13893165199) (lf 13893165199)) (node (lf 8255332403) (lf 6936723446222775697420) (lf 8255332403) (lf 8255332403))) (node (node (lf 99516071190675) (lf 900827140072210486) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796967) (lf 113254932529180) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 9371900852629469298742) (lf 2023623) (lf 2023623)) (node (lf 8523800639) (lf 93468420816916) (lf 8523800639) (lf 8523800639))) (node (node (lf 1302559) (lf 927820693310242832) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 98966650126366) (lf 35738221912093) (lf 35738221912093)) (node (lf 1040479) (lf 14161084424) (lf 1040479) (lf 1040479)) (node (lf 3227943) (lf 97867541135396) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 9003074055346641010738) (lf 11208417415)) (node (lf 57728185999369) (lf 864774695634042904) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101532535098123517960) (lf 819749693805674540) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16712016041) (lf 1098966279136378888) (lf 16712016041) (lf 16712016041))) (node (node (lf 25840603766799) (lf 107215269134364) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282405043) (lf 9150485864056349065240) (lf 12282405043) (lf 12282405043)) (node (lf 13758963857) (lf 7527091336166825705524) (lf 13758963857) (lf 13758963857)) (node (lf 134706483601589) (lf 882782497342423052) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3691241495) (lf 1144019869408149568) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558581) (lf 918839882200645660) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564368585) (lf 8265069192104676802624) (lf 14564368585) (lf 14564368585)) (node (lf 3219847) (lf 846758097833099284) (lf 3219847) (lf 3219847))) (node (node (lf 123705863954585) (lf 6715371526736136437776) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823350956063) (lf 105563719991326) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 116008006647822) (lf 1892581) (lf 1892581)) (node (lf 3391797) (lf 8560136017098110894116) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 103365502009386) (lf 1335429)) (node (lf 1400995) (lf 1008885487811018768) (lf 1400995) (lf 1400995)) (node (lf 4362575929) (lf 900812289283047464) (lf 4362575929) (lf 4362575929)) (node (lf 7852630117) (lf 14161313828) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379382255801213173892) (lf 3309941) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 7527028270378879615000) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 9150512896649229615148) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639370194860933196) (lf 8560136001704948105224) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 149534722342920) (lf 1008895937332641822) (lf 149534722342920) (lf 149534722342920)) (node (lf 64325524332597) (lf 900806791724777500) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400632852) (lf 8265069185507607035956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 7010510423617259749390) (lf 17114783975) (lf 17114783975))) (node (node (lf 84122774184073) (lf 1117015863829921888) (lf 84122774184073) (lf 84122774184073)) (node (lf 94300641436780481776877608) (lf 17046683676) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1810643) (lf 139651399532616) (lf 1810643) (lf 1810643)) (node (lf 3522833) (lf 855775199403425830) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 12751192120) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 9371765723749927010320) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55530505183301) (lf 100066832859176) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 14161576004) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 107212047761424) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884133) (lf 900803493190025240) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 864791188308672558) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 10738565132) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 109964249595950) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 819749693805658140) (lf 103915996881045) (lf 103915996881045)) (node (lf 974871) (lf 105565330604086) (lf 974871) (lf 974871)) (node (lf 1121531563521933528) (lf 882793497827508244) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671579283) (lf 7084234350616960499728) (lf 10671579283) (lf 10671579283)) (node (lf 16845889707) (lf 9371720695450234617886) (lf 16845889707) (lf 16845889707)) (node (lf 6510321741) (lf 9150593983432754987092) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 127554087092280) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7231862348606289805445) (lf 3539287) (lf 134153170223166) (lf 7231862348606289805445)) (node (lf 8486322021408760414342) (lf 9150512881256066826256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 9371864816135868874792) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 630578718380752904) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 112709673787525) (lf 900827138058944536) (lf 112709673787525) (lf 112709673787525)) (node (lf 61027123585039) (lf 7822239225953552613400) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532684431) (lf 954876376337989678) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 9395699724) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235077) (lf 1008906383028650038) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 139646432821276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 136351656640566) (lf 1777753) (lf 1777753)) (node (lf 1148555360443678942) (lf 103364025614356) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10551960982613777367054) (lf 1143993478645252112) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11658630518499183001628) (lf 7600878300367170224158) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 2089183) (lf 1004396184787566604) (lf 2089183) (lf 2089183)) (node (lf 3195179) (lf 107763145932836) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 1062953972912341048) (lf 40133852274697)) (node (lf 128104447385737) (lf 1143997876691763224) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 7600869300864496861228) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 8560027915313891016712) (lf 1925227) (lf 1925227))) (node (node (lf 81604190059559036492267526) (lf 116561319460892) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282388627) (lf 7822347312344609701912) (lf 12282388627) (lf 12282388627)) (node (lf 1843401) (lf 100067638165556) (lf 1843401) (lf 1843401)) (node (lf 134705544077493) (lf 8781496932788888633356) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282175639) (lf 1008916280780783688) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558569) (lf 12885426204) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711950553) (lf 9150539929242110165056) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 1062930883168108564) (lf 3318163) (lf 3318163))) (node (node (lf 106113677861009) (lf 8264898028930557345808) (lf 106113677861009) (lf 106113677861009)) (node (lf 69823216607263) (lf 9150503881753393463326) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876131) (lf 1071979316391034894) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 6936741474914936373286) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 129753781469226) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 7084360451406527102992) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953567420) (lf 1144006672784932904) (lf 12953567420) (lf 12953567420)) (node (lf 7852564517) (lf 1062972118612672548) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793767399556) (lf 3187075) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403964941) (lf 9150341748868272947224) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249124504285601153036) (lf 116559775957036) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726061) (lf 639588116658765836) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956877) (lf 878307491728326696) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 1008893184392282140) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206549) (lf 9371900851529957670964) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 104463134605326) (lf 2039929) (lf 2039929))) (node (node (lf 119307280490633) (lf 15033172035) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819341483) (lf 7084306415907579953182) (lf 12819341483) (lf 12819341483)) (node (lf 1827019) (lf 9150593979034708475980) (lf 1827019) (lf 1827019)) (node (lf 3408153) (lf 1310776) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 15972810808) (lf 4630683653)) (node (lf 1368103) (lf 9150449830861283524624) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 7822284270745919422504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 15839518828) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944059559947) (lf 918841536031588368) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062952877763674276) (lf 7084360455804573614104) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1695823) (lf 1144014369366392878) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983758) (lf 882793497290637324) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 123158389325870) (lf 1220629) (lf 1220629)) (node (lf 846776247694688404) (lf 954857684640038940) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777863) (lf 9150503894947532996662) (lf 1777863) (lf 1777863)) (node (lf 8523833451) (lf 90169885884436) (lf 8523833451) (lf 8523833451))) (node (node (lf 1269899) (lf 9371630615761105649680) (lf 1269899) (lf 1269899)) (node (lf 1126004373065187498) (lf 1008893184392413214) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6241755165) (lf 139652204838996) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 1071961175657136190) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 130857453863016) (lf 2617368583)) (node (lf 22542605918217) (lf 9150593946049359642640) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 116559507521576) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757233557544) (lf 8781280757807751200776) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 918813498284261508) (lf 1008913529116033048) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11142328850567594852366) (lf 7379562404179991855128) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1695949) (lf 14227767342) (lf 1695949) (lf 1695949)) (node (lf 64329148440629) (lf 127552744914956) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 954846693886673028) (lf 1144021519950659638) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 100617327796375) (lf 12080021532) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 7822320312737077985344) (lf 5973385241) (lf 5973385241)) (node (lf 9408965512754617893054) (lf 129752305074196) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 105014166282383) (lf 6715326490739862650896) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138605) (lf 100066161770526) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101305049) (lf 116007872430092) (lf 15101305049) (lf 15101305049)) (node (lf 3359023) (lf 134151425392676) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760605864921497911300) (lf 3178861) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127554691580040) (lf 6715326495137909162008) (lf 127554691580040) (lf 127554691580040)) (node (lf 128106595131529) (lf 7600878308063751618604) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 93467615510536) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955787) (lf 548892) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538930286643) (lf 116558433779736) (lf 33538930286643) (lf 33538930286643)) (node (lf 1008919579920498832) (lf 7600923348458071916596) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1103514964915290292) (lf 720657313769357326) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282224791) (lf 954875284275494988) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136297) (lf 927853678659469340) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711884953) (lf 136352327729216) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 9003074038853966594068) (lf 3547567) (lf 3547567))) (node (node (lf 864779649745617040) (lf 774698303832293392) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691372703) (lf 9150512888952648220702) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 14966489108) (lf 1892515) (lf 1892515)) (node (lf 3277113) (lf 127554489745446) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 8707718980185845383210) (lf 1597579)) (node (lf 99517413531813) (lf 98965710602256) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953551008) (lf 9150395800859894513704) (lf 12953551008) (lf 12953551008)) (node (lf 15638241477) (lf 14966669354) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723149) (lf 7600833261072361553944) (lf 59927477723149) (lf 59927477723149)) (node (lf 112713566560397) (lf 139649520484396) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 6567707499954620760076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88520417976457) (lf 11275624488) (lf 88520417976457) (lf 88520417976457)) (node (lf 93091568025198314593337364) (lf 92362064068636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 136351522422836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121032761) (lf 9002866869972572291086) (lf 8121032761) (lf 8121032761))) (node (node (lf 972865490711134356) (lf 16644333688) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12685041819) (lf 92369580261406) (lf 12685041819) (lf 12685041819)) (node (lf 2056403) (lf 116562057658446) (lf 2056403) (lf 2056403)) (node (lf 3522841) (lf 15570567272) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 127555966140476) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 7822320286348798918672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 9371810772940340330536) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 122607492333618) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 1144021517400522768) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770743847) (lf 8264952076524132401176) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322920488879339913230) (lf 1116998268757737518) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1941737) (lf 738667308461096972) (lf 1941737) (lf 1941737))) (node (node (lf 46732801155093) (lf 12080930868) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 100059182383132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023635) (lf 9150512902146787754038) (lf 2023635) (lf 2023635)) (node (lf 2056435) (lf 7010501419716539875348) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606868) (lf 79167924437008) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1126004372394033306) (lf 6715425577628246376478) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 123160135106764) (lf 139654620758136) (lf 123160135106764) (lf 123160135106764)) (node (lf 3309861) (lf 8560036937906308562980) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 846774590507515954) (lf 11208302727)) (node (lf 57727112241161) (lf 139647641436176) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 9371954888128416448552) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016101) (lf 720657313366704136) (lf 16712016101) (lf 16712016101))) (node (node (lf 918828891648401540) (lf 107212987154460) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11289650596080848748562) (lf 9150449835259330035736) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 15101190289) (lf 1144037459110920238) (lf 15101190289) (lf 15101190289)) (node (lf 112434528969722038816768052) (lf 801717703244398604) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 954862087250813060) (lf 954870336271843392) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1107989974220161174) (lf 1008906378532012060) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901705) (lf 7600977398250670227520) (lf 8120901705) (lf 8120901705)) (node (lf 8120967233) (lf 6936777493816350752788) (lf 8120967233) (lf 8120967233))) (node (node (lf 8191210140627843072142) (lf 9150296708473952649232) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356211743) (lf 7600923336363444011038) (lf 35738356211743) (lf 35738356211743)) (node (lf 843877) (lf 1099000914021089292) (lf 843877) (lf 843877)) (node (lf 3522863) (lf 846766893926121508) (lf 3522863) (lf 3522863)))) (node (node (node (lf 92919001325703) (lf 3342701) (lf 92919001325703) (lf 92919001325703)) (node (lf 10994736873683535806474) (lf 7822131139562495524888) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302231115) (lf 105564659515436) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 103363220307976) (lf 15906726059) (lf 15906726059))) (node (node (lf 927820697673220230) (lf 878294296917508126) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538661834789) (lf 136349643374616) (lf 33538661834789) (lf 33538661834789)) (node (lf 1745107) (lf 7527172400960118521908) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 87970460139534) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 1144026468625399884) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023605) (lf 1144026463994478620) (lf 66524816023605) (lf 66524816023605)) (node (lf 761883) (lf 113263120072776) (lf 761883) (lf 761883)) (node (lf 3293449) (lf 90170691354660) (lf 3293449) (lf 3293449))) (node (node (lf 8265006124671624741008) (lf 7600833256674315042832) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114325175) (lf 9150593953745941037086) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 116009618112550) (lf 1990851) (lf 1990851)) (node (lf 3277117) (lf 846767993437749286) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 1106053) (lf 3440961) (lf 8781496947082539794470) (lf 1106053)) (node (lf 417827) (lf 819734300642885648) (lf 417827) (lf 417827)) (node (lf 35738356260921) (lf 94569274638376) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852597349) (lf 14966587448) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187435657) (lf 3195253) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053936882281627786) (lf 6715371531134182948888) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772246155) (lf 112161729380396) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 130851011411976) (lf 15772246187) (lf 15772246187))) (node (node (lf 9346855575561) (lf 900827138461597726) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 810734797835190300) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 112162266251316) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 90169483231246) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560988168) (lf 14228414548) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524816023593) (lf 15033171996) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007643) (lf 123158724870216) (lf 1007643) (lf 1007643)) (node (lf 3440913) (lf 801732003874881574) (lf 3440913) (lf 3440913)))) (node (node (node (lf 872488965) (lf 3539273) (lf 129754318340146) (lf 872488965)) (node (lf 99517413499013) (lf 8264961079325340647440) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 7527091329569755938856) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 14161510460) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403045515) (lf 878285499884830736) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884139) (lf 9371720692151699734552) (lf 130304812884139) (lf 130304812884139)) (node (lf 14832738445) (lf 1116991671687872558) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538450182190) (lf 8781316788803793485836) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1204243) (lf 107214463729710) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 918826688060915740) (lf 99517816152213) (lf 99517816152213)) (node (lf 729111) (lf 7822284278442500816950) (lf 729111) (lf 729111)) (node (lf 1121531563521933528) (lf 87970862792724) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080612379) (lf 684626310076760080) (lf 2080612379) (lf 2080612379)) (node (lf 12819259547) (lf 7600833264370896437278) (lf 12819259547) (lf 12819259547)) (node (lf 9224371956932425629850) (lf 136353267253326) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 1098976176351641650) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 127556100358206) (lf 11074183301)) (node (lf 819747502366670982) (lf 9150503874056812068880) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412634141899923931268) (lf 8265060171711282511912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 1099005866588143720) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112709673787531) (lf 819744752580083736) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049810447) (lf 7379517368183718068248) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040714383) (lf 13422362670) (lf 16040714383) (lf 16040714383)) (node (lf 16577896691) (lf 93467883945996) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 918841538581725238) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 116553870065692) (lf 31339772698647) (lf 31339772698647)) (node (lf 1630359) (lf 9150593966940080570422) (lf 1630359) (lf 1630359)) (node (lf 8523735103) (lf 8707628896098669903892) (lf 8523735103) (lf 8523735103))) (node (node (lf 10551960965571011592206) (lf 1008885487810871312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 33538661785629) (lf 9371756724247253647390) (lf 33538661785629) (lf 33538661785629)) (node (lf 778271) (lf 14966390792) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 11006312484) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 855787287454646328) (lf 13356032135)) (node (lf 92919941079177) (lf 918817891967795224) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 927836086473179180) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638012073) (lf 90169080578056) (lf 15638012073) (lf 15638012073))) (node (node (lf 43432789811215) (lf 109964249595932) (lf 43432789811215) (lf 43432789811215)) (node (lf 133602945179827) (lf 109961363914776) (lf 133602945179827) (lf 133602945179827)) (node (lf 1843405) (lf 7600878312461798129716) (lf 1843405) (lf 1843405)) (node (lf 136905641205973) (lf 1044912086343680012) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10268893331) (lf 1144021520621748288) (lf 10268893331) (lf 10268893331)) (node (lf 31339772813353) (lf 927847081589604380) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885013) (lf 9150512907644345892928) (lf 16711885013) (lf 16711885013)) (node (lf 3252619) (lf 855765297222058004) (lf 3252619) (lf 3252619))) (node (node (lf 106113677910161) (lf 7084306408210998558736) (lf 106113677910161) (lf 106113677910161)) (node (lf 34638307647519) (lf 9371810767442782191646) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925349) (lf 122605076414478) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 9002857874867945439268) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 104465013653546) (lf 1597573)) (node (lf 1466531) (lf 1116971880478523408) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 1008898681950552104) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 14966620196) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454313395251101828) (lf 3252619) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964965) (lf 7600815246673852039192) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 113261241024556) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639370194860933164) (lf 8781496930589865377800) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 149534722326536) (lf 10940039198) (lf 149534722326536) (lf 149534722326536)) (node (lf 31339638464533) (lf 918821190502694940) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007239381) (lf 113261777895476) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114783927) (lf 93468018163726) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954929289) (lf 1117015865977405536) (lf 88520954929289) (lf 88520954929289)) (node (lf 94300641436780481776779288) (lf 756691601904173086) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1810635) (lf 113263388508236) (lf 1810635) (lf 1810635)) (node (lf 3277077) (lf 1044926383753330726) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 13153894456) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 7379562399781945344016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 42336097181701) (lf 9371765736944066543656) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449944167) (lf 14966882372) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 878301992559493136) (lf 13624500363) (lf 13624500363)) (node (lf 130303739076749) (lf 954846689523777560) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1008906378532012078) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 801728703997820940) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 112163272884270) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460773) (lf 900814488306286620) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038938879508502) (lf 9371810780636921724982) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905708339416) (lf 1044923084413141012) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10671579275) (lf 7526956208386795044880) (lf 10671579275) (lf 10671579275)) (node (lf 12013887643) (lf 819741997224280094) (lf 12013887643) (lf 12013887643)) (node (lf 6510321693) (lf 123159530176596) (lf 6510321693) (lf 6510321693)) (node (lf 3473695) (lf 134151156957240) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3359067) (lf 127556503011396) (lf 1105927)) (node (lf 1035927981061849222) (lf 113259361976336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302198343) (lf 8265069178910537269288) (lf 5302198343) (lf 5302198343)) (node (lf 13282128667113555558440) (lf 6936606350433440595976) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552868493) (lf 918841536568459288) (lf 112711552868493) (lf 112711552868493)) (node (lf 11142112669538808283150) (lf 8264961083723387158552) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8781650092016033906830) (lf 1008919572671741998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 103363488743436) (lf 16846315699) (lf 16846315699))) (node (node (lf 117110136316053) (lf 1008913531129298998) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104703966975552176150) (lf 819754091852234780) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 139650191573046) (lf 6510288981) (lf 6510288981)) (node (lf 1148555360443547838) (lf 104463537258516) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 86441664369572064459407374) (lf 6198817656675055681552) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 7822239229252087496734) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 14161117196) (lf 1826975) (lf 1826975)) (node (lf 3244331) (lf 127554355527716) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926016521) (lf 3260777) (lf 1099008059235991608) (lf 40134926016521)) (node (lf 92919873962120) (lf 6198817661073102192664) (lf 92919873962120) (lf 92919873962120)) (node (lf 15638012101) (lf 7822230229749414133804) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 91268592222216) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 123158389325852) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308953267) (lf 9150512885654113337368) (lf 16308953267) (lf 16308953267)) (node (lf 15101141137) (lf 9371765743541136310324) (lf 15101141137) (lf 15101141137)) (node (lf 1117027414004498644) (lf 7231979437793722482700) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10671546515) (lf 13423108168) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558553) (lf 1144019866924613660) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272217) (lf 116561118134336) (lf 15101272217) (lf 15101272217)) (node (lf 3326211) (lf 1071938082557067284) (lf 3326211) (lf 3326211))) (node (node (lf 123705863905425) (lf 9150341744470226436112) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575607) (lf 112160789856286) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 116009215361044) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 11140530214) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 134151828045866) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 7527082309176361648144) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115624304800) (lf 7527082322370501181480) (lf 106115624304800) (lf 106115624304800)) (node (lf 6778560549) (lf 14161330214) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 92369177608216) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906480331) (lf 9371900847131911159852) (lf 15906480331) (lf 15906480331)) (node (lf 15906676941) (lf 8559928838321111941132) (lf 15906676941) (lf 15906676941))) (node (node (lf 88520417992841) (lf 900827139132686376) (lf 88520417992841) (lf 88520417992841)) (node (lf 64325524299813) (lf 1116979577059786780) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470204565) (lf 9150593965840568942644) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131113) (lf 129751902421006) (lf 8121131113) (lf 8121131113))) (node (node (lf 119307817394313) (lf 15033983072) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819341467) (lf 7379454321087469649950) (lf 12819341467) (lf 12819341467)) (node (lf 2056415) (lf 123158993305676) (lf 2056415) (lf 2056415)) (node (lf 3424537) (lf 12617777212) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 16375513144) (lf 4630814725)) (node (lf 30239724216359) (lf 105562780467216) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 8265006128515753967656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 15973736558) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944059559941) (lf 1008913528579162128) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062944631225090188) (lf 7379508360984463310872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920488879339946054) (lf 927847081589604398) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040960233) (lf 1098966279404814348) (lf 16040960233) (lf 16040960233))) (node (node (lf 15944596496389) (lf 1335342) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098981675319574692) (lf 1116987273641295900) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023641) (lf 112162400469046) (lf 2023641) (lf 2023641)) (node (lf 17114816755) (lf 6567779561946705330196) (lf 17114816755) (lf 17114816755))) (node (node (lf 33537050976269) (lf 711647907975233552) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004373065187482) (lf 1116979577059917854) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 15101305045) (lf 136354475212896) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 1099005863165591656) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 130857722298476) (lf 4765048839)) (node (lf 57727112241189) (lf 123154966773776) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 9371900844932887904296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 78074452492296) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046280383705464964) (lf 10939990040) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328850567594819598) (lf 7527136356769936703512) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101190345) (lf 1144030862041055278) (lf 15101190345) (lf 15101190345)) (node (lf 66528305913909) (lf 129751768203276) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954862087250813074) (lf 900827140743299136) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015642742935) (lf 1144013269854748700) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288969) (lf 8265042170506912530496) (lf 6510288969) (lf 6510288969)) (node (lf 8523817057) (lf 130851816718356) (lf 8523817057) (lf 8523817057))) (node (node (lf 8191075032088930599054) (lf 7084261372214724771856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105565801316524) (lf 9371765731446508404766) (lf 105565801316524) (lf 105565801316524)) (node (lf 15101304993) (lf 1044951121422778380) (lf 15101304993) (lf 15101304993)) (node (lf 3440943) (lf 801730897383931940) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79791760605869320014209030) (lf 3195245) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127554691563656) (lf 7084261376612771282968) (lf 127554691563656) (lf 127554691563656)) (node (lf 15638143177) (lf 7822239236948668891180) (lf 15638143177) (lf 15638143177)) (node (lf 16040960235) (lf 6936741458422261956616) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955783) (lf 1597468) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339638579237) (lf 9371900836136794882072) (lf 31339638579237) (lf 31339638579237)) (node (lf 696403) (lf 7822284277342989189172) (lf 696403) (lf 696403)) (node (lf 1117027413064843444) (lf 747685508603494414) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12282159239) (lf 13691805772) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 1008918473160097820) (lf 66524279136281) (lf 66524279136281)) (node (lf 761939) (lf 139650862661696) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 747687708834709540) (lf 3178761) (lf 3178761))) (node (node (lf 1008894837821472912) (lf 6715389541134645952528) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200686117047) (lf 113260301500446) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990891) (lf 950367283447365652) (lf 1990891) (lf 1990891)) (node (lf 3326265) (lf 129753513033766) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1335443) (lf 3375433) (lf 11945836594) (lf 1335443)) (node (lf 95119098552453) (lf 9371756716550672252944) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 98967321215016) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1062972119015325738) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059301) (lf 7822194189957278826520) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871693) (lf 819754091852234798) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 666609714423037964) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731940489) (lf 13087604776) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025198314593222676) (lf 810740295393411100) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9002984002601856041108) (lf 139650057355316) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8120901689) (lf 738678309751390228) (lf 8120901689) (lf 8120901689))) (node (node (lf 972861642219094152) (lf 16644595832) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16845873331) (lf 9371702681051725103134) (lf 16845873331) (lf 16845873331)) (node (lf 1728667) (lf 9371900865823608832078) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 15839002732) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 129754989428796) (lf 13221568645)) (node (lf 100616656707719) (lf 9150485859658302554128) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747289221) (lf 7527172394363048755240) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 1004406082942500914) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 107212584484888) (lf 42334217805837) (lf 42334217805837)) (node (lf 25841409253391) (lf 9150395792063801491480) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 12885426222) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15973843176) (lf 7010501415318493364236) (lf 15973843176) (lf 15973843176))) (node (node (lf 46732801187861) (lf 13087703092) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319459988) (lf 105557411610652) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827015) (lf 113261912113206) (lf 1827015) (lf 1827015)) (node (lf 2056427) (lf 7231862348601457147924) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606860) (lf 819734300642738192) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548349) (lf 7084360459103108497438) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 122608163643452) (lf 1826911) (lf 1826911)) (node (lf 3326245) (lf 9002758795676143108132) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 1062947375842525234) (lf 13355786375)) (node (lf 31338833158153) (lf 711652306021744664) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532535098123534404) (lf 136350717116456) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638241449) (lf 81372987424776) (lf 15638241449) (lf 15638241449))) (node (node (lf 1171471) (lf 13086605340) (lf 1171471) (lf 1171471)) (node (lf 11289920813158069854242) (lf 105563317338136) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1695889) (lf 16643981358) (lf 1695889) (lf 1695889)) (node (lf 13724904574675183108148) (lf 9002812825677532119052) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1237015) (lf 1008913531800387648) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 1116992771199516700) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973286937) (lf 9150503900445091135552) (lf 5973286937) (lf 5973286937)) (node (lf 211114286383168) (lf 7231925398996240449556) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 8191210140077751713934) (lf 86871082516496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956087) (lf 7822284265248361283614) (lf 69823350956087) (lf 69823350956087)) (node (lf 876647) (lf 122606285078542) (lf 876647) (lf 876647)) (node (lf 3162419) (lf 855774093315080228) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 10994736874783047434250) (lf 9150296712871999160344) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15772262603) (lf 7600959372857044434988) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 104462731952136) (lf 16846282987) (lf 16846282987))) (node (node (lf 927828394321764490) (lf 107212987285534) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 33538661834773) (lf 9372062965723380514840) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728707) (lf 7822320306140008218676) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 846764700405825550) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330428896601853558792) (lf 954876381639639118) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638497305) (lf 13825064988) (lf 31339638497305) (lf 31339638497305)) (node (lf 680011) (lf 9371873840927309676616) (lf 680011) (lf 680011)) (node (lf 3293453) (lf 846766900637040676) (lf 3293453) (lf 3293453))) (node (node (lf 1008911880453030032) (lf 8264916043329066860560) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 17114325151) (lf 123155906297886) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 1728672) (lf 1990819) (lf 1990819)) (node (lf 3309885) (lf 855775192826708006) (lf 3309885) (lf 3309885)))))))
set_option maxRecDepth 524288 in
private def p37168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb9489750b98e1e42e48c351ad8aaa46b28e7c1690b9e07840eb81a1033a03bc8e750899fea099484451cf828a46e23eec80f0fb9473611b83508fb3220c3ec51cb827606f228ec4fd0a3942e639d83fd0362472485c83b8829305440a48022a393173c0ba81b103bd471e05d81baa38b051c0115119827e16cc36b913c86b70fbc2e4911886b30d642a4835aa38716cc09d8161228d47062c88593076d45462e79150a37f17248da51bd898e03fa8b0c5930b1645828ddc3fd22a5021e0439094a373020403d8022a36f13dc21585088fdb22743f651b58ade176a423c89d108e14ba8d9c7090e1a180a406c80f101922864508835910620d28d8c06d030d46be05d806d1c9946b609d8182a33f0fe42e7873b233e1d3a83fc5cf07fe41fa28ec14f0a3946ae28085a6a3531c1c39551a78a5606028d2c06d0301468e30f822ca33b173c8ce51a18aae174a8cfc5410a9246761f8907ea20313f488047b3901e1eca8cdc7ad069a1fbe44987eea333216c3cbc8930f2d465e38287010c05370605d855f00da113c6e08187232b14bc3c9889d108d22264478888a32717341fc81d90b4a1d3a8b2d1650f51464639c87370c05463e02081530032036a8c6c5010e6e1b428c5c5c10ba51e4627e8790a3130b1c82051878b9a1cec1ff8754a30b13f42dd851ca30713f428e4519887214628c0c80b0f62072a8bfc4fd0a31217e430885ea2fb06f48bdc7a10f2945e60d381612256072204ad0850305024e0498007012944d632e9134a2ef192439751758dc61ba43015173827644f627b913ca2e3186c37a516f85ca0eca8b6c2e5076d45ae35591698d5e180a8b3c5750339459644e8856a2c7173c1fa916182ea07628afc575226506be0d780ef03ad451e2aa84f7228d457642f88611015456e38391598ae2198c397489b913a226a8abc10703754556383817522a70b941ae515187f605d483f514f87fa4462724c0bb00da39228a6c465107b20f48a5c899104144e62ba9138907f224c41f5149864a0d728a3c50d0306451641e88990f29450e39d8703228317341f9874ea27f20f444c87aaa27b143489dc83f11261e8c0de513983c605a40ce51378c6e1d3289ac7030b9a195c30187390d561d32899c16d03391ec643087b08f4322643d051318f522274401512f82da1c3c1ae512d834e4204895c1bd22531ea444e879ea24f05a483f4487890e169a892c70322471bac890c5670e55447e2ad85d2a23b06bc0ec4219806e086285bc5bb0872146a3e0c0a3216d1dde03a87c1112a1dda88dc6450c86152a88cc73b222f1c3c3a751158c0e1c5c32650998416191484c51138082036a3cdc8610f35444605180d2a21f15c439550e98c7a43a2886c6210d3d037638e864c81b3036400480dca21715d40cf50c58c821a0c862824ea21315240cf51078c4e1bc2882c675058e027413d47fd90fe1ff2881c09d057e09ea880c5b70a3943fe2b886690e59206642a8818a1fb43643da50fb893e12c42d350f9826243de0208152a1eb18e430150f3883e141c21a46158402185418b8216a1e319bc34750ef8092145c0ad50ed8d2a180a84cc06704991cc602490988e531ca429b8730a1d706d40d98022a1d3018412750e78f9e1d9c85747618ec200123b2c67d050d1a363b288770d1943964478878a1c7221c44b886c8897108c257844aa1c3107c3098507086d12ae1048047065a08ca24dc4ab0936169a3efc8950fbd1e760c387758eea1e723b6c76d1119437e211844aa1bb019c2a5488b8e321b623b4c81710fe222a3b1c1290d86081c40888170ec61da43ef878f11160b8436e83770281436e1048043055608aa43ec06104951dc63b8887ca1b322543e050d78136123c85a827ca17f0824025862b04611f1624590be8ecf1d9c3e244cd884a018c266863f08ad435633c867b0b4d434e10486290d9608cc00582f0a1a31b2c37847cd8f86225c3e650cf8846012c3158446a19b108c025862b08911e462b3851e8edb1db43c850cb910a1f2e44a87caa19342bc863c7c10ec621ac32650c580220a1a861c53906c11dfe42a877ea183223c40a50bf90ea1a4285ec209009618ac11750bb90f21ee644787b8a17302a485bc683050d42d634887cb112a21d2859c62f0c9942c62478d5ea15f081402a82bf047542b63c18101913a1ea207fc0ff00220402855c37507162b12743c0530c6208ea73fce751cfe0b1474350a99cea39bc15e8e7ea14f1b2c30d86ee9caf39fc72b82c31ce920964418824a14b172427e85630a95428e2e4856d0bb542867178e2d0a951a163428286a13f0eec84ec73f0e7a180a84dd08303be06bc01150998846145c313844a8d031a0433f85a6a12f15cc0cf50958ae6068232ac8590ca7226441e45dd8caa177432950938b66142c0dd9091907e224c3d1508f8b5e06ec2e9908d8f42226442c483788fa124a242c485099d1dce3b98836a1171cec3a850899cde39ec12d8e82a10f061c842c7a9113a1e4a1dac5750341068e34385a68333068c29c819887670ed42d283b2a10705bc0d681dea103171c0d38ceaa0ff06c40ec507d8a8a14dc67cc08908f533ae1ee907a95a32b446758d2b06d233e2568cadd15a20d9455f4ceb86f60dbc675507b82ca072283cc0a1014a169a83bc5fb0bce011c119507582620bc2839c2010431) (ReplayFast.packedGroup 6 0x1bba94bc465107b20f428452958f5a20cc84752938a561182948c03901ae004404644cb8d02132c244528f82c60ddc0c3528d889e12e2945c64d109a21b2944c03f08894a1e23f85a682e305dc0b8528582c2069c0e35283865e09da25bc8a1096d4a06215850b092249fe4168840a45716c4215922b0a1549f60d881d6a4f7192439652798f7e49de429864ca477189c22346f78ca6208c3cb850d03021b4c295923a8de71bdc2f486f2a4eb11f425c52738b0a12e20b7c16f026549c641e8460a4df1904127526d81be12e2921c521219e0cfa427c5b5027646b421592428ed71dac427526b8e1e1d3a934c61d088d499e8a28180a4cb1c642865263809618ac119526188fa12da92fc5af24a149761728358a4b745fc8c18151088d49662a2872ea4af0124223524d8dd61ca2923c707049d490e8a2850aa4774934231523588f6151439651f3892e169a8f1c68b0d7d4686383872ca2f316dc2ed517386e6490a881c79710b6494286bc03b007e146a862c1772157017c2a5509b887a45fa849c0470a3d05c60b88022a11f170c9234e878ad248d2452c60f21ad22762ba922c913316cc8f948978b8e45e244ac5b322e51d8e17d87629127173c84d489189ee424a443c5c1211d220e37f91e291030c6491d487f8b82468210cc617043121de30290f090e7080c8814869841a4312430c3872155203e12e8e868397171c0e542e1840e0b8216fc20705bd0b8e10382e285bb081c16e423b840608ea13dc20504f509f6102827c84ff081413f4433883e10ca21ac41f086910de20f8436842f080410b44b98b8612e2286c4f70a19142627b8508839f171c0e741c78b8e071a0e6c5c703991d262e28748897f170c25f44bd8b8612f225bc5c3096d12ee2e184ba8437080410d4215840208523f5c80f0fd51e2e430878a909b225c4264867912e221a409c89710251fe644b87f88f6f225c3db4865912e21da416c88310591e2644187888edf224c3b7484b912622423f3c8930fcd212644c88489057226441547e591321f92400c89d10951f5644e87d488a32004228485590022202429c80110e5206e400881a8f0321543c0477d90aa1df2428c87f11491fd643f87f48f1f21fc3c745e3912a178a3b0c8950ec1178e43285e2909f21a42f1484d90ce178a2c4c8530b11212e4278588909321442c4452f909614ba40ec84d0a5d1dbe424852e88a3207422840058ede001292ac631047b080c11e525382ca07262e381c8a4a3156c8c545198aca16ec28c4ceb8b8e33aa89bc5cd226d48462ba9210a23b173c88e51278b9e449a870c03521c143a610590e8a20b0814882487d841621f23e0c20d0f81434e19490d28d0b0834342508b8b9a422a242c5cb090908ce10482328463082411844438846110a224c42308911b4628086d08267140c099422d841208b2117c209045d08ae104822a849b082c126424f8416093a2edc5c90bb5092e105824a8493082c12442478416091a290c4fd0a41146e27e851a8a3f13f428f4489884e1222222c4230889111e211844688af109422b4287841a0a1a267c5cb099d1d562e687548e9b17343a647518b9a1d42178c20f05e141d61079074a49f05b41da41dd8b9e07720ebc5cf03ad07662e781d883b7173c0ed474f8b9a1d3a3a9c5cd0ea547261fd91c8a31b1c248c650838b9e420a926c6490e51077e2e781dea4970f6490e524988a6152a923c1c70b0a12e2922c01302b1490e0b1911f8ab617040c39199223d49063318726a47f00e404551378e1a44da91ec6390cd548ee189831b1fb948e638192378e561cbc3709134a46b06740d08147237106be2e781ae88db11b42a5523387f605d41ae4e398a0e38e2872c7030e5d205634890e5102948c63698728a297113c41b8461229620aa917c16d033d48b6381872b0e5e1b8c89a522b907a117a914c16920fd489e8be817ea44b07940ce522383ca4542910c5c903ca449a90fc4e903e948762e381610391468e10491a2a437157c03890869047224c4115219881e47740c35217a2ba103a8c0c5c323011e9e40787a68f531ea444e92159006103a8c0c0eb23014756198819c911f0db48ea47e1911e1f82909c7a30f2e05fa89ec5b30aa244f2908c7070e5d483e11b8f84a22f173c2009116a41b1d9440f40cd819a008a285c4f70a15482e05d81bea41304e42d986d7228d481e2e485db240b13cc0fa52038276451a900c06f021d47fe3d08804a3fb3d4c76a81b7207946068c0840ea3f71d943c151c78b6a471a8fcc5b3227947de2ba872aa3eb1cbc31d854aa3e704fc89e51f18e061caa8f7c13f0379479619b91e5067147b63d687ef06a11dae00288550ed544be1fe912ea3d7186430151e982c2060a83dc5c707d641ea8a7c5cd229d479e27b81350a194796023822e9087171c1f3907a8f0b1e843c2482f90c2210a3c6c80f0f191e1e3cb87868ecb22744174189841a1d920bfc1890a4e05fa8f1c3e9239946d62e481e523694786393918d2269477e3f688028af7161c2bd81bca3bb1e5c40345d38b5e170423e91d90f061e2444e8883105e217425c85230ba51496293852506a1476e27b8553027e1b5c2d9850c8a3313f428c51d98176042a85bc4fd216d475e2278462a3ab0f6c20751d38a72152439551d18e0a195c39351878a961c9c3318456a25f)) (q (ReplayFast.packedGroup 6 0x4fbe26386bea7db011c2904755808e012c28d434f849e1c343208754840f080c103834ea7d741e406a53e98f5e20d43d685c701ce113c3b7857f8afe12e2968d2d10f554f9e3d580bb0b6a4b429eec5630b6e4f7436590750c4d4f9636593e38c421bc29f0c5bb0a414f7e0d881f68c4f1bc4313851aa7bb460c8bf81310092054a9edc5910b260ee29ecd11b049d42de2b290b6896f0fa425b53d78082011428d44b78d4a113c23e84b70e914f568d98752a723010c9c84f1d87ce3c729e9c09f01f94f4696691aca79f196432f85452669450639d9140a79b214c3df53cb87e206c41db53c98362076a965c55b25961e5c42d9340a78f0f6420c53c586020d320b7c1ad02dd4f0e1f881daa7830a6c7aa53bf8c9e01d49dec77d10e14eee01c80d4a7731d949dbc47d09754ed605d842b1d49025609d8555034e02529d9c165089e0f9c9d153b18d4a3c129d7c16302c22c229d6d2bf0bb614dc29c9192a57f164c2c883f9257e4eae1fc874e8a5f170c227852ea40716cc0b19202a753069c90e53a78ac201b494753a58f621fca9d1c0eb26b74d6c0e7409582ca025492947e9889e11da18ec50d0fd20c729d0cedb051a405a37dc6fd0df6353a9cfd39f2742403414b8ec6a7430a2c1468ecea73f3f2475c82911f814e76145828f207d4e6e8218edb0522405a922c00724894e6602393978c5208ca9cac161012a4872962c06d223d11de03692c488d311dc234854a8c7318ec31c854aa72716ac2864ae38a9e15542a88ae2a72318941578232a71f03cc0eb418382c6060a9c6cd4317f60fac6da538b9b7a0fac60153898856142a9c3c6d714394e1637d86fd1a954e0e52e875714ad4e060048286a6ff0aa40c4482f8506180a3f4c82f0fd14dbe36b8af486b70d6c64a535782724d5a1adc35b15494d8e1f783cf05ca470237bc7a1037d0d6e63e86f703d607cc59c8c7d06b62eac0b081a70aaa04ec2d98a0326de48743d587ad0f421e5c0dd8181017601b49b1536f87da31a2632c3eb07da31921add36f06b632729b7d37f26de326a9bfcbab18f2058496587930202280c99c8c68a6ef45949a0536d87160576035817e82af05740058156a69b0ddc5d14aa182024c8a37bcb3918fa4ddc5528aa119324dfc63c934d193204ec2d9870722b2320c37b8a0303ce2eac9c181a702c24db41ec86d303921ca43d6866527011bde03686f710fd4e0e09d85b31756069c0b0936d082a1b4c1df8729037a19943d19381980e1e5c0388180a6ff32649a68163027616cc9bc91ad06e6301c33287290da64b729bec3ef26e54dee1f88414a6ef2a949bb914f19394dde59c8aa10b664ddc64c8c9b18f24b2c9bcc79710b6462a9bbd36f18f94dd689a8728a6e70f3c20a53718c7a093a9b7d14319394db60d3813b0b66143444a883b077e0404925d24b08294dae17782e50de94da6004808ca6cf15b48d4515782c2069c2aa813b0b66469c286883b108a04043d39157038d4a062a89280a6cb072489f850ca6c7321c2708c82a10b421499148018086034a246c48d10014d861f78414a6bf1a0c143535d877e10529add2a909791bde42c86f710b54d6609e935786d2060a9aac0a3050d4d4e3f68792a69f4d3c64c53518c521bba9a7cc9d269b1d5c64d534b81d6071a9a4c3d908294d1e037810ca66f0fb499b5345889e03a425e53438e0645629a0c5ab23154cfe2d5887ea67b040442b887ea67715240ef533987ce4cde07281cca66b46443a653338a7214dc1f79152a28f058409e83690306451c3c9857d020241ea998c04304654cbe39d83b6a5ab039c96a84baa65b19a4397532b81ce0422648c0e7038d2a865508a9f0ab63242550c5550a9e2a82994c06b22e5206e40d87bea64f188c2235325885604fc44853198e9a1d3c35083d9263212f2991c1a720f54c860d381c8a63f115c2a5531d81ce4a3298dc5b1106e49fc284531990721ecc0e553178f3e04043b292d9a5b2071a98ac5f10de14c4e3138442a6231b24378530f82d6023a986c09f01a54c2e0b681a0a613069c0de530780fa05ac88553058e021b42981c04508894c062ba92fd25ff15240ce5261889e498297ec57525f7199439752f980c2093a95ac44f25694bde8b2918aa5eb02140cc52f38e061d32978c08503414bbe17786d0a5db14d42a3819ea5d7198430152e98c56437a973c089212d429e19a90a7067d4b962a481a0a5c720d442e52e182d2068296ed2dd0a194b7e28592dd8ca64b6e42c918aa5b314ac25c52d7885211ea96ac585038d45e62b19178a5a7017413852d18f4206ea967c5b921454b368cc925ea54b02ec95252cb82c60ddc8d652c98852124a8a6c42b0b62453428552c7808a111a962c16101ce0604961c79725294b0604f80d6a57f15240ec52678cca1ca28cac44f01ce465494a51a7a4ce14328cac82308c5119623284630a0e469a2b5c56b0bb5374e0b183770dfa4a3c6e99194a57b10a409a851aa57700fc0465277a4ee1fda95cc82d0f494996932817ea56f016404652b581ce423a959c3ff25554ac604692af8026054a956c6eb0e554aae39d874ea55320d43d751e78da6479a953d25908f54a962da87a1105606ec2c28492a547010406952a1a28a05fa173c70b05ce1b42297c52f104a118a94fc1b103bd4a7601d808ca53700640a952998be2) (q (ReplayFast.packedGroup 6 0x172c2e780dd01fe046c70040dd87a600cc05982bb00620bcc06e86b91c6d037614480b3057603741e48c130b961a9462843c98b9617342e78b9f18a603ac60a40dd9bc2512c3df88530d7a37ac35c8ded01ba379a018c03107a600cc059828905e608741e482ba81bb182c31780dc8f77014403a43c99c1e512c3dd87fd1c52185420283c90b92173c0db8e011bea0644362c12303ed185635e82768b7f16fc5cf83e7185d16fe1f683e9172516561e98414891b43f4607403180620f4c01980b30b2a0acc1d2848d1c5638a42038e24891b30ec018859507a600cc05982bb056618542df83a5091918561e980330166165415982bb187600c44958e010cfa083c2e485cf123e07e4042826f04ee186431e82eb0c0512362468e368b7f1adc30a448da8ee38aa018c031187600c42e48d71006217346bb80310eae35d42a0853325f50b7e3758d6e80630f4c2cc859700621f8c1db40c38d861b62018c0c30a82150c018835c81870f4c71f840d1c7900c61e98217068238042ca803305120bcc2df85410a860cd419b835f026a512448f81052142384c6df8de90062512c04c87b50f7a1f7c3bf82df05ba030c06086c50256122c2da81bd0e621e7c2468e44923f17242e781fa8fc717342e784028b2b51fc10e820907a600cc05985990b2e1f8c1dd832705d238042cc85950b92150c2e7853303f207ec0bd819f020a045c058947d28f11f8e10e822704120f4c14087e328d60c9c1748e012906247c01154838b92150c2e7853303f207ec03d819ea8d716642cb85410b9a150c2e783b706be100a3f1c5970fc60a8c141821d045208242a0945928d61b44a40863d0d7d520612580170c0551ae172824700ba51aa3f1c3d300660a2417985990b2e15042e685430b9e0ca419983bb076e100c1a0835f289238a42e485cf1c4238046fa8de302520b740fd802f036e02643f181050efe0302a3fc21d07a6172c2cc85970a8217342a185cf172a30f4619947f06520eec1db8c0b080603ac352835f289251646f6547f843a172461b85330b9a30f42a087570e5630e2a3ec5c928f71d6c62d54798b9a150c29989f3153224848dc819ea8b7014ca2d5477859a0b246f194491c3100ce1e98032847b014c11e54758b9a17243ac94738eba36eaa38c479011d515e317864e981f0154165945a842f17342e7945d080500cea2b8c0f05120bcc2e585cf1ba238a410b82b51c3a00cc3da90d90f961ae471b91051bc6027c0818061009e3864160945a842f3744a2b8289055238a485082f31c6a184410b87bb0ffa0f2c71450a1881a389230ad45904e100ce100853f0a82150c2998219042a185485080331c7612bc3988df4a8cb1af415a545b8c6608eaa2cc5cb0b9a3722a2bcc0f1c1d372634194568c6f172c2e686830c6e1ad2607d4590542380410e85cb0b92173ca2d8c4f17363724607545ba8b20a84700821d0506516c2e585cd0b9e51946298c151b9303ac6e4811b01fd51961048757123e519462f546f834e16bc0dd5459a8b23742a36c19f03f151661558e01043a172c2e7946d28de51ac08e8b9d28b227c2a37c5990b2e0eeaa35cdc70a8614cca35546d9c02172c2e78de3022603faa35c3271c4a067c6fa817d152d51a642b9340a8bb16642cb945ca8cf16b423e918b0a4612e2a32c5410a665186a30872ea8c7172462d54618e56195c8ba545f8b9a318a9a0c54f2681517617283baa8b7173c5ce545981ce3142a2bc6410d695156327945390a61f22a28ce1d289f0a846e8544d8c8221f2a25c031042951262e585cf015201840815443a8863892a23c5750e5d5116185830f1fcd510e71882611c1d41368269017058a416a1a5c7171c610d261a5852d069151061318e7aa87f15c42ba8090a87b02a4143543b805641caa1cd0bb0d2150de0189072888f433c223803f04ed11c623890ce9eb750dc7ad83151fad50de17f82fd1e7150d62b781f103390d5e2a4874d0e9e19041ab824ea8671b2c17853f3807204449f95431861e0be47e2447588ea187401f8448a46b15c491a40a7825e029c011542f80c20d3aa16c5230a56462c8b281c8a85715a4040814d033540067678fc9053640fa7f0c6610e593ef601f861d08ea111a745c2a10086036a55fc2a327f92a5655f836706d22a5255fcabf06e63072739c23707d23ffa736ce731fc23ef412c8e6c9ce73a2c129825f1ce53a2e745825520015026006801b01a539bea04826304ae39baa04d4091ccd50a67e7828b2025509e81e8ed5052e3f3aa12c00900320552a11c00700260552a10c2571f91507e0c8808aa83b3f2c82482992071506e312822ea5bb153c96e54198f1a218aa0bc1e303b14dde2a79376a82b02ec08754138c5208b23f5c6d70fd5289605f80b914495046021822a8def1bdc3d5540fa0f24a8aa06c7950f4206e2846d18b211a06fa96dc7a125b51fae8ed813f108a1fac18f540b9fee0a3c7dc540984ba3ee2a03c367046e3e22a02d009204e0a3c7e254038032056aa00d07927ae034a7b1d4011ec63f6c1898f369ec70c441878f62a80341847ad831b1fad4ffe9ff8ecaa233154c88c53ff851a3f129fec62504594fee020815aa5f316d405f81c08387190497c41b9837215f40e153f9897615e62bc918aa7ef1d443a9870d23214fd602293f3813e03529f8c0a301a9) (ReplayFast.packedGroup 6 0x82ca404c5184163142905c5b524154d5e0b19356a29b15448a6522b8aa248aaa22c561290d32b61f68caca83f00eca0f544184c2510296ec5ab25b94ce61899444a613059499c528f8ac24a3a228c5af261110862108450a8fb1734a3e541782d2505a1abc06506ad3a2e0518e8aa92f15b48f8421984020862a4ac83b0202487296fc54f0b564b7aa46c169291927e62b189f8a75b07ac9d6539986664e62a49c2eb231952460b6943498cf0b94112822318cd523e0f89178a91b078c8ce548b8e1a1c248c8916b0ea1132e2d380ab099546ee38791baa9130cfc19a86cb0ddd521e37e83770e4152160f08169034206bc8dc548388fa4a32a3fc9630eba267aa3ec4ff084a15d4381854a880f3e642038f94a8f324fc36b8988a8ef158c2db917ea8eb0f5420e546d817e22d2a35c5b90bb5518e3819446a8bf108c2fe85eb0ad2146c8bf814f0de151760c6854aa8b33d8c7b882f71e8551467378e6ca89f199413a544b80d6447aa24c0e51d25510e1d585a6a8370a3c81941c18f4e070267cc573084610943338cf8a0f716cc83d4ea581763a929b2c70f26c94e0e2b3851aa6ef15d427f84250e0e4d960b6854aa5d705a48b352ada6ee072283dc13f034e4d926f5c3c31bd538d610e82769bdb15c49964deb827e16cc8964c7b9e4a0c1478f495d92b210ac4ae4c6b92fa25cc215898a98cf0d6411f824121d62e8684e83b693ff0f4c10e833693fb1a8432486be93f316dc28d49f58cb64baa44ac555112927464e88c6701ca27f24e8c0eb01ce27d22a1c0a926bd0d4e2e78353020a0b7420e85c903ee00c406e8c6b1bd6301a1a9c099006231ac1a98c7b0a8526ee09182768a87107416e4353806203746358c0705ba17241a989ff03da4e0a1a9c03118d60b742a1853306a606840f68a0286a700c406e8c6b180e0b742e585cd0b9e01a4044808513f228144fe89d1089e155c20e819113760cd42d781a72316215c42d8101104641ec23189f70c9209c41a98ba113ea03ac0e54deb8b9a32742a085c919321d5c97e8c9a98f71504299835b255a31ea6f0ce291c1e0a2c70e4c7b8b9a17249a740d7800e004406b444b808a188c22542dd8062026463e82dd18d7371c7148e0f05160a6470e916d1c690b766358e0105ba37b46f542dd8666150429982dc98d700c4635822f008e00f46f58e0098d71504299862905b93196034810e9747001c0048102926f24dc49c8602974300c42e685cf17462e846358de118c92e8e0188c7b1bc22e8a63dc0310b9a0fb41f38de118f52e8e2e685cf175a2e841f48ba2a707150c29992f0a6ff03a45fb43c98792318a8b6c0a326fd4286107820d077539163448602901f080c4074e3d85ca100a718c05d011538ae2f782869c3f010ca0d4e158c3e3766021822e9b9b38546e6828f1bb13856146829b1c3d382e6e58e0b052a385270cc63d0491371e6e88e0f052e38a23bfcc990eb6327204cce0101321dfc70c84050a8217242a185cf0a6607e46f68dc698b31d6c62c4e198b9a518c3ad8c629b8f371c0cf477f813210142e485cf0efe07e406e80310a8614cc1968de9033d1dfe20285410a661cbc3bf4ded8b92173c0fd808503f137a630f8de89bd717242a185cf0a6651b26f4c26d1bc700f41174dc786620b72629c757171922267128e0f04be371a43dc75716f921de4d28757132d1ffe1b980948ffb383c6e382631c611f8631e824c8fa3389470782531c310b76395877e80630f4c018421797162e343ab8b86824f4e0c52d4099a14238a2018c0990fa2085c3fe85430a820e941af9459041a0a0c140803104a20a241798c53044e08a41518e211c6e38d4093824b290238f419994831c01049e1a085f30c7a09140118e31024e21dc16e87e110f11ff604c85cd0b9e100c3e8c099006216642cb8e2901ba38947158de9289e101c1db83271bea06dc5b6477f8b9a17243bf94751b7a1d6c6db477f8b9a17246bb8d710eae35d231bc64104910d2e6708cdb0eae337a061cd4d1a921d5c6a740c187d632ca04cce291bd61014018828905e6378c06e8ded1c6e026471887d11c3a51441518e3510ee181443c887b11121ff41e681b71bea0c9c1998e211c760d2c06140999bda38dc01880dd1bd6378c31b840504a20a24179863d049601746e387d128a2026401381071c8a0f34060877f0ffd39166f68e371c4a00c406e85cb0a82173429981b71bea0ccc71d872b0e3236f466f86a51b4d1f463e891049bdb18dc018825128b21904a2e82488c6f37ac0188de31c4a386412d8e311bda0b2c15f8e370c6e38726f6ce250062386412d8e311bda1aec71b4ded9bd6378c01880dd080a0a2417987d1220a51446f68df5036e2d2a6f6ce191c4a15042a183271c420d7c1a28cb28fa31f443fe83ca9bd700c42e585cf01be03fc6f68e191c4a09646f54e3f80c2091a71ec5970a82384e17586d09bdb09442e585cf1bc603fc43e863d1c6238941328deb9b8e045c7004de98b32165c1dc4de7996e039c5044cad87ca0fac6564de18b32165c8b64dbf8076023a629c0dd0061314631e948081bb383c712825304be0944a218e1901ba371a48fc05d04951f8e02e824681bb0174019c63d049500c648f8033006203742a08533165206dc3f18df4923f0f4c71447e386661cac2e4945f0793317c3ab8c5a81bb)))) (q (q (ReplayFast.packedGroup 6 0xce2aecc13b112d52fe0af8547297d526e0b68707293556961b2840eab2b35bc3ad8db4a7f307340e585272b294b563b2810125a9148e3d793f9106a148c25e509b8dce159c84d53938a9e4e4a0d9c1b32b494bbe38592ee9b0315646c053898aa24e22470c11111c1461e8e8918688cb157c2324dd38ac2374a633c20918cd500627e9400896f1bfc25b52978aa24a5a427c555109d451e2aa9146a64b154499251a78aaa469a452c2051149575e2ab80e70af1575623f8688aba70ca4ae8c6cb0de9496629a925899a3039c0728cd099630f741f08cb0a8d349cca34555d81ce557425d55cf8e764bca2bcc44f0af1573632e872cab9703ac2be55c9827a4b72ae3cd5b0eb63632ae2c37b06d234b2ae1cd750eb636f2847c0e70aae21fc22788570af21d9484755c18c521bd2620c7050e5d27ae4f5806d188156fe30f95bd808e08caaddc6210de956e63328276ab6f140c28082f0ab6b0f841f28caaaa9b553436c55b3a5c612e2441c373110530ce60580eb186556be03595aeab63159c8c2517380e245caad7c373030d327e67783ed193d56b632e8728a4e71d9408080e7039a072c295927299c7338c55a836b158956ae644821d189954de10e80892a6d56a6011808325d9569e0c88274a6a34d4419a55a585da04caad1d0c5011d52e610794b8887f10fc28d55a181d6293aacfc75716015676409886ca5ab039c96a852b0979566e036810cab3301a491745798f5e040441a88570af212e22bec74d0e9e1a841ec93f9039615f42c2918b25c612eaacbc5ad231546ae301909d235556562be918a87ef1c3c1fb8752a5b311f407392d8ab2701b408453f98f5e040441a885727f1309e1c58377184d56461e392f8ab1f0f9c0d39252ab1b0efc228518da31a45aa972c53725c9143609d850ca41305841c19208ab1741e406d5589a30614842b290ceab0f522c3a755858fba218aac1c62321bd30f661b8757187956060158611043555fe098804702b555f614d8f9eaaf721543e455798806470291dc51b2476460aa51c047045505160a294a2aaef0b648cd557582ca0f740e6557386e20df45a75571841e082c1b1556f834e04e49ca556d878a552aab5c82510b955a62278460aacf018412655658e9a524c8b551cd82ca0f9c8e655638c4618848bf556182ca0f9c421823723d9557e0208154aabb20e43d981c6aab745ec8f452c988fa4b22aaccecd052a402a843c161210e071a173c6e505cd555e8ff81beaaab05840b28ad2aaa72e0c5b9842b16f555465298a4108562922a51c1b32945553e13b826f02d64dc2aa6c5e31109552e2da80bf037d552666980e71421548ea9181ca887b1bb421e8520aa8f02e40df445f889e117a59ec3e107ba2cf2aa2c06101f11426215850924c14ae69eb80d4892711f495c8492aa870e249ca5541887a51da8fcc13523f154fe1f083dd1965130e261854aa20f146c8839182aa4f10a4a93531781ce11f498b81bea5af113496b553d8aa61b5c0d3813f078647e2a8dc37106fa0e245594509aa361422a9dc42b0a1154e63c688448a13154c2d88508aa6f199c13b4ccf8d66333aa97d52f1a3149263889248aa5b039c23e952caa6b0e1c1b88c2887fb1c3c1fe8752aa6708dc66d553182da4b9aa97c6d71b5d54b6a5881ccaa571a1c244531d88fa4c72a94c53d0e9944062b1910099c70e0c1bb8ce2aa4f04d44fc55258ac64f5ca7b5523a15a042aa90c70f0e99203e1f283dd1a951dde40780530eed547e1f283e119b938f61dd8e3d077154761f083dd195d546e41a8840aa3317b42ff86f0aa2f01c40c355158086537298ac5e526290c5683583151fc53d6e7ad8fdd20ba0c0c7b255138bd617f43784455849e115432084ceaa23190413a550f8be617f438994a6a1d309bc8748276aa1b027ca84550b9a960f9c66e550980b203e24d8ca9100de26c2a83c6b90e9954161c1837719d9540e0238230aa03011ca6f54ff843a0cfaa7ec09f01f153ee2f28712a9f3091c1248065223553de2b19101247627e2a7ac209041a0acaa79d02b05fe407aa78c165069953be10e82baa4d311bc93454ed8c4a08c2a75c5370a720d72a74c5e70bee1bc2935c3f724d5539e2f385f70ddd5366a6c8abd07022a4aa72c70f0ea5538e29985a6a9c31b2ca5d4d818aa615746c053b78d4a03a49db54d185025342a6fc625046553763148230a9b7137c6d154d987060e2c60d54d782024c22a6ac34d0da60b6419c54d3889e52caa68c23f0045478e32491e2a99f0fcc84552d3a5a609daa66cd3100da28aaa65c6f31ee153261fb8414a18714dc86154c79c6a0874969d2d3011953161f98416a987039408554c187e61052a5fc1c701be133aa5ec05d011d52ee31486f0a487460c2b29242a973082419a54b781ca072aa5ac007001203e2a59c47d01ce071ca58d2a9097152be32c865f232152b67e8939d202952ae67d86d71add52a610e826ea94f109427f854aa94b03140658022a9470ba409954a19faa41641479016a93f3b6c2838e9aa93b179c2f7866a8267059c09952ff8a6e4bfaa4dc20f04160d7a475d03b2086141c7a648e180b200e4047483d91d623b4011407991c623840114077907a117a000c077000201e2481c16d25e1240648089030045526648789110045521e387870905e14e262d89388a903) (ReplayFast.packedGroup 6 0x36fab62d6c527114fb602593ecada307fc0fd8169253d02561ee836f012918ee27e85670a960d84397863b0cca21f2b3ec1650dfe0facb3e56cf889e12f2b66c59d25e5478638191e0ad9750649a356c9878a103ab63c13b0a155b1641d96c38eca4982b60c70325555afe0f990a2ad6f16cc286415182a25ada909c139242606e2995c0bb2c361e0c99548118ec2204421b56bd8dd656c2b5dc039011a5ae600880d4837716cc09d81baad6f49a439456b58d4a1d22b59c5b5017620dab58c70325655abe080932083b306c40b481e103b15ab60b481e124f95aae2ba91cea29b1ca48fb864922995aa6041819ead4f0394b52c3ed03955a8e09a91c6a96f01a488550ada96e42b4a615317834e02ec98b56a1ac361e7aa62c3cf29895a7e05c810ead3b02140cf54b787c252da3c5c78b10155a6e2b8872ead331874393569782ce459a925c1a724955a5625193f4a0d718a48355693841e082c1ac55e38c12578ab48c1b10e760ffc1dc4873a1b21f2c85785df10e5431e863823aad1f0f940b0952ca3f711f48fd84b8ad1b1c1c2ba92110e56186cae846cfab6e41d436785a6a29b4bfc972813500d24532b45c385027601c4950441387de104ab44c70722415a1e0838180ad0b0f64955568381420352b40d67b178959fe107820d077959f69f481ce815702ac07e567b98061b5c5fd56799d5a041c73153658b9a4d92b3bc16b215559ceb398f78aceb0a547e056739f220a34756538794b64e1c52954aba95635d2accc1352b3159c635992f2acdf1c1c97e515587f64552b36c707224549ee22785c30abe13dc09d85b3234e060436987930f32211c41286f924f6475a2bbc16326ae04e41e187930f2a211c3d085810aee06f2b35c0bb2295568e927816d22ce00ec383856f0b9213cc85192fd09da1634ad1564ba4c2155c9cec5ad2c953f5e7e4939d20193d962aa8161034e04fcaf89395061a41ea440d12923dd0c567b2888106290c5e18b8fd6acd30c0417e505da0ba0bec1888fd8a0bb3f74182905c869f01741a7529788564a5ab33c44f01ce4d6a8f7c5b323dd59960f09228acc715d49965661878616bc896565f8d764252014c0290c0e117428384352b3a1942b2ec02b047a43f483953c383d64f0a297c44f0ac214bc40e871d0eea46c2b2dc70706b92e861408022882f0fbc8a9816d24ba1c1c1729333079e46a420b872f0dd24f7c31e8ba0acb3457c927803b02b5595e38383ef02da0d742ba91a92422186c9b556558bca18f4b29c6f50e59594637e9560a747113c9d1564f8a5a12e2053c3f903c605a4a0b80a703b959360ad819eac974b8c8c5452d8b8e20cc41c876f0f6614b2b24d2870c05454e3839152ac8f019c125564587b6103c898962cac8715b48725095a26a1cdc979407f82d601fc84a564186ca1ea4929563f85ca0ef2b1ec6970c0558ee86b923aac7316dc86b94f6a1cf186439440d1819203440114fb3a1ce21ca794c7030ea5391631e887c947b13fc280859b0b3a39124f5c9eb1e523ecc1898fa893d727ac793830d1e6527ae18583191f5d26c64d889eb00e201ac51e49b193622b82224c61d08911da628390f30ed21b72b1bc303060e3e0a924c16d0ae6492284cd099049a01942a55635a8fe265ab19ccdf19b61d7465f448d891a086ab18d27d080558be7d08ef905963e12acfc0110012023a3e4d59f15f90b861a282e080071f243e9823b000609ea2d2c5a503bd060e1b78182ac5b03acb15c165039958a60f791bea363157c8d856278b5a4942b12c1352725588e37c876eac4301649e9561f82d20684a428119035a075ab0ec1f1237d4a869509388ac371d9408081a725b1124e2da910128ee04d4214849303714c3e07583e1039650b4a58476d82d6078407881d68dbf06749878198828304a428386c302821db436f5619865641d2b0bc61b0e461bc2b0ac483099d584e009801901f907060e08844ac2307b420d560f8412082c137560d8b6a365a3fed4f9049218f43fe560b87a21072b04d4190215581e13b82712c0b017412755f5abea3de28c9c3ff03624aac84585490a86077a170d0d90fbe08f42f082e0814f464c29b81a1033a016401d80a6ac0700f4afbc61f0461540e97a8085095609baa17c50309fa056a723c7571a3d390e72187191c8d4cee1fa841aa0d70ccca815063a3b604fc42287a70371418600480fca0034004afb4fe789964cea7edc5270a56118a0b9c34f285e05cc0ef451d8ad21472633c3ef18ce0b941d98359066a0cdc120823f02921bb437282850c05319e1f78c6685fb0bf47ed90630612418217ec2fd1fce0bdc83542fd85ea0bf47f1560187ea105a313c5690b76189c8c255ff89b2320aafec23705ad57ee37a93830de157e679c83071fc54006afc8ed7052e4002afcc29905363b3aafbcfd11d720a7480055f59f3a09847ca531fa2364c7aa8dc4052a362b42af9c6ff06a157c609c8896abdf11f407484bb23f747ec8ec412f825e054aaf6c4fd0a021bd2af5c1e502d249f2450c6fd06ea4732296c581039d12fe0e681cb0a5614b42c28587097e22843a455e9a4e6148caf3c85727f1579639d874cabc7117421955e18546537a7b2cf651ee20c5c79c4ea1827e0f1c75051cfa39e06b4a4255df8e064bf2aeec687050d576e09d9394920707b44815351a6a2)) (q (ReplayFast.packedGroup 6 0x280ca45c3f32c214afe08294cf0d421acc63489d1191e0f9caf45237880a106cb08835aa1930d6c20d4fa9a29e48dc63e8c9916723254491892518f23ea45d583f9014e5ba455291251936450429b870d29161bb495f878f03ce280c8648c07044a581a95fc61d0cbe45fc60392bf2192079c5015237992a248c492877d0e06159c91b56e998e231e459c85af124624940538aa50ab64de69bc92e89f5331e459c96e92dd631c47d496ed87e6106a7d4cc7d07ae0d941e18fa8add72ce464c8c95224a5baab74cc9518f25ba42b48923124a48e459c8c992dd7326c2ac96e718d15ba60e28c99167216bc55281f9298231a41df83cf07ce57c463856e78b5e069c97b8842abc700b4af152f183da4bc2b6fc0bb2a455b6e3558688a88b19243699444ad9b146cb33c6eb02a5598600b802102f2529ab16c5670e5d576e99691b0a8ab13ac34f545387ce58b29dec1c710ae4e96293918aa263103c8989080857f3fc478982bf20194e8e215914aa66f173431b96cd29f111160248444a64f04f49505317834e1554aed52e98ab64d5a94bc1632b5d48160b18883274a4cda8aed1cd274a4c22879c7f30f3646b23a9c2490c6e190c3a950e38fde0d22864c1630ab64b34ad750c7a6563212857c5b1252d3ede0359226911b04e44464fa38f52072a7cdcc9d0eb2326a7c9c5b32bb131be0d39666934f16d498b488d827631ba445c4db191d21c6036932a90cf069c9ca47c7a40a45e23ddc55d27d11e06207915d26811df664c875d19351da60748763889e47ea38dc6e70dbb1b848b5465180da4a82327d1990305192e0d393a28c571a94af745778abe113c2bb407582725982028c05108ba01d49de85dc8c1b0e5c1cc90fa81db0afc02a90af01da1e043e34001a18e00047bc45e1894649a2219c61d258d0096318825b2191000601280011f350b8602196dd065a0b82000c64b1f220a54144862b009612ac11996dd06423ab47ca8fa31e463e4c30686c300960a24315823305e642f412884a324d2433c9748471005e3e7422c85051cc6041438d86dd02fa00043be888c828318c412e864f28a642ba012d0c7004a3de2014c867111500960128f9d0052192c7c882951d5a0a2430f84ab005a183c02193312dba0bcc1908f951e463e8c7c9817d028100a601280291cc60a246f48f9c8053431c7bc40258c9610a47c88295218e0a24012845908ba00a47bc804727320cb47568e63023e036406984a700220064046815b032a45fa170c0d901a6129c00c815b02a600d62b4917e80533c8c8638f79004a1174325860f1f220a5434580291f6e3e8c7568e631f2a436c08f871b04a2099cb6f8f85091618c4870881910e21932014c64b065e3e8c7ca864b0642141c01a802508ba183c7c882950d163ab473187631f2500963258f91052a431c14480251ef23ab402190db2dba0bcc1968fa31e463e5438d82e0804b192c7c890c70052009401682510c1e0a541448f791cc65b7413390f31f463e147ca871b0c62269c85740298c963e4414a90c7051200a42f086311ef23ab47c2804304ce5b747ca8e631f46438c179831305f64cc47918f930bd204c483a835502b6054c2b481a080530944325860f1f220a54863828908663de475690f30086398cb6e8f951f461c6c01486511e4621b419696da88670944993860f1f2242bc3b4886d10e2204c3be8433091609448638f791f0a00bc13381050f76398a3b4c2510ed14c9e3079454a1e70a247bc8ead1df200f499347698c1e193a325cf9105263e5a170c0350c1e0b843b488190bc221c432550e38e36183c13286d921c61772170c03521e504a609482e0adb7204cb6d53ed8b764fb2b6dc02d08ba10d4af185050916056c00c9112a64f044498647638ec64384245811f2dbd431e1478f90a18300440694fb7851218a499896db1d593e8631890c69a0700fc99349af8bee1bd24d3d4530ca1205e40b80bd017e269a40bc9af0172299a3e7d4e90d3d050e0a180b9017a2de23c7c78f1f5e1c747db478f8e321c5c7d6427f817e29220a1ca47017e2722017d6e12dbe0a247c88ead05220a347cb8f790c4a12ac791802f0d3e19dc7d096e71f46050c86790bd00964ba422c866704a2537c2828f9d05e60c84303862f1f263e5432786c30e3621b443386dc82870a241488f97051a3de431284ab1e4600bc34f96e71f4619dc7d0866d0bde3e6c283827f14a602e405e90e1102e1e3c0a18d0306263e520a1c2f30642050c0948f9284ff3e8c7cd8613051a3de41488f97051218942558f230a0e00bc04d851f0a7215942b3827f29be0c847c98f950ec6438405e80bf0e32272213fc6130c4a12ac7918507007a398c13f832104463e4c7ca866b0ec63e7422e90f284ff00f473186130c4a12ac79193fd07ae09448ce96e904fe1f3c3b390c128b643cc7c2845d04d23e72b74c009000e0b1c07c8ef8adcf17dc19794132dba53a437a8251009600f438a86650a0a3e6c7318f9d0c12117421a96e5ab3a1772b71c5f70d3d1446255832f2dba1bd4afd85110ea95b8614480d8adbf0a24b6d80d91d595b761979396adb73e7c14a8f90876b02141da56d9a17a147ab6bc1e922a14cb68ee840e98c307c4a624c5998b23182953c571254d206e2b887072659185e30b843510360862b6acf851ef2095473156d3a2b2) (q (ReplayFast.packedGroup 6 0x29c2768a9c9917069c596d6a1238d0d6e0fa840506b52a76641810509162cb406c8b39034e02ec54e8c7d215a31a2603c88b014d2a7624580a7153a07c4a4784451d6a136c2158c8a953b029c26d8a9c965b4c7441c87b30f1a301c63e88310f4220cc073844f165a069c90581cb077e4d22596c0a712461714530948f2cae2cd459684f70aa2323637f81650edd301e0738923014e15b41f29575268e072c60381a7165a31e638392fa974f157c8d24a01889e5a3a38fc0a70e3e13cc501478f87c24c5a38fc0a70e3e31a426d8c8f01d213b464196e910721e3459c91d912491c7e053871f18fa13b426d8c8f0b8613cc2738a03190e1e3c5008c83089e2e9c552806d071232045d580d9167202ec6e98c79190b1004a724ba7814e136c64781e516722eac07391fa954702ec0dc87a50f1250523c7c7411246029c2738aa309da46fc5528c9b014e45e4643871f18fa0e243c74aa3814e1644a908c7909da175c05385b90b6e1d044918c9b190e1c7c63e83710f1f1e3c64a842b190528063a0892319351c7e38f89d1ac32280a38fca010e3e029c9d68105154613b474b8ba90aba533c63480ff174e27446428a9d00da421c0d38b32990b04145518e97299e029c9d6871f09da2ea4500855d18d203fc6428ba78d4204140538ba714e2113c074806d097a396441984e70d724a444118ba51e363a542479568990b2a8c5d4871f154a3206073844f02c24b0c8d84ba9814e13b46414aa38e3e029c9d681f109b62eac08296009403029c9d6874112462ea4b0c8a01154607c4a4784e709da324c26d8c85088a32042158cd101fe3c0a551c7411246586450080a7275a2ea438f84ed154632040b091b10f2604043b292b51d2e3232222c445251206623c7cfab2626110c30e878e9d2f136c053471f8e3e533a59bc16526b527de05d8e908e3f029c38f81f12dd91c7eb0c80a7275a1acc07f874112461c7c5388aa31356274438e86bb09ce03645308e9701762a6a38fc0a709da1acc9d6874112461c7c5008ba91902323403684e7218e2cda38fc0a709da4eb4359874112461c7438f8377229e27dc9a6561989e6029ab00c0ff13a23bf263ac755272d31ce2af960093ef05846398c7513ee58060369194a69b2ea49a68a70abff082c104827099d716cc8e546f78b6a02ec0d386f719d54c7e98b840d1f2532760ea80fe924b139c6434923993a029c2b6892512461c0cb2f872e86af0d5c86ed0dd263d01de2a8842b089e01daafac6d324070dbc9015539827601b49c495392829579e38192f30d761cbaaebc1a71129012688094770092139c934546f82d22eb29a7c1a708a244a40e450af80de19248575333834e02ec37f932302ca0fac3d587ad0f421fbca37920b05fe0c2c1a651498e0247da64cc5410a7a1a0435f41a383460ef2053c0a71931432636596189f1f16443444aa19f1e09847bb477f82da247c0d040a7814e1dfc63e90c9269e3274550914919064ccc50195d703c62ce45d585af034e21fc42b81012d4e31a2aebcc832666280c2ba92831246249420d83d92bae47dc39485450e024bfc972865d0d76180c6df80592c2a323cabb948d1755575e20d83d9083a301c641806f23ca52345d595772bea323c32484d5190e16b443f885710b604044118b391fb64c82abbc0e72bae49ccaf3533389be323c0f6841b07b213ac6438925124615d4b0f8bab18d21a94075926110721ecc25f52838e0a195c39751e5865e504a8a4c0a7269e198c39490c922b215243bf8c7d193a456c63c84592bfe323c2788a0309c6321c8a4916727322a84afa8c06a29316b40f18b391756069c0b283eb285a52ca550c0a7269e432497e92670cca2a8484bc4e3212d2a8686480a7269e1dfc63e92fd0e0e31e464e8c8322922a842d78b38a2934bf42a487072292459a550c1e310fe2ce45d58aa110ad425e2a4907d01121cc484b5149a5fa499c33287052732581a864c0a719322a943bf8c7d269e5bac64e8c71219231e48a48bab23ca5bc291bc3f12bb147960b18c7d06b6079c3758b3914061ca493385af0cc6301c6418373258945268648c790dfe058c4918c7d07d60f3c20e835b0dd61ca49338b390cba301c99191e506e655da864cc7d0e0e456c8918c83192a0d6c2d590c922922eac91b9332a29301a40388c0724ce1994941841ca1931c1c891835b18fa0fd40ba960122924322999c161234e1b4c99991a8a2f745ec0c056eb814e3264552934f0efe5bd460396eb0cc6320c038837f167216bc09c817f0f2e216c43f56eb954a5bd4b758c069107058c44156eb86fe0bcc59c81392dd6159c3978707259a31e2b75c35b2dd55bd65528c7d0cca2ce49668c790e0e1cbc2b3835b2de70fbc20d52cda59a4ba23f2c7e50f29432663e870707ea448486456f1879e1072b77c3f508295bae0ab8f26abb3079c20d52b180764ac295fc1ed08393ea60ab8f668efb42ec10c40a799323ea40538c7d0efa4afcaec56e98d421acc647934518d1576649189252cbe1ca295fcc991f52029c63e877d12462494b2f8c991f52029c63e877d0e06511c55286d325ba48de09d8b38814f101428280a706b648dc8cf8baaa46f48dc501914f257e31e291bc4050a0a029c1ad8aa50b5648dc20e83d907f20efc5d595d91671029e8a78c79124624940538bab257e) (ReplayFast.packedGroup 6 0x69c073852325aa4ef2a37c2f1077951660f99178a39716bc8e5543d889e25c29f3c13b1e594dc607488fe93371d644cd408783c205a4043535b86de46c297bc7591349230e97b88c2a69b16eca2f532793f24e64a3b45a58802445c0ba85a4a5f7093ca2752f780da01ac48b52f1ab9624ba830c8d900da25c27b1cc95129d262e2118135027641844c54f039e063d8c17d83052bf14b0e2ab96e6a56b198c0474c87990e3f2a952c5410e550c5e17e92a5062e4172952c2fd061a4172948d2f726413e961878fa4a51313c44b85281801e008400e8017293149fe2ba92fd0a924bc2938c9970b5e23da4fbc0e713ed499685181f31175490e2738976a41b0db420751fb89e622ea1dac1e10769478e0b4947ca38f1e8442c9340a34b1e84ab65195801e008400e801700f220f445488e911ce058c1b78555236201b42158799229b2094ab450fd8846003c01085670b765b348bf50ed89ce22d225cc06d0971431e211800f004227e4b339476a177069c8be91e8a1731c1c74b50618ace1bac28f48718dd621c27f1c5690a3512f60f8800f0042524425e815a9f3716dca2f4f1b87aa53ba438c56910e13c0e7b1945905f20c0c7f14e978b9215b4a534e5984da580a64dc1e72675325e0f8841c992b1c1c2e78175294d324e0d393e72641323e2ab91d6991321f41b0468f8cde184434790bb2875321e768828d201d320e33e943c98ff58248c54c77880a3032639d4192b3531c61ea80a6981b3034ae18db898db084c7e34c69aab606e2606d4731aed2eb60b08c7297573ba438e8ef29753048406c4ba58d3243b25a3c047065a08aa5a0c6292ba52cee20a841d022e2ce60ea9508966b2d045a1842b168d2cce36394fb0ddd2cc60ad800720c12cbe02c959f01f92ab62a884b9889e10ac23e9569241a12e2542caad150a01b46064aad80d601bc5564aa789c600ba552cec31d9a094c75c4a9f86d204e47934a9b83ce1072538c26f26e209da1dac1690769298641a9260940b431486b808a909301b44244a0384a640c24fdd6b72d8e184caa649d18e0e1c7a4d5d1c903620ff439d90b90a8658fc1eb488b8e160bbc1ae4871829e147a410c14f2d791c7e2b692fa8a1b1bac880449590521252285d0fd287512f61e78412814f029c5d4435b81b23ad2053c0a706b6222a23bc06d0aba05848ca871d19010d6e227835b0aba1c7c053850d08ee142c0368461103e1d942738c6901d212f425c86a508fa3222285c71f0a1611dc1ad80a70eb231f459c8a0303e645e44108c950b6a11f4227813b2d8a48ac94086a123c511de23b89d08a17029c2798a0488ef21c4286835b0aba1c7c0538477026a142c2b789ab167616d405d96b3229620a40348765033e4c74a3749ab8a1a0d6c2ae80a70eb231f4b0e81f10b52066459c80692cd5142e08288710916036423e850d089e0d6c2ae871f014e2a9c53087590b6a02ecb598c7d229620a40348765263a12e454d967888ef0d6c38f80a708ee142c8bc89ab154e29c43ac81eb18f926ae053917906b61c7ca4781e518fa1d645d6450b90e21434227835b0aba1c7c4fd850b167626ac64b450b86b6029c3ac8c7d2c3a16a459c8c950a1649fcb5949fb90e21434227835b0aba2a7c53089aba45602ec38b931a90e326ac05344778a1a029c23b887113572ccc5974871a63a20c441586532d664e2459a44778e3e11dc59d8aa7034e2cb45994477814e45e42db850d06b61d6423b8c7d263a587441892a514c114361ad80a7085214348bc85b713f204d44fd88710eb231f40f9961d15362a945308c8b13552a96053850d22f20d6c438875918fa2a6c0f9842913f204d42ae87e914052a6e0f58baa90e327ec053850d22f216dc38f8b3b09e628145528c7d03d658745d68871154d27ee05384290a1a27e409a91790e3e11dc2738c8888ef2ccc227835b0aba029c3ac8c7d03d607cc2738a9b174a11dc4fd450d814e31b42868b350856139c5984c6d966610ac64a4b33814e0d6c38f8b3303e231f43ac8c0789ce366a599c0a7237e16e4643450d814e143454f842b165f139c54d450d992a10ac286806d10412a961ad87150e3e3e6a286c50d06b520860538a0309d2321a286c13b0b66157441091d70e3a1c5c0bf91450a19208641088270ca61dd493249258b66157c93896c686b70d6c64d80a709e62cbc59980a722f2139c2768c871672320c5018c95180e2a948a680bb12492cce05384f3165e07945524b2f965e029c27384ed190e2ce46418a032a723252597c0a709ce13b48bc81eb03d2136c63e80d9190e2ce46418a03191e16d405d855f00da452c21494770dd631c41eb83c306f63b82492c6d30856154498d435b99362eac053835b12492a76073967c92474fa43b7858119210d6e1ad89d0911b1bac024c0490e510d6e49185c5014e2a740b0835b111a039c2768b2f0abe113ca9694b3252a1d142c0876e911b029c26d8b3290930dec993435b92462a740b085290176069c24588490f561e54991932112460f9463e816106b604d45d380a709da136c63f435b820a036474d80a70ada04e41ad91010dd6136c636435b827605ec053835b111a31dc9b185da909302ec24587a12416471c0dd83bf026a04e40538c9518e216dc37592428a5316d40d385c508fa52cc648955d0a521eac3a18848953b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c540b488bd118615bc911950e918722f4488948d0b7201e44cd895e917b24442dc83ff2442265a2dcc5b9122122de37e8163108d22be8bf83330a3522ae19383290a41193e211800f0042054ca89851e8c975b449e445b980f21c54a3f80790eae26941f881b1003a005c8cf92b303ce152407e81de89730b949a8407980f24a044cf864f1306192c25c85b912ce1c0cb6095e51d2e0f6435084ed02be13cc472895718de22c22dcc4b90c9e267c4c1914311f2069c2dc84e709da25f44b9844f296622f22dcc15f02ca42e44aa44b9897216e42eb864e9153230c45545b98c9e12e4007801d0b72231406a801700f203ec3a0898311521a9445788ad13ee237a454c98311523c1407380eb115922a62fc85f30d6912e63258963133e193c4c196bf2c3a431c25c8a5311a6058427388ed0a5225d225cc99f0c9e5874b5f898311aa22fc454855501ce22dc47484ed0972239a46ac64f133e49940d3864f2c3a260c45b89772c3602ec3cf81bb11b122de273864e8c9722dc4cf864f0c96260c2e49377229e236c27689d112e624841c28c81117b13cc45e48b7933e193c32589830b924ddc27984ed09ce22ec46c8977140225c2457c4e7125d192e4cf864f130622dc2768945115e255438196852bca3a5c350892902be192c47148af89ce251c276894509e622bc1f280e7263a20e43d988e3119b069c0e548b78c9e260c47b90810f5e20d48fd84ed09ce25dc98e897080f301e445b8996800300047cf48b7916e23144cf8983001e00842b68c9511ba0794863815511fa233446a856d192a260c007801d09ce13b406a91952d62108c4be8c6b12823a9246ad6b111b523362b68c9503ca23f486388d5117e234c27384ed0b66233c46680bb08561544830914a91ab431c2b68c9511fe139c46a48ff8ada325447e800f0042431c0aa8423003a23fc4a584e709da04ec06a8947276a251247fc56d192a23f40b1836f0dfe431c2e1800f003a005c27384ed01aa023447f89751b8225aa47fc16306de1bfc2e184f70aaa46b43c9943d108d23f686388af14a6229c45490ed06de058c276884f1165237645b88c5133e15b464a898311fa254c46c84e709da428c1b7816322f225dc4b888dd109e262246ec5b90b6e22fc46ac4ed232922de462899f116e108c007801d002e139c27680d511aa22c44ac895711ca02ec46e81e51196431c046806d12ba394a46ec8b112b202ec211917912ba3ad246ac01d002e03f4a4848b780f2257c1f8948d118a237494f854902be14e403c88ef11aa22dc4cf898322b225b403684f524f643f44c248dd918a007400b80fc918b13cc327c99700f3267c4c185f90be601e446e88c511fe240448396b10d6a193c484d15102364722327c5ad2d6213c44b985570be6005c4aa824f121207848c588db0c9e23e2484d6b10b5a13c44b985571276462c42b87652906037cb17464f9282193a483d6b1246e259a480c8dd118a1d0491b898a91ff23fcb58897c91ff260c2fc85f30e821d6c4ac86b5125e1a940f383f122a23ed449783e9128d23169408983133e01e446e88ff118a573c4c548c5a28613c448385571212565c42b885902021d943d0948301d6240449d88df118a4c8cb0883ef125124060b088df12024c8449383d926e524264be84bf125d241e4b984bf125923fe27889830d4223fc484964b120d23fe27888ff12d2155c4c185f90be6244c3a086b4922725f4381873b25e123fe47f8982920304e4ac6924a91ff1a84b25928891bb267c4c188bb11ba23fc350898312264a0247fc5f90bfa17cc2f589112b9e269425f893691bb01e447f8977291a23641f885ad24a2216c3cb88dd12a64dcc49f92e911ed23fe4cf96b1131523f60b4801d002e324223dc57108f5237600e8017122d20f61e88414897f03ac35283ed0a4612fa03cc4eb1176260c4cf84eb0ba220f446e807911fa23fc93889010be6005c27189732aee423c1ec815f02ca2554383836125fa092a480c8ff1306138c4808913a77a23da480c7472aee25c247fc8dd250123f68a181fa80f3005c275801d11ba03ec4c1800f004217cc72e8ddf26ee093c77b92310a9223fc03c8901046e4bf447e4079930623fc72e801709d6007407d85f3049e3bdc2fc891300f21ad49d8895480f317440078021003a005c8a1873b128649c403c83e12859244e98485230d42579448948ff9cba174447f892926e224ec8a1873b125649c446f83dd285b069ca169318a6e30facabb84e3125948c64c188dd1cba005c275801d01f617cc2fc947d0d6a48c478249138d4a0b24489957709c625ca918c9a50d4a24e272ec0e726e1324607e927c91bb478ca46898a907b23644cf84e309d6005c46e801d107a245e07e91c8907b260c87e88dd12a6156c2e892712316216c3cb88590ca6215c2e1800f0042007400b8163122e20f447384f7089e5ac442386ff11f1245e2ad89170276262248bc1632b5e2e9c4b589172d6e242e332923091bb13ac2e8898324e243f4271855b2316215c080800f004205542e881f7002e023446e81611922423c0d388e691bb241c46e890b00da04ec72e555d8a924bf2aa6c3d9264154e607596a4a9f716ec9c154e58276060a4c5c9630eb626924a0c13913162502a53c3cf08314d2e0b081a7269552460d893c2a8e70fc49b953bd8b5e) (ReplayFast.packedGroup 6 0x529a4fac9f50e51495ea3b925722014bae0f292eaa6a30f0c09f91ef267342449c4499b87fe266a997c059098e0464839c0a901f91dde305826320e509ee33a82c104f5097612e82c1004e1dda97bc5670a950ab631282ad0955429e376918294ff0dac53f47398e6e1ce485352f1a61a001c9e945278f3e149cb5752af800e4aba7dbc13906fe3eda977d49b12994b2e2ba9282a14741ac851529b84820d82948c56d25054a2609f813915b549ee004929aa4e3446c1b15265884a01e44a18e1f0d66133a925c90b25b9490e09e8b68a4630e0c09e86d71ee148860748b4aa3f7558c35f91f98c3a186c8bf51eb8a46072a8e1d3bd236f1acc6ce519dad2625428cac4d91a0131ce63990f4a30f002c047516983ee106a87ec1610ab6248287ac5af10fd43b61448690a17318a48c850a7a2d24f52851d0bf0c5257ea84dc0472bed423e4d38d3ea11304e449b505d9fe20b2c820505785663fde9cf80a69f6b0ad47eb80a68d3b088415982b50d3a03527d2ce7d04ba40f27cdc575235130560ea811b03f52e3e60a83eb171d3e1e32b8c0c9eef0a9c05344ff841a140427f867d23d5390e38e8e429ee70f3c6064f65853e029a7a1c3d3014d3c36133891e90ab21543534f058b3a54a277bc2ad014d00fe01f95829923047c15b4c0d981a32422f0c0450bc13ad615b80a69d4b0104a174e9f89fa140c01d832b02b53a766f9817d1b893a5e29894e28d5355ec3544e839d063a5c76382931d9d3a5e14e829520193a0e76b9015052240fa72ed5592065394e867906b22fd392631095ec9c3f005c00e80f8981b1c546068c6f0eae35c26efc31507263c0a6e0c551236d33e609a9388992331bc6ba4b2d965a1cba264c5cb0a7613242d34c6f981a31ae3ad87591b6d21e668e87591a3d0c5618a887926723cec1888f7298c3356c2158d6e862f1d645c642fd862e417417e4b578026006407c4317acd20c5a43cc31526720c241868f428ecf1d9c43c47cd8cea0b043e64b2d8e0e1c0c20147cda8b61f3413d4ac3875a510a501c70b21e927dea4f8ed2935f3b347e3828d2015266e0d8932e930b552407295a09307110c9899698886b117421a497d813e0454263806101f925d62d98f6480ef16c403b47e98abe1fa24b9c7392db5185e2d69328806f00dc30b496d8aaa5b1a4b5c5632c7125a607395e8914b0a544524967822a5a524aec1112a19255e2aa96b692ab1b1cb0b494f8b5e58324a5c2af1c3d02be057952a928f02bcaee49458b76426a4a1c4df00f1250603c918692771cecab249378ac2550a452c671114924d62db9524925f0cb40238152925b44a4905492b8e0a18f4a2349298bca17c4382865b124f58b437a49258bde093a490c5af2521246e3c18789020221749fc4917ad9621fa489c3c52a8d241e36991f8920300e498648ff958604ec5ab48fd8e7a4bba476d0010576029a474c0390146047c069443f8b7610fa473c8e721123fbc473c8e71cf6097481848e784b6096474148e391ce238c7e3825b1f9d239e7dc8fef04c23fd2471c2571405237e33e910c91bb179c4d748db9d3e3aa417d8e9c91ab1844a1d48cf9d863b641658e9291873fdc82b82cb1e2d22d67dc8fd305963c1a459cfc70e3a3f3a458c3031f4922b614f93988f1f3ddc7c382f71f11193e042910a897315d40f192e083a7056c011816b1d0d01e603c8715097251fc0e945b981d60f840e541d380f2074c47b84b9034e17e42fe85f30bd616e44cb896311b20e2432789890f1e24da327c8d90ac2108c2fc85fd0be617ac4fc81352a860f8449b45b9932e260c03c81d311ee12e42b781a709fe1094279896325ee22ec9b284e701ce54fcb6f8976897b0f3c2fc85fd003a17cc2f583ef24ba4d8c172945f07661bbca4082e513fe0a1a25cc079097a21dca6786a107e6453c2f984b903a623dc0d381c51306007400b85b9129e040c127893501d60f9c4218f0d0f5e08dc41a891b2d9e230a2dcc079097a21dca6786a107e6453c25c88f703a607144c185f90bfa00742f985eb002e4ef44a989371176040c07583e703da3c0225cc4bd03a623dc03c8715097221dc8a085370c9e0f3ca608876897312e445685b911b122b68a788768b7326242dc89528973003c01081550e2a17f4a3c88d9132e12e44c492cb12a512e61e784b8914f087485344bd80f21c542fe85eb097a1bbca2c85fd0bd601e438a84bd0dde3e6c0e988f71306108c4fc813509ce13b44538561116a11f464588b3115a113c07594b12695229e0d388a7165a233a25ec4ed084651dc4c4842328ee23dc4c1807903a622c425e85c309ee154c4b8844f12a61bf40b288470ede20ec3d691db264624fc63089a4916325c4921842328ee122c007802102aa108c4c4842b116223640f993e6916b22d446787e912d1234e05c946c918733e44b648bd82ca11f4075844f0aba593a2dcc3772385074e0e985b9132d22c646c88bb11ee26244bb897120c2113c215892483a713cc03c8911117a06c4461853903a6234ca35801d002e13b445880fd278522c60078017011a007406a88cb12b223944588e4912ad234e03c92f71222230c462c5492565074e2a481d3118a4aac97b48c39222007400b88c307fe41fc94f81e901f9230e48888c3118a46744b148c583d6258a461d2f700f122f648885cf00f2)) (q (ReplayFast.packedGroup 6 0x4a5c9a98882ac7f1cec935531981ce113c98c563d89ce122cb1cc0751b5d58b61ba9560ac3f173ca4d93772d554cde99b80130495470e8e18a52ac3307dc20e473988021ce488b407580ea2e0a65cc1e122a125a699e96a680eb25a403a8cb8ac2f1a4cb1e4c89a5fa47241fd8c88a66f15d494192fd266d32e665c8d14914f0f4c10e94a904e206444534cb9ab2a5ac45fd4987ad1a0d7203ac07512d2345465c95950aea573c35986af0d5647c403c898722e932e6b008cb8a66f092c48f80072c993ff61e18d1299733ff41df81a72b2a344cb6095cf07b21a843599619034e349c65c8d6324a6148e07585229ffb15d4aca95df2d824cdc68983d9034e585c7fe9619ac82350a7fecd27197230d41b382371ff9585e1e18d6eac1b1bfc1b3956098e7133c03c49699b2601d463989692c13453caf44c73acae25a6a468c732bd2533c35086b317f6580c7d681ed14a625a46ce56039a860f9c66a4c73a28636d4a4685af1a862fec991810110ae21fc2718d8280eb2e0c63980752c0358043a09594abf304e41bd8f6698e72bd403a95f918e658068a78db498e745448e481e70e8257a4529870701be45646398d82abf301d457a94c587de4dcca6255e99b6a1d5c6d954c5a29e0fbc6da85af17f6344c66a83ed26ba57c203ac0751b254e360b083e12641033606380cca33f2fecac78cd480eb174403a919f03f25654b588d14a6cb0f448c9519f80ea350c5c18af5259a344c1e7937b0ba213ac0fb4f2ba3265a426a2c79725d12a7e8cb915880eb01d454f88c52b292a7e03a936500ea35140ab919f153d35166a183f126ca2e0c57a81571a2604e479583e919a92e1605c81b880eb01d457a8b851a2b36cc3ae8d6e970b5654b6083d917f643f45c14075a71a01d4a628db480eb36d4b768af51ade2fec6a18b8300ea344a54fcaf71a8a2e1454f8d14a71b1d045fd95552b2a4e346a18b8315ea4c843d6879725d25bc468955dd81720f1c0df507f90c61e349e448c5918a41fa96bc73b1fcd1fa609c87e8a10b42149474fe78362173c1ff92b31fce422a916c56d2459394e2af9394951b49d496b883695172a3454548af915e394aae9c0af158522be86788aea9ef002493d94f6ab970e8c1d09589815e169a729c7551ca65374ac444c98ade07940b4819a8157018c29d85a7099202aaae1c4a313f14a2602195f6a4874a249218a64ab5f1ca4606547b987651ec63155a1ab420dec1b28a86ab43308c1b48a88ab070db41bc9582ab371d6c68f558dab2a35aaac1c3851565407e183901e98b3560c62c55878cca303261ecc3d1871560e3ae875918b95536a8682552a9955f62c983ba8e271b1c389557785ee0bec7ea543da87a501297ac1ed25e94ffe9ff9008aacb5284ab29404a87b2d1c17c943caaeb0be45a3556585f62d1aaacc0070022036a9dfc0530c624efaaabc11d0839553673e828b1ce9552674d8e4b02fa3b32028c02d00a1551e81d8ed305224042a56c12108393f5e0538fd19fae52b47e882931f8152b67eb829929593a0e74180a6aa8740ac766829d206554ae35f886904e1538e32c8602a92b538c0534b8982c2255c41d84150202553257dcd4b19ba30046d88afb1712069c1f3949512ad54a62d88dc0aa4b1584ab75513a056402c1458fc6aa1b3fc41458feaa9e7003400f8155297145968b288cca27f255c89f93a89e9353cc7a48f4aa9e753cc7a4cf4906160be48104f499e9a0bd47a455039c5237441488e1c824b4e4409294dea8bb006400580daa87b3d14a1e8f349f070c4c7c1541bace6029a092c03d024906560ca942f28b9070609f85b30382476a5a3d41b1f8d02061158b470101527635f84f12939538e7bc957d1d59534e01e8de9272e1ca2a53cf491eb20bec7a5517f9d360a547aa500fa9be397276bc53722fd3906a0991a30e51389638391d306c10a3e76b828f053659d2147ceb9051e3b1a710d00f1f95372e7208dcb1c4a0bdc7104e419c4a383c17b829b1c8150c6044866904ed46a62ba86d323513ce609c8f38860750c4a538f4b0606407aa53c30f05ee3d22a18cfc728623cd2a4fc0190016034aa48d1590125403e824828f201d500e0049402a903028c889547d8076054aa1ec279287951e618d8f4aa8db187c2554f3986fe3ce2a35c6292661517e01e822aa88710ac96f543da8360c3ca1dcf45051e3d52a0dd41b201531a61c181390ac231a294cc5e5253150b61e880a69f5b0fcc7cc4f8199be08dc6a64aa18e065a6a12bc25715423e2212bc2571f5a094c7c0425784ae096c7be4c09956232cc5dc8cd50ffe2d2a5cbc06d172d2e3e88d891e95232e7460983ed18c516fe2df8b8f18112a36546842b152102060f6808103311d2e2d0874b099d24b64969322a82f0594a6953e78e76561a9eac1ed010a540c137861f04e92cc6b098b30a79302e490053a582ca248280ec3f1282d21760cf819902d207ea0e3c7830f12040442e93a5038d405639d83bc9daf3f4480a828d1dad3fa686e835e9f87555c2074ef1850e251c0da85a69d93069c88c4ebf9de23b247e182951d7d3b2614d828f1d913bc67788fe9051a40729e1d07922253f9e29e8fe6a7634ec49e1902905ee3f529e1c31105f63f129dacecb05f63b6a9d8d0371f8e0c1480f52418ae21c0c92053718a7a1a048cb536587e2) (q (ReplayFast.packedGroup 6 0x6b60b485cf0aea0784a428bed035a4e3a5d7c3e107b62f5a4ffc40507be32b45d749fb85c60d7a442c6350255102e1ef95a483434c7c20481a70b6606f43d187970aaa225c20591e880f705ac03d81a08fbf208c7ed44658c92119236cc21d13fe479c19a467386da40d2171c54b2236591a095c6c30aaa17142d984f713f61b6439a88850e921f7c33982e30256162247fc13f11fd34165ce836d17a92fb60b485750e0e587c8af9659010e140c0988fe897a744ec9c44bc3848209c250dcd9b1602213c6c649878aaa5392427c16306de213a3ebc2e50e0e15d40b6835f22165a743c5c92b123d1c36383816d130d024638683c31f02524c75f8a290122136c273914f0f1637ac3eb478b878627745e98bf5176e2fb41b283db01d2103c3c591d88e1b3e04a498ebf14521c340488bc31436069c26d84e7229e334465896df1a093e062798ebfa29e1c340488d1d07863afc6a696b906ca1e0269ec47d261d1c36a49912f0e1934d626f8da69227069c840912912251c36a49870d0122353439d8a2909e6300c52d81a7210205943d687af0f1234d46cc84db130a476269ac5c709ee13842698d891b4e15442279623263128a60f292288faf34f451489a71a691c3675f80910e1a35343eb8c02914f14dc2a4969c8faf069c0b283dd25591c36048850529261c340b4873b24520ffc0d8929f23120f4c4cd8fd702e6037c13c82d90d42353466f96b9114e0b5462f87d71f020db48714ebf812236da386d4930122141405381690b9a1cecb3283ff03624a7c9558fd7232659fc4cf96b90a7a1c2438686b321125a4475f8b90ad7335341ed8cdead6f179432f9606a457113c9154ebfa5e20c84b0b8ebead5f3b4476c82c91d85560e0a596a8a927453c0488afd0122560c048949309b623140f48fd70d42139c66f8a5b1b4e57bc6cc5583980602546a6549381222bf4ac1809129260f6498f8c02a92710140fc94931f295a961b78d4cab071734202873b03624acc7eb88c5182e14f40ff850509d642228ddc1752375524e2058f98a28b16cc8d6914512d94dd61438009045d477602c9072a3ab07fc462518987a65a4282ecf13231240327ebc3ff2115306682e8f12982f4acc1ff8549253d2e461ff81b10779278e5c889e3182e125460c4e098072567c06a4091972602425e5c0e92bf92f2624c84a70b4d2ef615a928905712e4e39d92f30e061aeca2346df83f61b7a571c2b51fad2af61478eb495674754704409181222aa639d8a87a5e615b435d90e488032e4c5e4968b179502460488401229e14140ab96c107b210140e281f9263e1c0c8ac8ae3155204fc6f58f272b060f0c5de8a8695532af455496e715652ef6381915915c65b041ec931f034e499c36988991581100604896c1177a100420281f9150214140ab813b1e452ef604896b1067714140ab840503f20cec53a8a73027e0d94793433b82763c9c1bd836f1779024619d80908af303ac2bc85b886774dd419d4acfa3ba2b3a9bac6d3038a1414ae786ab0d5e5a848ba94f3077e575c46b433b838a1414a4996a106764dd2b50c42724c95a6e20096c0ad3308dc1b68feea3bb0db4549433b841e003400f820902aa0cea47dc18323ba223a048d5cf0d6601e43818405256607e435786ab01221ca4487917481231c0c8ac95cf0d6601e435786ab229e4acc32e86650c6e02448ba893a81230054006820911f60244b6a446988d24372293c1a723de149c44c5695943a37ac515560996621322632c135036e319488554c58e76445aa22c2d50fb2202260dc36d06ca306a8ffc59f03ad470e8f791ff2b4942262de84ca9fc30f0c5e24e9187863462689d17511fa3f843014bcf9b662bd45d98e9123865824a6284db19aa453c5e7856107122fec6ce8d43034e4e340b08937211203ac37e95610f5a040409a8d13210e315442587ef100601a41a683512d920b6411a9445014d58f62798a52979f0f6c1f08bceac1336cc8e18bb31d2253141ff84db118a422c0f486a109ce294c6c98cd52bde3672b01cd151b5951161e9821d04e6511419e457f8b8615849d3844f0f261d942bf88b6abd30decab7521982c60dbc1ef9218a98b1d646da51c3976635ba748cd151b5d35ae68a8d6a999b0ffc3254827878a029a3cec79d104d2ece5d98b828d13120c3444bb397665314a468bfa838f530c07281c697672ecca62963d1b263a448e195e914a6450c6a18165034e364c2da8db50a5233546ce8969199957a67488d43034e07b420e841b077e0f441ec80a724a644a4aa551c3a98a2ecc74895e9299e580c3508fad03da470a748d6572c112ecea62948d1b5e07c426d84f317f6107452994c5291a03fcb1e8d9301760efc1e88bb301b20394748568f8cca0874b034c6d86ce31b2b42c16b0341333626c8d8297672ecc4d38cccaceb07b4a3a54c597062bd4a6296752cfb0fc40f5841aaceb59f4a6284ed2c7a294c6c98d8300da136cb3a567d89e65312b3acd9d26562feab35c0072d71125605d85b508fa586c24a4b37889e03ac59b566989b6269c6ce54c59706531457a566786fe0572a62d63d1b2616f46d794c507e24b5c91b8a530176589c42d88630f2e1e34b338d4325d24dcc6895667abd247248ad80df2b26360aa62cdaf298a156c5fd81612c062482a62d4c51b5d593e37f9560ac9b) (ReplayFast.packedGroup 6 0x10062ba969d03f6459a19dc0851c6908e63828701174904ae98995ad088502563ad8bfe800b021c04886130eb6024404382390c26001438380950ada139c276872f0e561924369812b07ca44fc5738aeb00ee10c2095ca8117d22e74b458bee812b2ffc1f28af9262e0e1462d40058122021c11c86130a0a04ac27384ed000a069c1f2809515a62a5c37f836d2ac2302204ac095262e0e14616400586762a040028bee8677100453a412b82560bcc19d4613980a2c040d0c13b034108e60438091109e08e4309875b1329184e0488087109e08e43ad8091010e213c11c86130122021c42789910473101408281f50a0a23fc49982391b75213e0438091109e1d6c20285d103f2141447fc99902ae23fc5808f2706f6566a4ccc99913ca2c0498f8c048db30f4c36c49e585ca1c1c33283d929d61cba4ccc5d124ce2c04afa8fda909f021c048884f13322654309c50502ae021c0488405080625bc19d84ed24ce1b4c30992032bf233b219dc33b025626d66f58d4893330244043884f132226564e8899512162be44ab883b02024ea45ff499587c60f945da499185e6021c095856d09da499c94186d32d1e209c30995d724062f52309c4f30c2525be1f189fe825704ac6a4484f909e24ce4e88dba909f141493386d315f6015e27384ed09e626d402b8a4a901b02ec42447dd8cca425a3c2cc1b18520de4674476f87c60f7c657415d8aea4a0c0b4815c83af02fc522415d8e0e3222043c15d0a0a021c3b7816903ca46d42c981d709b613b42798781966213249808b2e8edf05a40f291b50b26075cad184ed09e615d4975928325c201646df926706623e5cb4788268b0f1e14210434786da0b5e11b8ffe810f0574282808722aa0fec3864087810e024416b83470eb63a4452b8d191a9204fc37f83df19b6102c8e18803100a161c44d87a10e9206e435280bb0beb368c26a8d96868f36ec6a78d1f07860d9467083db0f010b5e043815d012217d43ad82d70aea352466d834718b60db411b928304923fba1a3c993132e06c42ba85cf0a0a199426a85bd25fa4a0c933853d22ea435464c42d78eb615d416b8a5718b6368c6a48cdb06da03a411b9283049239cc4278f0a85af01e40a281690aea1994ac18a571b46264c6a48cdb0c56365c16b83bf104e087434d8271056a581c1218ba085af03a435283df0dfe171427b84e31b0e154422796cf106620e43b7880d0fba103c1a382d68beb17d4499896f1b75260626c95c692df153c0b485750b6629746cd918b10c61e34a0a8069033e136409a94431b1924ce2fa8dbb14ba366c6d58ce1123303a42e945f589aa05a42ba85b30bea037c6dd854f1a9e297467083db2316218c3c6810d00d2067c970813503aa4b7c2718d8d122e11746318665208d2216382968e909f07547c445f58aea173c6dd85f51a9e29746318dab19c20db407482371bca53e478545f58a9e16cc52e8dab19c203a48c588630f1a042c05980b9014e1a6c1e994ee810f057404884eb2d5a32b40ec83d90ce614142de83b503621db412381e10b9e021c2fa88851fb60f0c427875b1f1637f46d18cdb0732132c3528ff8910b566c68c45f59a3e353c1e183650f0236ea043c07903c205a42ba91cf22ce17d40438135288625ba339cd9b0eb6365a2fac079076a15d48e785f50bf626644a689331232260435a86a50ce5213e3ad953318b5081e6a58c5d046e3372002c0050786081a31ac7471d4d108603794148473139c276842082bb057431a823890934ce40dc463589da139c279861315d616cc4d98ae7152e02ec2a8842b00de452c218461389ce499c3698aeb13662b9c05d855108564c6c218c4db15e1057611c843109da45544e8813b09e6139c9b386d312ae21143ba87a702ba18d41e18613037202ec5204635983e5a2c680415d9a0e312c524837b02b9184eb45884913e110c609d823909e6139c2d984310da6480c4ab8841104a34dc2768555299a34c48d3842b252510c611c84e7012213b4210861308620f0c1038cec8863139c27984ed24ce10c2309c2f324ce081c69b8d312d1630b2103c5c50aaa13dc9018163130e0dbc37f83df228a1e4c3ca8797108e107c30987ed1136194caf98207110a0d32218c13b086234dc31a80bb03721e8c3cb883f271230941c2815c8c6b288cb4589e48863261c1b783df2659108650d8d4e80af28b44278a42800b155409d85c50b6613dc9018163130e0dbc37f83df109e45143c987950eea207420f861308621fb444d87a1069a57cc10381bd0af61b0c02b8635035606a43a480050ed61a8c21042398122264411c89951f0214140ab813b1fb61d6c1fd8d1919b60dec1f18f66932b14140ab88ff1602347c1bd8f4a8473264404889950eb62be468c823919b526562d98b010aaa261c3cb885b231636ea4c8d15501223f6c04882f3132226542d98a5d1602480c0b1836f0da6499c631944b1b75264604882f3132226563ad812b99b604ac57c49919602480c0b1898706de1b4c3c987ed24ce338463183db046e0d4427586f9221e286a095c995132204aa7edcd4f0eb635227c0c75b15f12a661b7836d15313afe8e480ab0a9532b607996ac84730f0c1f189870f2e201cad2412b87c61bfc4c3836f2406058c3c987950f2e45143f6889b0ca6184caf9834d047204aa5f6d1a90a4d)))) (q (q (ReplayFast.packedGroup 6 0x59222bdc00501e6113420296b10e6616d42bd86db0176192c06f8ce1123231fc6d585571301192eb5889a3080a262c36d876f0b6a192c1ec8ce1123236ac3a48c6306da1fc611b888f1006202c3f6885f0a4a462a3b7c5b52d62159c20286db01761dbc06f8b0106de058c9288617223e4b1442b885918c601a4ae387651056199426c8a8d1b551dbe2da84052d62192c1ec8b0106de485c92847498ace4bf493392830a8a1c0437386030e6b1ab4b0a4733ad62113427e81b10b9e10142bd85af0db6262c4d18d9b09aa25142dd8dab099a1cd458092fd18c6101467080e9122e1cca39ac40506de058c962873389c6571a36dd6b114b915eeb588dba899b1c148cb909d250d113620296b1126503ce27980f282df1bac92d91f9234103ce226800501e626d43ad816f1d22241c57c416f82de32e457c416f8362159c27e87410b9e2be40b483b503c232b4893942b0eda53e40d780791fb6264c62d8cdb004608dc0a3816f07263e2a25bc4eb129d03ce226875b01e50b462a4912281e7001422682d11d2226d42b384fd0b9e12dc383817507f647242a580f319b6368c1f186a509e2133482544b78e823f6c1ef86ff1a32336c09c84eb1b2e12dc3a183c5081512de2788d87096e536a1e2c803100a226c3d0857b0e910b46002844d136a159c27e85cf05e61bac8aa89e5078a1dbc6a4882719b61bfc4428c5b29f2220c11b87f10fde3fcc7c28ffb0fb2227c0ea8f0913fe1d2416887350e66027436d90cb04f927fe35294da93cb45544da86eb0e823f6c9338cdb18b6220c8ef888e936b1d042028995ab2a36ba226c4f32d6213ac00284051266159c27e85cf089a0ed40f08cb929f2318c670920f1fb511366dd8d9b0ace13f42e78b010ab6265438381752392152c06f80f3089a36ac9ce9274932b36ec58089952b364b347ed49998266008a4cac94f080a45547ed86eb120e499c5808dbb18c645cc27895c69323217cacb4933ab2a36c2489d49b26ee3a1a099c1470265221633288850e59241e0b481e1029e459a47fd26321251f5e1b78385185110c621d851e86670f0c68f423f817642b2048c5b317a50016199823f000a10c40488a5b1b32337c2c3c4db0c56369a293c4d71b1110c6273823e880f1a6c053433389e608fa120c0bb2649024600280911b79052e07881ef02d206bc26e80792372008c0a584c8847f02440028087880a31ba002c087000a090411f833309ce13cc20383e508620f0c29386d31f360f0c0d391ef0f3e1d940808deb2d2a34dc96c93511a7e135c6984431880e1414218824519d910c627986ff2102059450e84ed1a0215449f484db1a1d101e2038bc4848b2744b468244880f0f0c09f84f309ce2fbc4ef80bb109213b45f443338482021c002823f012a1d6c199433b8c060a0c5de433387ca3a441998bed1a310cce4da8d18848b15d4941816d0e0e4cdc1af423f800a09042ba8087047e139c2799283048a0cec383816d05ca27447cd921106660d7a19dc1a709ce13cc2d9833b077e101c2188a2b1a6e02ec8568cb288630f940d384e709da16cc37f908102ca1eac3d687af0ca61fbc3c484310b0e02ec3eb836d239a108466347d7a15a304a2c3d0810f5a1fbc37f84e718960db48e68cca886329045248cf908610cee0d384e709da13cc2d98407067628ac6988d370b0e30b219dc3e50b661bfc8408165225a0cec3d587ad020204d405386530fde200c1e984310dee48346254431948227c4524836d29aa3702203c1a70aea4a0c27384f32d1e029c19d8a2b19662894856433b834e420448987ab234a2922122c4e709da13cc2d9850513be2fbc5f480bb0aa210ac12289d11f3648445ce86d3215d09162738bef09e6277c2768be917aa0f7c1228b9d00de452c26d8bf6848b15d494184e709da13cc202866524ce2cb4989968f01b23bba11fc005028a02641208575010e0244202809506761c1ca4d816d05ca4ddc1af823f05c616742cf8f9b080e0efc4138e3d05060a048ba82450046089e0a582270669101e202809926ee08fc0b685750e0e0b941af82e31f362acc0fd875b0e0e3e6c36981a70fae456409a913d1b0d0cee1208091010e0014218833b080a07ec2028403080d0cee0028087048210c4413809506761d6c0d38d4918b61bfc1b6956119b510c604a85b30eb610146a49081225a040409a88030862316c4478cda8677199419d4241800a02440438240868f0e541cd835c85af33bc61095b5068e32aa120c5750a0a0b5c383816d048223fc2e489d124223e6cb46865d06be57b417148ff84820b5c60281a71b76347c2a783c323522262120c2d702da1c1c2ba82e506be090427384f313a248447cd92830667092c48f80070022442c06a83310666100635e88ec84830b5c0b6870705ca0d7c04c9377293630140d38575080a08fc171859d0b3e36ec12083bf104e0eec14194608483153c20282411f36241c3eb424183f637fa11fc16d0e0e0b941af8145293615d43329583047e0904200872d21d6008c68983310dd20a1484f42d7980a069c16b84e709e6366c52e80bb215a3382427c1a7185e34e45168d330b0f161c9054613a32e5182221cbaf07ba32d216bcc050aea10146dd8d4f07ba42043d586532506110c631836d0806338412482d688874bf493385490da658942004431aaba) (q (ReplayFast.packedGroup 6 0x3e8c0728cae889b590451343dd889a146439385af0eb615dc6a783332b362c041ee95f08aef5b0436e83d9127a15dc46b47278e4e3f6c4a686dc8e4f3a441ee90810202200c57c836f081d1b762b385cd0e06573c8f89661096d14662268bff0ace1d6c6029281121e48e225bc7f10db911367fe84b717f502560798405021607ec002809506921d245fd4095812a11343a08727136a159c375875b2aaa069c1f281c90f5a1fbc3cb8741077e101452b8af91a920dbc37f91b1069a361c16c85191b2e324c09a95792305113622695550e9244945808d4f1b76156c1ee89208e93069c52996390db702ec2bcd0ad19a902562bc8095096e1d6c37583e50e823f6c93390810db61ea204ac0950af3113425b85790b5e1d246a78a5d225a1bdc09a96bd1b351d26375856709fa026438196610fe224ec00a801f02f2250435992f31e5216441ec9183026a225c89688c68af344946dd44b794a636bc03a86f71a8511365fd8c050dd6159c04c87032cc21fc4487893a869315d4375814f104221c40cc92ff0899081e1ee9130821703cc08582070fae12dc1a4875b07ca069c748872d1a32336c62d83791f4603aca6d43498e0e1d240d38349100e45646708d8d0aae15e426f8daa900f0d24199816d0e0e069c2b384fd1a36547c66e872d18ba0de47d180df01d636942e582e306c20d7c1d28393057d12de3eb80f30216081c3a48349110a202c44785490c9e04d440384b69017069c405488581e6042c3eb82070e92221497e888f8eb6069c3c28c5b1a92593c66d48858fae069c10380f302160d24405c3331016217eacd8fdb10230f74b20480b901e352cb208d1a901308d48f644b79fb612dc89648078786566c74847f18ace1b9cae647d781e6042c1a48bff0eb603cc602474986921d243eb875b0fae0ccc580855b2b3604e41bd955b08a11f5e6dd8af90fab0f947488d192be257a44a7855f0edf138c6c3474986921c9a396c56718f11c9e2058bfe840f042cb36810b040e0f1637583c4840f042c37580f30692081c393875b1fb6499c58083dd21022a642ad810110ce215c09a96bd2b2e366a393c3490815081e079840503f2042c37580990692159c27e8bff034e203c2018fdb24ce53e436d8f8d040e1bfc66d956118b51b6e3eb8ace8693453c89295cf0d661b6c1a481a70e4e16bc39683c31a1e32a42758d3d1a0d1cb60d395cf2bbe5b041ec86b306da1cb469f8cb3185a03ac1bc8fa28e5b069c1ec964086db343c6768ca9183e03ac1b68fa28e4f069cae795df2d820f643598e910f0a1c9c65791811a751c9eaef95cf0d661a8484087af020220d440184eb0e4e223c6278c4724c213c462147278d42333c664926109e2331238dc78519d23294b228d0c86931b6caef91252d820f64ae789431fc20d242d78bd5177234143f88b9c8693159c5e88b9b121a2ed43c2888f046e200c3f6834905b21c6c8f046dbab9e1abc35989430e0617342b384fd23e21b84373916b002a007c0bc854b22b2115a2bdc14d087d15de1e195f088c70f64af8440b8eb630121e2d1d30af5042e0798005080a36bc2d7959500ea573c5fd8cd5021646da0d4d17524cd042e0d38d3c81e7001407981a9021506ae27e8a04835306ac2db91b5035606a444684e709da136c1e2870702ea4724852806329ee03f21e2c72708c61cb436d83c307be1bfc2e2836f02c604e42bb840b100e0f143cb86a5236235f22bbccd30aee331a396cd071a1e18ac65447278b8a26cc5158a1d149e290437f85768db72ac4575862b15e1118e69b8cb30c5634fa230d61321050bb626d84ed0e46195c22b90a4835706a45298cd509ce136c6c9862b1b3906a6b5881a903ca57ac06f917914a6139c26d84ed1b26367c3b18d8483535ac458082ed0db65ac427384ed09b6366c0d48d8d0b6a347c1e18139016d06a6375910102a251da05bc06d1546157c0368d0912f625e46c8837b089e05fc91387930f2a1e642c281ab03521d943d08825251a06e4230846301c602dc304881086bb366c6c68dab0b6a02ec036855f22950bb6b588db485a306c42e782d082bb084c75c410b82ba0014079875b136a159c27e81b10b9e1c9c0b4810b14ae4bbc7b18d4919b61c1c1fd91c906ba152c1b0806105da0bbc88d887d0e665a246cb86e70c5642746d180ab01ea1454ad4410b8362173c1ef876f1d22295c68c8cdb0816200c40487d50f12042c62d87491b4613546cb84210e591d263528bca8217265c4c992fd24ce24a438087331b2e02ec315810b1b46037c3a4476f82d215ea393c741080a07fc8a88fdb14ae26d437f83df15f20dbc0b187271d22346409c8cdb0816201c1e287970d4a46c46d1872d89b2361a393caf906de10140ff915114ae159c27e85cf0dd6499c62d806b0e5a336ca7c8883046e39843f980930f361464331817f0e4e04d40db85490a3e3aac9fa927c8e5b2be41b783df081e200c3f6888319b515ee375857a889b3ef439642d18e0e3afa0aec00501e611340ae83c32d62347c37582d102d215ee410814f10e2442c7de872885a345546a786eb1b7616bc52e840503fe2c041b78163258a363428c8d9b0176185c88f8c6300d20b44334923524fa4fd4758415d81e615ecb58876f02ba3f6a402d11b0e651dbeb58840503fe45447ed473389fa25142dd864ba13a) (ReplayFast.packedGroup 6 0x1e4c3ca88470f421604905458780ea03cc0f78d4d09ca02642738d99017616d426d85b709da158c57f8da91b160dbc0b191b10abe01b43ca914b0f42161a191c5b709fa17242d380af077a0c8c1dc44e589ca02620f7c1ef020a01d404c85b919be28a460181a7215a02ec2738d988e9333445db80e917e916e639d91790b6e10140fa84e71fcd07be04c917900ea1d240f78a29141e02648bc81ef00ea139c52384db09da16e23a4c0990b6e10142738727a5ae1f1a191c323064a440238dc6ed2a81043e036810e8b0f4af40dc41b3828e06ca079c0f309ce0262079c58700ea03ca2dcc07513ba28fc52681a7089e03ac2dc847d2961161e03a8cdf0132161c272c4f309c9161e03a8d99013201d42c346db89b6369a2e9c6a52689139603a8a5a813301d4202809906db453c606410b8d5a0a0c34440f3a29e36f204cc09900ea31aa04cc0f30132042c03a8c031a3a069c65896411a9903ce079836d00ea31da1b6c075080a333406f84e506da3f5c52d86b30ba6369a1b6c075080a333436d809906da36640d883ff0e7605ccb3f81690b9e15a427e84050b764d3426a80ab0b4e11842a5847f0902521c8d980fd13362e448fc805907ae0a7c47390e9183a30ac60883650885139603a80991a2e351c1b28cd908870f6c1c2c3ff205903ce1b686db00ea0e1407982d7088601d40d385af080a58cc69e8d34888701d42d78d4d1b321394840933d1b110b5e03a8c0281e715a42e7816903620784b3281af05ae543c3b6942b1342471204cc44306da01d420286db029e0e142d78c03181a337c8978d4d21021ebc080878910ae026452d887f2986362405d90b71b31026603a836d0db61014606912f1a9a337c2b484fd01321c6c07994f92d32317a38dc07508860db436d8c03080a30348978d4d2102040440187ab0f42337c1f0899d034e58d40a78569014e209cab6920d1b321c6c62f40f3829e15a4079471b914e16ec8c295e5214e1b948b546db80ea00142029602888701d420284430e823032221c0751b7a110c0d8836d00ea0014202873b07fe59949598fd7182e59fc29b86b301be01e46d38d1514b64f9c0a786ed0ba646146cc444386da01d40028dad131e26346dc8569029e0ffcb328a551fae4f9c66c86a10d661bb46d091852bde36521b6c36d00ea021a1b6d14f06da01d41c296b9088515e601780a686db15dc20280752d720db22bbc8c50236305a1b6c1ff06d91466b528afc8887300c87e8afc881759fc13a865f29c50ede8d99506870b01d46db436d87fe3e62199c425084e31ca16bc16903c20672085c07507863472079d69d043a0214aa740958e061fc4370810a80eb001407980750b9215b4273809509e60db427e85b709da136c02482d70e0e31e40b6921108d20d7c45782ed06c2001c00880d5074a0e4c82b42d789b613b41e284f309ce0b5c19981a707ca0e141db840b143a27c437f83652ac228421dbc1a7076e0f0c6838ced1a1e505c68043b787ca069c1db892d211d0ede69b96411a0d0e1626d84f30ada10143328b2d01fe261478a433389ce0b5c5f784f309b6277c5fb862b17710b5e02486e70dc2136c03c83c505ae0f0c199893d02150b5e2e4856d088613f41db94f909da0f1427984e7034e10141c28403109e204416b44918d161242221c3b7034e136c1e284f309ce1014aef8333088603fc20185190aee1bdc4d38d408aef34e4b208d088a3328b450f8a1314a20d940758f18876f136c27684f309ce15b44ef838517e22fac5fc876917750e1639d95e686db13cc2738d9314a602ec5fd81a70af102562b684050f8e02541b68c790a310db604a8741080a15b490385930b221f1c4b78bfb0806350c57a9555233e1bfc1b787ad0fde0d3416c836d077e0eda1b6c1a709ce364c496963c812b10142b692070b2616443e385770db60db404a8c790e362bdc66b8c5707c24e341c287a88e3715b420292070b222a1a1b6c3bf1ffa42846da89890dd21b8c085d16b2b9d025620287c71b6a1b6c2bb84050ada481c2c8858f0f8e042c2738d9309b6025493292f30d421aac357871b09da069c1b68acd15c22abc59b8aec8e3745d44a488d112fe24c436ec36f2c891b6e2b684050f8e47c46da4577880a1f1c5fd451997f60f942768af518aa360c0b093a9070a486a25bd09d0346180a205c5b72c5228aa1eec5b72c510db60d3921d2be21ebc67f8a611a15042e2d485b50bb6487c6c9409587b25b0203ac0f3000a101408581fb012a1c1c03a836d07ba13f42b3914f096e102c28c915f249e05343ad959b18f24564631808f06f2381c8624519834e159c2d7875b2b362c0463c83331f6e318a205c00501e6042c04a836d229e102a25bc36d229e11321eec36d080a58021b6c0750e0e10140fd8daf09fa159c5ff914f1a3236ec3ea8af922be493c63c8c5b06f2381cb3b96d280eb0db41ee966d00e911363ad8a5c80eb069c52986db00e90f76b368bfa86db59b46d74095821603cc00280950a3211342d7836d07863ff449f893d19da4204080885710fe3404acd87032b9e12dc920436d889a14640d383dd080a07ec42f81a72bbe573cb6086b307b203fc1b68985119a3bfc3d583930f423bec22882f91df9113628c81a707ba3a44226880f1fb6590468c444dabbe573cb6087850d660f6438d844d2c82))) (q (ReplayFast.packedGroup 6 0x1a9c36c81a100ae547402b80051d22209c52b8d49043a021437e837102ca4204404826e8edf0ff435381a10ede1dce02b912f1d211dbe04381a700ae0014a9a8cdb18b659446a44769810a09d2390c6490cce1c842ae8d86810f015c0438bfe8db3021c02b8405020a07ec0d080050d4e3a446dd912f1a920dc47ca46a780ae021c3538d4900ae02645ff46a780ae453c6dd46519cfa041c78940878a36021a297c67500a618cc160823b847655ec3534087834207bcb3281ef07fe14bc8dd873b036205cc2028057199a021c14480050db2194405c87631d9a3b447618371195e5abc15e85431d8d1d8e2c3809f100209ba328ca2706e2194236cc3ff2376101402b86d919991946328902c8db3015c0029535051240b432880b91d9a036426a92f08ca328341ed8a268a5f07bc0438289080a14ba0ebc0b903ad170e06c85bb280114be39d81b107fe0f5c8c983b8810f146c0434409843a09c2043c2d5010d0ff602b8dba85ab015c03a8207880a0db2043c1a1040e015cb328086840f029c00280571a920dc402b840503de0ffc39d8ccd0ea24acc06f86a10d66118410394872312336c13c8a571b460f6caf782d51b2e1f6c3b996cf0edd081e4cd86f7077e09e466d83db288a103a0f7c057010f01d404341c9a30a433a0d0c057000a1d7457c4183958e10ac564414b8b6616d46c94099800a0dc410340918276024202bc0050eb213cc002818300ae052c3dd81a7013216cc2a981ef143a284489783e114561bf41b8908101e655843d5810105b227c432988032d921b64053414b83de015c0c1814b14521f520a5ca5d180a268c68f814b2bd5015e00280990aa613dc02b85c7034e0684580914f09b654fcaaa8ad315e2072437e87b3103a113c2768ae680af060c04c84f7000a0ff402b84db0a5e0c8c5408bd517ee261c2e187930812113c2788be88a5f0f0c4ef40578306015c04c43fd8f0e453cb6b8c04864707a4462423faa6243720a5c1450295060e0c18099047e16cc8a781c5020a136c07f898509ce0c8c2068f10864754fc0e2800507fa0dc419143fd834e04147e18fa30176261407284d5199508fe0c181a719c2139c11f8d9a8307060c1e184db09ce13b41fe44c98e764acc7eb8c17229e0ffc0d891890e121aac0e1932f08150f0e46284e70bae4b5a0c1cc0503062c04af584e709da136c06f8d9b1b1a1d8c6d541838306103404c813b09da139c6c686511b35060e00280990b66154c0c18b0109ce13b426d8d9b1b1a36ac05d880d085604d41e1914a830702640c18d4f2392037c6038099027602ec0dc87a50f1247620c1c0050276154c0c187950f4206e405d8c06878701a4264431d87a62e9410e82810569026604c963d0132139c6c984db09da33543b48d9c83df02640f7852f09e6294c04c81ef0a5e0f0c27396691b2507be0f78785063a1f3c3c287d589e6277a3e7ca290f7713cc52e47a982ae532a3c3d14f14b91e16002875909ce1e1418e47698ed2360a3c2c3c3000a1e1483180bb1b3628a45f7478581322fec04c8a291b690c76002837d0786026403a8bcf0aa616cc09f86d70fd60c7416c821105e6055c3798f028eef4b244fc476da56225aa38dc5630b6e4f5c06a927b12691bee0d394b284ab0954b2e44358c1210d2094c2f902511bde39d8b908db70a94a40463b80561dda2dcc73d1c25161e0888900854f0a9c46f4581865253822bdc5b312d914bea9e80048a532ecc5b4451d8ad215ea28dc75d000901d638a80748a331abc35586b300f2180a288c7070c7513961fd89aa899717c4b2a443b81522cea204c561116d04a612c812885c318a428840ed85560b8204ec09d01d90f7631087ce813302648bc42bbacf23be205bc5b70ac60aec15a80a3257102660028759013202dc0f28c05034e0f7452e84e70876136c6cd84091b5602ec07395228877026405b81e5180a0f7452e84e709b6366c4d38daa86bb41e495c40b7800a1d6420287c7099602642db8563000a07a452e80b70df6353c0b184e709da136c6cd8d8d06ba36ac03693a70852170c29787950a3616043d096a2816f02640f48a5d134a132c05b82e70dda1c6ca3b84290876136c1ae44cb800a026426542e7836216dc2b185c909fa0b940ba83fb2d260b5c39e82e689971d6458040b7880a1f1c0f484e701321414002871510f21d6427683c3160229746cd84db1b1a04e42da80b685af12dc3889270813316dc2b184e709b613b403c82d7013214740a786ed0dca58ec91d800d22d64424af242d789e613b426d84e7013207948a7800505ae0ff4a9f8985099623341e187af1a02343c68388352905132e00283230dfa1bdc84081651b1e1eec6bc43fd97ee2fa45f7876917710c8e5ea908f1a6d0b5e4ef8a2b1492293c520953f130a1bf40b2844f0aba14b4a41409989b6139c0028715080a02643e341ef8eb2001204cc4fd0b9216dc04c81b10e76169c1ff80af06464f745c8410fa4c64c9a04cc1b10e76472426583fc800b001403a80991b6503ce0b2919b2101026627281ef013245e4079807509ce136c6cc8d4d021e079416b81651b7a14a46d3410f80ea03cc6a684e50132139c6cc80bb09da14642068d8915fa043c0b187872361146603a80f31a9a02642738d9909da13942c385c50db61bfc6c48afd0a32113c0b191b10abe) (q (ReplayFast.packedGroup 6 0x183c34888750f964414789887d1fe219ce31986ee8a6b1afc1c38665040240fc820820908de40ec29a84f309b601e484a86731d9e123c5ba8b7d0d4a2d0a339d03f0c1e41040218e8b109a385229ac201207e1afc237903b0f9a08041c386bf0cca198c104804309a24254498841d082a048427a8e0901aa027c24285350a8a1cac1f8906b25da07da268c01d1286035221bc6731ac10e1e21b84eb09c6135427382010d7e187c81f90410cde0e1c20e841509a219ac31e8ff1193a3c4c16583f1160a20444de46ef891619bc70a84a305120a8481d900d0c1e0b0434888750ee21f2c001910504b23c4c4708e7c89a3094413682691cfa3fc410b80530e820fe411d80ff0ddd0e1e815843709ce080435f903f208219bc1c384e70c3e0824128826d04d239f47f880530f8510de26882010d7e11bc81d8437207e40ac20e88a71d9e123c5938b7907160dd45338b5b03e2532443d8b76914f134420e903f04021afc237903b0c1e10dc82080431d163854090884d81aa4034144809f1e2644143e9877111f5134621b82010d7e187c820903f2056134442684f309da433c335903b0c7a123c7f88ecf1c1239f412c8096909b10dc1c3902a89a3229c593438796da13441c38b8a886f080435f861f207e410433782510cce09b4134902b219e39f47f8903b0c66183c426841d12de3b3c2478b790e3210dc821496f8242025a426c2010d7e199c867903b04d23fc41368e7d04a2410481f884d09e6025c3e6cecf091e2dea04bc0431d16036406a900d0512025c3e6484da19e40ec337884d1d9e123c5bc8b650eba2dda426ce8b201a0b0435484b51f2e048427a47c3926258d43a093e71f2e08ec60a86ef85963c4a21bc02d083e080c2c09021068a08f43e18813109a10dc36085050ddd25b62688c3a92d71afc30f923d2bc908ee319823a929b0e9419c404b8086012c259494998061d5c602493b8c8e4cd249bc0a92a8924d6ae38d5692670a0c8cb493196da249e5c3875b171924661f78e18922f27bc4f9875713d9240615c8e8291bf1cbc29a86468e6f1ca497987030e6e249a468c08f012615d4b3b481983aa07f2268c4d118bd1ef652d875d14ad15ce13486be89a31d7462d420184023f242b984d11fe21b56129902a8ae71ef440c88ec89a31ef402e86d511da00e47138e29040209447da80a3041a022c047857309a201e40118167171d1b563de88ed103223b436a87bc918f40f4130902a8f7b3f241008e7d04be40aa100c2011cfa1ef414488ed11d23ed240cc11d1f2d1ef647682011cfa00e481f90410cde3f247da80a3023e03543bec6110916128c348877d20751b5601c88de891b23b47da84d5019e47721dcc62f0c664012100c901091623b42518fc9207e410481d8611040240f422e88c6840323b44808499094e41042458fc9207e19bc46a83b91e26128c81d841f0c2200ac10087bd1fe218cc607848d0f860bcc409884d086e1b0436a850522e2410a3dec8ed11a23ed447689010932129c7148e2709163f2481f90410cde23541448ac30c7a0ee448684a32076028c9518f4d122e1ef440c90e12086186c483941d0ea21d1c59584e70cca10546064917ab020c3c815490d884a31ca1dcc2891c4e38a47da88ed0146045434285a715860ee40d894b491ab1844a1c88d48d1b1a343e14901920223b2354c6330d52516a483c20d2139240634788ff97523e5a47dd03f21e2410246fd3f11f691a3e3478fc891a304847cb468f851240fc3479040911f0164447489f80ba09ac44f44c78c821a0c26381c3229e1ad2463d5e32b3a515a40ac8152bc522de157811f01b1229e5bc838716c911be23790ce913f00e408f9470911f046404748858c464b1a43ccb4316ea03ac587485f9a5232ec11b8c36909f213c53c806f14dd213e0358b96904f209c6f380e501d628ca413c9d717ba03a45d8481d9022271407589bc902303940738b44901f29ec53e842b14f1202e5f4842b17f509fe05c827e901300142da8d60900f50ec79a4805a93e557a3edc56f02d248923ebc00513ae02ec5ed47d588fe0a1a3e7c03925a51eee2b681752dae0b423d9d45f0456011c0cc4787a82623fc115478581ba0b8a3b9c5e92dc50ee606980a301420ee23b7c56924c631d401a470ba6de2bf236cc2f71d951a9e4d38d6282d704c49fd40cd800a02e405f8a30818f031c743816702d6033228dd12b25090d7627e835c88270f4420944c9946e20346ad4443934e359a1edc3db13ce01c451743db80da01ac618438582762eca19ec515096d0b561bf83691851081e27e880481e704ec406409987a24d82043c70b05de48ca03ac1eb0831015e36b8dbc800b03cc413851b00ae01d400282071a91001604c851b00ae2ffc02b8075040e0014043838900ae01d43ae8405181a58cc2218d4883df1c4494d41a18dfa058c0d040f385aa021c002838900ae01d420281ef0eba58d4b198d4907b61bf40b186a707a603cc04380571a92058c00286fd07b60e2462d823706a21fcc3d8938d070a2ffa079c21d09922ffc0d3908101e624dc3d682d9026a212c3cb87ef067a4a3c1a886d300d208d439082728d4f015c6a483db1326021c00285611d22346409c95e911f62ffc62d83ff27ce0ff611096b683430f6c1a640878a3600143ac83fd0d4e06843b9876f010e) (ReplayFast.packedGroup 6 0x36e81f8611208213ac08a80db1e260a242858c0e859319bc3a382c90475095602f88ed12da1074090896d082a050462f89f118b615642d787572316318c42b94c907f204046168b9d2612304a10dc61101460354069848b051223542ef825502530d14468402b805601047a6830f04361ed409488d1874a4082236c7230e4a11b446849338512034a02fc05f1fe11b56683813915d5017e57a825b00bd11d6091841c84b7048c7cb405f9fe21b54499805f1c4e38a457a803d083a40ac12d903d1cb2198c04988d1078a06443918bb308ea23aa499c6d500be2bdc4808af5140a292c7138e29007a187c6f48663011e234400b893295ef017c36a8af51496389c714803d1c2a198c15088e111a20afc38185d480bf1b5457a8a4b1c4e38a401e861f08f2024c047923d00be065e0cb8f9695eb39f412c902a8dab3fc436a8fc895db1c0ca318a7c95c318a43944acf9d8a3b8412c8e4e845b08b411585e727012b362b3857121992ad69218ab49593123c6b041df82d2077a559c5cd007a4d0c4684aaf8cc62952551d44729212a6623c959e951b453c31b4a7d8e5e15c40494a7b80c241ca53cd14f0491191e104864694eb14f439740258e3a0092528c0550475270e4e186310c76393a4f9c9f31f15288e1308fd905f23cea130c2f7061e3d7212fc25f1fca39ac1328fdc84bf288c12f82611d19288e83482631d11287e62c8c3c848f092412385e5000e08ba323c70325e61ca492c8647217127ce75989c31efd27b60c982e2938718c4305864d279a50da4dad15b24b2133c27a494d848e09240088e2a8f9f26145dc474ba506093a31dc60b04c649e431d467f89ea023c02f874a858f39dc74782c71cb5175665f8cdb0eb63382162c4fd25ed0af62ea82c5200e0af480d45d5a03241c416090028983238426c9620858b0b241628fec858710ac4ca420180863a2c06c80d5201a0a2404f86711f663c4a0a0c4c1136a0504b21820102821aac26089b509b601e427384ed09e640fc50282c314a2433c8d9903b0baa3b3c24787cf16ea2d0c4e180e91e25175627684e7219e40ec35784db00f246442798e271c52010c74580d513da027c83c91790baa2cd41ab82be85871abc81e8fb511da1f04051914f016e03549818007007240ec1278e7d04e6514422e8b24828313044da84ed09ce080427984db058627cc81e814112021a0c4a64141a19e40ec2b6903f0c0a010c74580d5201a004404f8f130cfe38249418e7d049611740a08ff093e727cc81e42c3898226d427384db09da13cc81f903d040227cc867903b16f6123c767831716da272c5a5804312f20b0c06a49f39f6a23b450f8dc91652382473749898ac622ba3e6d4e725321ad23b8cb2914462d2a18bc31717151bbe51b8a5b0eb22972260c9f30dde450c100898909822ca44da903d2056096c1328ff10f9a39f2260c9890dde27cc81f8a050402107493384150c52130476789010d06298453a90cf0ee22dea53ac4eb09aa29d2260c98913e61bbc9338629082a10747138e29140a0804021812114ea1ac435684d50982007406a4a7593962d2c64e8f1301d22dfa260d1970d6a180c26a84c10d9227e42de96830b4d262637789f304023f244c48b292056105412983ef0c6e3fc24c4c66512ff262420a46ef926226d453a8a79207a27cc10086af0d56281435980790e0640ac394944712fe02548ba906b16821bbc7a48b1e94f329d449889f304021abc3558a050d6601e4aef81a914de5a6caef902b24ce02545a081571e922d3c531836f16a129d649889f3040226d481e96b1229e29bcaef86371fe250845944a6f83f23e5a4c6c98d09b21ad2530cded09b201e48cb4a55ab8e361a47dc8fb10361f2a328c6511d9d294630f8629207a410c38b8b8a949740f451fc25b2055288e11b8b6090231acc03c86ab23664502161d00d0022027c78982bf058620440748641049e40e41fa8b1093e727cc4e24a1f9f6a23b46e480a3277609ca47cc8ed023e09ca472c8f90eb6239250dc3f103ed065e0cb818f0a952816104820d1f6925fe10489430d5e1acc35585cd0e5243944bf80950a622404b6089ff89d616f4ae949f98dc244824c4c3ef0f9519fe33284db00f2139c38f9267131214f438086290d0619fc480804301b227b410e91790de927cea60821693df0824426822106ad27b62e485d709ce4faa4f2c5bb23f127165b68b8b0eba2e1a4dac6bb040126ae13a8415167210724d0ce15045608bc3748728933b24a4394498fa6c218da4c6c571250524d649a842b2b19262610487290e3e261e3149196889b28dc2268a569303209c77f497f841245d4a8a497b9316265a4bcc2a10f81253635a929109e923ee3e192110f95229e008828690f71c7485847bd8f7a28da426d14f10d10d5e35980790d5e1aac2e685192366464428083568f9f4acc07f47cd8c823c323e5c2710c82581a3e1c7cf04ed0e3612882f306520e441c6902102fa0d1473e82671fe11dc6247903a8ddf099412d8e7d1fe214d601e8e3082e305c41af4387891e11bc81d4201a07e410410082090d7e0e1c29a84e709aa13ac03c9095139624c437789011d9e198c3328e271c52107420a8c9d1e26041c73e803d1cb2024c0478197032259dc391894c8ddf122c32b86630cca19bc70a84a305120a8481d902b201a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51ec52a806f058d080e0378a548403453c0e14129a42229f206dc5e50bce229c12540c9807a017429a9249011d02d6a1f872e80ab4844495824e80a7001c860402ba65e1afa012cff100a6036c23a802b04ea036c01288ed005610740298251023613ac35d846f207e3b3c789903b20820e1c3078c0f0cde1a32029c0db0056105401288ed1202014c136843b00a9014e015944f00a60094480802b0d7e02d4029802501b600ac20a80559202094481f902b207a3c4c318871d0c0a0154326886b21b204a492a40b5a65e09d2029c0db082a10740298c9d09aa009448080530152036c015841d082a075407c804f16ae037c1ec81410cce23b4867826d0406094481f8e7d1d9e40ec1c38027083e183c35d90410c6619bc06480b50172029c3488f1b10ea43643b085e3047a1b0416d834105e24082064ca47148a27642ac85af22ca462a029c02b01b6009450288ed0c3e09b4128903f1cfa3b3c7898053020e049c3a0881120820b2c337823a804b00ac10080c904da036c20e811d082a02740158201019209b406d841d023a121401240c98056032412ac66504e10806015944f0193036c1009557040200ac2f0827101920a8447440c981b600ac10085e104e209542c380c9135600922c3c5870049178601c802b04a209b47da80a32776034c14486bb04e740fc7e490410cde1df2100c02b04ea0804275889704e6121605182a1100109ce44b8201091609cc73e85e1051200ac12886bb207e40ec80690410c1e19c4160945b0ece1a42139c02b140a20043b1801d057e1aec32f834b295e245a100c02b04a212141398201020a13c48678610890b036c20e81210909123e2ab8920890b00ac44b8e8b0086199c50280d5003a027c15f86bb09ea12149e7834a891b52bc3a642559d164fcc01240db84aa13ac06d42c982363e5a06dc0db04aa13c447690cf0282001481f8ecf159240ea12ac0db11da2404502802b04a2095435f8683059212349338629091e135403c866c891f23b4128848d24ce18a435f89010d0628142388141000a40fc767903b091e2564336d1971f2e4bf40ff448d8d7e24049978141000a123426a903f205640f478986050e3a015451a8fa101d2359a246c8ed02820014238903f205640f4767887b20750b2646a8255940a00ac32f86650d760b2426a8079181a4f9c1ec963304aa4102164c0db0056199c476826d0d76094427a84b5207e39f482080530cde1aa41648255859619ca06dc02b04a2095408284f1091a033c06d90cf0cda047c308466d8056095424680db0542199408a866c81b7095401588f904aa123401580cb018a047c12886bb1f92036c73e448d84aa13ac47f42558056094424688d104aa0a2415087c5004a4fbcb1047c5808639f43e2809f12ce03542458815a07e403481e903b0c0a19c440a47c5a07e3c4c806903d0402181443986710f89080681f82010c6240f212ac48d11a2010c01580d901a64c34271801101460afc46a82550119235613a802a91a309c4015448d940a00ac32f8665091a010c46882a111aa027c06a9635181a52bc35d89178e9a57548d948d58056010c46882a10cca19b2468c6650ec6034c051866d857e58ca246cfb50146225c01c93bb01a61aec81f802b0cca58d45028c0d295e0a2432f8251091a1d348d9866d2c661df445a489784de00aa432c665181a3e5c79581fa8c771174b7295e284ab1754aef963280bf016c855402b8056225c23a863b04aa00ac576863b0d7e0954015805f140a219401e8c1311a21a0c4c68093011e511c00b89870e51234648084c1057d219635f88ed1f6a028c9dd868309c6135404986b50e0a511a31dc6bb04aa00ac02f8a050282001428584750cc62a64049841d03c6304ca848c18832f00f4a6e4025a07e3fc481e902b1e2640343028024812f38a471381968057025c015805f04aa1c54432810509e213ac7f88e7d207a184431890cf0c75219644b805f0056025c12a89f118261c5481f8ff11cfa40f431886050c9a21b4432863b11a225e476781071f2e3c4c04e841491a340fc81e86051fe218c4480900d057e080433893ef25e2122c876463b91da3ed47e487c1051218ea44bc05f02821ed60028c3a8ce73e5c7898c152071184681f8e7d207a40ec302845d005a4efa12ac05f079253044b6409da7de327204bc6bf00573fc435d825500be28140a0802b012e250c27584df212a51ec95f8a97129e050481f8e7d2082014c16480052056107404e817d03ce3b3c44b83871731025e015825500be025a2efc0d50437135403c409782820014502850b0cc640fc73e904100a60b2481c85df207e014c1649039028240ac20e809704363b3a2efd65f07f25a8210dc9f1020e02ec05c8f1303aa327460994b509aa57dc4a78c47173256ac61f81a712d100ae02f88ed1f6a028c73e8fc9005613ac06d80cb11fd00ae81f805320820b2481c8fc90c223ed4476902b0056086a285c915212a51ea12ac50b1cfa095435d903f00be050400284eb09be02747678387189502768208633020a3854944896f022a3a2ca3a8f13201a30cc04e450b9cfa095402f86bb2056014c81f90410cde0b2481c896d083a025c767850b09aa327478981070596245c3a0823a8a1740fc1c389e9188e312408387571e26313464e84d912d5025e04b84e30ce5) (ReplayFast.packedGroup 6 0x40ec7a686310c1249dc1c642bd807a1894104822f083a048c5518239002e01e426c808e84db000ca27850b0c1e129a05ac03d0169097624c825d0006082415e826d12864254323426da5e616843818f05007a2acc13695df0c8e2a8495b890c857b126412e8003004a0afc15e811900b225ec01e8209070e0ee4229823922b24bf495b4453807a01641c38729014e4e6460a9301154e4ada1dcc03d0c4a0824117943f04721cba1c3c6652569097600184990a16183c13a825c857b0af42ea42bf857e175212ed47b1652001448a86468007161c0018475070d000e01284990b0e000c3a0825d070e1af41dc8251083a10541fc96a1098a114c64e80a709aa19b2262c2bf1fe240348208f130cea29421dcc03d0c4a0824117869b0d2a0ee4447845308d7136403c43b986664f9c8d9850f0e9a11ac33f438780061d04285860f0989097601284990bc6009424c894b0d7a09d2001c49900060414297850b022a046427884eb219e3b3c7f8900d208239f481e82cb04b9000e24c80250bc21844128850b0cd63fc48069041070e40f4815867507721c7433980a700061a6c42984710c9a182481d46739d9e19be09380b9042d19b6767903d20561c740a1466b8a1609d4308c5e10b0e14bc28583c90c1e016410b841d283e3fc451f91fc8c1f3e947f845e3895222da2f0c02509320abc021930d0a5d169634a84d1a3665792262c4d11fe1114e31282090d361a548d9850f0e9a13148c8845309e9161e1c396328a5f0afc1a544998932142c138450fa36624ea285c6bd0049134680690410a5e39f2246d1b30919126624c84a6898f128c34f44a7870e304a251c62121cd126601284478d7a0d021c3cff1201a0b0482043419fe2508481e41d182260742139c6c7297508f654694ce847718f4321892b03bb37b43e141d180c20754a7e4141a07a40ac1328e7c813b231c7e44025804a05040e8809d03ba240426f94c11b9107760a094ad013b00940e881410416077411e841504e624041638221013a13544088dc8813b077411e80250282074420a827312020b1c110823b013a111c26c83f31b910276012814103ba08f420a827304ce08ec20e809d0ca2094402842cd87e205ec0fb42c787de21a2139c14126c209ca150cf13207a40ac072871d180509ce0ee84850476009411e81d104ce190412780532cd60a2424584a3102a39f211ec02503a219041249361028108ee0ee802503a20504134898e83bb00940e8814111da3ed435d897f0c82092c546966b09aa37220e8c1410d7e07440128269123210520e8c14111da52b40a0802503ba0742101c1d5126d077635f863d11da105411d82510406077211dc05304630fbc127420391da0a2413941dd8d7e0944476823d01b107460a094cf0d7e009472288ed028200cc70c806500a659ac14481d1083a1c1cb7781f70aea09cc713878483a30d2c8208f1307de0b3481c4141804a082c11d820303ba17343598079028213c427581d1109a02bc11889ef044214c49f383a51586463428789fe84630b1c0a0820311da047c13b41d1858e050427584f1020a08ec1018251004a3ed44808267219e25f4028ce7d1e2640ac81d903d0e3a01420a0c23b03ba1acc0128141000a07442638c170461074611d81dd0d6601e410180250c820504002820b1f6a2404021897d04621694127801100a659ac34e84e30932129c8c893e706ae3a5c0e88f9683bb080c16380250476050400282a109be13c42758dc91f6a240413390cf12fa04846068437207624d42b38c790e5e1524972963103ba29ba150c203058e08ec0a08005004a0a842638c0d146e0d0413384850ca10d0647d88ec8543080c163823b004a082c7da8901181a25ec9338f970c5207fc0fd80550aea511c2e7966b14ea465c25381b10d01080e012823b151a080a118c1fb1301080e012823b289a19040a08005040624046e4891f09be0a82101c025047619041018dc90496135426f966a8407009411d86411f6a010c10184df09e213ac86782490d6a179c1188c0d14aa10dcb3682db858640ea165d03b08ba40f2101c025047619040a08005123e092cb3582031cf90b1e35d823a85071c94606423b8282001401286bf0c7a08ec47682690c3e0b6c14184f109d619ac23780331c32001cafb966d086e24d481d4283804a23b41348e450282001414182a18ca228da141c26908f200f4a5e423b804a1afc105889f04760a0c4a184eb1d160a841638251295e54845389559047b1a3c11e42c785421afc012914f1c310a8635f95870d7e0b1c141812109e2009444f863d02820014105866b0a16386492782a114a90a0e11d80250d7e227c24282cb06820a0c8a790e88507009435f83410476219432f82cb04160ccca57874d050646ca1a0c2cb004a1afc7228f9703f6169470c42db9c8a0ccc31e820b2322548470c42cb8d7e561c35f80250282001411e82032cd600ca163c65d1819080e271947b040628da11ec89f1cf908ee01286bf113e18f40a0800504163ed413480430c3e57dc51e82dd0476250c27881210cd642542858a55047a0a8656f80711cf908f6927857525ca426211dc6bf004a3ed413480430c3e08ec11e807909aa134211ec63d0416464448b95212cd61f8211dc6bf1f6a0094134889f0c7a0504002803310fa59ac51b84e30baa)) (q (ReplayFast.packedGroup 6 0x3c1408c80c8812f21f420e811701ae190c32280970a6904460018051007e0184019887d0be6179471f81110416045439c814112da484453741158006014401f806100661234088c00300a2107420a81d10006014401f841d00c200cc08d8203193a050482b84d509b2433c73e82cb188901562d69172807f000c0288025007e015413380d70252415c22384d527e5015601f800300a20184105802500aa0454088812920ae53f49e98c0d2c6a1acc642824f0bca4fdc0e88f96822301540888050822b015401f8051000600940888129022a415a094cc830d323034100834082234d848744055804a189401f800300a2018402a8c0d2c6a1ae424c873b0bde044202ac05500060144134803f083a105464e84d909aa433c73e903d20560b2c38e8d8880ab000c0128625007e01440308129181a58d41dc84eb00aa1a7c2f786790223548412740558416189434a83b6807f000c02880610cca0754133805504be15c401f81110f8500fe012800300a20754030825f0ace15c429b826701ae415c641869b007e077449b92b30475077608c805081b7036c21b41d583aa1994001805100c2009413b81dd04be2b341dc82310479097e63c874a84631994118800300a2018402a81d510323e5a11ed2a71e52175452a82cb1cfd08c6164805083bb0a8c64141d58cca000c0288061083a015420a81d503ee04a6028811b0839035e20a843b083a074482b409d981a58d49f3405181ae000c0ee87e3013a0db400180d703ba247c321805d00661f8c0288128813b000c06b81dd123e190402e80330fc6014401283f704620d2c1e4905d057e0272118c91f0c860174019805514f9077606b8003077207741189633181a41748a780250cfa0ccc13396b7093108c6a6080d7000610540ee826b00a20fc413641dd87720ccc06b800304ce09ac0288025046208f482e90570baa1c0c0ee423d804a000c02880d707720ccc118805d04d60154251820b0cfa0b6c8cb92bb05521cbc0c485672bca1a6c11dc99514aa10dc215903a8463099c135805d082a08c482b823b248e0772118c05d04d60154133820b0cfa0e9416d929d066a267411840d78772035c01282af004a01441dc825f0586035c001823d0f790b0e1a584a7024d0af62f284a084bf0ee4001802500a2035c12f82af8ca245b435e905d057a304a12fc333041627c4508905d0cfa0afc714825f0c7a18640198e1918a213fc501806505c61c9447e40d780a2000c01282c322da0ee482e84c5069658cc1fb86bd095209dc157844d01ae2492262c02505860ee402880030cca12a413b82af089a035c2f7867b136a093a161c0510ca20ee416187bd299e049a161c3b92b9e0ee4199865100a2000c10580251422199482e82c30cfa128c20a8277232e0a8c39789470d3e14c429984a51585129e328916d20b9126610583b78e760eda226c625055e1a7a16dc4a3153d0b0e328844c857b19444a5825e83bb4bf40ee40db85862952028c02500a2036c4a583b922da4174285811f04be304a06dc3b900a2000c01284eb01b60af416d9057229e253216dc625048e1a7c33c9520857b0ee400180db004a082c19986990b49036e012800300a21af427582bd05b6126482b867d01b61a7a250c5ef0d3d12660128625045e00f4246c14128f50b6e15e83b906660144001820b004a1a6c606947b086e08e48ac8a550a1605043978d030ace0b6a15ec051000608f42758051004a105420e83d90d7a079c0f684df0246050454b8b9d18260f2459482bd01d643f4627425b800a249a028c25b023e014212dc25b014e000c012848d00a2099c9cf867d09d61a7c2518c0d229e5ada028c0510049123620e812300a3094408284eb00a1096e12d80250d36094408280518d7a13c413b90cf00a110d6016843488eb002400c86eb02a9114e0028b28888f0444b10400380060ee635c8024857b079c594894f173a4a140d387ab0f4206f409c813b183e49345d942a18176484a136c12705420d2a001c26d299e000c01282bd0c4a0d0413642bd84da000c01282bd01520d0434c8188857b0af4012800304da083433e833304e20e3630c848c86830d04ae79634868319f410684d0857b009413695cf088e25b2136c025000619f41368625054651542858003004a09b415186250cfa08341a0869f09aa01e415e8025000619f413682a30c4a1a7c2548673014d0af68cb8275007a0af411943418006009413682bf8546189433e9374857b237c0d4426d8a1609c413642a980224da2136c02504da1a6c28584a909aa01e427184eb06821a5c001867d041a0f244f89197288e024c641865084db142c138850b0682000c01283c90e2a09b414482a9057e0af409189f31f610af62858341004a000c154828907921c5415e42bf804a09b400182a90512142c1a083c90e2a51ec15e820d08762a8c1998238857b0d047f88fc9138640f2136c50b06820f2401280030cfa131a12ec6190cfa08343328657232e2afc30191750b71016ea238ded0119000e2858499004a09b401e825d0006189410482bd083a105492c8123057e1a6c34a821d14c213d42e5805b14364bf489c8239084e387c486405bab4e023400b805b248a08e416242bf84da1264012800304ba142c15e9267080a1c54a6993990dd60afc250803e857f09447f8903d2056) (q (ReplayFast.packedGroup 6 0x232c53b8adb15ae2b54a3081a72a5201dc41d8ad902021ab4a5f89fa8a1359b42b68707077e1cac36980051ade137600295d717c907a604b87070ada1cac19285c902ea0d7c28484dd09da07a486e858d0bb5142604b87070ada1cac19282d7000a139c38381750ada1cac369872f0c9259b42e4915b13a2024c4fd84db1b8a0f6c4d88ad515ae01dc56c418786e601c44419353030d0b5e2798b8d13960b5c2f1809716da29ac2848b1909a20f942b680e7098e1e0c2768b73089e4d1ca968b2902ca31e45b04509abd646d427684db01be16dc23c8b7316fe2e0c55680692c1104a601f812925d5103e2af879d2ad10dee263881f2ad10b5e4e582d716d90b463f892570dc20b4216bc37b17190b461fd84fd0ada06c42e4817505ae0e7c168437b8bc60dec58c84ed09b62dcc5008b7e86f7178c04b850916aa0dec1df84ed09b62dcc5bf855f00da11f422785892432103c5b0880323921d94936458987c62d2a284c3bf22aa13b45b08b7302c60dbc1ef95da88af1c1c2b692330e5e1cac1cf866126d657b42db87ba80c71c1c2a590dd00c60d8c4a084570bca4daa23cd5eb0fb600fc02c833124ce36fa094c33108f21ca204bc4f30252025c52d42e78a0a001409d8ab4825313cc09442a3905220da094c09714ba025c32182e709ce0efc52485b50252294c8bc948f03d626cc4ef8561079e287409c8383217504a6173809709ce29242da85c50c8613dc28284ed14820f3c37993872a7620fc15184db0252293c4ef847d0a12069c3a185888547287428282a31365190e04b84f30ddd18460ab86f324610b9e04b811189e6272a04bc4e705ce04448bc81eb0822025c1e8810501b2029c0a18ed1180636f41f68cde8ad7136c68845278ac204e41c18866812f025c30882e7022245e40f5948f020a139c1e880d9077e029c05c84e70a4e15ac4d384db1a1e31a4578456b81722f1454083831d99149e5758d0718d22fba04bcb8b05ce0444308948f14d62d541c18096888b1eb43cb84ed23622dca04bc4e70b6e13f408285c907a2036408780a7135e0e8426d80968223044417384e7077e2e2c5d984451b320f3c68e8527291a300a293c0bb134e069c99285271b4d111617381111716139c1df861117662bf46cc8d1d0276155405d81b9101a1e8c6c48797107e4d5c4ab8d4d088a5a040f583f522c215aa222c13b101a36244d384d71b4d04a6af58169166250d2088c129077e184417381111766111408285a92bd605a4a1a84db166116a605d855309da136c24889a720c6343a248d68110164c6c5fb4445ac3a164c2738d9b079e341c8ed84db1076363c80e84c717dd04a61738111176658742d484e716f604a45aa86d709da136c5b9955316fe54ec23e80770a12210432486a1105a124435f412989ce2dec0f88bb30aa604141ea80d9014e02f427684db2aa611145bf8ee50e324c6a088c111025202ec5e783bf0c22055c3218645979e418c560464381760efc09d81b920c620343d18d010f2e20fc9b68957183e1c5c38c86671ed518461e782e682530b9c5d9811105ce04a42a983d514d6029c05e84ed0c1f2dcc036805109a3136c5bf41118bc6139c6c982e7077e04440d39119079e341a088c4e70bc6364c1738405020a0efc5758bef027607ac2768d7900da13440d291631a6e0f441bb8111014d178e2738b7a8b8f02ec3cf88290372549cb5944a19b2633cc7648bda85cf0c5c17384e7077e12848bc81e516da171c6b045e1834e24b2250c4ed062e0b9c27383bf16da358425085c797ca269c26d8d688943139caf5803f09b6037c03484a089a300940a5813b112a1c6491342e7862e35d418b8adf062e139c1df82e716da358467d80bb0706134490942e785ce0ee626d852885cf0c5c6bb85c509ce35845b680bb020a0f4c06c8963077e269c28783b9004a124c27686ed1ab60b9c227806d1ba634b21dccb6d01760ee2268c06d09da1342234c16d08d20d7a2d9c7070b5b05b41af45a58ba64aa4a9c4587889e15742e381650dfa248c94a4535979e2e02298cb8b0a5f00146ba452996fe00146b4450f97ca001458c450b9a0211dc68744ffa2ee2eb2268cd5b1b1a1d646c444c7a5aa1d1c93944c5817250b2260c505027a3ea2253cbc52a0a035a16dc1a702c20b6a094c6f302ae04a21dbc163076d0c5e0028316894335bc6ad8d69155a358224cc403077912366e7828d1c1911364ef8bfb17d22fbc5fb8553017a014221dd00f135d0ee656f8b6d027621242768d5a876f155409d917b03710d062aa813b03010b6e2aa8ceb027645ea165cbdf000a2c4a164c9d7000a26da161cbd9000a2c32157ca2f000a270211ed50504790a8e0ab923084db33ecae28ade84bf15bc985423d95820dac569423b99c62b42118c17b10c20dcc695420196aa08045c54203960e0dac584420186d62d820eed6371f4e0c6c7bd41d59cc63e741318f7883a32f941f58d2c828352ac3d4412996aa48c4535411595be035c5f2411182f602e475888051e4d035e0b081a70b6604ec8be91ac819304eca0691ac816b0014ab940978746562201fc1e5007d01462d893a2807f15bc9704025979e14a2001c00300a20184012803f022238fc0198097016a04642609057025229ec90884d9012502d643e864300c200cc71f944d007a02d4a7682dd181a) (ReplayFast.packedGroup 6 0x33600280cc8193032401f8051000a09b2150c4db000a14a44d384f3146d09b62878a2915bd03260bd871504820144002803f09ce0efc1228025017e453c0028d2d02c60ddc06442458b6e1c9a120c3cf016904a601f84db00f248b205ac051000a139c6b0405189e600fc028873b150e2e2a04bd14f16c101460288097285901464e58051007e453c1df84db02522c645b680b5167a14a4939921482530f0c01f4097812e00fc09491431715080e9378274812f272c01f812909b6453c04b80bd007e4eb407f84e7051203640288203103a3a4a101cb11160a080c0748e9482530a2402883d681e70f9c296409789ce0a24028803f012e2de4b6083f307ad025e01f84db09ce01445a9873b012e2d949d6926b161e2d6c5a1887901fe0dac1f383f31e31025e0288289080a0f5a03bca8113be2fa4601806d0899018e05e89ca80a313cc01f873b150e139c1e980d907a600fc8a783cf0bc614c44e580a716da2d8405e83711d9900fe27980f309ce00fc02880970252018c6cd9179176601dc0d38a5d0482347a03bc07700a23012094c051025213bc6c6409781e6014403b8097007e139c1df81f3048a018c52e81f11b3609b44d382a109b62bca150c0bb0b6a069c0df87a30f2e269c0b08ba7027215aa136c0bb03e215b45418bc700da484c1b4837f17ae31e45cf4245807e07cc094c0f300a201dc1df824509da2fac52189a709b635fa079cb8d00a304a4079803f04da45e45d982a1055e069c031805109e6287409f9389108a1e9cac8942c855f014427682ae84db04a4136803f03e607c403180f30b6a01441df89b3143a57c4168c3ed142109b601f81f304d902460d38090855f13cc52042a189e609b603b805113bd03ce02884e709e62922028c105025213b404b803f077e09b405d82a1055e45e426d8bb3085603cc02881a7134e24b499282d119ce568c55d4051877e04a413682a1007e0abc8bc8bb301e610ac2a884db017604142768077101a04d409f82d114e62f040cc806900a10b468bc8097007e139c1ea812b06b50abe150812904da025c01f856d077e07c415781a7134e24b490587a50f120b4426d8acb18f2108454742d182520abc0d3826d077e482c3cf81012d4e1e8c3cb89a7007e0a8404b80f302c22ecc5d3888d0272136c65142af807e07c403b8a81007e10440f882a1025209b405d810509da01dc04b856d09ce0efc03680f3176622343b6871b09b6394472687471caa1aec3978707055e2f041b48bcc855f5b0c2e342a184da04a427683bf0542069c4d3920b0f3e0404b5384db19850a86276807717d109b60948245007e025c1509179176609b42a884e7055e069c26d8d8f15d62a74ad18d36855f139c03b8bee854300fc27381f115d600fc04b824505422ecc26d888d025201dc2738d8f17de1fa468342a1807e07c409484e715d609b603b84e7077e01b416d8bee848b13b42738d7882530444122803f012e04a48bc8bb309da01dc273826d09b613dc2e28b7314d62c645bf85512b46113c98e8b61191a20ca136c4db14ce2dc45878b752b461544073844f16b61bfc0b283eb153a14b42c2928c848b0914273803f09da04a48bc8bb30aaa136c5b9955316fe01b41bd424580ee2c62094c4ed012e2dcc03b8b19025215b41228b5509a213fc640870706d22d82122c097007e2dcc2af84e716f60f5444680a7176602f43074129807e07c45354119834e146a03bd67d007d018e1e7803e8093001467a89a7177d00fe16b80051aee018c16b803f012e13cc1eb84e7077e13b413580770252091408c804909b616dc27e856d09ce172438389d1242205b44c482ed0d7a11a4b35839b056d0916122858c82531414122811880ef0efc273826b000a1f1c26d8077059603363538a5280ef0efc273826b09da01da031c03f012e13cc03195eb236a079427684db0b6e1e02031c03f00c613cc16b84e7077e13b4135807709ce09ac1eb8289000a0efc26d80cd146e001456f80bb00da001467d826d242503360668005055e2b546788d211aa602ec09c83690372124c90987a30f4a1b4c03587e7105a0c7c01b96b2819b00146938cf715b6294c6aa836900da0a8203bc2e70991018e04b84f305ae15b427383bf0e0e0fec9118457192a05d4ab884ed04d6018c03b85b705a101de0028cf715b6294c4d88c3501760dfc909406387f605d4383856d2446472427980050b9214141738157130601dc26d806280ef024c6e18df707b610ac56a403f85ae01dc066803f09ce0efc279826b023304640d38005146e24b46964119800a2f9201fc0972bd600fc094811908f117861b995168bb70fac7c9458d800a0b2c5298d930bc2349a2c4cc3b076f0dcc69640cd80ee139c16b8809000a025c279888d09da033456a8adb135a2b5c21585510176162493386d326360eda2c4cad515ae26b456d855108562a24037914b076f136c56c40cd911a13cc0028d6f09ce0edc3698957108a1e9c09d8005077e06e4066850987a631f21dbc4e7077e499c00283db027609ac1db880d2542279c1b98a20876f00141578d2101760eda264c005099109ae0028d6080ef025c2b687070e5e1cac192833100ee05b491781e986be09ac3c54077812e0b5c0f484e70e0e15b439583250da61cbc324966d000a1724903915b13a216342c785091192)))) (q (q (ReplayFast.packedGroup 6 0x13ac6cd41158eb60f3c00a803f181a0f3c5b682b717ca32fc0e783c5022a35bc696854f2dcd0ade00a803f1ee6073c0b485cf0aea0f4c1e79155014e258c4b08b6d197e34b4b5585af07d228dc16b9283056e4bf493383310fba442c6ad806910fe5064b4f42b796da029c51b80b9197e34b461d8249046e2a9470b8ff301b218341ca82b6839f1d6c0e742318eae35320e7c1cf079e32fc56f8b6d0b5e156c00a803f181a2b7c696816305be199493386d30dd60cbc1188d6e85bf34b40b18c3b0b12220c0c387f31ab61e6c33191ad05be1ca2176c03f042d073e0e78757079e14c20e7cf43077e45541e78adf197e2db45f281a7039e0fb4176435b963204ec540432d91de00144af43259a5200145ae4321807e24c2176d129243904560b6811485cf2c6c0028be685b705b48a942d7865e0cb439491d31bd2442a0f4cc8f2ad649420cecbe1000a2c5208acf9b24221c1c198832503d2442a00ac1150e0600540028405007e0b5c16d85752bbe06748fb915906621b7c4a188f311390b6e16b8115002a001420283bf2b9e453c3598b1914d62d2c5b086dd0a510b5eb588115802a03260028405019900561e780c9022a577c01f85750e0645648fb8331002a067436f894312c222720cec00d001e227200ac70322b2577c2ba816923c606740cf889d03c20054006808e85933d54828850720b10adea058fea855f083c10686f6822b0f3c8a78114848313f42b382e2822b2b7c064870304820efc2c48b6d224a35bc959811481df224c01180ef03fe4472120c3cf04810a8628c95ce848b1044000424181921c0c33292670dc61ba4aff85192bc908c613b813b00d2469a064c0c91ae9073e0d384512396552c09a8d6f2d7a3582064c71501923d0a079c0f31ae1050601f8d7081e700145c340c981920f3c00280cc81930f3c4b18961007e0a245b6873b01e613941ff81b1028259940648ade828335c45b685af0ab2333451b80df023302e463f40f3879e2db401f8d7117ca15648a78cbf01af5b9c69640cd807e271203bc14f00ed03260b983cf051206c41ff873b000a00fc46292b3182e3f5c8c98709022e044c35586f708160c844b68231135d02d62758bee8123159421840778b7610f2024c04901ad01462c89318807f00fc03b942c80934824253403f80a200fc048873b00ee136c00284e70b920efc63e80c90ade13cc08c80f3016a012406684fd0b6e13b41ae81cf05b61c0cb6095df2a0e2624ae982b68093012427984db000a050416d96c107b2209c0e0c1a723de44a4466414189e6136c0028be317ba0b24ae786a12bde2ec2079c0c9023200fc279805109b6139c1df81410382033427681cf09b600148a78827048228cc5178a2114121574227948302ca1bf40794241834e00144d3920b1a4a32dca6b879e839f13b426d800517ba0b2416185c70eca209ca4141c18e76136c0028d5d14622f6c07381a709da354498c85870e1e348a0a0c09101920464279805109ce0efc2828141009204fc8ed88450f4e3b243eb81b8828300142504119945200fa064c09100a2001401f83bf016a16d406481190f8e050429a8adb059633dc23196c08283014408c87c7019202d4048803f09b600141df81410ada5b041ec914f23e21b4c26e8a7700922b645628aab034e05940758881039d05060028be315ba52acaeb4119819202d40288005007e024439d84e70b92445c0a08add023208ec29a85630b6e13b4279835d1ab228d43b691ae82835ac401f40c980a2001401f84e70e2a0324122802481931c5405a8051012200fc1df81190192069c88c8048819300fc0288091000a1c5408c8bbf019229da08cc50505ce1cec002911704760502064c7150251024603b8c7100a200142848077807e04648a18119019200fc26d805109ce0efc12080770382024206bc0d71f2635341f38369194d07060d380bf275a0a84a4784f3176607045d985a914390a860d380bf0e7649ac9d682a11766070425386448543533c35591410a7a1cec14485c905ad01de01f8119275a300c0288241017e00fc08c93ad0192136c27383bf22820fcca6785370a7a01dc150948f176613b42a9849085431aac05f873b275a0a2426d80790b92230453993e720c62ecc2db9459021e13b438d9563055d01de355873b051217240bd82ed02f602fc9d682890a0a01dc09d86f32d02055c27780d91d51090627382411b3200fc02880c90e76046493584db09ce0efc8a094cf0a7a1a841508aeb291e13cc5d984ed1b1e069c1ad81c11942339450b8cfd01d6161a1adc1a70172289450593b314750a86355873b051217240bd82a105db2ecc16bc5b728b2043c276871b0d720abe778828e854348246834241807e04649d684e717dd04a60bd85050c210466064828907ad012626d8005009213cc50a409189e6369c4d38a5a80ef16d426d813b00ee024408c8d7d01d6331a064c3cf019101de9d684db09e614140bd871500ed03260648051048200fc1df82d7025228a415082ae85b700142218a348253014400288c902522b7216bc0c900a2001401f84e702f6091416b853512b604a216bc03f0192090426d8051000a0efc09d826d055e069caeb92f90da61e7ca4b81011ace4d2c65e42af80a20014482812917c509b6b588530819b033416540c980a209041df82a10191) (q (ReplayFast.packedGroup 6 0x5cc00280610b5e0054b488d152c6609e483991930a9e0164a54896d1a5a08dc16995852315110608c80610a5d09060308119009a17440e996650f7908865d2810b044101861208119000a5ac44b28060876b1f74b3142418e82074e08c800512c201820d9c13f08c9042609f944280c3174408c8c0d023200140308d7681ef598c3ee926680c304640028061146e174407b81b3132a074c08c85d10882262c0d884d5086e02ec27e804d02d2173c87a88630f1a1084a3d866524ce124492c84570dce427430186ad090658542d380df0a2a52dc08441b3800a110408c8cfb0ba204fc0d981d389b229520d9c5d12886134207bc119000a01842e885d5146e35a407b84e30c5610da07bc5d1000a29540e992e321e901860028441023233ec2e8804d0aea05a40f083b5035a51ec0308d2d280e175207ac57502d2173c8e4870707f606cc07b80f506c2008c120814d2d51110608c80051aee046400291551a5a01342e883f92b2a15d494184410baa03bc6b484d914aa43d4431878d09765a3ca3d842109a3135421b44bba1ea218c3c681190ba201341fc9595002a000c0b4800518fa4f24632924b28f503be07486a52682215c3b2889b0976160c07744c5a5065a3a220c005009a046451b85751286473a1fcc3c518190f4eb6289fd24550ba60a786eb10e22084867833e83a735dc6ad8d690ba632fa0d7c20f04120cda0d6c16903c206bc2e783d326ee06b20a4c5af20fe21fa08cd48d0099045e003801303a501862e78e3f23fe53e2026c061009a045c08c85af02910466002806115bd045e2e8811700c207fc8a84061822e0134030873b07f20ba2043c5370e12441a030c0610ab6045c2e883f1098a04e40438119024e08c42209356846308c46a74119810e018426283f1009a046427781390ab61344220c7950f421102268c13926ae599c6164119810e0184262855b022e16bc9bc8a2a810f01842628139022e013408c808689831d5c6d34119a392037c1f8855b0b5e10541e88119014d021e8e4817507e2173c2e88127010e14442e881270e0e0d848ad8a412cb622ec45c8bb302ae510c52484c103de499c20a961716820f441a38807014d130652e89f109a20dfc3a384c0898b0fc4030855b022e013450e80f1098a33b468f8ca92c9a307c277d26705be10541e884dc898b16bc8e4915b01be3404036887f10c61e34b7784c50211137693386652c0e18a411994d3000e4bea110c2210c0513464f8944d06fe3dba13ec671216a09f2220c44108cb0f1c5c2406187e2045c02680610e760ba693593ab0ea21c24359846105e21bdc9b2899a80c30fc408b804d15821f244d980611602235c46c8ab115a60fa4232883d07e2029c05c82e901b23b42232cad315620fa41f88bb302ae04fc7a74441907a029a174c1b10b9e09aa030c7c9009a2b041f885cf02ea4724383836100c214445d9813f25ba1b4c93380330e5109ae2b3845725061cca114c24106c10526881855b000a33ec9ab8d2c822f0014026923719f62b7c484855b0b5e00149bc8d2c82270f1c00140f19c8e3472077c6ff07d25ad2026d473009a17440ff88c50ba230342e8800503fe2b7c51b80ef01e210dcb1380bb10b2194c08989572b2a1bac9338eb728f659ac91f806b1cc9044e2e886d324ce34b430b947a81e317440028adf146e03bc2d780f12b2a1bac933947b265234b2078c0ef0ba216bc002813b01e2138c52a40f180da21fc96e885b0da61e5c933858902fd03be2d785d12cda456c4ca8a55027601b443f92dd10b61b4c411879708ca1ca2026c4dd09de09ac26885d128e613fc5e78943002a0ffc4cd96912566305c4628281055e0ba42a480f10226045c9f380ef029208a4220804c89ff00142758d610276510c27884f689df09aca3985d1181909ae268947309de1c0c275826b09fe448c0028d6e89ff1c0c09d944322b213de0028d5a89df1344a3985d1000a13bcaca86eb2cda499ca3d84eb086e13c452a80551a5913be2e8813b09d610dca2184f114a9137600a8f2b28e61744606947309a245540d885cf0ab61744002898b0baa25846bb8d2d09ba5654375856724ce4744a3d84ef110610dc4c887f289df1bac27e85bb128a0f542dc864a89bb174409d924b09b9139636992dc89bb001469681631aee51ec2c490f311051346002947315bd133600a8a9a899708dc1f48ff2899318dc70c86be894f353466f8a5b2c9a317a250d29d14e1120624087d48927010c4d044918cb6267223cc5050e1508eea8d823a861316dc4c4426186120982085c73f0215089e00a822688d30054a7f4463802a53ca1eec01507b9116e01f841c85972ecc16544578e0227e2226c01522dd0ce600a8338867f005419f4337802a0cda19ac01506690f5e00a83d6888712bc442443d802a3922218c0151d49102e00a94b887b7005486d4353802a0d4a16ec01505b9074e0e9815287ab14f426643d382da244a0d6d49b0359065601d81948103005404041a38e7e068a1e7c54126e10f0e188947886f71c148fa43718e0a132a1aec01518cd0cc600a948882df159c0b740ab8a7e02aa197d50d1f710b7e494931485af0054b7741818abe33ac3cf87a30f2e20fc27b813b0af6211c22d8180802b00fc00a83cf01e5045601f8c0c802b005408a83cf056f35dc0028b8c839f) (ReplayFast.packedGroup 6 0xfd403a418593be2f545dc806b02c6220c9a9818489774c5c060c3ed01810dc66a78ce106e23012241c0e70b0d11e68d992aa88cb281c1f689d48833069c20c855b08ca33b41ae8cb288cb069c1f586ff2ade5584654441995a61bfc232440b965229ac9d78a6b0ab62d845c68b4b05d2061c2788b7286bb0fb4ab7435b98a62e2a174cb6113962e345a5964d14d50b6e3f187fc85a72c0455889b315ce169457842d18ac2352466d83e72add0a7e2ad886684830bc417e42298e0e08a20e7c1cb029e102c2b482e526c612f49178335214e0d746f141cb829e15a437582e903764b9c2a490fe83770cfc0dd833883930c9c0e4851e83830dccab041bb864e5b62084d3a5046101867bd82f91ef9015e0099186809301345d9804900ae0bcc09f806102121bcc08281bb03820fcca6786a10d664ef407f89851b4e334c69f86d71e3907062a785d1039e08c20ddc04d1766012402b82f3027e018408481a70ba20fbc8a7834b01ca4d7488c81c107da36f2084d68125b903be3598bf680c32ecc02b813f25ba04242d78bb3009203bc0dd81a700ae174436991f70e52499c37c86490cc6090405383d1107a000c1ec830d0602018407281cb0f5a04043f7885710fe53c46984241834e04fc2a780b9110d04265d9854f0092450c07781bb00ae04fc1798105009a17440fb8157021255548ab907b15a60fac58041099e4e0bcc36983110e52499c4f58f1f07a2468a077d143009a30145d98057027e01245dc81bb17aa03bc5fb84e5009a1ca433184d517d204245f741bb8092041402685d107de595c8b441a987de1c3202bcbb30a9e013402b81a9178a0a7c8a7965701e106a600a94c10333015c0248bb30b5e4df40cc81a7037606a20e7d6e7069506ee5d9854f03765b9c67041bb82ca2ecc2a782da8353353c65983ed12d251a469884d91a7d06665d9854f009201342d78c0512922ee45ea80ef0aea2fdc94184d917d221fc431878d0332029cb478b9d084213545f74199809a243c48885af0172052463f8b9d01be19940d492590e6906062608daa810336243ab8d8c80c3304c663806f10fe216c3ef92ac80af01245d9854f00c2015c560925f10b61e5c42c87a110ae04040d3813b02c24a14b4381ba80c301345e28057809200542e8804d020a5862024c061009206645d985d1270e015c0d38081027e4e4c093883b229e04045158843142102060cc8049143901860309143009206645d9854f143a04fc52e80812cae0904515408194ba26cc168897480c3012402bc04d13bd01265d9804900c202040d381cf030207b4b79805707e63eb420c83bf223235341f38cde80af069c2a78057046222640b283bf278e41ea0c0cbb30092018404081cf034e0b4c8a783f3030235349048ad285a736f490487c8839f04fc2a78741039e1f240f696f30462090699183eb0dfe05943d6907b08f24d3a0e7c74112ea02d62e883ed06950206030804d1292522c5d98049027e0134030967b272621143ba8949229e0664379815706b64ba453f8f7080c32ecc024813f2286020403080b51a9e05940e78b01257e58441df83d9269d073e0b282d2816b2ecc02480612286456c6c68109039d018604081a71766012409f81990a9e018405a81ed257e15d4b08807b077e0f4494183d9072a093c44c80a7269e0704369800102ca037c39486b72c5e32ca05ac13f0a9e555405a824126460fac37f87ad20f611e63f7830d278909061df824115a60c345c440b5a38e1142030cbb3027e0fbc030870702ae10541df83d11132029c369926723a61ca41a391a30786201c79e86b70e8e3d02040c04903322ecc02680b517aa11e495f857507a24a0c26e80a7010231b45ce4479809a2a040b182d386d24f4205acbb3009201348ad80b517d106065d9935d0a9e47bc44c87a31a8a11e2024c199009a2f140c0914f009207b47d68ced07ce32a2024d143229e01340cc8bc5176653041df8049158106060c081991a3d06060cc8bb30e8203c40c08ac103da018495f857519da0f449418ca909ba09249078c1e83031d04078804d178a17040c08ced07d6176c3ff83bf183e242c5c4418182c2069c1f7915b1a0210541df8f930e8a06020ccc5d1002a0b4c0cc94c1024d11965588ad32ac22a5a220c3ed21f90dc61f387fe86b701345ea42d39766450c0cc8a5d009a277c2a785d105a628ac0b282db87d62482169c3ef2d2622ec20b4199802a4dcc1f782d317664afc1ec854f03310b4e0268015257e2ecc1ad84eb09e24b7c4058bee855f0fbc16d429f99da5b9c6544241aaaa4f4456941d3a6821954a944199aaaa24820b9c48f15cd02d608480b482e341ac0cb819880ef0c4478f40618aea07b403d890329365964383915f0032002c010813102e20dc4125404d8ba20014026811900c20b4c12081050362074c15783ff199a1cec8a792b31fae51fc0b993e701be1c2435086b308c201dc178899b0dee0f5c14f84651ac211042ac95971ad24ee442b44658ad22794048c27111c625b203bc1d31fae1acc08c806105a651fc15783ff27ce17441208105009a053c03b86ed012213d2169c04d02d204642e88241020a074c1ff8ccd229e4acc7eb85370e121acc23082d316620bc437b907300b2067a169c1d31fae1acc35081190ba209040828ccd01be453c39d81b107fe))) (q (ReplayFast.packedGroup 6 0x29c20c7c089055e00c60448031046a00c40c08089028a0fbc172844d097a5a4c92e822729a100c60848181011216541ec947503c6080c10e82f30a4a049ca9b83fd0062066425d83311b6e35246dd8d87034e059409a8d81153a324c2fa4031802a134410e803109fa15a40a78469066a1b941d282b505661a6cb358a71031e4eeca8793d9063a196420442d3acde08d2157c1f128e908d6a3a82d703ed080e0c08089040608d42b68099098908d61018089046a0abc209423584060424110c089030215d426242038132080c53581292cfa2c640b08b8b13962d841bb82351695080e1a781298a4a085a044c089007e5304b3e834d013204a46768d1f143a2f1499187af106a139c27684db1a0e340498e8d0e825302240948181007e105404c845b03e259f42e482211222243c93384e709da1c7c33283fd09b657b411c85d7040508860c08089007e04a420a83d90132116c0f8834d298217241108975176613f42db84e709da1344332852d09b6080eae982028443069c169412981320d34044967d007e53041108371088a04a45608ced1a3a2f14842806d09da3402094c089007e5304b3e834d04420dc40948d4d18062bf49c5816506d204e4ab78c930abe36642708d8882530dc411e84a7150204a45d984e709da1c6c5f7876d235e2fa2253c23d007e069c20a83d92a4a0b4e27684db05a511166a78dbd1a3e2c04602836b0ac20ed628d956e86e3296c4d98a5d13be28ac50e823d0ac20facab7434d811259f44e58b551632116c0f8809914d655545b08b4b06d208d6222930884430d3c044c099011204261e8833b2c3102262928181291a042424882350112264c52b89971b762ffc66d81a725fa499c1fe8239232e0ed40858d870b4a368a044c23503020f4420a83d9291a01242d784570112199426896070442069c1a6852f1455088648889df180a2ee45f4822121ea2fdc42b87650ba50d360b293210202215c87a8cc71b1a25c411084bf1af902263349663011241f439485490a2e442a11ac181291a23cc47b8b8d170e2c645a592fd0cca1c04b038221097e2dfa084c18107a210541ec841d291a149410b81091a3235244c98a57132e36dc5ff8003270a0dac0b281a724a61eac3d6865310961fbc8ed834d06a22ecc17f8301046a15a464983fd0e42365c13a82712b4e147403e837123090426a468525042e0f4420a83d91292049c11880f1034e494c080885721ea04246de8d892666138c6cc41098ab20422250cb8712ea2be2232c5f10cb61c14b29442196aa012468c40b7843a00fc27384ed016e1af4a6343cd8cb631021e2c33128461282101c6bf05725aecb35820286e34c54379858106e10e2e03e968486e343ac84f828113310d3e01f8c96855f0abc8aa81f6861313bc4e983e908c90ba651689e107ce284a0c2c271069e09da0c1c33f02620cda0c0c0990302582c59489f1185a061401f81f103d6105454b8b9d07b2058c99087ad0f2e0ba462f84e70306312c5d9813b19250ba69d384ed18890616b058181165230b44f88c5b009216bc026852503ee2e7463183c91826069c1e28969183e311499984e31895060e27684e7007e134429683088233078c08c8a9283030264b05818103d607c401f85d105d20a2420284150a4a0f642608bb306e21c540c1875f030a228c1bf83730ff22f541e58f928307139c1b884ed0256024c4d981830716069c92987af15d62b9c3c484208717203c4278e8083072b1c0c1806f1d010dc61e68371030a15541c584a6879b2b4c54083cd1365130601f84150b9213f42b185b729f2139c27688af09b6574ca3288e2879b069c9298ab10f5a1ebc07287ef0f121f6445095fd15fe1a9457784d309ae2ba42108ae48303582c0c081f706770f449bd418181321494b0581e305d20a2420283d10006134420a83d903021c542ba928304920cec6a48cdb0ebe08dc4518fef0ff20d9c1e5433b8aea4a0c12483d1082a0f6402483c508ae139432e8663079a24445d2833a879b16bc0d383cd098214be6a78cb312d234c2272c72911ce065c47144c1834e494c080885721ea13046708ca9198e4ccc2718cca8983039411b8f091fde03fc1b39194879b29745158a1d2c1a28420c0c34b030235246dd8bff1b6e1bfc2724181824e0d2c1188949261203943d687af02021fbc3ec8857114257f487a8dbd0d4a362426c818085d3582c144840505d21c5426085d1007e07c42768093139629ac3af806b11461fe473d8e7d06fe0f32296c56d2506431c288c457174913061e889cb05d210541ec84c12dde456c58c8b8716962dcc072806f12360432260c4c10a5a14445c3452d85d213042ba92832c16078c4e58249171a2c645c38b610ee22d2c37f80e526124574784810106ce03fc42b8b5509b20f145b9933f176513068a182e9ac16149410b803f03e207ac20a8a6b07de272c26082e916be2d249028b1685d3158417444c189822d8a292c3d12981146e1f383eb19c113065368b4d163613041b983e726121eb43cb87ef0a4a4a5a288ca6b0ab60ba2284c50907d20fac5da4509aa16300227fc57502e21ca43958e5925c913be1f5846489cb069cb1644bb97fe012458c4309861202da0c2c55502760dc425d818480eb00fc03a44d180360034104820d29ea035434d82b489832d3411b8b6280eb) (q (ReplayFast.packedGroup 6 0x1348a180b9069252644d28eb105e224fc0b283eb1d5e0f1c17c934e86631cecb3841e592c6001447b41e38662478c0f281e3065a01344724331ad420cec0f8830900f2172c9bb834d04360cc21a6c42310e2265c02488f6866317ac01885f90d3e029c00782330662104447b88d31da2254c4d2800f0042007400b83eb29310cee18e81fa86634004053431d89b601e2184c00f003a177a168c16326b1054628686eb02a10ae623384730a9503be07786b30f9d03be15c89df01d203ba15cc6b313090986106882e847b1c440f4c36107260d7a0e7c2a526a9061e6058005163903666e68e0a80ef01dc79340b585223d1428390108103453c2e880b503d2020409b81268103061c0248031016a073c8a781e901e201344a481a70b5e029c08280b92bba1e8442c887f0102138c26c80d9130a03fc74941e9830e0fbc05a816d009200c40e785690e0e456c97e928306c21dfc0f6935d006201243c384fd014e07a442c87a1039216bc02680b9037e069c5f48149173907a62d7887f0f0a31120e4c78513e102d60c383ef229e16bc02680490062029c20a83bf002a02d410a870722b6159c890872f0da619240f48a9715022b9c2ab814913664b6c0d385af037e13ac0e441e9a2b6453c2d7804d0062029c2ad81e9027208f45f48b9d00e20dfc109817f0fca0c7a0f4d15b0b5e00c40538c1f1a0205240388a1d03d2137c687423d827257c485d837f152108562d7804d0ba2252407887c90792156c09c837f217502d60c3804d07de105400a83bf229e16bc024872d129203c43e495f10ab604e485d8383016a36f20c3c5d1030e08f41f7841b2c7e085c38392fd042a081c0fb423d87de174411e8a6b082a05b45948031002a58fc10b87070aea06a41b084fd0f0e1e1211ecb290ba200c40538415002a58fc5aa821706fe084c8ad8b7300e208f47208e68847b061c0bd85d10d8a106a0c3c5d107ea4cec0f381e3139629ac0c3915b16e601b411e8b29012639ec1bf937316a908f62e8933b030e078c53583f5082a31e493380150ace1b4c5aa95c9176508767bc82991f3d085663c92670ace2d04a75420787de0acc20d41c9817e1b5422841738f663de209bc1ed2de504a680091111fa1026619481c880ab173c2b381b1040d00c60948015063a00c402a8b8701324dcc95f84cd04c20f6457c8bff1b0e4ea43d58653026e59b45d984eb02764e246cb413780aa00c418e8b87025202649b983d9099a2ffc00a92bf15f24ea43d6879702c209846c38d49026e05cc62d41378abe178204cc099063a01540188db71a921bf466d8b87025200541798289080a530419d850917fe069c001967507962be43fd856106ee1ee4ab09395079204dc10e82151f8d061eb1f821682e704a400a80310572107202ac129006213340948015006208f49b992bf07b2061c02483ef0dd6448c27592670e521be4331817305a243f45ce8bd500aa2fba168cd31198e2fa462281a7038105ce540955502e5061e018823d04c22dcc0948015257e29ac2ad8b1902c210749b994c107de2e345b08b4b030e2ca415cc21d056719944dd426189e200c211ec129002a0c7401894c1042e252404c82312cea146c87e87c88253098418e8d1904c20c741b8809904c20c742928dbb132e264c5c381291a920fac15984910572128411e85111b5d0ae693f80308567098418e80311b760fac6db852706622be2130c34d04c22d5456083d12982347c159809919d90ace0268bc5053f0fac87e4261869a04a41e894c126f609843329267092220f411e80992bfe1b4c1ec82b30092115c5d288d912a60a7c48842b394d62e3447b8b1916c22e948a38457176509861e8937b298209844a483d129824dec15987c90eae0264118855b19be0da41ae42b39b7a3014580838326925492130c3d129820d6a11ec3d10062107433294c102421afc09184df05723724a274129847a0c7468c8261063a08f41848c5b025209848ad963f069a08f418e8b8719b62be46dd8d8705662ffa130c23d063a316c1a6823d063a2e1c66d8af91a9214946dd833b11060fa45ff82610fe508f61a68525047a013404c82d1178a33b460f8ac11a3e0dcc20c42d1847a20f41ec8099009a0d341688a97185a0a7c5ce42d1825208f404c80490ace4a0c124883d07b20134292834d09ca198c168855b06fe55bc5dc8c0517aa2fa41dac163030d0b460268b0115a62a041b38418847b0cec04c8525069a102a094c129063a00c411e8525069a36dc68c8cdb1b762be4a6c856105a20d7464d8bfe85a30c7457c8d1905a20dc61e8937b17fd08f604c812907a25304026834d047a08c46de8c0318be2a5420c423d809a156411e82310f9203c41da8948869b00c4198c3d1257d04a6094831d80620c2e0f9845a853f04e41b4829e8613326c01842e98412546478142d78b7600d2169c1a725a24ea215ac6e111f90ace0d3813907da0dfc72942af85b6238a130c7b1275108d60378ab6844f3d6c130830b05ea3cda110c9cf13722e244d44203a0561c7481e418f86120ba20c0c569217e1d54a6e8034821324ac12440b7939a012452c4089aa5e36da018c181006202dc4e880b7006206041698088816f00c40c08089016e15b426240b782120884018c099031e00c40c08089043a0ff427683c50ac616dc05b800721ae) (ReplayFast.packedGroup 6 0x5014a50943301021384040803f040e05cc10b41e580aa0e540f2821b0242106a10dc39b072a005401880a70456086c274829b19da3b4476583431d9913a6813904920660d0c118c01519d908ae7e38fc505f208ac67641e5810258fc0f284e0844f307c54b81391651085610b813903c71f2457c407b8062533c355828680ab00c40538021002a13a41cd807b03ca08545aa8a6b1652078c02a4215877e00fc00a8031014e0084274807b03ca138411881e7042a13c44a780490ace4a0c0908227178a11443d0885924be462c2ab8ab6844f0e6c1d08395002a00c405381e3044e3f1a10ac021042a085a118c0210062029c00a81cf09d107960f2839b002a00fc0108031014e085c07884ef03c602043e48fc706d208c2284c1230835079601881e489df00c4270817303cb1994103952a82e7005401f802101e205cc57c407b872a005400680210062029cb1f96c1299e11e435596b700f60a1c93d81e51e6905ce01880a70042005409c84e90736078c1d183a1072a00fc20d81211b9605cc7068f35041e068c77844e9851e463c40344e189c20c2c62d44e1802a0c2c0108af90062029c1858d19042601561bf8fc6801f003c02a4261801e098207ac00f01e9034600780d084d7003c135425d801e09721c6c00f0719135e007891689a3003c9fb44cf801e241a266c00f0c2512de00784b6812b003c04a4239801e08e21eac00f07a9131600787328983003c8c644bd801e585a253c00f232d128600789f4879f003c1e74479801e4f9a239c00f140511ae0078ba488d3003c8f04467801e4252226c00f2cbd105e0078416888b003c8d5443b801e5292213c00f2909109600790ea8847003c44e4419801e45d2209c00f2269102e00791b28813003c8c8424d801e42720f6c00f213d031e00786028047003c01140799b360c2c3ab8d96804301e4042960f03da107400a802080f3522c007824d09e601e40f6803118b624746318b29009215a43ab8c5f2de24a0c22b87b3018e585ca4a424d89e213cc03c948d257e2ca41df8031049a029a12fc395072650f2126c94f18b6312c6228b9d017e155c0d3908c82e70a3c09bc39b276101e609b807902e658420e7c395083501ee0e7916d0f82527203cd2bf2c220e541cc81ed04a25bc427f857500f64a0c12687d109e600c405380790a8e151429d91670e56065412f860d04890656018941a80f358440ca81ed2de201e20cac1ed04a25bc427f857500f64a0c12692bf0062029c109839311c61f447e38fb927620c0c12c8955032a399a0b9c1ed04a2107400a84f30062029c1f980f1042605ca1fac367070234aa1e0c3c116d90fa6ad0836706f20dfc56243d180621a7a18dc1fb00ef01dc18d830f1f050c6e7d7831b1ef901861e888b100c10f467928f2705ee3c7a03bc0771e650f2e31095d0855f094415743c5878a2c8c1b38b58878b0de41b28b20869b0d34a534089802a00fc0444375935e034c9d88313062241d479a437184a20d7e12488e2860b0d7c77483051db90d7e17b83111dbd0d767168e391be50d6e2dd94fb27c614821a6c313203d0d2689091f702ad0cf629992a48677003c9418ba481e303c468c433381a60f0c1898f34865b3974804829527690c7618e900905f23d1218ed17f052a0be47654309801e00341f996c129d211e2183c3091cb90ba672e902705f20ba2137c26f063a417c183906e863b09bc18982f920c90c2681382fb20b10ba68bf8f4684df3dd47b082fb1ed9097e10793c284570d0c7e54227801e003401880a71c1a372c7e282f92aee3cd40ab84570dce0cf2010d6f30041086e1cd81e2841f14542de420b900e52841898b4683cb4f0474d41e386061b6c0f1829b0db23b320f1d02705ee40ca069d3a11fa9007e00f8960801b007c0068960803f0014479401b844e288a00bc20d041253d47fb400d927a07940f180170062082400f800d0036082c10782710436034c9ea81530cca0ba210dc209041609c401880a70bfe083400685ed041e4ffc21d82f7068a0bec33286f11f7d07960f18031014e0824636891c83c746741f78950802f24f400b8031014e000c1e388f2802f00c405385fb041a0824006801b0bda4e7c7e880170d3d045e9fe822b00862402010c1ed00624bd40428021003a045c538407980f2043667d800516a901e60f18d1d021a33b403c8c1f03da32a4084920e83c701e460f810d19da0dd40f68f94821b02042798d1880f300c497a8085003a07b449e8021021a01e408bd5bd0bca093a086c08104be346203cc08525ea07b449e8a710043003c0088116803b09d4adf826e801f0c74007401789d2034a007c00f2c6a17f400785eb0c02267c43b8519299d003e4a1800f002e0c7419640179176007410d80170ab611ac01085fd0c0217ac4d2906112ee1464acb833310c6037c3c6810c803b003c3ad8962802f003c01088cb000a22fa007c031001e00740698079084e17e42128287002e387c0f284ce802f17e4018801d050e003c06983f103c617e4018801d050e008400785f30bd64dcc11980170cca137440d92d2802f24e40108079001e17cc00b808b049642a426c86bd28a222a20f2c6b903c700c4053800f0bd6240414780150465008618e81e50062029c0f1830900f2172c9bb800f0bfa008400e801711ee265c45d89530092))))) (q (q (q (ReplayFast.packedGroup 6 0x10f43248ef704f64bf40c3427b84f6092a10cc0a7002a0a0c08a84070e6205dc3058649056208642399447030d11ce77b81770c9209c401f8031014e25b210cc60b10da1edc06e41878e2a0054006864d0c5a11ac370815681bb0864a1b8ed2814f005408a843d02ee192477b88e304a2192406e944104f6003401d891f0be24c54a1f80a682ef061c0bb801d20620bdc8124283801a08e4346427b801a019402e827704f6446c17186c708d509ee00980070a261bcc2ba815882ef144428d8ef7002a003401886b70c7a11ac1c685010c7a0054006803f04a20924125847302ee23f4364874d01ba0a0c4fd418785621af476a8f77007e00c47fa90130d72026c82a82c10c6619d413d85d50fa61d0442a4115830e19a4b588015022a00343348239080e3bdc018801d007e456406d812b1262265409f8f691e7e0bdc7af41158cd2005400681150dc219ca334c1871eee00c401f82db8dee30320c3c03f0062061c08a801527c61b1c28893112a0e30320c3c6bd022a10f477b8015001a00fc01882390cd207e40fd857524224bf409184f105b6061a334c6b90062573c347866908051a3e7cc86b90d1e573c0188be5006200fc2ea83e707da34bc334d15f0cd11a3e06480310a1d19a600e803f006224c412d8adf02723c8a077c0ef0d6907763da868e822b005400685110a3600c40ee811508161304af241dd83ba15d400a800d0472474433441dd8062077432dd6b10cb519a6288846b049a1b4232dc03f0cb5077677b801d007e00c40fc81dc830f061c334868f000a2e5461192c3186107760ee8c7b1e651a3e58180c916451a3636393e285b70b6ca2842d1a4a2466416844c38b96130a342c4a523e519fe36595fa8cf7144400695d10d964344339c567014d19c6006840b0e9a1cdc988466d849a0ef2233c74d18190e3635b8015001a00fc2338665071a3032233c015001a00fc4b6846728f519ae5b380c9162119a601f8b9b019230da291c03f17e63594064c0c9000a101401f8931000a025a064c0c90a1300142028320853f19943b44231828e008a064c0c90e76001420292f30d4208c4b388b4b0a52148ca294231800a00fc5c3401d807e007400a8d18837f0254234401d802a19b467d801516aa06fc3388669002a533c35086b3003a28749de8d0e803b06fc8a094cf0d5e0fcc024914301021ae429b84eb004200c400a80550b12192c139851f0a124abc127801c837f020400a8ced002a347c33886690cd600540df8021053e2b020dfc01516aa08c400a8a1d0ce219a40d385af006200541df80b9037e1e7c080958f264632aa118c081046119c600a804d16a9124624884dc8cdb0014335c01516a90a863818015001a1fc437082a08cd300545e2466783c24b820d1c1a30bbd0a5680b9059052a3b6a330c625045e101a32dc25b126213be0268d7088a31964a8841bb807e096c00a83bf126235c467d804d027e2f949c9909108a102662b386eb03760ce419f866901310a2614484ee86770a243b940a78676029a08bc289022d19561449410803b0a2400e464b85121e1a130c261014d04a6144812887fb0ff405341cb8512072a068c0d1014d06ee14481ba806300c405342bd85120af2323c2892581137614484dc845b0a24116464585125022029c28900a5190e1448de28c6f0a246ec42478512091a315c28912990b1e14482c689030a24240461785122132309c2892945184614495bc8c1f0a243b744938512124a306c2892545170e14485c28217042c053410f8512043a11cc239014d062614481888c070a249ba46018512562a2fec28928b917e614495588beb0a24a954125851204922f9c289281d17b614493268bd70a24a3645e3851251aa2f0c2891001177e1448ef08bb70a24a6945d38512527a2e3cc91014d11ae23580a68b830a248d145a985122ea22d2c2892db90b8614482e08b2b0a248f243dd85120f722c6c2892219162614492628b0f0a24a09458585124cc22c1c289128d15ee14493968af30a24a6f456b8512540221dc43b014d15961448de88ac30a2470a45438512150a2aec28926bd154e144930c8a9f0a249fe454785124e6229fc289231d12ae14484aa8a770a248894535851221a2297c289217914b614490d28a4f0a243424525851241da10fc21f014d08ce144823285630ac405342ab8556029a152c2a5014d08be144822e8a371a54053451985121a7a143c289050d144634c80a687af0a241eb40c5818a029a065c0cb014d0a0614080a6819f033c053450d850a008a277d2a30862500c2dd907889d30ca419380b489c3386c713828b1c190b26018857885370964733428f9d960a44804417d84425524148900b02fa3d12115ced50522404a110ce4b052239d210ecbb30062029c1108651043a0a440a18817017a309c805421daa922a2c76941e583ca414a10dc21b11d502d69cd80b511d5086e164829d13ed02d605a89f683cb0a4c8094173843a3e5a02ac1e50062029c1228031014e07945a3803f002a0a3ca2e8173043601540108e2101e2576420d811d2b721384113808115822f141b98c9e843700c4053963f07e645047109487168e50141a18cec82e700c405381e5051e517402a801502e64504a439575280904f65d9813d027e29aa0b9c031014e0794147945d00aa00545a382f90626) (ReplayFast.packedGroup 6 0x29c00a85e30b4a151c2c086f304e653a41eb810307ba147421f9141012a0fbca7541038012007414382e8812b007401f809481ab0354314868b014e151c00e80150bc60c7429685950b021cb4ae840d58b4a00f42ca80d5289e1694004868b0aba15cc2ca40d58b4a002400a80d4812b02540f140a787ae00543148309002a178c05385471e9616940048e5d0206165408f812d84d2157435f411f822a00f4a274115803a00fc10a4103802a040c2ba85690de5040e00a85e3014e16940048e5d007a151c2ca819f0a924bf406ad4e9050d029e05380d501a3169401e800701a21652053c0a71f2a040c170833b0d9200542c481150c52151c33f85a5001206241de803f08220b6c27581fc822b16540538f9502060b84364843d06761b1c332872f0a661a12081c595007e16441eb8411094a0f7415385bd077a1cb429640d1894a00541ee833b057a513cadd872d049d029e2c980a705c20cec27580d502060f5c068841a820700fc9ef40d585c21b1c2ca80150c1e4bf437940d188223e52053c3a1002a178c72e40a585125b8204dcd29009a2d6204ac3690185021618280a680bb040442b87af106a519a01bc015004e15d40b680730e0e00740f4805d2616457c01b803b285e013c171405d812205b43838347002a009c2ba8073006200fc0fd803900ba22240ee4073a0d6065c0cf405d82da07a41a380910072067c75a843105c500e608e8eb4806f0e4c383816d03d200c40138575002a4c2c8af81711d3e0a0c02e8027049500b6a1990c92d2d009e01b821f0c520aac7b28031005a199401386d30122007400a803918f2159c0ab8073007e007400280c9033a297cae482ca807300dc10f862905563d94018802d0cca009c0488015001a007401c809502ae0214039d24300e63c82042c00501922c62039cf2f1e623a64302809b114a09f4796848b21bd00e601b80310122009c01686650d7e087c01f86d3003a24c412d807315be04e479185670c520054006892f025e14541e7803880e7007401f825b132a490c96e8d708073140c0058019002600c400a800d0262055c097812d0dc2025437384c3020658c401c863f1c02152a01cc24d04c20ef201bc02d0cca009c00e801504ee00e4a3e806128661c1c01b40398cca024435f82710032002c03984f11542138c26c80d51b923ad201bc27704e201741288091002a003400e947d00c250cc1cd839f06aa3ad421d80d100721f0c06a8f79006e37c41878e06806f00740428459007e0ae483c80370a0a16f2042ce05061e37ba01bc0371e5a0c3c7d540738cca00b400592d3010a09c413b80910e5e1afc08f85390c8201ca042c7070e0a581a016c0270da600fc01895df005a059c8b3814703762652039c0911d6a0d1cb03404f9bf6381c17b8e02805b009c3328073010a00b42ba838b01220054006804e810b005400684df0b9615d41c58091007e0aac068825504ee4fcc04193bb2d06029422a810b226659645e1820f0dce1112039c0270aea0e2c00a800d007e01cc155843b01a250c427a4073804e15d41c5866501220054006802d009f09dc75a80830502008a016c0270aea087c016870702da4c2c13381e8805b0054a1980270aea0e2c00a800d004600c414084252bbe0ff420183bd05be0932013c665006200fc0fc9211006200fc0fc955d002a00c401f81f903f602143328277043e442ca1790c905563d9414f95df020a15d40bd82510e2a024408a90ef02b6141415886bf0386100c9ec804f005a17540188403012200fc72b802700e61de43bd88130fea0d5c21a9023205e41141a1825b071d0d5e829904f114a404a016c5d51cae3b4c01680730ef2204c21a8ed48563165c2cc8498822b0054042866504ee442c314829f0aea004c0a38465049d02460488115002a19ea141c16d06c207bc3c281dc822b00540068511056211e408a803f006256ba13dc01d000a03241bc8b0505ce0f8c8164205a0b6405c1608ffa822b024400a800d040a11ac36586cd022a101c28d803f006209ec8ac845723ee04ac1c680db205e0a0c00e42b187260242141c37906fe2b7a13dc115047300fc10cc0311819081608a803f00623e1a08ac6b70a22146c00a800d02e9029e75d82fb1d81024635c80a7022a101c77b801d1f8e4ec43988fcd040a0de40484205883e3bdc7bb8fc11fa619d410285110a360054006803f00620e347e788b30ce218bc304947b25160b7c360846a8123007477b93b1014e3f1c7078e0d01220454288851b002a00fc018825106fe1af4338827b181a24ac56f417588165792048cef7014e024435e8fce81230054006803f0062086404882390b5a0a0c0fc817507f60d8a141c0a71dee3de2048c6491dee00fc01880908433192477b803f0062238c10c827112d9086632480311dee029c00e82190aea09c41f48fc68433005400682390e5d061e07f82ba814f029c77b8177a762007206ec03f006225b2053c219014e00541418115080e1cc40bb860b0a220ac401f803101ba1efc42981872622119c00a860b0562101c39880dd0f7e214c0c386f30a261414288803106ae00dc2ee871d205d0d5e00a800d007e0d5a0c3c6490a361c54326862d0c5e11cc0c38e370b961ad2239c015001a11ac3708283087a3bdc2e6827b25fa055a1abc45906ae30320c3c0150506)) (q (ReplayFast.packedGroup 6 0x74109833b2dc217f400a80210a7e4e441e18f59025a53a4add82a10cee007400a803f1eae0c0c1c982f11e9e081c040874718b902be0a78fe2815b18849f1931121f60cea046c33f062a01aa045c3a9074e43ea03ac1c3130a277a033c625008e08ba031c27f00c501962c18ac28047008c22d405f80be3bcc38c8ee680bf1c5c5d5402584060194148822b0e3a402a011c03f03e6139c01896e103e2105438a80750bae13b426d86bd0116415c1f780230b3a167c1dd8e230a5a390a011c03f082a0fbca6081f10e2a10140f984e700625b8403a85d709da136c35e808b20ae433c2f68025193a17640f585c9004600f4046805f28462ccc05a40659d9a1c7476a40238b9200c427396e1007e415c312841507de02b4a608405219e17b40128023000e002c0238179016a4f64369827511ce0872011c03f20ae189411782750046004c15e824e804700fc82b85ed002e1724011815500ce019412180b50e26152a056c011001200640da82a902f208bc05882750b364f62045d6e10b9202bc0c482a9158613f4a12808b1baa1c746eb408b902e3a747114075807e07cc27380312dc207c4202890111da136c03a86bf0d0613b407390cf00120064a6085ed02aa1f3410d802480eb07c420281f309ce00c4b70803f11da11bc2f680251202136c0578415002e17242eb807529ce086ca119425008e008c2818ac280eb187c01880e70c0602b432c844480d7043416581af01e2139c03a810d00620b6c082801d03e207acb70811711da415c34584db193a022c32884ed080209dc083806b163d022e0e08009002219f4273803101165adc28c411785b60414078810d006207ac00e81170af2001c004823509b603ea11ac10d003a0b6c0788117006215e400481c1007a1a2c0f8810f02ae041427396e103d6194426d817d157629cc55c849514c5070633e80e6822f07c4018810f02ae2ecc2c4810509ce5b84480821b0c5215ec00480e70bae17dcafd406b81e2139c086803105b6041405c806b13c503c608681c101e2007408b905704a64f6c1d9828b046a01d401882db020a07dc2e996e1286612bc01a842084a70b8408680311952045c0e0801d2a26415c07882e9046a01d460f826512ba1f8c19788e304a60c3a132d51304ca50a470c832f2a9a0a6a187c6b711690b8608683f305c1045e0e0810d0062007408b94c105c103c60e0810d0062007457189010bc65304078428b85d20704086803100023e44148828b1d5a4e447bc42e9803a000a132d44104ca399a078c10d038200c400e811724ce03c2083c107284d08b630885e920e90706086803103820074a6082e104590b8e0c480092bc10706086801d2982043401882db038201d4082801d05c218ac60f8b55084202e4552916d2dc2147409441af835e04320e0c10d046a0702083c1071d72098c7254107852e3c1c0838e6685c301d40868031092203c211acb55009a346203ac10d046a020403a8d18846b043400e82e1192e0b8417184ed04690b1e05c8e92846b0b6c08284db058d01ae16d8e4b00d608d2170c2e102190b8e00e82db020a043416f82e18102346216fc7070062139c4e8856d26ce5b84397858708010b6e0868a1d0596079c18580210383070400e94c0838332a40188b5501e2346468f8bc5158202040d3849119da307c37f81c08597007420e423ba29e08ea163cac1143a2f142858d1c810f1c2483a8086839b139cb70405d88fa0f84075805d039a4fe429595b285731034001412f8bfe04ba0dfc567037d04660f58118856312ec28740878e06021a0ccc2f3033109161228030853f157c1da4299878e0f02144c48100610a1e249803084cf0f5c04841af803a1052085c51b021506ae163803082df118c006416587ba0242096c58d0121039e143803081c706bc00640e18a820f52036c4ed0e820c5c273800504ce2dcc26d85630b6e04442e28405025a23c447a8b7f089e039c28791b514d6157c036816516c20f7c37f816306de103c8d8842d085e1e4c3cc87ed0eca211c412835124c2520c27c84fb23ae18c435180e301c21daa0b2c11109ce00141338b730b6e10142b1812d09b62dfc073850f236a29ac03681050b9231e4383816f03562ca45aa83791cf5039e227800507ca131c073952d0f0605949a38b6118f22ca2133c00516e6139c0968741062e00145c1840507721544215811104ce1b4ca94884105124532133c4b5000a04442029267165201bc1338aac85132104416883b0eca10ac2d88837020e520a141c749149a27740758a0e8503093424380c684fb1644abe4267a44214a2130ce1b1c4e0a4c719425584aa0f045aa4255800a0f1c67d421f89ee2dca0e1c10503861f3a10ac9010ad64e7a0e1c98526fd04460028110837700c4298417b9c1a389c14c8e3282e310643944147800a272a097c4190b7104b60028b7a823f3ab47cb82971ef1040e28e86f281ab013459140d1884a0eea053c547002a16942ca8589007a035404a80d12b82029c38a82511eaa0cec332848b0205029e2ca80150b12035404a80d11682570400e80a705f2047c38a8251204e408c19d8665091618ec812411f81a22d042d2803d1cf1034604a80150b12151c9c180d10ace03542d2803d0012178c2ca801d0cca09d463c852d025a0ba2081cf531cbe18ec7a8409581aa) (q (ReplayFast.packedGroup 6 0x4644d940638306063c03181eb0595018e0c78183139628744ef80632cda1bac51594770e524c8c2148151087219243d684d31482208c527855f08bd018e27389cb14a604ec2aa81a70062018c44884ed2aa1063e0c181190e82272c0358a571172105c0cc804d14561bac0fb92671f2a0dcc4f841838306063c0c1803f13be07ac20e418f9396277c0268a56830700c40b08183031e4b3c4e583c7027206bc51583eb269e295a0d7c08114ad063e0c1811900621d040d789cb129e0f1caf883ed031d06be179803f22f2294c0ab96e11396018c7504183823207140fb803f05e600c416f84e7004a5b8401f82f300621054476954307b2043c1b48a5312ea26fa08fc6830d7d04660188119291e15a408f81cb0306020403589cb14560134089817d13be27c432583eb06ce084c7ef84111ef9060e08f81190062072c2b4948f09fa271c50c8113030605b4383921118f207a42e081c8832b0094b708abc83070464a478031023e072c50c89c7022652344ed8569144e0fac0be89f10c960d9c1098e111fbe0e541cc85c3135d05f696580310396137208fc119291e047a0b2c02314b5047e3a08126823304641a78a56823301244e5410d874a1052033c4fd1c36098422580668163373c713829d1c6501e670d80679b9e0a44713403d97662b6c0028a68805f0d34a53902905f240da014ce1d1c1e0a346e84025804a00c40318029004a047c01780b1006200840f98067017e01e482b8625046600f401882150006044c0be8ab880f300940188067017e00bc014800d082201e4312811908f2043203cc031005e0cec01480790c420594add83090566159c0d74079806202c408f802f067600740128067017e07cc01483750102365a033c02f03e600a408f80b10062019c19d93e300d601e41ba914f042d01e60178079082200a403381f3001a189423c821680f302c4017811f004a019c0f9802120ae18941e8867700f1019e01780210052047c058803100d6019c08c89af05662ca41bf8a6a8233153c053926680cf07cc010803120ae08542ed800302fa29aa014c025023e00bc0588031002a415c0c1802103e6019c014800314d61af409187290a8e05f2014c067005e047c0128029002a060c0f9802100f300c4001821702320fdc5c58b6106ee29aa033c02f0162047c0128031002a060c0f980bf00ce3664a60807880cf005482b803100060a440db8f450a8e499c033418380c600c205ec1d716ee02f44e34179802a13a482b41198522402a014c0b1023e005482b8625005200c2012c03103060094014c6770a3100960588ecd023200c40c18025002a08cc005802f032a029c933833b082205e4156801d007e047c058802900be070c17880811b72336482683130c6a3a8a0e1c34d11b60be476f4029823200c40c18025002a08cc005802f032a029c933833b082205e4156801d007e047c134802905e20d34826834a805300bc01281950062046405392670306146400a8589055a104401f80b10102430c1ac851f073a02242de8ddb1bba4352012d361006202c408f8ed9005e04640ca8ecd04a2101420a81cf03861af40128ed50c5e00a4110803d08e2048c2bc954705e61824326886f0fea0b341c8402980623b34202806904060a3c17a80292736151c0be83910fee214c2ee845908ba433caa3402985ea181c88a86c3005221b2101c031080a14b49cd9115061a21bc03587f5064e05f41c841c380461744058811f00623b640ca82510232101435e84ed1daa433c31795470c12070c32641cf816206541288119080a3bb400185d100461af42768ed5219e3bac30490b3038721bc428875e832b060c0188119045e153c00a82bd0c86047c058800704963b1c76c8ec300623b340ca8acf04b208820cac2c11825063e4de8a0d010201340c7417989a217ec28c4119816200bc08f8183006226bc82b803f002a0074208800d057a0cec643847902f2059437a8567032a1af4397870706e216fc5948119009a0b520d7c0310162047c01790570822321c15e81e70d7a1cbc38383710b7d065682b80150dea159c33295b904e231e4b0241838c4218940bcc11f016200c44d7905701a600741888eb8810b02141828ebc80c7018c13f8b7a823f047c018802f03e219f428c86210c4651dc312803f011a50940e0412d97fa512466c411f8cfa0f44096811e826f3b3481582971f8d04b633e84a307a1047e31086190c4a1794092841529820fbc08f96b70491049609b801c823f09c447183c8822f02340c1813105fa01aa017c02f039e00bc33e80310a321894058811e805f107401780b1032900be00a80310af2045c017812509be2e8a08bc031002a15e400586250676146433c83f103624544a3740b1806202c42d4841c821b01e46cc410787e60eca078c03100060f1c10b40b1802a4e44048801d2dc2008429f80b107360a9c78140b1802a0244b7080210a7e17f419d9391003a03c49d882f1229e041c103811501623cd2083c0912dc217f419d801d002a008429f939101e2377c9d882f10bf20af4083824b1c49041e048833b0bfa0054b708021003a4e4407893b105e2453c29f803f042e04540f183c901623ce2078c09106765b8400a80210a7e4e4400e812d0c4219e427884432bf6164c07883bd08220182078c091072616a420d40b18122) (ReplayFast.packedGroup 6 0xa9406580c5019e10ec03784250a06059c099837b11ba16f406d861b055e077433396ad195a111a06dc425004208a42228403195a122206ac251007502de0078575002a003400984270042077401f81090806026e12d85d500fa34b4739902d07ce0b9a03fc03b004201140d683d7006d01f603e801c80df00fc3e8947a807715d4941800f002a01bc04d81a9049201140188587007612e45c9801d00fe0c0a04dc015008a003c03780310b0e15d4941800d0dc21b9c063824d013e026c27e80310a2a007405b8285034618346e540b7957a50145a385f305ee383a04fc4bd0049026e00a8045001e01bc0188587011f0c0c00e407f8062007400a94030c1a01fc59482131f8e0964733407f976600c400e803f009201640d980b90f3e05740808b9b18ba4c8c614406f8aea4a0c022800f07ae01bc124887d239200da037c045001e00fc2ba803b10ba41ac5c985b306420014037801d007e07ec0ee878f046e1752037c005031e007401f8203013603541b38fbb1ce2098c0378aaf1cd9016608c80b68077003c00a8045032e007418185752506003c48f8015008a065c01f818d032200eca1780590cc6456403f84e50a821364271820f2b96023ca46927d04ce027a047c2c903b9016600a803b285e06440c685752506003c48f8045032e003402b959f011e056c02c86e70a2a49f412680db08da13940ee80310c1a068cb3940db809e0072041c44d21c90116022801d002a00c400787290b824ec402291f70e02474c39480211f3615d400a82f120ea004c005804b870e067a022c045009605da022c7290cc60e6c7cd839d00960f5c0488575002a3ad404180450866112424e9185095a0cf43674083802a3e6c041879108ae41d2041c3d70736012c0488eb50106033c1c996c1031e00541eb839b0096024475a816b0cc60e74007801d007e51ec4988a55132a01bc09f8e5f11c2077c0ff4083802a0f5c1cd804b01223ad40b5866307265b0400e803f01b624c2025c00f0aea007400a803f217e012c1c996c11262020c0c784f109d61ca484d851f01b7265406d813f1ea1020e01f800f002a041404181fb09fd020e02583932d8200fc007947b0aea474412d89311f3605a494f804d0136559c6b984cb0ba9012e2ba91d107ae3d94048804b0b224c143948015001a187c06386bb0391012e00a800d0aea11a401f825b126247441eb8091001e00740c08995027e1ca430f95f70cc6093452a9305018e042c025843707a635a2025c47f009501f61bc83671a59003e933800f0aea007400a92fd0cca31e42a487010c9e01f401880a702fa56ec2fa8abd168e201c2e982f905e2501203ec00f25fa152432787010a8215d463c80f72602090400a800d007e07ec1eb81b100fa0ff4253407d802a003401f88dd0216131427a400fa5fa1c0400a87070a8214f4120800d001e0644041807d084a499c39196072b8218a428a82810461003e93392fd25ca1c042a285410a7a15241208575002a003401f87232b4e09dc15688ad2b82151c31485170a2a009c253824d08f606c4333800f0d021a2427a42db809a2db216ac8c318320a7446742cd853a392a165d04320b20a4c80b42c587e20eca160c3272afd0a9e6fa8e3b0a0e38ba150c031054205e60bc8bb2854316ec455425984b23ee2129d27b05ae500a11fc0a7003a00bc1cd8252846308c42b4838a8453109433640fd9d323cc44528f2c81eb00fc666409f813e03f2055d1c907f61c1c2ba81b102d2173c27e82c5045202ac07a8515047d0a56183832d1cba0bec14a428f802a05ac01a90f884eb15d40b4807281b300746e5839b01b1035606a885f009a09d20d7c031007e06bc6064231829a08c20d7c015001a06bc30d828e846f08dc696429b872a005400684c1039e135c9348034835f00740d7873b052f4ec400a81310726521c3a74291807e09946b541af80620054006801d007e0a4411c81af0e76377c132874f08f214dc30e851f1ad506be00e8291006208e40dd86d7003a00fc00a800d138a377c8a7813f08f23dc432f81ae852300c401f8c0d0c360054006828fa9d21aec0ba420b8086187c11941ff803a00fc18d40a5803a005410580a5157901de00e803f03fe01da146c3c516de2d647398b3e851707e47ca4283807e00140648b170eba0672129c0a7003a094c72e427f970200146b6427596b208dc59f4271800a1014498806d1719099601f800501922714b588b1884c335c45b682b70a1e110465f4253852a0c4c8bf8f44811300745d980890dae01245c5425180420f5a127d6132865027e054809f1579090e2468e1a83470e541cd83a1034509062ba83cc846b442c2b2833e845743dcae14221a506031a10ed08b0e9e19dc20542158b6a02ec645961b026a20a43bb420780360cd4035420388a603520f9c61f15c107460e88d7683d7045c120806a839f163c2c89137081225cc205874c8393163c7c741c58aea13320e1c33700d506de004822e835f06bc1bc837d06ca30aa0d7c3f518720dac61140d581aa30da031c0631471066601f806314b1063e0318a39000a27320c1c30b09ce00c4b7093ad09b603fc55480230506139c01881431d25006e00d8f5a82cb373c71382971c19054651a80051391018e09d8063000a1d6c4e3413b8222018e51b87410276018c0b281268277)))) (q (q (ReplayFast.packedGroup 6 0x3f5c37b86b3049d013e0008029035e00d406e8031002a00fc0fd8257262a29e201ac029000208e2014c015000200c400780570016003400e803f07260ffc0fc8061037e055a000c00100aa012c1eb80210329000602a800b00960054006801d007e0efc027802927c61bcc3788b47157a15a4313814d0b76186c059813507ae0084a46805309c613548fd84250d4200d410b809d024e00040dc81910f3e1e9413b92d50f120f2490083811af500d6025801507e645048a78087202900a602a804b003a0f5c0108029168e5594a50839f0622383c052402987ae0154005804f0096007400a803f0d261a5c0558217006a00a41ba807f07de0054006804f07ae015404f816d047a1c4420d809503de27b201ac3d70042002c00e8015095e174c2588035176602249fd809b827e3d6204ac04b0952090a027c3d70e7a17dc28085e900aa002c025803f004202ac02785930b320e741cb81b50836026c03f80950316222c061409b8016007400a85f31266040c7814095935e4ffc1a18c86809f17a402a800b0156523439e8501009600fc02783930d960bbc0618095157a00a4069849b01350256005803f042e008400e80950b1602b42578035051e2ecc044813f1bf102b6025801d168e38841b5938a812b012c87d80a4809f0154005873d0a02012c00e8015077a104412296732762013c056405580aa025400a853f21ee13ac2e9405587ae025402a808f8952009202ac3d7012a012c00e8015168e097c403841b05f2501402a8115228204842e9948680ab0f5c00e813d002a0f5c0258b47003a0be4a02839d073e106c04a800d007e159c06581f700aa023c159826b1112089a065c5cf03ce170a062c015007e08ec6064095809626bc55e801d002a00fc1eb80250d261a5c05580c500fe055c04a81e306fe0f2203fc04b135e2af400e830300fe0cca062c3d700962af401286970d2600a4121801d018a0c0c1cf839d00fe126c069926727c20222062c3d700962af4012869701561a4c4d7801d002a00fc0ab809503c60e0c1b480c3010236da05ec005028102de0a982d702b502ae00a800d07e611e204dc2d70111023e08e841a80ff00549f280952ba1012e03f8031009501fe03f83d6810b2b7c7c08b0080ff01fc8b6807f002a0b8c042839b011d025600a800d0129021603f80250cfa005400680850d2e002c0ab809588ae159c110408580fe0e8c012867d010a13f42dd80950b9e177a04ac07f002a0254010927b0311025603f8085072a106c00a856b012a00fc0fb81910136222430a83c8813701fc01283a30b7613f433e85de810b0e6c03f80150ad6025400e803f02ae1bcc010866f010902561d18025002a00341ca8697043901fe04d80a700fe02540058015001a00741cd839507420364181815709fa115c28a85670dce4a0c25b407f872a025403f841b0242029c1cd80a3003a1834181409d92922ffa04ac01d002a0e6c1d1809b0de653a404a84fd013a0c0c6e585150bbd0276051809b002a1bcc1d183a1072a106c09084fd12665b84306843f0a662f2204dc125002a012c018858900fe0e6c1ca801d007e106c04d802f0bd6184c35f8543013a02aca4695a70aba185c29a82530102066405e805f025902ae01f892f210607da04ec031004249ec2ae409b8242121203fc04b024a00c41cd801d0e5217ac017404b872a015c02583d71ec9012e01f836d07ae012a039c015001a00fc04e4057ad82003a025c04b006200fc0d783950746015c0c28c0c80af00c401f839512da30343a988e2809700c400783952d8101167ed8d2c801f00fc284800f09de0c82007c03f0016003a01dc13b14b900e608f89008027004c22d402d839a00c2009c0310026043c01f84e7005a0094476402d802607c418580310ba608acb70401383e2055c0168039002600c411980090b0a16245d9803f0076004c018823300122374073403b8062070410d4039802600c40168585006f00fc2738025120100b60f88157007e02340f88157002600fcae88206802700b401f80130062043c18584e700d6008c20e81f117665b840a181571d422e2a016c1f30027004c00685e50bd2027a009c0310616073401f88ec801f096c1308ade801700ec00a800b0aea003c022816d00e6484438380570d96003401b81e907360f5c31e8021013e2af40298032801701140078015007650cc00594dd0736004c01083d7012250cc0b390c90aea00b401c819e8027011400a803b2866059c0058013219215d40258045001e005401d9433001653741cd86cb001a01fc01894470ba61c1404f8abc80ff011400a803b00ae00fc0fd802c80af011400a803b013652341c98575001e50cc864807f007e217402b84d908c1026e03f81690b9e00ec0228575002a003438392112d1a186c27e8639049a02ac0f4407f8076011400a81ad03c200b203ec25b17c900ee5c9803a80df1aecaf2403b80fe00ec0108045001e005408480d500de026c05b807d04ea16442c984988137008401f839503b2026c0ee407d80de0354048800f00fe042401d8021008a1b4c00e8015007e02dc10890bf04ea428c0c0840303ba1b2413d83bd051a06942d184b3029601f409f899480fb00741df81bd0f461f9c03e831e816f024475a406f81aa003c03f8109007602dc01080450aea0054006803f2a2a) (q (ReplayFast.packedGroup 6 0x40188589004a15ac1ad85bb27061484363806b228203c203bc0011e9101ce000841c80df0b347424067800202c2031d00b052640ca030cd4915f20ddc6db401b8002006c00b82fc80af3c5c1498f0e80ab005c19a403b8ade066a011c02300aa060c01d405580aa2aa40a840558222018a011c147004628da029cd5d1462357c5ed8d5108ee2b5a027c00115c5012e000864500a612142f0804301a241e4160858100ce0d7200bc0010c42151c02590571b8e059433e851900aa0a2400b8ac3007d005e0008057009e005c8e0404f86560f2a00bc0010a8e012c02a90570cfa188428c805709ce005c07383f107e602a4a019425009e008410b812700bf0d2c04e80b92891015e00085470096415c33e86210a32015424b851502ca371c561841480ab00042a3804b20ae19f4310851909ce000c00b829900d604dc0c4804f181a14c40ba871d0d6e509a027c1c508e9012e00080410a8e1884025804f095245b428c8de10cf21804b7084f3041d013e000850109c2083433e80c6809712a415e403f8002105201ac00105fa070a019c3c7170d003e0078728805300040b940278002000a007c001001e19942b0808d01c6195c32e833d004e159c12685c300022b8c05184eb0a75009e000800f0cca15840468117004e0004332800f0ac22b8c32b865d0146133c0bd833d011a01040148337075e2f2429d40298002045c04681eb22920562013cf9b2abd003e000800f0cba19942008901045e170402383a506710076000865d0cca240447686830c05003e000801d082a003a00ec0010cba1994476822f0b82011c1728338801f19743328015045e170400780470671005600088ec801f000432e80e308f2195c332822f0b8214bc003804705ba026400583b10162086c1d782eb018e1a1c2d3899523a6136c27985d7046a09c483981db03a2003c61d83b715bd003e0008ee320ce0a74836400b9202000601380010016024405380150a9e15e42b5801d001e009493393ed05da022404d8bb2801f009c01f800f1819009e000800b0c4a005400684790122029c2b5801d072600ba005c0290016009c01a81231189009e02a805f001700fc0278031001606740648d708017013c018803f004e002c1418033009658cc298850f229e156406b404b80620332019c04f007e009c0058218804f013c018803f004e303401f804f0062009c1418015000200a472c86bf00d21acc4e296330a62143c2948adf018a15640d380eb210d009e01f804f006207e400a80010052396435f801d001e0cc435786ab006613ac271809301fe4ac40778265004e56c49218ef48067013c0188057001e00fc0fc8015000200a4155804b001a0074238839304ca06fc921815701fa3c82014c04f006200cc064850f0052017e02780310cb500ce014804f0062003c02b83ff0052013c018800f06621c0c0058033017a013c0188001055600a4005800f0e060cc402b83d90e764bcc3508033007e07e402f806101fe0aec4eb4061809e00c4014800f0662002c02b83d90e764bcc35087030066017c5ee84f109d60b0cb258bda80bf16bc018801d077e069caf88aab15b203ac8f54033807e1cec5b58b0b167e19ac53280eb0ab615f2014c055005215dc01a40298066013c018803f00aa453cb198265138a1afc35980010556017c27884eb0052358202fc03f03f6061c51b4055807e013c10c40338002005402a82692bee001c0194055809e00c401f8c0d0002005402a827300dd01560278031007e01540308c0d00be0312030c04f006200fc60680010c3e00540068479009e00c4025803f04ca52ac1c984c1040a58ca02ac001009e00c4108801d007e0efc02a8239138a0a443f581ba80ab013c0188055007e0a2c606805f802a000402f93ed0c3e003439d847907260a6a02fc0010c3e013c018804b002a003401f8c0d00e60e4c26095e5039e11bc76b40558002187c0278031007e30341ff8072809f0004053801d002a013c02a805f047e00bc10586bf002a00042c285e70bca0184b7084d50d69018609083930835017e02a804f002a00042c485eb0d7e017c076802109d614fa02fc001014e17ac39484ab0bd2011c00a85890096007401f8295026241d40a980b70102085c010948d03ae066402f91bd025901560278001014e00fc02a85eb2b5d01560278001014e00fc11f83db24ce3032027c3d70002029c025801d002a013c25585e900aa0a548a7907480ab000402780150b1203b409096ec809f0004053801d047e00bcb1f8015000216142f485cd2b6e0e74178873b179217f201ac04b002a4acc7eb80550ded00a629880290ab234b4b738be4805300fc0ce83250a46355c37e83e711790006030803500020244018804b007e00a40078a1f035e3ad42e3812103a900a6014807f009e00040d78035012200c401f807680ff00d40148001012200c400e803f1bbe015c0d78c0d00ef25b48a784c911c501860008031007e01dc6068029003a1cec14b806080ef00a400080310016003c027807680c30004014803103fe0074781801525663f5c02ac3ff290e1acc230404f802a1c0c1a44029809e000401481af0122012c2e382770062005401f8c0d262a25b48a7835e809f013c01ac035000200a40d7800101221afc8a787ca809f00d4000804f002a5314018804b01ea) (ReplayFast.packedGroup 6 0x3404180030012003e0028aa9170d000e19896b10e76000c0048567000a2e0a001c001001215d4554800309d607f407f8075016a3bf2001d2f30d4200242b885750a9a01ac554914f004e003c0018d79198e35f402e8be8800716ac00182d115d5003e69f8d372c9634c2004c5750ace1534554806b229e0022005c0011ae100260008adf1ae235bc69685ab05a1001e00082548007074c18c9442800300fc008800b075a0eac00b8015004a0fbc1f980090026000c10480070062019c00d8b4b042e5bc400780190c5216f45618e970a82133439786830cca091c08d80008037001c00a8025002200fc1f783f107b200240098003004200c44a780a30036365c5ff8af900c202fc00c838505a5006e018800700260054012803f00220fc400480a307de0fcc1ec80030042012400c81e3013a030c0b0837709e2123c6c440198dd6003a005c015004a004c0054017802200240098033006216842d185830111005627580068027001c090807280130024008c30b000d00260088009006200fc0098353004a45b4056808b00aa0cda004c03f00260d4c00380210062024c0628015074a07040328025001200642dd81550669004e0038021006200fc1f7806b014a29ac5b083690022027c01883a5003500460038031002a048401440078026001c02780070062004401f4013811e001c018803f012600461d280c9006a005c00a80410151001e0168011006200bc30f822f001200fc0e08561000e01cc2e480670bae0192003c011006200bc30f822f000e00b4015803f0012039c2f7824b0d06004c0e080470ac2159401383f101f20004508866309ea585403792ed1509004e0158031005e0044009861f045e00240038561005a4dcc32b825d0496135400e83f101f600045088b4b00ea0b1a017c02d005600440178039006e198400481c080730044015802f004a00de01880390e52010c31481b6805f0044143802a805b00440158287006e00ac0088287002601cc104802f019607dc00584a3004a1a4c0e240138062004c32a8002805700b4008802b129600cc01286610062153c039852f057e02dc06580b303ee52d4057805900be085a015c0110062012c314863700160044018804b0c5208bc004802d0b0e4df431b858100e614bc301807b0a4e539c05381f7015e02441ec802b0145012e01680110062012c2428033012a00fc05183d907e20fbc015404b801603342b096e1004e138c0f2871714b6317c5c58db702923622016c0310022139cb70802d09ce0094018852f0bda18a4a73822f0012010e073800a805b00c403984e72dc20094008852f0bda2ecc0f880ab0016011ca12822f0bce039a008c073002200c401680a10bc100b60088485009600fc01683f107de004402183f30062016c044852d24ce009c093834b013a03942a9805680b700b41048031007e012c013806300f209341f8801100b601da03cc027044a18a4035830d019901de32c86bf0d62009c018807500ad016e0218c9d09aa191a025c011004a12c401f916d095e18949c8802d07e20fbc104803103ee178405780a11766012c07082410aea1cac194808c8097178405084b1095e4e44057849f0c4a1a4c0258597011214b419382a6809717840508209009611142ce83a90cb201dc94c8338805b00b4008c03f07e60044273803f07e60044018800307e2016c03c808100fe0ac40e5809c80ff000c0198031010e01fc0d380490b5e072c0a78cdf1b7a42dc4b48d8880ff088c112820900622e2c03f854724cd021e38a8217006202e40d385af0e2a071c1a5408180b600fc1f883d900622ffc66d8b8701ca02e40d3952280ff0ce40a28241260e093420c850d016101e60398a1b007d016e0018073007e0fc41f981f70062049c0e58058805700ac0934011804a002c104807900060894008812724ce199437180390d7e031c07381c514c20aa4228401180f200c4051803f07e20fbc019800b07b20044015944f0cca06ac35f402b804e002c13c834b013a030c072962b0f5e1f6416783451d960a74813401180f200c401f80270006088c11283f1001608242b2802b0072039c008805b06960274a2480e5053a3c5a02dc4a700b501e6018800b00ce00fc2e480650bae01ca03bc1932b4e062c88d4033806600fc1d2800a8067000c0128031007e0e941d383a900f202f424d82a0805f000c194832700621ca404c802f0a5e00c401f83a502f100be001832924cd000e0188003176601ac03f8027006602040178087014601dc18682f50a8e4192000c00105a9033600082ca8073000401c40cb80020b1203cc00100f103260008206818b00040b240bd8002540a05bc001020d02d600082b88167000413e40b180020342056c00109c102ae000821a8153000409440a780024f2a052c0010225028e0009542813f0004a89409b8002266a04ac0012981024e0009056812300048e0408d800207b2044c001077501fe0008bb326c201fa017c07f006215ac2a7802f2b761bcc2f884dc80ff00040188589168208b405a82e30435000e03f800300d501fe000807f021a2402001c001006201fc00180330102021c1e38209011209bc30985250c2217a425082012a850226018854700ed021e14e80871d960bfc1808e9b0a8e3b6a043c29d0a5a08b476d83191d3500ce0198d1880ff))) (q (ReplayFast.packedGroup 5 0x1b4000c0030012006c0238015009a00742ac8003007a00048a780068013000c0104007adce00da001c001000e000c892816f2b9e1abc38180030d5604bc2098170800f2e4c000c01500020034012801f0086096c0268053000e00d401c80e522b600b426c80fe800f0004278800c8003155c01d803f0012008c029804f002600bc012801f004e010c00396e7000201447cd9211056a12fc3738657018e042c01940098012014c011c04d0085002601d803f00820114004934110c61e3442b8101003e009402a80432b1e00047cd86d303a613ac0114055804a00d40729346808b007c93392fd0da6152496e81352602193c01cc043009a00e201dc557004a007c01d80090086096c026925f003a2164b738653000231e493385670da6255c020403b84b6007c01d800100e20114928885b00aa01acb3680410f2e010c026834102c2007202ac79700e20dfc0bf8139008501162d780428077009414f8050805f00ec3ad89a2805b0074000802f1e020f9c060802c8027004c0104035828e00d2000c0010089014e000807c80a3000415b404f80020fe2025c0010a5101260008c60808f00044e24043800224c2020c001132900fe0008084807b0004b19403b8002258201cc00103f500de0008d2c806b000451b4033800235a2018c001197d00be0008402805b0004660402b80023582014c0010a1d009600085d48047000421b4021800200144e2401f8002303200dc0010a610066000800f17ca000400c84f30046139c0088aa9001a007c10a8d5f0906453c69140198002136c008800f001a006c27981f5003a14a4000856f0046139c0a58aa9003209fc6c984832656322cacc8d268033000401184e70032358200fc0010771006e279801a803b00045f2401b8002003c5f2800109b614a400080230022139c0a58aa9001a006c6b680191abd006e006844f0022008c0d384e70296003c241847700364cac37d8c8b003201a40af8135007600f200dc0010046136c2738aa9001a014c69191bf0e1e014200cc0bb2c3610ac1514015800203ca007c01b0032003c002800d170e0c8c4e58097000a28a4535809b05b200543c987ed16960e240d0401b80321d7400740198002006451b83230035006600680191452006e00082db1ae10066000810523aa000400c914f09b6305c06f8adf1a5a15fc2944019800209b200bc00115bd003e0028017001e2e2a00bc0051716001400b969b16c1005e0008019003e005a00cc003224a0014535816306de00345c185ab258a051c275812b2aa640ba00bc423000500560b1935a8027000c12d401180022db2006c001043d0026000947a8007) (q (ReplayFast.packedGroup 2 0xc002800909e6002a007c003000a002400584e70056136c02580292c36085441496b309da0122003c0010006001427680188007001c014800300a2003c2768000800f0044138801316c200245c38aa909b613b400d804b001a120c003400380060042009c011229e09c2004c5d10001001e27980348007) (ReplayFast.packedGroup 1 0xc0028001000e002402884db009600c400284e7005613cc01a80bb01d24edc418883910561e34b5984ed001a01242db91b52b26005a004c00f006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37168 : (runProg 6 (evenMask 217) (s37168,get4 s37168 0) p37168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  intro h16 h24 h62 h64 h78 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R Z7526 u92 92),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4810,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1617,Z5306,Z1617,Z1617⟩,⟨(R u113 Z2520 113),(R (R (R Z6248 u16 16) u24 24) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z178,Z3825,Z178,Z178⟩,⟨(R u93 Z1076 93),(R (R Z4935 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1925 109),Z5478,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),(R (R Z6822 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4206,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1314,(R (R Z5056 u62 62) u126 126),Z1314,Z1314⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5623 u62 62) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3028 107),(R Z7060 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4654,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1428,(R Z5180 u78 78),Z1428,Z1428⟩,⟨(R u45 Z2308 45),Z5802,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3388,(R Z7302 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,(R (R Z7634 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z922,Z4839,Z922,Z922⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5351,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6452 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,Z4961,Z1127,Z1127⟩,⟨(R u104 Z1981 104),(R Z5513 u87 87),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2787,Z6908,Z2787,Z2787⟩⟩,⟨⟨(R u104 Z394 104),Z4312,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1338,(R Z5076 u78 78),Z1338,Z1338⟩,⟨Z2206,Z5663,Z2206,Z2206⟩,⟨Z3076,(R Z7175 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R Z616 u92 92),Z4726,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u93 Z1500 93),(R Z5208 u87 87),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2325 109),Z5844,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,(R (R (R Z7340 u16 16) u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R (R Z7657 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z971,(R (R Z4874 u62 62) u126 126),Z971,Z971⟩,⟨Z1777,Z5384,Z1777,Z1777⟩,⟨(R u113 Z2614 113),Z6520,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z268,Z4054,Z268,Z268⟩,⟨Z1161,(R (R Z4989 u62 62) u126 126),Z1161,Z1161⟩,⟨(R u104 Z2025 104),(R Z5550 u87 87),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2893,Z6944,Z2893,Z2893⟩⟩,⟨⟨Z483,Z4468,Z483,Z483⟩,⟨Z1360,(R (R Z5106 u78 78) u87 87),Z1360,Z1360⟩,⟨(R u107 Z2236 107),Z5692,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3211,Z7199,Z3211,Z3211⟩⟩,⟨⟨Z696,(R Z4759 u78 78),Z696,Z696⟩,⟨Z1530,Z5240,Z1530,Z1530⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5953,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3498,(R (R Z7411 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R Z7695 u92 92),(R u65 Z126 65)⟩,⟨Z1004,(R Z4906 u78 78),Z1004,Z1004⟩,⟨(R Z1859 u40 40),Z5416,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2669,(R Z6765 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z304,(R Z4142 u78 78),Z304,Z304⟩,⟨Z1278,Z5023,Z1278,Z1278⟩,⟨(R u104 Z2086 104),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2975,(R Z6992 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4582 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1411 u92 92),(R (R (R Z5136 u62 62) u78 78) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2252 43),(R (R Z5766 u62 62) u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3317,Z7244,Z3317,Z3317⟩⟩,⟨⟨Z808,Z4783,Z808,Z808⟩,⟨Z1580,Z5272,Z1580,Z1580⟩,⟨(R u49 Z2496 49),Z6112,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3557,(R Z7448 u92 92),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R (R Z7567 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4816 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1629 64),(R Z5328 u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2525 49),(R Z6258 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z187,Z3845,Z187,Z187⟩,⟨Z1095,Z4942,Z1095,Z1095⟩,⟨Z1939,Z5487,Z1939,Z1939⟩,⟨Z2731,(R Z6839 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4224,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1318,(R Z5061 u78 78),Z1318,Z1318⟩,⟨Z2176,Z5631,Z2176,Z2176⟩,⟨(R u107 Z3037 107),(R (R Z7083 u24 24) u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4688 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1432,(R Z5186 u78 78),Z1432,Z1432⟩,⟨(R u45 Z2312 45),(R (R Z5814 u62 62) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3395,(R (R Z7310 u16 16) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,(R (R Z7641 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z927,Z4846,Z927,Z927⟩,⟨Z1731,Z5358,Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3980 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R Z4966 u87 87),Z1131,Z1131⟩,⟨(R u104 Z1985 104),(R (R (R Z5519 u62 62) u87 87) u126 126),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R Z2810 u56 56),Z6915,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4376 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1342,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1342,Z1342⟩,⟨(R u43 Z2216 43),Z5667,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7179 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z625 45),Z4735,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1505 93),Z5219,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨Z2329,Z5851,Z2329,Z2329⟩,⟨Z3460,(R (R Z7353 u16 16) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R (R Z7663 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R Z984 u87 87),(R (R Z4881 u62 62) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1781,Z5394,Z1781,Z1781⟩,⟨Z2628,(R Z6715 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z283,Z4082,Z283,Z283⟩,⟨Z1166,Z4994,Z1166,Z1166⟩,⟨Z2035,(R Z5561 u87 87),Z2035,Z2035⟩,⟨(R u113 Z2924 113),Z6963,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z495,Z4490,Z495,Z495⟩,⟨Z1381,(R (R Z5112 u78 78) u87 87),Z1381,Z1381⟩,⟨(R u107 Z2240 107),(R (R Z5700 u62 62) u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3237,(R (R Z7227 u24 24) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z747 u16 16),(R Z4765 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1540 u29 29),Z5249,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6032,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3506,(R (R Z7425 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3773,(R Z7736 u92 92),Z141⟩,⟨Z1019,(R Z4915 u78 78),Z1019,Z1019⟩,⟨(R u104 Z1869 104),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2674,(R Z6783 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z310,(R Z4160 u78 78),Z310,Z310⟩,⟨(R u93 Z1286 93),Z5033,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2090 104),Z5593,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2987,(R Z6999 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u107 Z545 107),Z4592,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1416,(R Z5151 u78 78),Z1416,Z1416⟩,⟨(R u107 Z2272 107),(R (R Z5772 u62 62) u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3324,(R Z7250 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z812,Z4791,Z812,Z812⟩,⟨Z1590,(R (R Z5283 u62 62) u126 126),Z1590,Z1590⟩,⟨(R u113 Z2508 113),Z6136,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3569,Z7464,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R (R Z7571 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z883,(R (R (R Z4824 u62 62) u87 87) u126 126),Z883,Z883⟩,⟨Z1654,(R Z5337 u87 87),Z1654,Z1654⟩,⟨(R u49 Z2529 49),(R Z6312 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z191,Z3860,Z191,Z191⟩,⟨Z1103,Z4946,Z1103,Z1103⟩,⟨(R Z1964 u40 40),Z5494,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2757 u56 56),(R Z6885 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z380,(R (R Z4248 u62 62) u126 126),Z380,Z380⟩,⟨Z1322,(R Z5066 u78 78),Z1322,Z1322⟩,⟨Z2195,Z5637,Z2195,Z2195⟩,⟨(R u107 Z3045 107),(R (R (R Z7108 u24 24) u88 88) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z602,(R (R Z4701 u62 62) u126 126),Z602,Z602⟩,⟨Z1439,Z5195,Z1439,Z1439⟩,⟨(R u109 Z2316 109),Z5822,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3418,(R (R (R Z7320 u16 16) u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R (R (R Z7647 u24 24) u88 88) u92 92),(R u1 Z41 1)⟩,⟨Z933,Z4860,Z933,Z933⟩,⟨Z1749,Z5373,Z1749,Z1749⟩,⟨(R u49 Z2579 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z4012,Z244,Z244⟩,⟨Z1141,(R (R (R Z4977 u62 62) u87 87) u126 126),Z1141,Z1141⟩,⟨Z1989,(R Z5529 u87 87),Z1989,Z1989⟩,⟨(R u120 Z2819 120),(R (R Z6922 u16 16) u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4398 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1352,(R Z5094 u78 78),Z1352,Z1352⟩,⟨(R u107 Z2226 107),(R (R Z5678 u62 62) u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7184 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4745,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1510 93),(R Z5225 u87 87),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2334 45),Z5856,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,(R Z7365 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R (R Z7669 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z989,Z4888,Z989,Z989⟩,⟨Z1807,(R (R Z5401 u62 62) u126 126),Z1807,Z1807⟩,⟨Z2652,Z6723,Z2652,Z2652⟩⟩,⟨⟨Z292,Z4098,Z292,Z292⟩,⟨(R Z1170 u24 24),Z4999,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u104 Z2076 104),(R Z5569 u87 87),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2942,(R (R Z6974 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z505,(R (R Z4506 u62 62) u126 126),Z505,Z505⟩,⟨Z1385,(R Z5117 u78 78),Z1385,Z1385⟩,⟨(R u43 Z2244 43),Z5753,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3261 u128 128),(R (R Z7231 u24 24) u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z753,Z4769,Z753,Z753⟩,⟨(R u93 Z1547 93),Z5253,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨Z2435,(R (R Z6056 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3522,(R (R Z7430 u24 24) u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z161,Z3799,Z7773,Z161⟩,⟨(R (R Z1037 u88 88) u92 92),Z4922,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u104 Z1876 104),(R (R Z5441 u62 62) u126 126),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u49 Z2688 49),(R Z6796 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z331,(R (R (R Z4181 u62 62) u78 78) u126 126),Z331,Z331⟩,⟨Z1304,(R (R Z5040 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u120 (R u104 Z2094 104) 120),Z5608,(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨(R Z2994 u126 126),Z7012,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4616 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1420,(R Z5157 u78 78),Z1420,Z1420⟩,⟨(R u107 Z2276 107),(R (R Z5781 u62 62) u126 126),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3328,(R Z7255 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z822,(R (R Z4797 u62 62) u126 126),Z822,Z822⟩,⟨(R u93 Z1601 93),Z5291,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2512 113),(R Z6172 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3577,(R (R Z7503 u24 24) u88 88),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,Z7597,(R u65 Z28 65)⟩,⟨Z906,Z4833,Z906,Z906⟩,⟨(R (R Z1675 u88 88) u128 128),Z5345,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2549 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1113,Z4951,Z1113,Z1113⟩,⟨(R u104 Z1973 104),(R (R Z5501 u62 62) u126 126),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u120 Z2773 120),(R Z6901 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u104 Z386 104),Z4294,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1326,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1326,Z1326⟩,⟨Z2202,(R (R Z5645 u62 62) u126 126),Z2202,Z2202⟩,⟨(R u64 Z3065 64),(R Z7129 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z612 u92 92),Z4706,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u93 Z1496 93),Z5200,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),(R (R Z5835 u62 62) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3436,(R (R (R Z7335 u16 16) u24 24) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R (R Z7652 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z954,Z4867,Z954,Z954⟩,⟨Z1768,Z5379,Z1768,Z1768⟩,⟨(R u113 Z2603 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z261,(R (R Z4042 u62 62) u126 126),Z261,Z261⟩,⟨(R Z1145 u88 88),Z4983,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2018 u40 40),(R Z5545 u87 87),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z6934 u24 24) u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z471,(R (R (R Z4416 u62 62) u87 87) u126 126),Z471,Z471⟩,⟨(R Z1356 u92 92),(R (R (R Z5100 u62 62) u78 78) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2230 107),Z5686,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3145 109),(R Z7192 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4752 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1516 93),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2357 109),Z5867,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3491,(R (R Z7399 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R (R Z7683 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z997,Z4897,Z997,Z997⟩,⟨Z1837,Z5409,Z1837,Z1837⟩,⟨(R u120 Z2661 120),(R Z6738 u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4116 u62 62) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1254,Z5014,Z1254,Z1254⟩,⟨(R u120 (R u104 Z2081 104) 120),(R Z5578 u87 87),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R Z2968 u62 62),(R (R Z6979 u24 24) u88 88),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z509,Z4560,Z509,Z509⟩,⟨(R Z1407 u92 92),(R Z5128 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2248 43),Z5758,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 Z3271 64),(R (R Z7236 u24 24) u88 88),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z773,Z4776,Z773,Z773⟩,⟨Z1572,Z5268,Z1572,Z1572⟩,⟨(R u104 Z2479 104),Z6088,(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3540,Z7435,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z167,Z3813,Z167,Z167⟩,⟨Z1042,Z4928,Z1042,Z1042⟩,⟨(R u104 Z1882 104),(R (R Z5452 u62 62) u126 126),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u113 Z2712 113),(R (R Z6818 u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4188 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1310,(R (R Z5049 u62 62) u126 126),Z1310,Z1310⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5614,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2999,(R (R (R Z7056 u16 16) u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z559,Z4645,Z559,Z559⟩,⟨Z1424,(R Z5169 u78 78),Z1424,Z1424⟩,⟨(R u45 Z2299 45),(R (R Z5794 u62 62) u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,(R (R (R Z7295 u16 16) u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z826 u78 78),Z4804,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1608,Z5297,Z1608,Z1608⟩,⟨(R u113 Z2516 113),Z6228,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3599,(R (R Z7509 u24 24) u88 88),Z3599,Z3599⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,Z7531,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4811 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1623 u87 87),(R (R Z5310 u62 62) u126 126),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2521 113),(R Z6252 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z181,Z3830,Z181,Z181⟩,⟨(R u93 Z1077 93),Z4936,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1930 109),(R (R Z5479 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4208,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1315,(R Z5057 u78 78),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5626,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3031 107),(R Z7061 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4668 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1429,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1429,Z1429⟩,⟨(R u45 Z2309 45),(R (R Z5805 u62 62) u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3392,(R Z7305 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R (R Z7636 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z923,Z4840,Z923,Z923⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5353,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R (R (R Z6454 u24 24) u88 88) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3888,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,Z4963,Z1128,Z1128⟩,⟨(R u104 Z1982 104),(R Z5514 u87 87),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2801,Z6909,Z2801,Z2801⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4362 u62 62) u126 126),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1339,(R Z5078 u78 78),Z1339,Z1339⟩,⟨(R u43 Z2212 43),Z5664,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3080,(R (R (R Z7176 u16 16) u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4730 u62 62) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u93 Z1501 93),Z5210,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2326 109),(R (R Z5845 u62 62) u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,(R (R (R Z7341 u16 16) u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R (R Z7658 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z972,Z4875,Z972,Z972⟩,⟨Z1778,Z5385,Z1778,Z1778⟩,⟨(R u113 Z2616 113),(R Z6550 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z270,Z4060,Z270,Z270⟩,⟨Z1162,Z4990,Z1162,Z1162⟩,⟨(R u104 Z2028 104),(R Z5552 u87 87),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R u49 Z2902 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z484,Z4476,Z484,Z484⟩,⟨Z1361,(R (R Z5107 u78 78) u87 87),Z1361,Z1361⟩,⟨(R u107 Z2237 107),(R (R Z5696 u62 62) u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3213 64),Z7200,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4760 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1531,Z5244,Z1531,Z1531⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5962,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3500,Z7415,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,Z7703,(R u65 Z127 65)⟩,⟨Z1005,(R Z4908 u78 78),Z1005,Z1005⟩,⟨(R Z1862 u40 40),(R (R Z5417 u62 62) u126 126),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u120 Z2671 120),(R (R (R Z6767 u16 16) u24 24) u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z307,(R Z4144 u78 78),Z307,Z307⟩,⟨(R Z1279 u29 29),Z5024,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u120 (R u104 Z2087 104) 120),Z5588,(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨Z2976,(R Z6993 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4584 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1412,(R Z5137 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2269 107),Z5768,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3318,Z7246,Z3318,Z3318⟩⟩,⟨⟨Z809,Z4786,Z809,Z809⟩,⟨Z1581,Z5274,Z1581,Z1581⟩,⟨(R u49 Z2505 49),(R (R Z6124 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3560,(R Z7451 u92 92),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R (R (R Z7568 u24 24) u88 88) u92 92),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4818 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1632 64),(R Z5330 u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2526 49),Z6300,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z188,Z3847,Z188,Z188⟩,⟨Z1100,Z4943,Z1100,Z1100⟩,⟨Z1943,Z5488,Z1943,Z1943⟩,⟨Z2734,(R Z6843 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4232,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1319,(R Z5063 u78 78),Z1319,Z1319⟩,⟨Z2177,Z5632,Z2177,Z2177⟩,⟨(R u107 Z3041 107),(R Z7085 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z592,Z4692,Z592,Z592⟩,⟨Z1433,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1433,Z1433⟩,⟨(R u109 Z2313 109),Z5815,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3397,(R Z7311 u16 16),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R (R (R Z7643 u24 24) u88 88) u92 92),(R u1 Z38 1)⟩,⟨Z930,(R (R Z4847 u62 62) u126 126),Z930,Z930⟩,⟨Z1742,Z5360,Z1742,Z1742⟩,⟨(R u113 Z2558 113),(R (R Z6464 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3988,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1138,(R Z4969 u87 87),Z1138,Z1138⟩,⟨Z1986,(R Z5520 u87 87),Z1986,Z1986⟩,⟨(R u120 Z2815 120),(R Z6918 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4384 u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1343,(R Z5087 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2223 43),Z5669,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7180 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4736,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1506 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2330 45),(R (R Z5852 u62 62) u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,(R (R Z7355 u16 16) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R (R Z7664 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R Z985 u87 87),Z4882,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1782,(R (R Z5395 u62 62) u126 126),Z1782,Z1782⟩,⟨(R Z2649 u56 56),(R (R Z6719 u24 24) u88 88),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z285,Z4084,Z285,Z285⟩,⟨Z1167,Z4995,Z1167,Z1167⟩,⟨Z2038,(R (R (R Z5564 u62 62) u87 87) u126 126),Z2038,Z2038⟩,⟨(R u113 Z2928 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,Z4492,Z499,Z499⟩,⟨Z1382,(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),Z1382,Z1382⟩,⟨(R u107 Z2241 107),Z5701,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3252,(R (R (R Z7228 u24 24) u88 88) u92 92),Z3252,Z3252⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4766 u62 62) u78 78) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1541 u29 29) u62 62),Z5250,(R (R Z1541 u29 29) u62 62),(R (R Z1541 u29 29) u62 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6044,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3517,(R (R Z7426 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3793,(R Z7739 u92 92),Z158⟩,⟨Z1025,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1025,Z1025⟩,⟨(R u104 Z1870 104),(R Z5430 u87 87),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2678,Z6784,Z2678,Z2678⟩⟩,⟨⟨Z320,(R Z4166 u78 78),Z320,Z320⟩,⟨(R u93 Z1287 93),(R (R Z5034 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 (R u104 Z2091 104) 120),Z5595,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨Z2988,Z7002,Z2988,Z2988⟩⟩,⟨⟨(R u107 Z547 107),Z4600,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1417,(R Z5152 u78 78),Z1417,Z1417⟩,⟨(R u107 Z2273 107),Z5774,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3325,(R Z7252 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z813,Z4793,Z813,Z813⟩,⟨Z1591,Z5284,Z1591,Z1591⟩,⟨(R u113 Z2509 113),Z6152,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3570,(R (R Z7489 u24 24) u88 88),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R (R Z7573 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z894,(R Z4825 u87 87),Z894,Z894⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R (R Z5338 u62 62) u87 87) u126 126),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u49 Z2530 49),Z6316,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z192,Z3861,Z192,Z192⟩,⟨Z1104,Z4947,Z1104,Z1104⟩,⟨(R Z1965 u40 40),Z5496,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u120 Z2763 120),(R (R Z6889 u24 24) u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z381,Z4252,Z381,Z381⟩,⟨Z1323,(R Z5067 u78 78),Z1323,Z1323⟩,⟨Z2197,(R (R Z5641 u62 62) u126 126),Z2197,Z2197⟩,⟨Z3047,(R (R Z7109 u24 24) u88 88),Z3047,Z3047⟩⟩,⟨⟨Z604,(R (R Z4702 u62 62) u126 126),Z604,Z604⟩,⟨(R u93 Z1493 93),Z5196,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),(R (R Z5826 u62 62) u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3432,(R (R (R Z7332 u16 16) u24 24) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R (R (R Z7648 u24 24) u88 88) u92 92),(R u1 Z43 1)⟩,⟨Z934,Z4861,Z934,Z934⟩,⟨Z1754,Z5375,Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R (R Z6478 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z4016,Z247,Z247⟩,⟨(R Z1142 u88 88),Z4979,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1994,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1994,Z1994⟩,⟨(R u120 Z2821 120),(R Z6923 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z455,(R Z4402 u87 87),Z455,Z455⟩,⟨Z1353,(R Z5095 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2227 107),Z5679,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3117 45),(R Z7186 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4749 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1513 93),(R Z5229 u87 87),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2336 45),(R (R Z5860 u62 62) u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3467,(R Z7368 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R (R Z7678 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z991,(R (R Z4892 u62 62) u126 126),Z991,Z991⟩,⟨(R u107 Z1818 107),Z5402,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2653 u56 56),Z6724,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z294 u78 78),Z4100,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1171 u24 24),(R (R Z5000 u62 62) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u104 Z2077 104),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2946,(R (R Z6975 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4508 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1397,(R Z5119 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2245 43),Z5754,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3262 u128 128),(R (R Z7233 u24 24) u88 88),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z756,(R Z4770 u87 87),Z756,Z756⟩,⟨(R u93 Z1550 93),Z5255,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6061 u92 92),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3525,(R (R Z7431 u24 24) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z162,Z3800,Z162,Z162⟩,⟨(R Z1038 u88 88),Z4924,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1878,Z5445,Z1878,Z1878⟩,⟨(R u49 Z2693 49),Z6801,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z335,(R (R (R Z4182 u62 62) u78 78) u126 126),Z335,Z335⟩,⟨Z1307,Z5041,Z1307,Z1307⟩,⟨(R u120 (R u104 Z2095 104) 120),Z5609,(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,⟨(R Z2995 u126 126),Z7029,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4620,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1421,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1421,Z1421⟩,⟨(R u107 Z2277 107),Z5782,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3337,Z7263,Z3337,Z3337⟩⟩,⟨⟨Z823,Z4798,Z823,Z823⟩,⟨(R u93 Z1602 93),Z5293,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2513 113),(R (R Z6186 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3578,(R (R Z7504 u24 24) u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,Z7602,(R u65 Z29 65)⟩,⟨Z907,Z4835,Z907,Z907⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5347,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2550 113),(R (R Z6402 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3880,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1114,Z4958,Z1114,Z1114⟩,⟨Z1975,(R (R Z5506 u62 62) u126 126),Z1975,Z1975⟩,⟨(R u120 Z2776 120),(R (R Z6905 u24 24) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u104 Z388 104),Z4296,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1327,(R Z5072 u78 78),Z1327,Z1327⟩,⟨Z2203,Z5646,Z2203,Z2203⟩,⟨Z3067,(R Z7133 u92 92),Z3067,Z3067⟩⟩,⟨⟨Z613,Z4708,Z613,Z613⟩,⟨(R u93 Z1497 93),Z5203,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),(R (R Z5837 u62 62) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3437,(R (R (R Z7336 u16 16) u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R (R Z7653 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z959,Z4868,Z959,Z959⟩,⟨Z1771,(R (R Z5380 u62 62) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2604 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z262,(R (R Z4044 u62 62) u126 126),Z262,Z262⟩,⟨(R Z1147 u88 88),Z4984,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2020 u40 40),(R Z5546 u87 87),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6935,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z472,(R Z4420 u87 87),Z472,Z472⟩,⟨(R Z1357 u92 92),(R Z5101 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2232 107),Z5688,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7193,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4753 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1517 93),(R Z5234 u87 87),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2360 109),(R (R Z5868 u62 62) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3493,(R Z7401 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R (R Z7685 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z998,(R (R Z4901 u62 62) u126 126),Z998,Z998⟩,⟨Z1841,(R (R Z5410 u62 62) u126 126),Z1841,Z1841⟩,⟨Z2663,Z6739,Z2663,Z2663⟩⟩,⟨⟨(R Z298 u78 78),Z4120,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1270,Z5015,Z1270,Z1270⟩,⟨(R u120 (R u104 Z2083 104) 120),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨(R Z2969 u62 62),(R (R Z6980 u24 24) u88 88),(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨(R Z510 u78 78),Z4566,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1408 u92 92),(R Z5130 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2249 43),(R (R Z5759 u62 62) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3274 64),(R Z7238 u92 92),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z774,Z4779,Z774,Z774⟩,⟨Z1577,Z5269,Z1577,Z1577⟩,⟨(R Z2484 u128 128),Z6094,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3542,Z7442,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z172,Z3814,Z172,Z172⟩,⟨Z1065,Z4929,Z1065,Z1065⟩,⟨Z1887,Z5453,Z1887,Z1887⟩,⟨(R u113 Z2713 113),(R (R (R Z6819 u24 24) u88 88) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z348,Z4190,Z348,Z348⟩,⟨Z1311,Z5050,Z1311,Z1311⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5615 u62 62) u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3005 43),(R Z7057 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z565,Z4647,Z565,Z565⟩,⟨Z1425,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1425,Z1425⟩,⟨(R u45 Z2300 45),Z5799,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3355,(R Z7296 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R Z827 u78 78),Z4805,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u93 Z1610 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2517 113),(R Z6236 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3601,(R (R Z7510 u24 24) u88 88),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7534,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4812,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1625,(R (R Z5312 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u49 Z2523 49),(R (R Z6254 u16 16) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z184,Z3842,Z184,Z184⟩,⟨(R u93 Z1088 93),(R Z4938 u87 87),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1931 109),Z5485,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z353,Z4214,Z353,Z353⟩,⟨Z1316,(R (R Z5059 u78 78) u87 87),Z1316,Z1316⟩,⟨Z2155,Z5629,Z2155,Z2155⟩,⟨(R u107 Z3033 107),(R Z7065 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z589,Z4676,Z589,Z589⟩,⟨Z1430,(R Z5182 u78 78),Z1430,Z1430⟩,⟨(R u45 Z2310 45),Z5806,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3393,(R (R (R Z7308 u16 16) u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3656,(R (R Z7638 u24 24) u88 88),Z35⟩,⟨Z924,Z4841,Z924,Z924⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5354,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R (R (R Z6456 u24 24) u88 88) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3890,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,(R (R Z4964 u62 62) u126 126),Z1129,Z1129⟩,⟨(R u104 Z1983 104),(R Z5516 u87 87),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2807,Z6910,Z2807,Z2807⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4364 u62 62) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1340,(R Z5079 u78 78),Z1340,Z1340⟩,⟨(R u43 Z2213 43),Z5665,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3092,(R Z7177 u16 16),Z3092,Z3092⟩⟩,⟨⟨Z618,(R (R Z4732 u62 62) u126 126),Z618,Z618⟩,⟨(R u93 Z1503 93),Z5214,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2327 109),Z5846,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3455,(R (R Z7343 u16 16) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R (R Z7660 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z982,Z4878,Z982,Z982⟩,⟨Z1779,(R (R Z5388 u62 62) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2617 113),Z6576,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z276,(R Z4068 u87 87),Z276,Z276⟩,⟨Z1163,Z4992,Z1163,Z1163⟩,⟨(R u104 Z2029 104),(R Z5554 u87 87),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R u49 Z2911 49),Z6950,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z488,Z4480,Z488,Z488⟩,⟨Z1362,(R (R Z5108 u78 78) u87 87),Z1362,Z1362⟩,⟨(R u107 Z2238 107),Z5697,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3218 64),(R (R Z7215 u24 24) u88 88),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z724,(R Z4761 u78 78),Z724,Z724⟩,⟨Z1533,(R (R Z5245 u62 62) u126 126),Z1533,Z1533⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5982 u24 24) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3501,(R (R Z7423 u24 24) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,Z7728,(R u65 Z128 65)⟩,⟨Z1009,(R Z4911 u78 78),Z1009,Z1009⟩,⟨(R Z1863 u40 40),(R Z5419 u87 87),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u120 Z2672 120),(R Z6777 u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z308,(R Z4152 u78 78),Z308,Z308⟩,⟨(R u93 Z1281 93),Z5026,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2088 104),Z5590,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2982,(R Z6994 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u43 Z531 43),Z4586,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1414,(R Z5149 u78 78),Z1414,Z1414⟩,⟨(R u107 Z2270 107),Z5769,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3320,(R Z7248 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z810,Z4787,Z810,Z810⟩,⟨Z1582,(R (R Z5275 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u113 Z2506 113),(R Z6130 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3564,Z7456,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R (R Z7569 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4821 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1638 64),(R Z5331 u87 87),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2527 49),(R (R Z6302 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z189,Z3848,Z189,Z189⟩,⟨Z1101,Z4944,Z1101,Z1101⟩,⟨Z1950,Z5491,Z1950,Z1950⟩,⟨(R (R Z2755 u56 56) u62 62),Z6851,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4234,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1320,(R Z5064 u78 78),Z1320,Z1320⟩,⟨Z2178,Z5633,Z2178,Z2178⟩,⟨(R u107 Z3042 107),Z7087,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z593,Z4698,Z593,Z593⟩,⟨Z1435,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1435,Z1435⟩,⟨(R u109 Z2314 109),(R (R Z5816 u62 62) u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3399,(R Z7312 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R (R (R Z7644 u24 24) u88 88) u92 92),(R u1 Z39 1)⟩,⟨Z931,Z4848,Z931,Z931⟩,⟨Z1743,(R (R Z5361 u62 62) u126 126),Z1743,Z1743⟩,⟨Z2575,(R (R Z6466 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z237 65),(R Z3996 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1139,(R Z4970 u87 87),Z1139,Z1139⟩,⟨Z1987,(R Z5522 u87 87),Z1987,Z1987⟩,⟨(R u120 Z2816 120),(R (R (R Z6920 u16 16) u24 24) u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4388 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R Z5090 u78 78),Z1350,Z1350⟩,⟨(R u43 Z2224 43),(R (R Z5670 u62 62) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3102 u92 92),(R Z7181 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u109 Z657 109),Z4741,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1507 93),Z5221,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2331 45),Z5854,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,(R (R Z7357 u16 16) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z87,Z3724,(R (R Z7665 u24 24) u88 88),Z87⟩,⟨Z986,Z4886,Z986,Z986⟩,⟨Z1784,Z5396,Z1784,Z1784⟩,⟨(R Z2650 u56 56),(R Z6721 u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z286,Z4088,Z286,Z286⟩,⟨Z1168,Z4996,Z1168,Z1168⟩,⟨Z2041,(R Z5566 u87 87),Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R (R (R Z6972 u24 24) u88 88) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z500,Z4494,Z500,Z500⟩,⟨Z1383,(R (R Z5114 u78 78) u87 87),Z1383,Z1383⟩,⟨Z2242,(R (R Z5705 u62 62) u126 126),Z2242,Z2242⟩,⟨(R Z3258 u128 128),(R (R Z7229 u24 24) u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4767 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1545 u62 62),Z5251,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6052,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3519,(R (R Z7427 u24 24) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z159,Z3794,(R Z7744 u92 92),Z159⟩,⟨Z1031,(R Z4920 u78 78),Z1031,Z1031⟩,⟨Z1873,Z5436,Z1873,Z1873⟩,⟨Z2681,Z6788,Z2681,Z2681⟩⟩,⟨⟨Z321,(R Z4168 u78 78),Z321,Z321⟩,⟨(R u93 Z1292 93),Z5036,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 (R u104 Z2092 104) 120),(R (R Z5596 u62 62) u126 126),(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨Z2992,Z7006,Z2992,Z2992⟩⟩,⟨⟨(R u107 Z548 107),Z4604,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1418,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1418,Z1418⟩,⟨(R u107 Z2274 107),Z5776,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3326,(R Z7253 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z820,Z4794,Z820,Z820⟩,⟨Z1592,Z5289,Z1592,Z1592⟩,⟨(R u113 Z2510 113),Z6160,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3572,Z7492,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R (R Z7574 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z904,Z4828,Z904,Z904⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5339 u87 87),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2531 49),Z6336,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z193,Z3866,Z193,Z193⟩,⟨Z1105,Z4949,Z1105,Z1105⟩,⟨(R Z1967 u40 40),(R (R Z5497 u62 62) u126 126),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u120 Z2764 120),(R Z6891 u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u104 Z383 104),Z4276,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1324,(R Z5068 u78 78),Z1324,Z1324⟩,⟨Z2200,Z5642,Z2200,Z2200⟩,⟨Z3052,(R (R Z7110 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z606,(R (R Z4703 u62 62) u126 126),Z606,Z606⟩,⟨(R u93 Z1494 93),Z5198,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z5829,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3433,(R (R (R (R Z7333 u16 16) u24 24) u88 88) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R (R (R Z7649 u24 24) u88 88) u92 92),(R u1 Z44 1)⟩,⟨Z936,Z4865,Z936,Z936⟩,⟨Z1755,Z5376,Z1755,Z1755⟩,⟨(R u49 Z2591 49),(R (R Z6480 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z249,Z4020,Z249,Z249⟩,⟨(R Z1143 u88 88),Z4981,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1996,(R Z5531 u87 87),Z1996,Z1996⟩,⟨(R Z2839 u87 87),(R Z6925 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z459,(R Z4404 u87 87),Z459,Z459⟩,⟨(R Z1354 u92 92),(R Z5096 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2228 107),Z5684,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3119 45),(R (R Z7190 u24 24) u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4750,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1514 93),(R Z5230 u87 87),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2338 45),(R (R Z5862 u62 62) u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3488,(R Z7374 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R (R Z7679 u24 24) u88 88),(R u1 Z100 1)⟩,⟨Z992,Z4895,Z992,Z992⟩,⟨(R u107 Z1827 107),(R (R Z5406 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2654 u56 56),Z6728,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4104,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1172 u24 24),Z5012,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u120 (R u104 Z2078 104) 120),(R (R (R Z5575 u62 62) u87 87) u126 126),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨Z2956,(R (R Z6977 u24 24) u88 88),Z2956,Z2956⟩⟩,⟨⟨(R Z507 u78 78),Z4512,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1400,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1400,Z1400⟩,⟨(R u43 Z2246 43),Z5755,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3263,(R (R Z7234 u24 24) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z758,Z4772,Z758,Z758⟩,⟨Z1556,(R (R Z5256 u62 62) u126 126),Z1556,Z1556⟩,⟨(R u104 Z2472 104),(R Z6062 u92 92),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3536,(R (R Z7432 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z164,Z3810,Z164,Z164⟩,⟨(R (R Z1040 u88 88) u92 92),Z4925,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1879,Z5447,Z1879,Z1879⟩,⟨(R u49 Z2694 49),(R (R Z6806 u24 24) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z341,(R (R (R Z4183 u62 62) u78 78) u126 126),Z341,Z341⟩,⟨Z1308,(R (R Z5045 u62 62) u126 126),Z1308,Z1308⟩,⟨(R u104 Z2097 104),Z5610,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R Z2997 u126 126),(R Z7037 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4628,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1422,(R Z5165 u78 78),Z1422,Z1422⟩,⟨(R u107 Z2278 107),(R (R Z5786 u62 62) u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3339,Z7288,Z3339,Z3339⟩⟩,⟨⟨(R Z824 u78 78),(R Z4799 u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1604,Z5295,Z1604,Z1604⟩,⟨(R u113 Z2514 113),(R (R Z6188 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3585,(R (R Z7507 u24 24) u88 88),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,Z7608,(R u65 Z30 65)⟩,⟨Z920,(R (R Z4836 u62 62) u126 126),Z920,Z920⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5349,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2551 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3881,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1115,Z4959,Z1115,Z1115⟩,⟨Z1976,(R (R Z5508 u62 62) u126 126),Z1976,Z1976⟩,⟨Z2779,Z6906,Z2779,Z2779⟩⟩,⟨⟨Z390,(R (R Z4306 u62 62) u126 126),Z390,Z390⟩,⟨Z1330,(R (R Z5074 u78 78) u87 87),Z1330,Z1330⟩,⟨Z2204,(R (R Z5650 u62 62) u126 126),Z2204,Z2204⟩,⟨(R u64 Z3070 64),Z7150,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4722 u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u93 Z1498 93),(R (R Z5206 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),(R (R Z5841 u62 62) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3439,(R (R (R Z7338 u16 16) u24 24) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R (R Z7655 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z960,Z4870,Z960,Z960⟩,⟨Z1774,Z5381,Z1774,Z1774⟩,⟨(R u113 Z2605 113),(R Z6496 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z263,Z4048,Z263,Z263⟩,⟨Z1159,Z4986,Z1159,Z1159⟩,⟨(R Z2021 u40 40),(R Z5548 u87 87),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z6936 u92 92),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z475,(R (R Z4462 u62 62) u126 126),Z475,Z475⟩,⟨Z1358,(R (R Z5103 u78 78) u87 87),Z1358,Z1358⟩,⟨(R u107 Z2233 107),Z5690,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7194,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4754 u78 78) u87 87),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1518 93),Z5235,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z5872 u62 62) u126 126),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3495,Z7406,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R Z7688 u92 92),(R u65 Z117 65)⟩,⟨Z999,(R (R Z4903 u62 62) u126 126),Z999,Z999⟩,⟨Z1853,Z5411,Z1853,Z1853⟩,⟨(R u120 Z2665 120),(R Z6748 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4124 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1275 u29 29),Z5018,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u104 Z2084 104),(R Z5580 u87 87),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2970,(R Z6982 u92 92),Z2970,Z2970⟩⟩,⟨⟨(R Z511 u78 78),Z4568,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1409 u92 92),(R Z5133 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2250 43),Z5761,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 Z3283 64),Z7239,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z775,Z4781,Z775,Z775⟩,⟨Z1578,Z5270,Z1578,Z1578⟩,⟨(R u49 Z2490 49),Z6096,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3543,(R Z7444 u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z175,Z3817,Z175,Z175⟩,⟨(R Z1067 u29 29),Z4931,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u45 Z1892 45),(R (R Z5471 u62 62) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4192,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1312,(R (R Z5054 u62 62) u126 126),Z1312,Z1312⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5617,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3009 43),(R (R Z7058 u16 16) u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z579,Z4648,Z579,Z579⟩,⟨Z1426,(R Z5171 u78 78),Z1426,Z1426⟩,⟨(R u45 Z2301 45),(R (R Z5800 u62 62) u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3357,(R (R Z7297 u16 16) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z828,Z4806,Z828,Z828⟩,⟨(R u93 Z1611 93),Z5304,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2518 113),(R Z6238 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3602,(R Z7522 u92 92),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7536,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4814 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1626,(R (R Z5325 u62 62) u126 126),Z1626,Z1626⟩,⟨(R u49 Z2524 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z185,Z3843,Z185,Z185⟩,⟨(R Z1091 u87 87),Z4940,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1936 109),(R (R Z5486 u62 62) u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2726 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z354,Z4220,Z354,Z354⟩,⟨Z1317,(R Z5060 u78 78),Z1317,Z1317⟩,⟨Z2175,(R (R Z5630 u62 62) u126 126),Z2175,Z2175⟩,⟨(R u107 Z3035 107),(R (R Z7070 u24 24) u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4686 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1431,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1431,Z1431⟩,⟨(R u45 Z2311 45),(R (R Z5809 u62 62) u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3394,(R Z7309 u16 16),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3660,(R (R Z7639 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z926,Z4844,Z926,Z926⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5355,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3976,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1130,Z4965,Z1130,Z1130⟩,⟨(R u104 Z1984 104),(R Z5518 u87 87),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R Z2809 u56 56),Z6914,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z406,(R Z4372 u87 87),Z406,Z406⟩,⟨Z1341,(R Z5080 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2214 43),Z5666,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3099 u128 128),(R (R Z7178 u16 16) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4733 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1504 93),Z5215,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2328 109),(R (R Z5850 u62 62) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,(R Z7351 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R (R Z7662 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R Z983 u87 87),Z4880,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1780,Z5392,Z1780,Z1780⟩,⟨Z2626,Z6682,Z2626,Z2626⟩⟩,⟨⟨Z277,Z4074,Z277,Z277⟩,⟨Z1164,Z4993,Z1164,Z1164⟩,⟨(R u104 Z2032 104),(R (R (R Z5557 u62 62) u87 87) u126 126),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u113 Z2921 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,Z4484,Z489,Z489⟩,⟨Z1368,(R (R Z5109 u78 78) u87 87),Z1368,Z1368⟩,⟨(R u107 Z2239 107),Z5699,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3220 64),Z7223,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4763 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1536,Z5246,Z1536,Z1536⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5984 u24 24) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3505,(R (R (R Z7424 u24 24) u88 88) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R Z7733 u92 92),(R u65 Z130 65)⟩,⟨Z1018,(R Z4913 u78 78),Z1018,Z1018⟩,⟨Z1867,(R Z5424 u87 87),Z1867,Z1867⟩,⟨(R u120 Z2673 120),(R (R Z6781 u24 24) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z309,(R Z4156 u78 78),Z309,Z309⟩,⟨Z1284,(R (R Z5027 u62 62) u126 126),Z1284,Z1284⟩,⟨(R u120 (R u104 Z2089 104) 120),Z5591,(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨Z2986,(R Z6996 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u107 Z542 107),Z4588,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1415,(R Z5150 u78 78),Z1415,Z1415⟩,⟨(R u107 Z2271 107),Z5771,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3322,(R Z7249 u92 92),Z3322,Z3322⟩⟩,⟨⟨Z811,Z4789,Z811,Z811⟩,⟨Z1589,Z5276,Z1589,Z1589⟩,⟨(R u113 Z2507 113),(R Z6132 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,Z7459,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R (R Z7570 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4823 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z5335 u87 87),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u49 Z2528 49),(R (R Z6304 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z190,Z3854,Z190,Z190⟩,⟨Z1102,Z4945,Z1102,Z1102⟩,⟨Z1962,(R (R Z5492 u62 62) u126 126),Z1962,Z1962⟩,⟨(R (R Z2756 u56 56) u62 62),Z6853,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z4246 u62 62) u126 126),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1321,(R Z5065 u78 78),Z1321,Z1321⟩,⟨Z2193,(R (R Z5636 u62 62) u126 126),Z2193,Z2193⟩,⟨(R u107 Z3044 107),(R (R Z7095 u24 24) u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z596,Z4700,Z596,Z596⟩,⟨Z1438,(R Z5194 u87 87),Z1438,Z1438⟩,⟨(R u109 Z2315 109),(R (R Z5821 u62 62) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3417,(R Z7315 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R (R (R Z7645 u24 24) u88 88) u92 92),(R u1 Z40 1)⟩,⟨Z932,Z4859,Z932,Z932⟩,⟨Z1744,Z5362,Z1744,Z1744⟩,⟨(R u49 Z2576 49),(R (R Z6468 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4004,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1140,(R Z4973 u87 87),Z1140,Z1140⟩,⟨Z1988,(R Z5527 u87 87),Z1988,Z1988⟩,⟨(R u120 Z2818 120),(R Z6921 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4392 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1351,(R Z5093 u78 78),Z1351,Z1351⟩,⟨(R u43 Z2225 43),Z5671,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7183 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4743,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1509 93),(R Z5223 u87 87),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2333 45),(R (R Z5855 u62 62) u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3464,(R (R Z7360 u16 16) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R (R Z7668 u24 24) u88 88),Z88⟩,⟨(R Z988 u87 87),(R (R Z4887 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1789 43),Z5398,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2651 u56 56),Z6722,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z289,Z4092,Z289,Z289⟩,⟨(R Z1169 u24 24),Z4997,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2048,(R Z5567 u87 87),Z2048,Z2048⟩,⟨(R u113 Z2937 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z501,Z4496,Z501,Z501⟩,⟨Z1384,(R Z5115 u78 78),Z1384,Z1384⟩,⟨(R u43 Z2243 43),(R (R Z5707 u62 62) u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3260 u128 128),(R (R Z7230 u24 24) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z750,Z4768,Z750,Z750⟩,⟨(R u93 Z1546 93),Z5252,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6054 u24 24) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3521,(R (R Z7429 u24 24) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z160,Z3797,(R Z7764 u92 92),Z160⟩,⟨(R (R Z1036 u88 88) u92 92),Z4921,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u104 Z1875 104),Z5437,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u49 Z2682 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,(R Z4172 u78 78),Z328,Z328⟩,⟨(R u93 Z1293 93),Z5039,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z2093 104),Z5597,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R Z2993 u126 126),Z7009,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4614 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1419,(R Z5156 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2275 107),(R (R Z5777 u62 62) u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3327,(R Z7254 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z821,Z4796,Z821,Z821⟩,⟨(R u93 Z1599 93),(R (R Z5290 u62 62) u126 126),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2511 113),(R Z6170 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3575,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R (R Z7576 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z905,Z4830,Z905,Z905⟩,⟨(R (R Z1674 u92 92) u128 128),Z5344,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2532 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨Z1112,(R (R Z4950 u62 62) u126 126),Z1112,Z1112⟩,⟨(R u104 Z1972 104),Z5498,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u120 Z2772 120),Z6896,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z384,Z4280,Z384,Z384⟩,⟨Z1325,(R Z5070 u78 78),Z1325,Z1325⟩,⟨Z2201,Z5644,Z2201,Z2201⟩,⟨(R u64 Z3063 64),(R (R Z7114 u24 24) u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z609,(R (R Z4704 u62 62) u126 126),Z609,Z609⟩,⟨(R u93 Z1495 93),Z5199,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),(R (R Z5830 u62 62) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3434,(R (R (R Z7334 u16 16) u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R (R (R Z7650 u24 24) u88 88) u92 92),(R u1 Z45 1)⟩,⟨Z941,(R (R Z4866 u62 62) u126 126),Z941,Z941⟩,⟨Z1756,Z5377,Z1756,Z1756⟩,⟨(R u113 Z2602 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z258,Z4032,Z258,Z258⟩,⟨(R Z1144 u88 88),Z4982,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2017 u40 40),(R Z5544 u87 87),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u120 Z2867 120),(R Z6930 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z470,(R (R (R Z4414 u62 62) u87 87) u126 126),Z470,Z470⟩,⟨(R Z1355 u92 92),(R Z5099 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2229 107),(R (R Z5685 u62 62) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3143 109),Z7191,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z688,(R Z4751 u78 78),Z688,Z688⟩,⟨(R u93 Z1515 93),(R Z5232 u87 87),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2356 109),(R (R Z5866 u62 62) u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3489,(R Z7390 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R (R Z7682 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z993,(R (R Z4896 u62 62) u126 126),Z993,Z993⟩,⟨Z1833,Z5407,Z1833,Z1833⟩,⟨(R u120 Z2659 120),(R (R Z6736 u24 24) u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z296,(R (R Z4114 u62 62) u126 126),Z296,Z296⟩,⟨(R Z1173 u24 24),Z5013,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u104 Z2080 104),(R Z5576 u87 87),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2962,(R (R Z6978 u24 24) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R Z508 u78 78),Z4556,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1403,(R Z5126 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2247 43),Z5756,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3270 64),(R (R Z7235 u24 24) u88 88),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z772,Z4774,Z772,Z772⟩,⟨(R (R Z1571 u78 78) u126 126),Z5257,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u104 Z2476 104),Z6082,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3539,(R Z7434 u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z166,Z3811,Z166,Z166⟩,⟨(R (R Z1041 u88 88) u92 92),Z4927,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u104 Z1880 104),Z5448,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u113 Z2708 113),Z6809,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z344,(R (R (R Z4184 u62 62) u78 78) u126 126),Z344,Z344⟩,⟨Z1309,Z5046,Z1309,Z1309⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5611,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2998 u126 126),(R Z7054 u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4644 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1423,(R Z5167 u78 78),Z1423,Z1423⟩,⟨(R u45 Z2298 45),(R (R Z5788 u62 62) u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,(R Z7293 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R Z825 u78 78),Z4801,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1605,(R (R Z5296 u62 62) u126 126),Z1605,Z1605⟩,⟨(R u113 Z2515 113),Z6206,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3587,(R (R Z7508 u24 24) u88 88),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3652,(R (R (R Z7633 u24 24) u88 88) u92 92),(R u65 Z31 65)⟩,⟨Z921,Z4837,Z921,Z921⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5350 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),Z6436,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1126,Z4960,Z1126,Z1126⟩,⟨Z1979,(R Z5509 u87 87),Z1979,Z1979⟩,⟨(R Z2785 u126 126),(R Z6907 u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4308 u62 62) u126 126),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1333,(R Z5075 u78 78),Z1333,Z1333⟩,⟨Z2205,(R (R Z5652 u62 62) u126 126),Z2205,Z2205⟩,⟨(R u64 Z3071 64),(R Z7173 u16 16),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4724 u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1499 93),Z5207,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z5842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,(R (R (R Z7339 u16 16) u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R (R Z7656 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z970,Z4873,Z970,Z970⟩,⟨Z1775,Z5382,Z1775,Z1775⟩,⟨(R u113 Z2613 113),Z6500,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,(R Z4052 u78 78),Z267,Z267⟩,⟨Z1160,Z4988,Z1160,Z1160⟩,⟨Z2022,(R (R (R Z5549 u62 62) u87 87) u126 126),Z2022,Z2022⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6938,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z478,(R (R Z4464 u62 62) u126 126),Z478,Z478⟩,⟨(R Z1359 u92 92),(R (R Z5105 u78 78) u87 87),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2235 107),(R (R Z5691 u62 62) u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7195,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4756 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1519,Z5237,Z1519,Z1519⟩,⟨Z2382,Z5918,Z2382,Z2382⟩,⟨Z3496,Z7409,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R Z7693 u92 92),(R u65 Z118 65)⟩,⟨Z1003,(R Z4904 u78 78),Z1003,Z1003⟩,⟨(R Z1858 u40 40),(R (R Z5415 u62 62) u126 126),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u120 Z2667 120),(R (R Z6752 u24 24) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z300,(R (R Z4136 u78 78) u87 87),Z300,Z300⟩,⟨(R Z1276 u29 29),(R (R Z5019 u62 62) u126 126),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u120 (R u104 Z2085 104) 120),(R (R (R Z5584 u62 62) u87 87) u126 126),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨(R Z2971 u62 62),Z6990,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨(R Z1410 u92 92),(R Z5135 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2251 43),Z5765,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),Z7241,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z776,(R (R Z4782 u62 62) u126 126),Z776,Z776⟩,⟨Z1579,Z5271,Z1579,Z1579⟩,⟨(R u49 Z2495 49),(R Z6108 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3553,(R Z7445 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z176,Z3823,Z176,Z176⟩,⟨(R Z1068 u29 29),Z4934,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u109 Z1924 109),Z5474,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),(R (R Z6821 u24 24) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4200 u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1313,Z5055,Z1313,Z1313⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5619,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3018 43),(R Z7059 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z586 u16 16),Z4650,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1427,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1427,Z1427⟩,⟨(R u45 Z2306 45),Z5801,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3378,(R Z7298 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R Z829 u78 78),Z4808,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u93 Z1614 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z6246 u16 16) u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3603,(R Z7523 u92 92),Z3603,Z3603⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37168 ok37168)
