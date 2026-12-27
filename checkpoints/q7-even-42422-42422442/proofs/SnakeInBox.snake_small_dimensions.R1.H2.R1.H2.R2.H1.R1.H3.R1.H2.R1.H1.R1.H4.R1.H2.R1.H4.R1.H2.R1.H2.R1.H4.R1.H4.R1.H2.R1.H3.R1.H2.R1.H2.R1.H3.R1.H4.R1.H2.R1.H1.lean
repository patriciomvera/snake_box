import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s33063 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2089087) (lf 7231889365801174908940) (lf 57349)) (node (lf 10671579275) (lf 1144021518340046878) (lf 10671579275) (lf 10671579275)) (node (lf 12148170901) (lf 1144006672784883740) (lf 12148170901) (lf 12148170901)) (node (lf 974937) (lf 954863182198439990) (lf 974937) (lf 974937))) (node (node (lf 79791760605864921497911300) (lf 3490079) (lf 7231916391796985692180) (lf 79791760605864921497911300)) (node (lf 8412526037914533249156) (lf 123158389325888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738222026797) (lf 774706002426953758) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241820749) (lf 936823494854443016) (lf 6241820749) (lf 6241820749))) (node (node (lf 113809185431691) (lf 3342661) (lf 765702100633337892) (lf 113809185431691)) (node (lf 8633913991695749628042) (lf 6715425569931664982032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 125908377215173) (lf 6862999535715749363752) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 950352991003951142) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 878297594512916496) (lf 1071953475719888944) (lf 12013723795)) (node (lf 131404458745999) (lf 6641611576436974796824) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 6715425586424339398702) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 860209) (lf 747672308961034248) (lf 860209) (lf 860209)))) (node (node (node (lf 1597575) (lf 8523620417) (lf 720657313769357326) (lf 1597575)) (node (lf 10551960982613777367054) (lf 1144021519279570988) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12282388647) (lf 837768490630152220) (lf 12282388647) (lf 12282388647)) (node (lf 1827015) (lf 954865381221695546) (lf 1827015) (lf 1827015))) (node (node (lf 7379454317793767399558) (lf 3522857) (lf 792723705108496420) (lf 7379454317793767399558)) (node (lf 8486322024707295297670) (lf 1144037463741677664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356244527) (lf 810734798640676894) (lf 35738356244527) (lf 35738356244527)) (node (lf 12986944728738600517712) (lf 950367282910494732) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7600842271574514024582) (lf 3391829) (lf 882795691481989156) (lf 7600842271574514024582)) (node (lf 11611234445) (lf 79169937997840) (lf 11611234445) (lf 11611234445)) (node (lf 40136939708425) (lf 1008898681950699560) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 1071972721200316458) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108257235077) (lf 89620398735384) (lf 1044949469739221052) (lf 117108257235077)) (node (lf 3288703017) (lf 819738699360550936) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 95662612414510) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1675403389523623988) (lf 8560081958509419560968) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 8781442890692871716878) (lf 4630814725)) (node (lf 123705863954577) (lf 927840490224205876) (lf 123705863954577) (lf 123705863954577)) (node (lf 1499289) (lf 109955995140124) (lf 1499289) (lf 1499289)) (node (lf 15101272265) (lf 1008919572671742016) (lf 15101272265) (lf 15101272265))) (node (node (lf 1155085) (lf 3277107) (lf 792727003643379754) (lf 1155085)) (node (lf 128104447402149) (lf 927820693310242832) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823216672799) (lf 837756397210255390) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925349) (lf 792714904653398036) (lf 1925349) (lf 1925349))) (node (node (lf 88520417992845) (lf 3162467) (lf 7674638259462424887334) (lf 88520417992845)) (node (lf 61026184060943) (lf 783709901133414424) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455598217) (lf 6715425585324827770924) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 5460866824533992112136) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282175639) (lf 98966985670684) (lf 12282175639) (lf 12282175639)) (node (lf 97318323159184) (lf 1143997876692058136) (lf 97318323159184) (lf 97318323159184)) (node (lf 6510223433) (lf 9371783757939645825076) (lf 6510223433) (lf 6510223433)) (node (lf 2089207) (lf 9002947931467330224136) (lf 2089207) (lf 2089207)))) (node (node (node (lf 10134560903) (lf 3326229) (lf 1044923084413141012) (lf 10134560903)) (node (lf 1351717) (lf 102265520652346) (lf 1351717) (lf 1351717)) (node (lf 94902964506261946789871642) (lf 1008922871206674460) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810635) (lf 1144037459110920268) (lf 1810635) (lf 1810635))) (node (node (lf 94567664820356) (lf 3277117) (lf 104464342564924) (lf 94567664820356)) (node (lf 15637749897) (lf 7822176171160722800656) (lf 15637749897) (lf 15637749897)) (node (lf 1144019321196232862) (lf 7822347315643144585246) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7852597349) (lf 116011228725310) (lf 7852597349) (lf 7852597349))) (node (node (lf 114909770817673) (lf 3309941) (lf 7674638261661448142890) (lf 114909770817673)) (node (lf 131403519221931) (lf 9371657641756916432920) (lf 131403519221931) (lf 131403519221931)) (node (lf 5167996939) (lf 8264979109117012951084) (lf 5167996939) (lf 5167996939)) (node (lf 140203773452463) (lf 792721504474628104) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805780631) (lf 139648916504604) (lf 10805780631) (lf 10805780631)) (node (lf 8929061900174174208146) (lf 783713199668314140) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728659) (lf 8265096207105371308084) (lf 1728659) (lf 1728659)) (node (lf 2056315) (lf 882793497290637324) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 155659) (lf 8523735103) (lf 792710504258076684) (lf 155659)) (node (lf 837756402512576650) (lf 107213658521640) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12148056213) (lf 94562295316508) (lf 12148056213) (lf 12148056213)) (node (lf 974919) (lf 8265096208204882935862) (lf 974919) (lf 974919))) (node (node (lf 84122371432581) (lf 3227941) (lf 9002812830075578630164) (lf 84122371432581)) (node (lf 88859811120685952419553314) (lf 1144024269602144328) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 33539064438813) (lf 9371720695450234617886) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843421) (lf 1071972718918615048) (lf 1843421) (lf 1843421))) (node (node (lf 96217938927759) (lf 3539273) (lf 8560054952304818077732) (lf 96217938927759)) (node (lf 26941055131661) (lf 7822230214356251344912) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026930679425286276) (lf 7822230227550390878248) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 950367284655325222) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004497941) (lf 89619861864464) (lf 8560172052492199690288) (lf 29139004497941)) (node (lf 8781505959783715651726) (lf 7822203197156533583896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300559) (lf 8264952088618760306734) (lf 114912858300559) (lf 114912858300559)) (node (lf 1990771) (lf 8781397851398063046664) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1335443) (lf 3219847) (lf 792721504877281294) (lf 1335443)) (node (lf 105014166282395) (lf 107214061174830) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819292311) (lf 927840484519739420) (lf 12819292311) (lf 12819292311)) (node (lf 2023575) (lf 8265096210403906191418) (lf 2023575) (lf 2023575))) (node (node (lf 2885787659) (lf 3260715) (lf 882795697656070180) (lf 2885787659)) (node (lf 57727112241189) (lf 6862873421732043227152) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356211743) (lf 8264952079822667284510) (lf 35738356211743) (lf 35738356211743)) (node (lf 8302034753247350751392) (lf 950349690858405902) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 44531361898509) (lf 3539285) (lf 1098968476816998436) (lf 44531361898509)) (node (lf 11611185293) (lf 1143993478645547024) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874249) (lf 8265096200508301541416) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 950367285326413872) (lf 15638241481) (lf 15638241481))) (node (node (lf 954846693886673028) (lf 1008889885857439768) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737416572945) (lf 8264961083723387158552) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436465229) (lf 1144009971319963694) (lf 5436465229) (lf 5436465229)) (node (lf 16443662517) (lf 855758700152324104) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13221568645) (lf 3211535) (lf 1071934784022216718) (lf 13221568645)) (node (lf 123156108132504) (lf 1008913530995081268) (lf 123156108132504) (lf 123156108132504)) (node (lf 100067639099544) (lf 123151745286172) (lf 100067639099544) (lf 100067639099544)) (node (lf 14564270233) (lf 1144037459110920256) (lf 14564270233) (lf 14564270233))) (node (node (lf 24740957921293) (lf 3424565) (lf 1044928582776586282) (lf 24740957921293)) (node (lf 11342766217) (lf 6346391609265000529936) (lf 11342766217) (lf 11342766217)) (node (lf 105015911309471) (lf 900806791725056030) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925351) (lf 1071972719723921428) (lf 1925351) (lf 1925351))) (node (node (lf 97316511015049) (lf 3178857) (lf 855775192826740774) (lf 97316511015049)) (node (lf 34637770743823) (lf 927825091356753944) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107668971721) (lf 810742496027377708) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925293) (lf 630578718649188360) (lf 1925293) (lf 1925293))) (node (node (lf 12282224791) (lf 102265520603164) (lf 12282224791) (lf 12282224791)) (node (lf 92487031319406406334308386) (lf 9371846792941266337816) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858284177) (lf 954862082686713908) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880247) (lf 6272532573176966791180) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208351879) (lf 3473689) (lf 6567779561946705330196) (lf 11208351879)) (node (lf 88255274414894044227608610) (lf 1008913531397734458) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 105015911276699) (lf 6420223629252828135454) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056415) (lf 9371954912317672259668) (lf 2056415) (lf 2056415))) (node (node (lf 43433863553039) (lf 3375425) (lf 130852622024764) (lf 43433863553039)) (node (lf 90068884532267570048622626) (lf 6641602564839673528336) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4362592305) (lf 9371954882630858309662) (lf 4362592305) (lf 4362592305)) (node (lf 7852564517) (lf 130856044986478) (lf 7852564517) (lf 7852564517))) (node (node (lf 7674566190327676371080) (lf 3187075) (lf 882798990016872490) (lf 7674566190327676371080)) (node (lf 105015240155279) (lf 756688305382555672) (lf 105015240155279) (lf 105015240155279)) (node (lf 42336231399437) (lf 927836086473326636) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696983726) (lf 936836692550746120) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268876937) (lf 878297595452440606) (lf 10268876937) (lf 10268876937)) (node (lf 33538661834773) (lf 927828389891653660) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762089264516544363790356) (lf 837769591349788726) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089211) (lf 6493992581253686394892) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1106053) (lf 140204310388927) (lf 8560081960708442816524) (lf 1106053)) (node (lf 10478164980977407000588) (lf 878300894926897196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1499191) (lf 810743593928343580) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 102259682181178) (lf 1777875) (lf 1777875))) (node (node (lf 92919001391241) (lf 3162407) (lf 1044916484390223892) (lf 92919001391241)) (node (lf 100617059377319) (lf 139651063988300) (lf 100617059377319) (lf 100617059377319)) (node (lf 33538661785629) (lf 7379481342685233922078) (lf 33538661785629) (lf 33538661785629)) (node (lf 1040479) (lf 1004392886252634124) (lf 1040479) (lf 1040479))) (node (node (lf 96217938911367) (lf 3490125) (lf 7231916400593078714404) (lf 96217938911367)) (node (lf 33538393350181) (lf 7822239221555506102288) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302198343) (lf 9371765736944066543656) (lf 5302198343) (lf 5302198343)) (node (lf 16577847527) (lf 1004399485335765034) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801187861) (lf 89620398440472) (lf 9003083061446384140336) (lf 46732801187861)) (node (lf 26941189365801) (lf 6862999526919656341528) (lf 26941189365801) (lf 26941189365801)) (node (lf 131405532717255) (lf 8264961095818015064110) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 7231889363602151653384) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 872488965) (lf 3318163) (lf 6493992582353198022670) (lf 872488965)) (node (lf 105014031999119) (lf 1008901984982138926) (lf 105014031999119) (lf 105014031999119)) (node (lf 100617327796375) (lf 837769590141796380) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 954873077803057216) (lf 5973385241) (lf 5973385241))) (node (node (lf 11476770955) (lf 3506479) (lf 792724804620124198) (lf 11476770955)) (node (lf 26940786647049) (lf 9371630615761105649680) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823350956063) (lf 7379517371482252951582) (lf 69823350956063) (lf 69823350956063)) (node (lf 843877) (lf 122605076447246) (lf 843877) (lf 843877))) (node (node (lf 26939175837705) (lf 3391835) (lf 8560172045895129923620) (lf 26939175837705)) (node (lf 34637904994347) (lf 9371846788543219826704) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135754527527676485861384) (lf 6715398563727063498796) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1049465172316979368) (lf 1071972721602969648) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 954862087250813060) (lf 1144021517937393688) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 91880723694654925561987088) (lf 7822257240352062128152) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510223439) (lf 9371954891426951331886) (lf 6510223439) (lf 6510223439)) (node (lf 16443547861) (lf 1071931485487333384) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11074183301) (lf 3408145) (lf 747685509006147604) (lf 11074183301)) (node (lf 303139) (lf 100066497396790) (lf 303139) (lf 303139)) (node (lf 33539064487979) (lf 1144024264971190300) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 8265069196502723313736) (lf 1007709) (lf 1007709))) (node (node (lf 80999653353768227677749252) (lf 3408183) (lf 96767761154096) (lf 80999653353768227677749252)) (node (lf 97318121808009) (lf 711647910256951312) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200551866527) (lf 1008893184392560670) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990891) (lf 122606687879206) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559503) (lf 3375473) (lf 8560145025396877279270) (lf 114910844559503)) (node (lf 61027123585063) (lf 6346391613663047041048) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443769540) (lf 9371756731943835041836) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735119) (lf 639585917903945736) (lf 8523735119) (lf 8523735119))) (node (node (lf 1261021641035644936) (lf 109964249595932) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 133602945179827) (lf 1143997876692156440) (lf 133602945179827) (lf 133602945179827)) (node (lf 1008921229322158224) (lf 8265042163909842763828) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577896681) (lf 6493920523659648335884) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 7305658333200028598407) (lf 3440925) (lf 9002749779680795328532) (lf 7305658333200028598407)) (node (lf 99517413531813) (lf 109964249595968) (lf 99517413531813) (lf 99517413531813)) (node (lf 138001260109995) (lf 7600815249972386922526) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728667) (lf 116009215262728) (lf 1728667) (lf 1728667))) (node (node (lf 43433863667727) (lf 3506497) (lf 1044942876427747396) (lf 43433863667727)) (node (lf 102816082665643) (lf 9371720687753653223440) (lf 102816082665643) (lf 102816082665643)) (node (lf 1614019) (lf 7822194198753371848744) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 950352990869733412) (lf 15638241477) (lf 15638241477))) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674728333653995716650) (lf 7674638256168252833928)) (node (lf 96218744414351) (lf 6641602569237720039448) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 7822320301741961707564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9372022478413690945710) (lf 738665109706276872) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14563877001) (lf 89620801388574) (lf 14563877001) (lf 14563877001)) (node (lf 64324987412501) (lf 774711497837576220) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 900819985864589366) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816755) (lf 7674584201973245181964) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1597573) (lf 1148553160883421374) (lf 1044912086343712780) (lf 1597573)) (node (lf 1302559) (lf 878304193461829676) (lf 1302559) (lf 1302559)) (node (lf 11437512784544503578662) (lf 954858784151683100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777815) (lf 1144016568389730362) (lf 1777815) (lf 1777815))) (node (node (lf 6198790635083801870468) (lf 3309863) (lf 8560226080294565445652) (lf 6198790635083801870468)) (node (lf 6715398561535624495238) (lf 1008922875703066708) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11658617006051033448476) (lf 8264925058224903012382) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 2089183) (lf 1004399483322499084) (lf 2089183) (lf 2089183))) (node (node (lf 7600770206283894702214) (lf 3457359) (lf 801730897652367396) (lf 7600770206283894702214)) (node (lf 97318390292645) (lf 7822257235954015617040) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503843527) (lf 900812289283194920) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 950363986388828202) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840616371454885892) (lf 810737553325326360) (lf 936853181466918972) (lf 83418980840616371454885892)) (node (lf 35737416622097) (lf 7600869289869380583448) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092566125297862) (lf 7822257252446690033710) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 64328208916533) (lf 792708305234821128) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 7010510423617259749390) (lf 2483134469)) (node (lf 8191210140627843072142) (lf 98966985769012) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12282405017) (lf 102258876825628) (lf 12282405017) (lf 12282405017)) (node (lf 15101272277) (lf 116553870311488) (lf 15101272277) (lf 15101272277))) (node (node (lf 13624270987) (lf 3244337) (lf 882796797167697958) (lf 13624270987)) (node (lf 10920940892388331929636) (lf 810727101253779472) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 69823216705583) (lf 8264961087021922041886) (lf 69823216705583) (lf 69823216705583)) (node (lf 942183) (lf 950349691261059092) (lf 942183) (lf 942183))) (node (node (lf 10035389090457605750796) (lf 3408225) (lf 8560054953404329705510) (lf 10035389090457605750796)) (node (lf 26941189316623) (lf 9371900831738748370960) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614601) (lf 783720898263105580) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056427) (lf 122609505796156) (lf 2056427) (lf 2056427))) (node (node (lf 3691192343) (lf 107213658325020) (lf 3691192343) (lf 3691192343)) (node (lf 97318390276241) (lf 83567984508952) (lf 97318390276241) (lf 97318390276241)) (node (lf 44535388905489) (lf 9371765743541136310324) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443416757) (lf 8781505937789120135176) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 87970862825492) (lf 1006706695)) (node (lf 1351843) (lf 1008906383028650038) (lf 1351843) (lf 1351843)) (node (lf 67624059232299) (lf 139646433067036) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007643) (lf 954876376337989708) (lf 1007643) (lf 1007643))) (node (node (lf 79174300680324) (lf 3391803) (lf 855781796473192498) (lf 79174300680324)) (node (lf 128104447385737) (lf 6346436645261274316816) (lf 128104447385737) (lf 128104447385737)) (node (lf 140200551768223) (lf 9371846796239801221150) (lf 140200551768223) (lf 140200551768223)) (node (lf 1990819) (lf 122607358967856) (lf 1990819) (lf 1990819))) (node (node (lf 97317584773261) (lf 3539313) (lf 8781695105466144456742) (lf 97317584773261)) (node (lf 91277957943850287122137102) (lf 711652309108768792) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443769480) (lf 9371765739143089799212) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203773485263) (lf 666607515668217864) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1261056275853262856) (lf 116559171977244) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 133603213598867) (lf 8265096191712208519192) (lf 133603213598867) (lf 133603213598867)) (node (lf 696403) (lf 1144013269854945332) (lf 696403) (lf 696403)) (node (lf 2007273) (lf 7674512144379207122956) (lf 2007273) (lf 2007273)))) (node (node (node (lf 40133852274697) (lf 3359007) (lf 7674593213570546450452) (lf 40133852274697)) (node (lf 99517413499013) (lf 113262784528448) (lf 99517413499013) (lf 99517413499013)) (node (lf 1126004372998013082) (lf 6641602572536254922782) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956932425629850) (lf 950356287525617672) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81605370723245044590043142) (lf 3195205) (lf 7010510435711887654948) (lf 81605370723245044590043142)) (node (lf 6862972516324592599178) (lf 783705504295010320) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734412161093) (lf 6862972514117985091624) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876133) (lf 950357388916310052) (lf 1876133) (lf 1876133))) (node (node (lf 3422724115) (lf 107212047613968) (lf 855780690384879664) (lf 3422724115)) (node (lf 131403384971407) (lf 774702703892070424) (lf 131403384971407) (lf 131403384971407)) (node (lf 1695823) (lf 9371873825534146887724) (lf 1695823) (lf 1695823)) (node (lf 909393) (lf 8560027915313891016712) (lf 909393) (lf 909393))) (node (node (lf 1946378259) (lf 954852741804097566) (lf 1946378259) (lf 1946378259)) (node (lf 64324987297813) (lf 92363272028188) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 1008906378532094006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846250171) (lf 747674507984289804) (lf 16846250171) (lf 16846250171)))))) (node (node (node (node (node (lf 155653) (lf 8523833455) (lf 7674611223571009454092) (lf 155653)) (node (lf 12550660251) (lf 878300894658461736) (lf 12550660251) (lf 12550660251)) (node (lf 16443154611) (lf 783720896249823260) (lf 16443154611) (lf 16443154611)) (node (lf 729111) (lf 1144014369366573110) (lf 729111) (lf 729111))) (node (node (lf 79791760605869319544422404) (lf 3522847) (lf 8781442893991406600212) (lf 79791760605869319544422404)) (node (lf 8412526040113556504708) (lf 139648916504640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222026781) (lf 7600833264370896437278) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241820701) (lf 950373879711924232) (lf 6241820701) (lf 6241820701))) (node (node (lf 87420906365063) (lf 3408201) (lf 7010528450110397169700) (lf 87420906365063)) (node (lf 1417261) (lf 810727102059282448) (lf 1417261) (lf 1417261)) (node (lf 117111478853765) (lf 810740296198815784) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 950356289538883622) (lf 7449944167) (lf 7449944167))) (node (node (lf 7748434236364146507923) (lf 810737552788455440) (lf 1098975073886765104) (lf 7748434236364146507923)) (node (lf 7010555477762724118670) (lf 783709902341521432) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929432590) (lf 6862999539014284247086) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7047094321) (lf 7010510420318724866056) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 1204363) (lf 794689) (lf 6493920524759159963662) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 878300895061114926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12282388631) (lf 98960341893148) (lf 12282388631) (lf 12282388631)) (node (lf 1826967) (lf 1008908577555447866) (lf 1826967) (lf 1826967))) (node (node (lf 7379454317793767399556) (lf 3162411) (lf 801730904363253796) (lf 7379454317793767399556)) (node (lf 1384489) (lf 684626310076760080) (lf 1384489) (lf 1384489)) (node (lf 35738356244511) (lf 7379508364282998194206) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709890896033) (lf 1044951121422778380) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1187857) (lf 3424597) (lf 936838887815741476) (lf 1187857)) (node (lf 97318390243469) (lf 927820693310537744) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 1144006672785080360) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 1098994318964588586) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136316053) (lf 107212584779800) (lf 1071971067906097212) (lf 117110136316053)) (node (lf 35737416605713) (lf 7379517368183718068248) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 927837185984954414) (lf 1712209) (lf 1712209)) (node (lf 2007283) (lf 8781442887394336833544) (lf 2007283) (lf 2007283)))) (node (node (node (lf 9463472261) (lf 3260685) (lf 882783596854083598) (lf 9463472261)) (node (lf 123705863905425) (lf 927848737702264884) (lf 123705863905425) (lf 123705863905425)) (node (lf 1482921) (lf 5100797980) (lf 1482921) (lf 1482921)) (node (lf 1843417) (lf 1144027563506122816) (lf 1843417) (lf 1843417))) (node (node (lf 15944059559947) (lf 3326259) (lf 801734202898137130) (lf 15944059559947)) (node (lf 11879653543) (lf 954842291477118992) (lf 11879653543) (lf 11879653543)) (node (lf 69823216607263) (lf 7822257243650597011486) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990885) (lf 950357387842568212) (lf 1990885) (lf 1990885))) (node (node (lf 97316511015053) (lf 3228003) (lf 8560081975002093977638) (lf 97316511015053)) (node (lf 34637770743847) (lf 83567178907672) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107668906181) (lf 6862999537914772619308) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 720652915320127496) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671546515) (lf 107214463729692) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 7600959361861928157208) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 900818886352961588) (lf 5436416017) (lf 5436416017)) (node (lf 2023655) (lf 8781695088973470040072) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11208302727) (lf 3375385) (lf 1071944682177413140) (lf 11208302727)) (node (lf 29140078370853) (lf 107214866481210) (lf 29140078370853) (lf 29140078370853)) (node (lf 94905178124558541550665770) (lf 1144030862041055260) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056413) (lf 8265096221399022469198) (lf 2056413) (lf 2056413))) (node (node (lf 1171471) (lf 3309885) (lf 107762877497404) (lf 1171471)) (node (lf 8560081976655523119240) (lf 8264898028930557345808) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1144019320927797406) (lf 9371873817837565493278) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7047258181) (lf 122608298491966) (lf 7047258181) (lf 7047258181))) (node (node (lf 114910844559497) (lf 3342709) (lf 8560081977201117233194) (lf 114910844559497)) (node (lf 105015240155303) (lf 6346436649659320827928) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893197963) (lf 9371783753541599313964) (lf 13893197963) (lf 13893197963)) (node (lf 131407143362735) (lf 801728703729385480) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10268893321) (lf 139651063988252) (lf 10268893321) (lf 10268893321)) (node (lf 8929061901273685835922) (lf 86865713807388) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 9371900851529957670964) (lf 1744981) (lf 1744981)) (node (lf 8523833403) (lf 1044923083876270092) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 548875) (lf 115457101795695841518534718) (lf 7010555458514021908492) (lf 548875)) (node (lf 33537051025421) (lf 1008898686447255592) (lf 33537051025421) (lf 33537051025421)) (node (lf 16443154597) (lf 954857684640038940) (lf 16443154597) (lf 16443154597)) (node (lf 581655) (lf 9371900852629469298742) (lf 581655) (lf 581655))) (node (node (lf 92918464454789) (lf 3260709) (lf 855765297222090772) (lf 92918464454789)) (node (lf 88859811084653856798556166) (lf 113262784528460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738221977645) (lf 6641611579735509680158) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810645) (lf 950340894631034892) (lf 1810645) (lf 1810645))) (node (node (lf 113810124972175) (lf 3375437) (lf 8781415881189735350308) (lf 113810124972175)) (node (lf 33538124898341) (lf 8264952072126085890064) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670170696942895236) (lf 8264952085320225423400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 950373881725190182) (lf 16577798375) (lf 16577798375))) (node (node (lf 46731190542357) (lf 107212047908880) (lf 8781532981377116962864) (lf 46731190542357)) (node (lf 8781505959783715618958) (lf 8264925054926368129048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 9371756733043346669614) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255348851) (lf 6494019600652427411464) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 1597587) (lf 3252619) (lf 87970460172302) (lf 1597587)) (node (lf 88521357582479) (lf 900827139535339566) (lf 88521357582479) (lf 88521357582479)) (node (lf 12282290327) (lf 954862082686615580) (lf 12282290327) (lf 12282290327)) (node (lf 9076798002143725928598) (lf 9371900854828492554298) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 2885804043) (lf 3309867) (lf 1071946882005975076) (lf 2885804043)) (node (lf 26940786663433) (lf 684626312492679184) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823350956087) (lf 9371756724247253647390) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714764448) (lf 950352989393338382) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 26939175854089) (lf 3359063) (lf 8560145024297365651492) (lf 26939175854089)) (node (lf 792728653582860428) (lf 900799095412162576) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99135754527527676485877828) (lf 9371900844932887904296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241449) (lf 950373882396278832) (lf 15638241449) (lf 15638241449))) (node (node (lf 954862087250813074) (lf 1008895936929988632) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362477609) (lf 9371765728147973521432) (lf 4362477609) (lf 4362477609)) (node (lf 44535523155985) (lf 954858784151928878) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007269) (lf 882780298319200264) (lf 2007269) (lf 2007269)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 1098956382189092878) (lf 10000375941)) (node (lf 123156108132496) (lf 1144013272338382900) (lf 123156108132496) (lf 123156108132496)) (node (lf 1531963) (lf 139646432968732) (lf 1531963) (lf 1531963)) (node (lf 1777817) (lf 927851479636213832) (lf 1777817) (lf 1777817))) (node (node (lf 42333143965709) (lf 3506485) (lf 1071950180540858410) (lf 42333143965709)) (node (lf 15637749927) (lf 6420178585559972954128) (lf 15637749927) (lf 15637749927)) (node (lf 140200551866551) (lf 86866519392286) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990887) (lf 1098994317488193556) (lf 1990887) (lf 1990887))) (node (node (lf 114908697059465) (lf 3211625) (lf 936839987327369254) (lf 114908697059465)) (node (lf 61027123585067) (lf 954846689523630104) (lf 61027123585067) (lf 61027123585067)) (node (lf 119311039013001) (lf 7600869300864496861228) (lf 119311039013001) (lf 119311039013001)) (node (lf 1876141) (lf 7231754255613330292744) (lf 1876141) (lf 1876141))) (node (node (lf 12282159239) (lf 107214866432028) (lf 12282159239) (lf 12282159239)) (node (lf 92487031301390908245950482) (lf 927825091357147160) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573265) (lf 1008905279020466228) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114783975) (lf 639588116927201292) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 738671706776043540) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 1144016568389681187) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911211163) (lf 6641584558137745408030) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826971) (lf 950336496316022792) (lf 1826971) (lf 1826971))) (node (node (lf 43432789794827) (lf 3408193) (lf 134151156957244) (lf 43432789794827)) (node (lf 90068884478223274941366282) (lf 6715389541134645952528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4362575921) (lf 6641602578033813061672) (lf 4362575921) (lf 4362575921)) (node (lf 6778560549) (lf 134154579869812) (lf 6778560549) (lf 6778560549))) (node (node (lf 7674638247921714299016) (lf 3219847) (lf 936842186350624810) (lf 7674638247921714299016)) (node (lf 131404458762415) (lf 7822176175558769311768) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388872717) (lf 954857684640202796) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 6125057697579801018376) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14563877013) (lf 810737553727979550) (lf 14563877013) (lf 14563877013)) (node (lf 64325524299827) (lf 954849988058529820) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632852) (lf 7822257256844736544822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056435) (lf 738667308729532428) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138821) (lf 1148555360443678942) (lf 855760899175579660) (lf 1138821)) (node (lf 10478164998020038606868) (lf 819749701120606252) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 34638307680295) (lf 837765192095219740) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827033) (lf 927843783054721082) (lf 1827033) (lf 1827033))) (node (node (lf 110511187435657) (lf 3211559) (lf 1071938082557100052) (lf 110511187435657)) (node (lf 96218610196615) (lf 954876383787122766) (lf 96218610196615) (lf 96218610196615)) (node (lf 95507501207548606221221916) (lf 783713201681711134) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 778271) (lf 950352989259120652) (lf 778271) (lf 778271))) (node (node (lf 113811198697607) (lf 3359055) (lf 7674638258362913259556) (lf 113811198697607)) (node (lf 26941055082509) (lf 8264961079325340647440) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893181639) (lf 837761893963087912) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 950357389318963242) (lf 16040911047) (lf 16040911047))) (node (node (lf 83417800140907063963435012) (lf 107212584484888) (lf 855781789896507442) (lf 83417800140907063963435012)) (node (lf 35737416622125) (lf 810731500105793560) (lf 35737416622125) (lf 35737416622125)) (node (lf 113813078204559) (lf 9371765740242601426990) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 7674611221371986198536) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2483101701) (lf 3326211) (lf 738668408241160206) (lf 2483101701)) (node (lf 8191075032088930599054) (lf 1008913530592428078) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015642742935) (lf 100059853537308) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288969) (lf 1008916274136809536) (lf 6510288969) (lf 6510288969))) (node (node (lf 13624254603) (lf 3522863) (lf 801732003874881574) (lf 13624254603)) (node (lf 57727649128485) (lf 711647907975233552) (lf 57727649128485) (lf 57727649128485)) (node (lf 34638576148511) (lf 819741998700740638) (lf 34638576148511) (lf 34638576148511)) (node (lf 876645) (lf 1071972719321268238) (lf 876645) (lf 876645))) (node (node (lf 44531361882121) (lf 3539291) (lf 8560226089090658467876) (lf 44531361882121)) (node (lf 26941189349391) (lf 927820693310636048) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455614661) (lf 6862972516317008347180) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 116010422599730) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 89620801110044) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 8264979098121896673304) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436465169) (lf 6863008549512073887796) (lf 5436465169) (lf 5436465169)) (node (lf 16443547829) (lf 1098953083654209544) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221666949) (lf 3440913) (lf 765699907515662356) (lf 13221666949)) (node (lf 319523) (lf 107214598045750) (lf 319523) (lf 319523)) (node (lf 33539064487963) (lf 113254932774940) (lf 33539064487963) (lf 33539064487963)) (node (lf 761883) (lf 8265096218100487585864) (lf 761883) (lf 761883))) (node (node (lf 95117487743115) (lf 3424567) (lf 882802294725836848) (lf 95117487743115)) (node (lf 128104984289445) (lf 7822131135164449013776) (lf 128104984289445) (lf 128104984289445)) (node (lf 105015642808479) (lf 1144001175226941470) (lf 105015642808479) (lf 105015642808479)) (node (lf 1925315) (lf 116009886548010) (lf 1925315) (lf 1925315))) (node (node (lf 88520417976457) (lf 3457393) (lf 8781505954281794551846) (lf 88520417976457)) (node (lf 61026049777679) (lf 6641539518842936737816) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 819749694476828716) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8523735087) (lf 7674485120582419595272) (lf 8523735087) (lf 8523735087))) (node (node (lf 10330573011789929414664) (lf 10939367452) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 133603213615283) (lf 7822347312344609701912) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912791167120) (lf 9371846808334429126708) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023669) (lf 6567707499954620760076) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1122313) (lf 3473693) (lf 6494001592850987663380) (lf 1122313)) (node (lf 95119098552453) (lf 10939367488) (lf 95119098552453) (lf 95119098552453)) (node (lf 855786745484361882) (lf 8264898036627138740254) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056395) (lf 950349690455752712) (lf 2056395) (lf 2056395))) (node (node (lf 81604190059559036492267526) (lf 3522881) (lf 6272640672762163413028) (lf 81604190059559036492267526)) (node (lf 129204361732267) (lf 6641611572038928285712) (lf 129204361732267) (lf 129204361732267)) (node (lf 1630403) (lf 8264916056523206393896) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1004396186398179364) (lf 15638241445) (lf 15638241445))) (node (node (lf 1204243) (lf 3408255) (lf 8560172049193664806954) (lf 1204243)) (node (lf 131403384971431) (lf 6715389545532692463640) (lf 131403384971431) (lf 131403384971431)) (node (lf 12248998395249496195084) (lf 8265042159511796252716) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909417) (lf 7010501413119470108680) (lf 909417) (lf 909417))) (node (node (lf 7969714099905612644488) (lf 107212987432990) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661720085) (lf 783718697226534940) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406084) (lf 100060658925622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816747) (lf 8560027917512914272268) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1138823) (lf 9408965512754617893054) (lf 1071933684510588940) (lf 1138823)) (node (lf 10551960965571011592206) (lf 94568939257900) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11437512784544503578646) (lf 1008901980485435420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728711) (lf 7822320309438543102010) (lf 1728711) (lf 1728711))) (node (node (lf 7379382255801213173892) (lf 3326247) (lf 8781587009179482718228) (lf 7379382255801213173892)) (node (lf 8486322024707362447522) (lf 1008922877850550356) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11658630518499183001628) (lf 9371729702649489375262) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1826975) (lf 950357387305697292) (lf 1826975) (lf 1826975))) (node (node (lf 7600842263877932630150) (lf 3490127) (lf 7010564478907416199204) (lf 7600842263877932630150)) (node (lf 97318390292621) (lf 8264979093723850162192) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893165191) (lf 92364077531176) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 950367284923760682) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840616371656237060) (lf 878300893584719896) (lf 1071961172301299772) (lf 83418980840616371656237060)) (node (lf 4362477615) (lf 7822230218754297856024) (lf 4362477615) (lf 4362477615)) (node (lf 8191291231262545068174) (lf 8264979110216524578862) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675403390463279156) (lf 7010555456314998652936) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 4630618117) (lf 3260681) (lf 765690006005432334) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 107214463828020) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1499317) (lf 954865381221548060) (lf 1499317) (lf 1499317)) (node (lf 14564368585) (lf 123151745384512) (lf 14564368585) (lf 14564368585))) (node (node (lf 11476885643) (lf 3162419) (lf 936839992696242214) (lf 11476885643)) (node (lf 10920940892388331913224) (lf 837748699420655632) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 69823216705567) (lf 9371765731446508404766) (lf 69823216705567) (lf 69823216705567)) (node (lf 942187) (lf 950350790772703252) (lf 942187) (lf 942187))) (node (node (lf 10035389090457605750792) (lf 3440993) (lf 6567833615037838524454) (lf 10035389090457605750792)) (node (lf 61026184060967) (lf 9371954874934276915216) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147913) (lf 7822203208151649861676) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925323) (lf 127557509644348) (lf 1925323) (lf 1925323))) (node (node (lf 3691241495) (lf 94568939094044) (lf 3691241495) (lf 3691241495)) (node (lf 97318457409704) (lf 927825091357048856) (lf 97318457409704) (lf 97318457409704)) (node (lf 6510223437) (lf 837768491032854580) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 7674728314962298044424) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 3227925) (lf 855771900063236116) (lf 2617319431)) (node (lf 1368227) (lf 1008913531129298998) (lf 1368227) (lf 1368227)) (node (lf 34638576115755) (lf 954876376337989660) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 1008919572671742028) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 774698310208405636) (lf 3506491) (lf 936846589766008882) (lf 774698310208405636)) (node (lf 11879653513) (lf 6641584550441164013584) (lf 11879653513) (lf 11879653513)) (node (lf 860289795624386718) (lf 954849988058906654) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1597603) (lf 116010423418930) (lf 1597603) (lf 1597603))) (node (node (lf 114909770817677) (lf 3178869) (lf 792726996932493354) (lf 114909770817677)) (node (lf 97318524510375) (lf 7600770210677578252312) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443753096) (lf 837764092986343468) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203773485231) (lf 7231790284410349322248) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1261056275853246472) (lf 116561319460892) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 6863008549520194945170) (lf 9371900836136794882072) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1745107) (lf 7822347327737772490804) (lf 1745107) (lf 1745107)) (node (lf 2007257) (lf 747685508469276684) (lf 2007257) (lf 2007257)))) (node (node (node (lf 40134926016521) (lf 3408159) (lf 765693304540315668) (lf 40134926016521)) (node (lf 6641602578041397330052) (lf 116559171977280) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1126002723126591642) (lf 6715389548831227346974) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321749) (lf 1004399483054063624) (lf 6510321749) (lf 6510321749))) (node (node (lf 81605370723245044522893318) (lf 3227973) (lf 8560036937906308562980) (lf 81605370723245044522893318)) (node (lf 8633913991695816810658) (lf 7822203192758487072784) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 97926681079912863791333380) (lf 783718698434543656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 116009483075620) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 734173610343907344) (lf 882802288551755824) (lf 10134659219)) (node (lf 105015105872015) (lf 7822194189957278826520) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806735) (lf 8265096202707324796972) (lf 61028331806735) (lf 61028331806735)) (node (lf 909361) (lf 8781388844198808289288) (lf 909361) (lf 909361))) (node (node (lf 3959660571) (lf 954870333990141982) (lf 3959660571) (lf 3959660571)) (node (lf 11363716799950764785684) (lf 900812289282998300) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9003002017000365523092) (lf 1144014369366474806) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056437) (lf 6494019602851450667020) (lf 2056437) (lf 2056437)))))) (node (node (node (node (node (lf 548869) (lf 8523833407) (lf 8560054939110678544396) (lf 548869)) (node (lf 12550627475) (lf 878304193193394216) (lf 12550627475) (lf 12550627475)) (node (lf 99517816152213) (lf 810742494416699420) (lf 99517816152213) (lf 99517816152213)) (node (lf 680007) (lf 8265069186607118663734) (lf 680007) (lf 680007))) (node (node (lf 84122371432583) (lf 3178789) (lf 801722101559345172) (lf 84122371432583)) (node (lf 30239724216359) (lf 139651063988288) (lf 30239724216359) (lf 30239724216359)) (node (lf 33539064504365) (lf 7822194193255813709854) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241755165) (lf 936823495659749384) (lf 6241755165) (lf 6241755165))) (node (node (lf 96216999387271) (lf 3424585) (lf 7231889378995314442276) (lf 96216999387271)) (node (lf 26941055131685) (lf 810727102864588816) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026937276696404162) (lf 810740297004122152) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274535) (lf 116009617293350) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220629) (lf 878300893047848976) (lf 8781505959779352690736) (lf 1220629)) (node (lf 8781505959783715651750) (lf 7379481339386699038744) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300615) (lf 810743594733699118) (lf 114912858300615) (lf 114912858300615)) (node (lf 663601) (lf 7674593206973476683784) (lf 663601) (lf 663601)))) (node (node (node (lf 1335435) (lf 3162371) (lf 666610814203101198) (lf 1335435)) (node (lf 88521357615255) (lf 878304193596047406) (lf 88521357615255) (lf 88521357615255)) (node (lf 16577388723) (lf 900818886352863260) (lf 16577388723) (lf 16577388723)) (node (lf 2023623) (lf 1144016568389828666) (lf 2023623) (lf 2023623))) (node (node (lf 1138699) (lf 3195179) (lf 90170691387428) (lf 1138699)) (node (lf 26940786663461) (lf 6420151563962208682000) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956091) (lf 7600869293167915466782) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709622460577) (lf 1071972719187050508) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9346855575561) (lf 3473749) (lf 1044925280483246116) (lf 9346855575561)) (node (lf 11879686309) (lf 954842291477413904) (lf 11879686309) (lf 11879686309)) (node (lf 44535120437257) (lf 9371846801737359360040) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257833) (lf 116010288382000) (lf 15638257833) (lf 15638257833))) (node (node (lf 117110136283269) (lf 954852741401444376) (lf 1098992666072973372) (lf 117110136283269)) (node (lf 4362477613) (lf 819738700165857304) (lf 4362477613) (lf 4362477613)) (node (lf 44535523156041) (lf 954858784151830574) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662517) (lf 801715504489578504) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 10000343173) (lf 3293453) (lf 936826793187835918) (lf 10000343173)) (node (lf 88521290481808) (lf 954870335466537012) (lf 88521290481808) (lf 88521290481808)) (node (lf 1482905) (lf 113254932676636) (lf 1482905) (lf 1482905)) (node (lf 15101272217) (lf 1008922871206674496) (lf 15101272217) (lf 15101272217))) (node (node (lf 42333143932939) (lf 3375413) (lf 93469226270762) (lf 42333143932939)) (node (lf 97318121824393) (lf 1143993478645252112) (lf 97318121824393) (lf 97318121824393)) (node (lf 96114251527134608856891438) (lf 8264979101420431556638) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1876163) (lf 116008409333780) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059469) (lf 3309923) (lf 8781442903887011250214) (lf 114908697059469)) (node (lf 25841409253391) (lf 900803493189877784) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502109321) (lf 810742495222071340) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250155) (lf 6272523563778688778248) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282159251) (lf 100066497314844) (lf 12282159251) (lf 12282159251)) (node (lf 32439284441139) (lf 7822320290746845429784) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510223377) (lf 98961147297844) (lf 6510223377) (lf 6510223377)) (node (lf 2023607) (lf 720654015100207116) (lf 2023607) (lf 2023607)))) (node (node (node (lf 13355786375) (lf 3408153) (lf 1098966279941685268) (lf 13355786375)) (node (lf 55528894308389) (lf 954870335869190202) (lf 55528894308389) (lf 55528894308389)) (node (lf 94905178124558541550665754) (lf 1144037459110920220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810587) (lf 9371900865823608832078) (lf 1810587) (lf 1810587))) (node (node (lf 25840603766799) (lf 3162431) (lf 114359947362364) (lf 25840603766799)) (node (lf 1400875) (lf 9371702673355143708688) (lf 1400875) (lf 1400875)) (node (lf 35738356260913) (lf 8265096195010743402526) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258149) (lf 116011631378500) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844690577) (lf 3252619) (lf 8781442906086034505770) (lf 114910844690577)) (node (lf 97318524477583) (lf 756688304577249304) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772246155) (lf 900814488306450476) (lf 15772246155) (lf 15772246155)) (node (lf 140203773255855) (lf 87970057519112) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 88520954912905) (lf 774708756708950046) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 900806791724777500) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 9371954894725486215220) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255332411) (lf 1098966279404814348) (lf 8255332411) (lf 8255332411))))) (node (node (node (node (lf 548883) (lf 140204578889919) (lf 7231916387398939181068) (lf 548883)) (node (lf 33537050976269) (lf 1008913530189774888) (lf 33537050976269) (lf 33537050976269)) (node (lf 134702322458773) (lf 1008900880973791260) (lf 134702322458773) (lf 134702322458773)) (node (lf 974871) (lf 9371954895824997842998) (lf 974871) (lf 974871))) (node (node (lf 110510650499205) (lf 3309861) (lf 882786895388966932) (lf 110510650499205)) (node (lf 88859811120682653817520134) (lf 123158389325900) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738221977629) (lf 6862972508620426952734) (lf 35738221977629) (lf 35738221977629)) (node (lf 794719) (lf 116009215295500) (lf 794719) (lf 794719))) (node (node (lf 113811198713999) (lf 3391821) (lf 792723698397610020) (lf 113811198713999)) (node (lf 24741897609229) (lf 9371756716550672252944) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026937276495052932) (lf 819747495453573160) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 1044951123167608870) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801155093) (lf 1008895936393117712) (lf 8560226095687728234544) (lf 46732801155093)) (node (lf 8781505959233624260750) (lf 9371729699350954491928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858267791) (lf 819750793988456494) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679219) (lf 765686707470549000) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 882793497424855054) (lf 7158066364012550996100)) (node (lf 105014166282391) (lf 107214061273134) (lf 105014166282391) (lf 105014166282391)) (node (lf 16577388711) (lf 1008905279020367900) (lf 16577388711) (lf 16577388711)) (node (lf 6510288981) (lf 9371954898024021098554) (lf 6510288981) (lf 6510288981))) (node (node (lf 9597722763) (lf 3359023) (lf 1098968479770247204) (lf 9597722763)) (node (lf 57727649128487) (lf 7822104113566684741648) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356146207) (lf 6863008537417445982238) (lf 35738356146207) (lf 35738356146207)) (node (lf 1013431976714698912) (lf 950357387439915022) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 44531361898505) (lf 3539287) (lf 8781505953182282924068) (lf 44531361898505)) (node (lf 1433647) (lf 7600959357463881646096) (lf 1433647) (lf 1433647)) (node (lf 99135164195684672269221896) (lf 9371954888128416448552) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108474212521) (lf 1044951123838697520) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822230218758660702340) (lf 1008889885857701912) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288670225) (lf 837753097870065688) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412361) (lf 1144009971320061998) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007253) (lf 936823494652952584) (lf 2007253) (lf 2007253)))) (node (node (node (lf 11074117765) (lf 3293455) (lf 8781505941087655018510) (lf 11074117765)) (node (lf 1008894837821472912) (lf 1144021519816441908) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 34638710399027) (lf 954873077803057180) (lf 34638710399027) (lf 34638710399027)) (node (lf 778333) (lf 954873077803089992) (lf 778333) (lf 778333))) (node (node (lf 42334217707533) (lf 3522869) (lf 1098971778305130538) (lf 42334217707533)) (node (lf 128104447402121) (lf 6641539514444890226704) (lf 128104447402121) (lf 128104447402121)) (node (lf 105015911243935) (lf 927828389891932190) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892547) (lf 116009483894820) (lf 1892547) (lf 1892547))) (node (node (lf 97317584773263) (lf 3342697) (lf 1044926379994873894) (lf 97317584773263)) (node (lf 61026049810447) (lf 1008889885857382424) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035209) (lf 7822230229749414133804) (lf 128107132035209) (lf 128107132035209)) (node (lf 15705342124) (lf 7674476113383164837896) (lf 15705342124) (lf 15705342124))) (node (node (lf 6715326495144419672198) (lf 10939269148) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 92487031319405306755432466) (lf 954846689524023320) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085524113) (lf 1144013269854847028) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783927) (lf 720657313635139596) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 7010501419716539875348) (lf 11208417415)) (node (lf 88255274414891845003001860) (lf 1144016570873266234) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 138001528610987) (lf 6862945487022662680606) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728715) (lf 1004379691844468744) (lf 1728715) (lf 1728715))) (node (node (lf 43432789794823) (lf 3440961) (lf 1071961175657136190) (lf 43432789794823)) (node (lf 90068884532266470469812234) (lf 6862963493724590800912) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1441187619047702576) (lf 774711499179786280) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1908965) (lf 134155385176180) (lf 1908965) (lf 1908965))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 1044928579018129450) (lf 7674638256168252850316)) (node (lf 131403519221903) (lf 8264898033328603856920) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132458639373) (lf 1008900880973955116) (lf 51132458639373) (lf 51132458639373)) (node (lf 1144045712696787118) (lf 6272631650169745866760) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10805780617) (lf 837759151492251678) (lf 10805780617) (lf 10805780617)) (node (lf 29140480991253) (lf 1008893184392282140) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726246480931749908) (lf 8264979114614571089974) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056427) (lf 7010501415318493364236) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204357) (lf 1148555360443547838) (lf 882782497342455820) (lf 1204357)) (node (lf 10478164998020038606860) (lf 878301994438541356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 65425170161703) (lf 95661806960668) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777863) (lf 954865381221597242) (lf 1777863) (lf 1777863))) (node (node (lf 110512261177481) (lf 3227943) (lf 1098959680723976212) (lf 110512261177481)) (node (lf 127005338443943) (lf 1008919579315667022) (lf 127005338443943) (lf 127005338443943)) (node (lf 11658630518499585720364) (lf 7600842271570151194654) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1843423) (lf 1004396184787566604) (lf 1843423) (lf 1843423))) (node (node (lf 113811198828687) (lf 3408207) (lf 8560081973902582349860) (lf 113811198828687)) (node (lf 33538393350157) (lf 9371765723749927010320) (lf 33538393350157) (lf 33538393350157)) (node (lf 15503794375) (lf 8264979106917989695528) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 116009885728810) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980732527781374738436) (lf 774708756306296856) (lf 882803388063383602) (lf 83418980732527781374738436)) (node (lf 26941189333009) (lf 7379508360984463310872) (lf 26941189333009) (lf 26941189333009)) (node (lf 131405532717199) (lf 837765192497971246) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 8560054936911655288840) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 6494001589552452780046) (lf 4630585349)) (node (lf 8191210140627843104918) (lf 1144021519413788718) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9076653868811560468630) (lf 1008906378532012060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 1144024264971190336) (lf 6510288921) (lf 6510288921))) (node (node (lf 10403045515) (lf 3178801) (lf 91270203015206) (lf 10403045515)) (node (lf 57727112224777) (lf 756683904920027152) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216705591) (lf 7600878300367170224158) (lf 69823216705591) (lf 69823216705591)) (node (lf 942181) (lf 116009215361044) (lf 942181) (lf 942181))) (node (node (lf 44533509398541) (lf 3318163) (lf 8781695104366632828964) (lf 44533509398541)) (node (lf 61026184060971) (lf 1143993478645645328) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595147973) (lf 783720897457799212) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 116011630624828) (lf 7449960491) (lf 7449960491))) (node (node (lf 2080579607) (lf 107212987154460) (lf 2080579607) (lf 2080579607)) (node (lf 97318524526737) (lf 9371783742546483036184) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750395977) (lf 819754092523339828) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443416757) (lf 7674701293364533772296) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221798021) (lf 3457297) (lf 792721505279934484) (lf 13221798021)) (node (lf 352291) (lf 927848737836482614) (lf 352291) (lf 352291)) (node (lf 67624059232307) (lf 116553870311452) (lf 67624059232307) (lf 67624059232307)) (node (lf 1007691) (lf 9371900862525073948744) (lf 1007691) (lf 1007691))) (node (node (lf 95117487743109) (lf 3506487) (lf 1098975076840013872) (lf 95117487743109)) (node (lf 11342749833) (lf 8264852992934283558928) (lf 11342749833) (lf 11342749833)) (node (lf 140200551833775) (lf 7822320294045380313118) (lf 140200551833775) (lf 140200551833775)) (node (lf 1925283) (lf 122606956314666) (lf 1925283) (lf 1925283))) (node (node (lf 97316510998665) (lf 3482023) (lf 8560226090190170095654) (lf 97316510998665)) (node (lf 91277957943850287122169894) (lf 711652308303462424) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560226109437932765320) (lf 7600878308063751618604) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449731119) (lf 720657313366704136) (lf 7449731119) (lf 7449731119))) (node (node (lf 1261056275853262868) (lf 13086851100) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 133602810945683) (lf 8265069170114444247064) (lf 133602810945683) (lf 133602810945683)) (node (lf 123159329751184) (lf 954862082686812212) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023657) (lf 666609714691473420) (lf 2023657) (lf 2023657)))) (node (node (node (lf 40134925950983) (lf 3490077) (lf 6567788569145960087572) (lf 40134925950983)) (node (lf 125905692598437) (lf 13086851136) (lf 125905692598437) (lf 125905692598437)) (node (lf 1126004372998078634) (lf 9371702681051725103134) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1663131) (lf 950350789967396872) (lf 1663131) (lf 1663131))) (node (node (lf 81605370723237347941498886) (lf 3547567) (lf 6494001601647080685604) (lf 81605370723237347941498886)) (node (lf 102815948431499) (lf 6715398548333900709904) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663171) (lf 9371720700947792756776) (lf 1663171) (lf 1663171)) (node (lf 2007269) (lf 950356289404665892) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 3539327) (lf 8560226092389193351210) (lf 1543675923)) (node (lf 105015105904783) (lf 6862963498122637312024) (lf 105015105904783) (lf 105015105904783)) (node (lf 12249052440094493458444) (lf 9371846803936382615596) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449944145) (lf 7231862342004387381256) (lf 7449944145) (lf 7449944145))) (node (node (lf 1269787) (lf 107212987531294) (lf 1269787) (lf 1269787)) (node (lf 64325524299813) (lf 810740295393411100) (lf 64325524299813) (lf 64325524299813)) (node (lf 8117540287063797563540) (lf 927841584031465526) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114816699) (lf 8781388846397831544844) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1204359) (lf 1040481) (lf 7674701295563557027852) (lf 1204359)) (node (lf 10551960982613777399830) (lf 1008913530458210348) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11437512784544503480342) (lf 1144009971319816220) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023635) (lf 8265042167208377647162) (lf 2023635) (lf 2023635))) (node (node (lf 7379454313395251101828) (lf 3424553) (lf 747687708834709540) (lf 7379454313395251101828)) (node (lf 8486285992611741450374) (lf 1144030866671910996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564735) (lf 6715425577628246376478) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 116007872462860) (lf 1843297) (lf 1843297))) (node (node (lf 7600842271574581174410) (lf 3539279) (lf 9002812838871671652388) (lf 7600842271574581174410)) (node (lf 11879686315) (lf 9371783738148436525072) (lf 11879686315) (lf 11879686315)) (node (lf 8486430125394151096454) (lf 927833887450071080) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 950373881993625642) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235091) (lf 878301993096364056) (lf 936856480001851452) (lf 117108257235091)) (node (lf 3288719377) (lf 8264952076524132401176) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 9371783754641110941742) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724904574675183108148) (lf 7231916385199915925512) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 7010528438015769264142) (lf 2483200005)) (node (lf 88521357598865) (lf 900827139937992756) (lf 88521357598865) (lf 88521357598865)) (node (lf 12282306713) (lf 1008908577555300380) (lf 12282306713) (lf 12282306713)) (node (lf 1777877) (lf 139646433067072) (lf 1777877) (lf 1777877))) (node (node (lf 13624500363) (lf 3195187) (lf 1071947981517602854) (lf 13624500363)) (node (lf 97318121824421) (lf 79169132396560) (lf 97318121824421) (lf 97318121824421)) (node (lf 34638307647519) (lf 837756396404949022) (lf 34638307647519) (lf 34638307647519)) (node (lf 106994141370981130044981282) (lf 950352989795991572) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10035389090457605734408) (lf 3473761) (lf 792724797909237798) (lf 10035389090457605734408)) (node (lf 34637904994319) (lf 711652306021744664) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311039013061) (lf 8264925065921484406828) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925291) (lf 130856044576828) (lf 1925291) (lf 1925291))) (node (node (lf 10671562903) (lf 107213926793244) (lf 10671562903) (lf 10671562903)) (node (lf 97318457409680) (lf 954846689523925016) (lf 97318457409680) (lf 97318457409680)) (node (lf 53331750395921) (lf 7822257255745224917044) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800631) (lf 8560226073697495678984) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 882793497827508244) (lf 2617368583)) (node (lf 1400995) (lf 1144014371850010678) (lf 1400995) (lf 1400995)) (node (lf 67624193450035) (lf 1008919572671741980) (lf 67624193450035) (lf 67624193450035)) (node (lf 1827037) (lf 1008922871206674508) (lf 1827037) (lf 1827037))) (node (node (lf 94567664820362) (lf 3178813) (lf 1071954578587369522) (lf 94567664820362)) (node (lf 15637815465) (lf 756683906530738192) (lf 15637815465) (lf 15637815465)) (node (lf 1144019321196298414) (lf 1008893184392658974) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 8929278100447367282850) (lf 122607493185586) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114910844559501) (lf 3228021) (lf 7010555475006696325162) (lf 114910844559501)) (node (lf 105015240155307) (lf 7822131139562495524888) (lf 105015240155307) (lf 105015240155307)) (node (lf 1663051) (lf 7379535393577343860780) (lf 1663051) (lf 1663051)) (node (lf 131407411798191) (lf 7674512142180183867400) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 88520954929301) (lf 123156241842204) (lf 88520954929301) (lf 88520954929301)) (node (lf 8929061901273753084066) (lf 9371954879332323426328) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728707) (lf 8265069185507607035956) (lf 1728707) (lf 1728707)) (node (lf 1908953) (lf 792721504743063564) (lf 1908953) (lf 1908953)))) (node (node (node (lf 40134926082057) (lf 3440927) (lf 792714902304587796) (lf 40134926082057)) (node (lf 8412526040113757855906) (lf 116561319460928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9224227823600260169882) (lf 774706001621647390) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 116007604027400) (lf 6510321741) (lf 6510321741))) (node (node (lf 87420906365067) (lf 3260741) (lf 8781397866791225835556) (lf 87420906365067)) (node (lf 8633859947400709554314) (lf 8264925050528321617936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 8264925063722461151272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 122606552842276) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403094675) (lf 878288798419763216) (lf 936845484885508144) (lf 10403094675)) (node (lf 131404458746023) (lf 8264916047727113371672) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465414) (lf 9371900847131911159852) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449747505) (lf 6272640657369000624136) (lf 7449747505) (lf 7449747505))) (node (node (lf 3959676955) (lf 1008895937332641822) (lf 3959676955) (lf 3959676955)) (node (lf 11363716796102272647188) (lf 954855485616750620) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 778329) (lf 8265042165009354391606) (lf 778329) (lf 778329)) (node (lf 2007261) (lf 765688906493804556) (lf 2007261) (lf 2007261)))))) (node (node (node (node (node (lf 90119) (lf 8523800639) (lf 8781415867995595816972) (lf 90119)) (node (lf 12550627467) (lf 92369916002344) (lf 12550627467) (lf 12550627467)) (node (lf 134702322573477) (lf 837764092583575580) (lf 134702322573477) (lf 134702322573477)) (node (lf 974931) (lf 9371873831031705026614) (lf 974931) (lf 974931))) (node (node (lf 110512261111943) (lf 3195173) (lf 7010564470111323176980) (lf 110512261111943)) (node (lf 88858040197222780681601030) (lf 1008916280780783688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 33539064504349) (lf 8264916051025648255006) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305045) (lf 1004417075240370184) (lf 15101305045) (lf 15101305045))) (node (node (lf 113809185431687) (lf 3457353) (lf 7674611236765148987428) (lf 113809185431687)) (node (lf 33538393350187) (lf 7600869285471334072336) (lf 33538393350187) (lf 33538393350187)) (node (lf 954873085387358340) (lf 7600869298665473605672) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927719) (lf 122606687060006) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190509587) (lf 819744752043212816) (lf 7674728336952530599984) (lf 46731190509587)) (node (lf 8781442908838841073806) (lf 783709903146827800) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967755) (lf 7822230230848925761582) (lf 131405666967755) (lf 131405666967755)) (node (lf 1657385142991847472) (lf 8560036922513145774088) (lf 1657385142991847472) (lf 1657385142991847472)))) (node (node (node (lf 1597579) (lf 3187075) (lf 7010429358823966933006) (lf 1597579)) (node (lf 88521357615247) (lf 95668450885678) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819292327) (lf 98961147199516) (lf 12819292327) (lf 12819292327)) (node (lf 1630359) (lf 9371873833230728282170) (lf 1630359) (lf 1630359))) (node (node (lf 1006739467) (lf 3244331) (lf 855774099891798052) (lf 1006739467)) (node (lf 22542605918217) (lf 6641512492847125954576) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356211759) (lf 7822230222052832739358) (lf 35738356211759) (lf 35738356211759)) (node (lf 1013431976714764496) (lf 1098994316951322636) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 26939175854093) (lf 3490133) (lf 1071946878650122276) (lf 26939175854093)) (node (lf 11879686285) (lf 1008885487811166224) (lf 11879686285) (lf 11879686285)) (node (lf 57729259970569) (lf 954855485617045544) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 122607358148656) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 810731505810817156) (lf 954870333587488792) (lf 1071984262045827132) (lf 810731505810817156)) (node (lf 3288702993) (lf 7822239225953552613400) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412365) (lf 1008901980485582894) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662549) (lf 7674647250169005228040) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 1044913185855340558) (lf 11074084997)) (node (lf 1008894837821472912) (lf 1008905283517022260) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1384601) (lf 116553870213148) (lf 1384601) (lf 1384601)) (node (lf 1777865) (lf 1144030862041055296) (lf 1777865) (lf 1777865))) (node (node (lf 15944059559941) (lf 3391797) (lf 855777398426681386) (lf 15944059559941)) (node (lf 128104984289447) (lf 6198817656675055681552) (lf 128104984289447) (lf 128104984289447)) (node (lf 105015911309487) (lf 9371783745845017919518) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876131) (lf 1044951121959649300) (lf 1876131) (lf 1876131))) (node (node (lf 88520417992841) (lf 3342691) (lf 9002803832771928522790) (lf 88520417992841)) (node (lf 61026049810471) (lf 83567984214040) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 7379508371979579588652) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 6493884492663606050824) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546503) (lf 107214597963804) (lf 10671546503) (lf 10671546503)) (node (lf 92484965266054652776169490) (lf 8265042148516679974936) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085573321) (lf 927840484519837748) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783987) (lf 6051171644292049518604) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10134610055) (lf 3424537) (lf 6493992585651732906004) (lf 10134610055)) (node (lf 88253503491431971867082756) (lf 1008908582051905594) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911276715) (lf 6346436652957855711262) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827019) (lf 9371954909019137376334) (lf 1827019) (lf 1827019))) (node (node (lf 43432789811215) (lf 3350935) (lf 127554087092284) (lf 43432789811215)) (node (lf 90067113590792198824411146) (lf 6420241635954756255760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4362592317) (lf 9371900839435329765406) (lf 4362592317) (lf 4362592317)) (node (lf 7852564549) (lf 116012436684880) (lf 7852564549) (lf 7852564549))) (node (node (lf 6493974569610265067656) (lf 3449251) (lf 855777391849996330) (lf 6493974569610265067656)) (node (lf 131403519221927) (lf 7379454317788934766616) (lf 131403519221927) (lf 131403519221927)) (node (lf 1053955576127045770) (lf 94563100786732) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1144045712696983758) (lf 882793497022201864) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10805780629) (lf 878296495940796446) (lf 10805780629) (lf 10805780629)) (node (lf 33538661834789) (lf 86866519113756) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400632900) (lf 837769590544482358) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8255266875) (lf 6272631652368769122316) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204578824383) (lf 7674638245168773726220) (lf 77978150488493595035746308)) (node (lf 10478020865789331144716) (lf 810742501865848876) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1098977826827436180) (lf 1144008871808172060) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038938879508502) (lf 900822184887844922) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 110512261111941) (lf 3326245) (lf 936830091722719252) (lf 110512261111941)) (node (lf 88859811120685952352403462) (lf 139648916504652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738221912093) (lf 783713200876404766) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 950349690724188172) (lf 778319) (lf 778319))) (node (node (lf 96217938911371) (lf 3457357) (lf 7010555471708161441828) (lf 96217938911371)) (node (lf 33538124898317) (lf 819734301314039824) (lf 33538124898317) (lf 33538124898317)) (node (lf 1630279) (lf 8264961092519480180776) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 950356289807319082) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190509573) (lf 1008913528579162128) (lf 8781695110963702595632) (lf 46731190509573)) (node (lf 1450033) (lf 6715425574329711493144) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 7822239238048180518958) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662515) (lf 7010528434717234380808) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1089541) (lf 3293443) (lf 1071944681774759950) (lf 1089541)) (node (lf 105014166282383) (lf 954870335063883822) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015642841255) (lf 1144013269854748700) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385289) (lf 109956263641152) (lf 5973385289) (lf 5973385289))) (node (node (lf 10403029131) (lf 3457327) (lf 765703206855852070) (lf 10403029131)) (node (lf 57727112241161) (lf 8264825971336519286800) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823350956079) (lf 819741997895434270) (lf 69823350956079) (lf 69823350956079)) (node (lf 1013431976446263456) (lf 116008006680590) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 44533509398543) (lf 3359067) (lf 7674728330355460833316) (lf 44533509398543)) (node (lf 26941189349415) (lf 8265042144118633463824) (lf 26941189349415) (lf 26941189349415)) (node (lf 99135754527527676485877768) (lf 6641611587432091074604) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638012073) (lf 1044957720908464176) (lf 15638012073) (lf 15638012073))) (node (node (lf 954862087049461892) (lf 1008913529116033048) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362477585) (lf 837753098675372056) (lf 4362477585) (lf 4362477585)) (node (lf 5436465225) (lf 8265096203806836424750) (lf 5436465225) (lf 5436465225)) (node (lf 2007221) (lf 1044909887320457224) (lf 2007221) (lf 2007221)))) (node (node (node (lf 13221601413) (lf 3375377) (lf 738678309751390228) (lf 13221601413)) (node (lf 123156108083344) (lf 878304194132918326) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638710399019) (lf 1008916274136809500) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 1008916274136842312) (lf 761931) (lf 761931))) (node (node (lf 42334217805837) (lf 3359031) (lf 801737501433020464) (lf 42334217805837)) (node (lf 11879653541) (lf 6715326490739862650896) (lf 11879653541) (lf 11879653541)) (node (lf 140200551866543) (lf 954849988058808350) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892515) (lf 116009618112550) (lf 1892515) (lf 1892515))) (node (node (lf 114909770817679) (lf 3285391) (lf 1071947978161750054) (lf 114909770817679)) (node (lf 34637770711055) (lf 1143997876691763224) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906121) (lf 8264952087519248678956) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 720654014831771656) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 13086752796) (lf 1253401) (lf 1253401)) (node (lf 102816619602099) (lf 1008889885857775640) (lf 102816619602099) (lf 102816619602099)) (node (lf 123159329751240) (lf 7822320306140008218676) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577781943) (lf 6051198665889813790732) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13356032135) (lf 3391773) (lf 7231862348601457147924) (lf 13356032135)) (node (lf 88255274414894044026257412) (lf 1144021520219095098) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 102816351084699) (lf 756691603112132638) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056403) (lf 950340894362599432) (lf 2056403) (lf 2056403))) (node (node (lf 43433863536647) (lf 3473729) (lf 936856485370658884) (lf 43433863536647)) (node (lf 90068884532267569981440010) (lf 774698305040252944) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 565315) (lf 774711499985092648) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 950350791846445092) (lf 16443580645) (lf 16443580645))) (node (node (lf 7674638256168252850312) (lf 3359103) (lf 1071950177185005610) (lf 7674638256168252850312)) (node (lf 105015105904807) (lf 6420241640352802766872) (lf 105015105904807) (lf 105015105904807)) (node (lf 12249052440094493458500) (lf 1144008871808335916) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1144045712428351662) (lf 6493992579054663139336) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14563942553) (lf 878304192522305566) (lf 14563942553) (lf 14563942553)) (node (lf 64324987412517) (lf 1144001175226662940) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 9371783759039157452854) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056379) (lf 7231862344203410636812) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1335429) (lf 1148555359906676926) (lf 936825693676208140) (lf 1335429)) (node (lf 10478164998020038557708) (lf 837764099630121004) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11437260579116744491030) (lf 927837185984806940) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023641) (lf 1008908577555349562) (lf 2023641) (lf 2023641))) (node (node (lf 110512261243017) (lf 3260711) (lf 9002893894868871446548) (lf 110512261243017)) (node (lf 127005875364007) (lf 1144027568137027662) (lf 127005875364007) (lf 127005875364007)) (node (lf 11658630518499585654812) (lf 7822203200455068467230) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1827023) (lf 950356287794053132) (lf 1827023) (lf 1827023))) (node (node (lf 6420178585566483398790) (lf 3440975) (lf 8781442902787499622436) (lf 6420178585566483398790)) (node (lf 33538124849165) (lf 837748699823554576) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512007) (lf 9371783751342576058408) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 122606955495466) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840614172431630340) (lf 878296495538143256) (lf 1098976173398392882) (lf 83418980840614172431630340)) (node (lf 3288719401) (lf 810731500911099928) (lf 3288719401) (lf 3288719401)) (node (lf 131405532684431) (lf 837765193303277614) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 8781415865796572561416) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 747675607495917582) (lf 1409392645)) (node (lf 8191210140627843104910) (lf 837768497676632116) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12282405033) (lf 1144014369366392860) (lf 12282405033) (lf 12282405033)) (node (lf 5973286937) (lf 113254932774976) (lf 5973286937) (lf 5973286937))) (node (node (lf 11476787339) (lf 3211569) (lf 855775199403425830) (lf 11476787339)) (node (lf 57727649128457) (lf 783705503086903312) (lf 57727649128457) (lf 57727649128457)) (node (lf 34638576082975) (lf 7822239229252087496734) (lf 34638576082975) (lf 34638576082975)) (node (lf 876647) (lf 122606285127700) (lf 876647) (lf 876647))) (node (node (lf 44533509398537) (lf 3375457) (lf 765703200144965670) (lf 44533509398537)) (node (lf 34637904994343) (lf 8265096187314162008080) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107132035271) (lf 7379481350381815316524) (lf 128107132035271) (lf 128107132035271)) (node (lf 1958123) (lf 116012436029500) (lf 1958123) (lf 1958123))) (node (node (lf 1677910023) (lf 92369915805724) (lf 1677910023) (lf 1677910023)) (node (lf 97318524493969) (lf 900803493190172696) (lf 97318524493969) (lf 97318524493969)) (node (lf 5436448841) (lf 8264961099116549947444) (lf 5436448841) (lf 5436448841)) (node (lf 16443547861) (lf 8560145008904202862600) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1105927) (lf 3522833) (lf 801728704534691860) (lf 1105927)) (node (lf 417827) (lf 954863187500105782) (lf 417827) (lf 417827)) (node (lf 33539064422427) (lf 123151745384476) (lf 33539064422427) (lf 33539064422427)) (node (lf 614427) (lf 9371954905720602493000) (lf 614427) (lf 614427))) (node (node (lf 774698310208405636) (lf 3359035) (lf 97867272781874) (lf 774698310208405636)) (node (lf 15637749925) (lf 9371657637358869921808) (lf 15637749925) (lf 15637749925)) (node (lf 140200551833759) (lf 8265042151815214858270) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990851) (lf 116010289201200) (lf 1990851) (lf 1990851))) (node (node (lf 114908697043081) (lf 3506545) (lf 8781587019075087368230) (lf 114908697043081)) (node (lf 91277957943850287122169870) (lf 7379409281792660979736) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262138234951729288) (lf 8264961094718503436332) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826438094895) (lf 6493920521460625080328) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10330573011789929414664) (lf 113262784528412) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 133603213631667) (lf 9371873814539030609944) (lf 133603213631667) (lf 133603213631667)) (node (lf 123159329702032) (lf 1008905279020564532) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443580633) (lf 7231790286609372577804) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 22541666230281) (lf 3522845) (lf 747678906030800916) (lf 22541666230281)) (node (lf 99517145063557) (lf 113260637044800) (lf 99517145063557) (lf 99517145063557)) (node (lf 1126004372998078618) (lf 6420241643651337650206) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056347) (lf 950352988990685192) (lf 2056347) (lf 2056347))) (node (node (lf 81605370723245044590043146) (lf 3178821) (lf 747687702123823140) (lf 81605370723245044590043146)) (node (lf 129205167055019) (lf 6862972500923845558288) (lf 129205167055019) (lf 129205167055019)) (node (lf 1613893) (lf 6641611585233067819048) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 1004399484933111844) (lf 1876165) (lf 1876165))) (node (node (lf 1812111379) (lf 89619861569552) (lf 801737494722134064) (lf 1812111379)) (node (lf 131404458746027) (lf 774702703086764056) (lf 131404458746027) (lf 131404458746027)) (node (lf 12249052440094493409292) (lf 1144008871808434220) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7449944113) (lf 7674584199774221926408) (lf 7449944113) (lf 7449944113))) (node (node (lf 2080612379) (lf 927848736225869854) (lf 2080612379) (lf 2080612379)) (node (lf 64325524299797) (lf 837761893560287260) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406036) (lf 954863182198341686) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315707) (lf 6494001588452941152268) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1335431) (lf 1040449) (lf 7674728317161321299980) (lf 1335431)) (node (lf 10551960982613777399822) (lf 1144008874291871788) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292339) (lf 819754091852234780) (lf 12819292339) (lf 12819292339)) (node (lf 1728663) (lf 9371846811632964010042) (lf 1728663) (lf 1728663))) (node (node (lf 7379454317793297612932) (lf 3457321) (lf 765702107344224292) (lf 7379454317793297612932)) (node (lf 8486322021408760414342) (lf 1144037461594194016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356244535) (lf 6862999530218191224862) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288977) (lf 122604942229516) (lf 6510288977) (lf 6510288977))) (node (node (lf 7600842271574581174406) (lf 3375445) (lf 855774093315112996) (lf 7600842271574581174406)) (node (lf 11611234469) (lf 900799095143661584) (lf 11611234469) (lf 11611234469)) (node (lf 1646665) (lf 954855485616947240) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 1044951123436044330) (lf 7047028777) (lf 7047028777))) (node (node (lf 117110136283283) (lf 878304192119652376) (lf 1044942872669356092) (lf 117110136283283)) (node (lf 26941055115281) (lf 9371756720948718764056) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092566125265038) (lf 900815587818078254) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724904574675183108148) (lf 7674638242969750470664) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 792711603769704462) (lf 4630683653)) (node (lf 123705863954585) (lf 107214463926324) (lf 123705863954585) (lf 123705863954585)) (node (lf 1499305) (lf 1144016568389681180) (lf 1499305) (lf 1499305)) (node (lf 14564368537) (lf 954876376337989696) (lf 14564368537) (lf 14564368537))) (node (node (lf 7453250302387237781643) (lf 3227955) (lf 1098969579281874982) (lf 7453250302387237781643)) (node (lf 11342766245) (lf 900799095143366672) (lf 11342766245) (lf 11342766245)) (node (lf 69823216672815) (lf 7379535385880762466334) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892581) (lf 950356288330924052) (lf 1892581) (lf 1892581))) (node (node (lf 79724190736521) (lf 3514795) (lf 7231916401692590342182) (lf 79724190736521)) (node (lf 61027123601455) (lf 756688302966538264) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107132035269) (lf 9371729710346070769708) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 134154579509308) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893319) (lf 107214061027356) (lf 10268893319) (lf 10268893319)) (node (lf 97318457376912) (lf 1008889885857677336) (lf 97318457376912) (lf 97318457376912)) (node (lf 5436448785) (lf 8264979113515059462196) (lf 5436448785) (lf 5436448785)) (node (lf 2023667) (lf 8781587002582412951560) (lf 2023667) (lf 2023667)))) (node (node (node (lf 9597689991) (lf 3293461) (lf 936836693356052500) (lf 9597689991)) (node (lf 1466531) (lf 1144021519950659638) (lf 1466531) (lf 1466531)) (node (lf 67623924949035) (lf 1144027563506122780) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810643) (lf 1144030862041055308) (lf 1810643) (lf 1810643))) (node (node (lf 94567463469188) (lf 3244349) (lf 1098976176351641650) (lf 94567463469188)) (node (lf 128104984289417) (lf 7600815242275805528080) (lf 128104984289417) (lf 128104984289417)) (node (lf 1144019321196298398) (lf 1144001175227039774) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1876069) (lf 14161281084) (lf 1876069) (lf 1876069))) (node (node (lf 97317584773257) (lf 3277173) (lf 7231916403891613597738) (lf 97317584773257)) (node (lf 97318524510351) (lf 8264852997332330070040) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302231115) (lf 7822257251347178405932) (lf 5302231115) (lf 5302231115)) (node (lf 140203773452495) (lf 8559955857719852957704) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893333) (lf 123158389325852) (lf 10268893333) (lf 10268893333)) (node (lf 8929043885775664726162) (lf 756691601501437980) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990867) (lf 9371873829932193398836) (lf 1990867) (lf 1990867)) (node (lf 135256306680024) (lf 87970325954572) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 79790579942186610048679940) (lf 3473695) (lf 7010555462912068419604) (lf 79790579942186610048679940)) (node (lf 8412490009117514285188) (lf 123156241842240) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222026805) (lf 7379472335485979164702) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321693) (lf 122604673794056) (lf 6510321693) (lf 6510321693))) (node (node (lf 96216999387275) (lf 3293509) (lf 6494019616045590200356) (lf 96216999387275)) (node (lf 8633913990596238000266) (lf 9371729694952907980816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 97926681115943859833552900) (lf 9371729708147047514152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 950373881590972452) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 756694357259911184) (lf 1044931877553012784) (lf 12013707411)) (node (lf 131403384938639) (lf 9371720692151699734552) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 9371954890327439704108) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 860241) (lf 6494001586253917896712) (lf 860241) (lf 860241))) (node (node (lf 10671579283) (lf 1008913529518686238) (lf 10671579283) (lf 10671579283)) (node (lf 12148170917) (lf 1008898681950502940) (lf 12148170917) (lf 12148170917)) (node (lf 729159) (lf 9371846809433940754486) (lf 729159) (lf 729159)) (node (lf 16779215068) (lf 7010528436916257636364) (lf 16779215068) (lf 16779215068)))))))
set_option maxRecDepth 524288 in
private def p33063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c27891bc88631c3c12d81751eee09447418e8704de099c36f86e90dd60a8c7e08fbb0e621f4429a843100da0a7a92dd2571f7a22140ba8f770072094492d826f0dd2496292dd2571f7a05d47bb83ef24b31f647e05257910a05d47bb803904a21b944b1826ea4ab01bc14f52538e3218aa928c05323d1258e1f2825b02ea3ddc7d68b3307ce0fd47d38fc108421e3c8d64835906a258a005c2eb00161af2927c207040a00b2913c2551122228c145800705d548969018fbc82eb489c0ba52218fde11ea905c7351f7d3a163688768904b20940074e81840a11da499c78f1f8123ee27284949177259446f482b8462045a413c253065a0a24145841300ba3ed41ba8f528f17178c2f292491f7515b627786e70bca13fa198c63b0bed05d69058f9f04b205d418186f904fe01347a683151f5905d67d692211f82209c00a802f009a3d3402a8fbb00a205d47ae417792d222ea0bac5e50dce0834198920b1f3e09647428e8102ea126c24c84e508963ed40bb896102f23e9c1ff841f07b505de12c87890f1a3e9c1ff841f07bd05d62f286e709de237c415885b11f625740cc819b09fa13fc3cf817502ee18dc2b685690f16196c499886b83b220de41b886a92c31e7c0cc883112c1209e9278f5d1f5a48847e0833104b21be413f8281063e0ffc7c988271f4e0954228878d02f20f3491288bf12ca229a927c25908121be4140524d86fa3ed2925c1e708914926278850ca48f01bc31552458e121cc2921c8fd2483253c4af523f80d20a72910d221063e48ee37e82592475488637e8259244248ee205827ca4433e4c37e82591f5a488422584511f4e101c9068015050148862059220904f3e4c9058f9f23ee0ccc41380691ea548861948f4d1f5a3e4c12a86fd0662482c7cf8259050200440288f5d104e13ac91048279f26482c7cf8259065a47dc19a829d0e2a3efa24bc259092d0cc691d88270662112c1f28259247e1bf4141801500a248347ae8fa707d23eb291fd23b1f823eb41fb8f5d07ca48f60289230a477209c1988259063e3e4c91d8fa71f5a112c1f2844f1f6a107c1ee83db0f1e05fc7e083f71eb948ee18f8f93104e0cc491cc4511f5923764b48890904f094c7c282bf04aa3e4c1f282590df20c7c13e433187ca096491383310606125e37c827c86630f94913920b1f3e096437c827d05020ca418f801500a23eb47a68f931eba0fdc1f4820d1f823e9c3c783df06624894451882711ba125a91bc25900aa1bfc1405235851601747a9523390562252918c2592461251e35e8835128d48c637c8282a45f13cc03585970e261472916c7811f7948ae39c873b0cf1489690592251f3d0cc67c98f9f23ee0cc42178fb4a45322444b488b4a44f0b5c7de920b0f023e7a24bc4eb092d489691283291e994896054830905cd482e192920aa447224c90ac96b1149480615e825906b6480413f86bf0d824852900c01100260a7436482fc8f3b1e7445d896912b50d3e1a1834f1f2520b641688c0869f0cb41a8834f2401488610680a9061e124c173921d11b9487e27880550dfe142242fc4f100aa1bfc28548319062217a90ec9691145486e39e874ca433224c4b588bca42f05647b45215853a484e00d82fc908b24d44225211806e083427880a904aa11440bc82ed1146209c42c81990bc61432907c96511f548363c783e0a4170b3c12c92091f76482c009802f009a01447a68f5d0df209f41f283ff08163e9c7e08fad04ae05e43c685e5041a066442c882711760f342258451089a3e4c7da835d05f1482e16792091f76096413d827f07ca10241ff840b0d821b7c7ae8fa71f823eb40bc85e504ae1e343cf895b104e22ec1e6844b08a211347c98fb506ba0bea904c25900aa1bfc13f520792ca2222902c14d1ed1480e3bb8fbea4033d4c7df80b723ff1d0c17e4f9b84aa01741a2828a9f2f213c08fc97110f1047608e801b023d2cce7bb8fad07e63d72596cb2d0b8616dc5994b2d9f2e2ccc2d48b2c9f2f16fc2d98e4a96672ccc2d78b2a9f1f016c382828a867f0cfc7c78f9b06963e8a7c7c33506623ee219fcf8b1f2e0cfc7c751fd8e6e13d436e875f0acd47ee05b873d0601075e30581d6a3f3255448351f79f0a3e7c1978f92a3eb1a542ed86390c5547ce15682a51ef147c634a86430d55167e34b859e8a870dcc8f745358a8614d431551ef8e861daa8f6c73f0ecd1fe63fc87f70db947ae8e3823b0ab7080401645558ab618542aa51e989e217c437d850c8dc31b84390473f8e821cfc33c51e7927247964b68920a3c739042468ddca3c3080405f51df8d0617a410891dd9246476e4b38870a3b319fc10886a123af21bc4b68938a3ab158c2d0480d8d3218ac4068678a3a71c243b451d18fde473e17884788b3f144c2cf51cd8a261a542e3859aa3971fd440b476f8e860c023b6c76f0d921db28e4c87912e2218a23ac1fb090e1192239c4750cee11ca8e3c1c303fe08ea8e2c37f0541470e8e18c3d090230328e1c483091e35828e0c3af0b7e032c09c51bf8d2607dc32651bd8e921d2c36e51bb840608d28dcc49f236f0f1420d51b5878a11fc1fd464d895246ca2fec5d90bfa19342f551b3837608728d8c0af016619e28d7c2550696113c17451ad82fe0f7a8d5c25104d53d2e8d5803900663d2a8d5cfef00623dd28d4c04b01b1) (ReplayFast.packedGroup 6 0x5cc0cc85e51f76178c38281751eee0944374803d04de221c4b5894b0a0e147c370494188063f041f2840109263d723e8c31b05fd124e3c481751eee0944374803d04de222c4a7895f0f35015e3c481751eee1ba43cd400b84be05d47bb8e831d0e3e7c00582a3054a0acc7c28fbd08421c3c14f801d00de01b402b926307c5109627785e509f9015e7cf81751eee002c1528f850546108412f82b31f7a1c3c14f80691ea601b40378021003a0a6c1968e831d0e112c93183df07ca10042018f5d1f8200f437480571f260bdc19bc6ed0db9015e128830501560b9c4538965111209ba005cf9f066e1084005844b09260cb43e88f9300ae10948d78fac884b05d47bb86cb0e2a1c3c7df8fbd0dca10923e8cf9f066e002c249879f86e617c63bd8fbe8927108412f805723ed109612f81751eee094418283350e6a0ba44538965111209a413583e5007a46b47ae4057889605d47bb8011003601a47a98fad084a2214443896912d6228c45b80571f260ccc19ec0ab24d1015e0ba8f770622119c7da833d09ca0ec4091812724e1002e19b84211f3e097c0ba8f7704a2124c3cf85f10fa249d41808f9324061b2c3c4878f05420a6c7e0801d00ae01a416586e907b63d4c7de83e5015609a47d6888512d2228c423894124d2002c2278fbf1f6a136c3b582190af203ea901c25f08420f8c00e91f785320a84165871524491f4612f86c90da20a8400e83e28be33e7c19b84210926097c7418e87240647dc00e806f00da01a41f18f530f223eb43158425110a25a445185f11f261f743e852039f3e0cdc38a870f244917c605585f0a3ef3e7c19b842104be0a7c165922c80171cd4381800aa35f05d47bb83050842097c212888512d2228c2f880ab1ea647141bd8fbf1f6a239639a91ae8fa33ef47cf833706e6480a3cfc4210926097c0ba8f770036008c05283db07c610043658f5d1f5a0a8401e8311084a2214444896912ca228c42085f11f260dc40588f531e9a083447d45f182ea3ddc188825105d649a439a844f249a3efa249c25f065a124c00d802305421b2c1f14493865a097c24982a1003a01a41f18f530da20ccc9354493865a1b2438a83011f7e0cd47c943379f3e097c7c28493065a0ce48fb833b066e3d4c7df8fb5016e1d0c233830089273e7c2498969110a10947d644c582fe06ba212c1751eee0c442628fc104be1e3c3e8840302ea3ddc1288e831d0e1bd43c5826704d62ccc37586e5235a3eec7de842509e2014c2f885350a151e2e37a81751eee00bc020803d1f763d7427885f10a19131612886e907ea09a2249cf851f3e097c0ba8f771122228c262849307ca10042018f5d1f5a3f0418888e524ca3e4c0ba8f7704a200f4133888b129e257c374878b05d61aec3cd478b82ea3ddc3748251000e02a41458f4d0d721c143cf8fbd0bca1bb47dd804f0f15499639e81751eee09447cf8fad062200f4133888912ca237c42092651e9a083447d8f53016e499c180526581620c8417f48fb814e049c06848e582ea3ddc1288f9f06223d7401e82671112259446f8f850896497447d8f92898b2394451889104be05d47bb82510822499420f82870e021adc3838fb5000e01747df8f5324ee0bac7c9874306f202dc180844b1f5a139426288010ed149de0ba92731eed124e7c28f9f04be05d47bb849307b60f7c3c78fc124e605d47bb86e90896094492e8f9308ce3ed47d684e507ea49bc134525d9146224417482e70d6e001c14548fb8896119c47d8fb48927228c7cf825f004600540bf8f5d24ba124c1ee86c30f121e3c93b8fc0a4f314347dd527782ea3ddc01e825107f21ba4136888b129e257c3c5879ea4eb05d47bb8303060a0bfc7c9449382ea3ddc249927386223eb2249c44b02ea3ddc7ae803d04a20ba47c984671f6a3eb459984e504ce221c444896b12ca22dc46f83b10926048c10692719e9a0c8406b525d82ea3ddc0bf8f5d007a228c4488f851f3e094435986b70516001c02e8f5324ba112c9348f9308ce3ed47d68b3306221394136926f91122594936c8df092949a6128830505cd4976359873302ea3ddc0bf8f5d007a06040118f9f04be09441ee86cb0f221e3c7e083f904da22244b288df24d20b8c67b8d0124ce3e4c39a925d1f7d49ae1808f92a4d305d47bb83f90e663a0c743926906023e4c39a8fbf0ed6165c930526982ea3ddc01e82510d6609b4444896511be1ccc9338f930e6a0c147df82e724bb0e0492e8fb4a4cf0dd417f83211f6a0c0c7a68fad041a139424d526582ea3ddc128841108423e141528288886302a40ba8f771f6a094421882e724bb113c7d64431910a05d47bb803904a210c492dc26f24af1ba437288298fae3f023e8c403084606041ef443188623e144528829112622140ba8f7700723ed41f281751eee09443e88fc124ae46ac35882890822104c7d3825f0f1e46b4599525782ea3ddc15487d78fb23ef23e8c1751eee0fd47d64431910a05d47bb80391d063a1c12d92571f7a1c3c92d8fa708620f943e891ab054649743eb8fc107f23d74210829f235a01b403792638f2249863ee862a8faf0a8c3c786ed0e621f5c2a984f32379497692e9258a4bf014c2f881aea4bb1bc41f2870f04b605d47bb8e831d0e0fe47ae8421053e46b403687910a6a1cc23e8c1751eee1ba43758fc11f76)) (q (ReplayFast.packedGroup 6 0x2244451894a886f3eb40ba84371eed11be0ba8f770616094447282e71f7e02ac1b68f528693097c02b84211f0a107c00483cf0822002c237847106920bb40b9c1731e990d2639e8fb5069e3eb40ba8f771d063a1c1a482fd1a5e02f41fa86790ffa3f021a4c1751eee01043758fad04a20d841af8fbf1ea61c1c02e828f112225a444283488fa30b741df44698d6e0a3a21bc251069309bc06d83f5105105ce02591f681af4874442405782ea3ddc0b987d11f821ba4004844b0016097c12888ff00ae081c237820308d23eb47c98fb512660c2c1a4843704de22144b488a311ca0b9c7df80a901563d347a9832702860db406b8011022d10de0ba8f77005e00e421b47d184be100c3c783de86930d241a187d11ea601a47c248ff8fde002236fc93511fd0bb60ba8f77062e3eb2052c35f05f9015e0b980090896002c0ba8f7704a20294181831d064e3eb423c8f931e9a00e4054805724060b9c17686b30d7625747de80db1112259442088df0dbe0b0c1dc8f85068a3d4c4998499041a3d747b4822f03ce0912499c25f02ea3ddc1f283f512660f7a36fc1751eee00e400586df077e048c068495d82ea3ddc01c800b05ba1b7c1df81230fb203447e0884107ea25944ae879a80af05d47bb803904a2229c4b2888912ba036c7de8f6900ae0f94201896280af002c16e817304be05d41ef84490f1e079c7e08b3300ad1b7e1068f5d1ed2100492540a58012097c0ba8f771d063a1c05284670e7a3eb47da86df05fa02c405e8f4d0cf20c5c01c8fad0012112c0ba8f77235e1ff44448fc112ca0fd4273926c8dbf1cf40b9800b04be05d47bb8251065a0d6c1b0835f1f0a3efc7a9870700ba1d3436186df0dee1bb41ef8fbb1f7a0f9402082a904da0a2c2b2c8dd110902960ba8f771f26221c052802f1f260024225800b02ea3ddc12884790aca3e148d7888512d2228c90183bb077a0a8c92e8345240a3d4a901c1751eee0944196836b24160ba28d7c17304be05d47bb825101b63ef4376874d0da20f7c3ec83e512c73f04374826e8acb0b0c1b183ba81b705d47bb86e504a2258a052c1751eee036c7d68f930616002c00492031e9a00e4052802702e6112c12f8e831ed248b40a680bf0cc215943a686c30dea1bdc1ef8fc108023d742fd91af041a302a916c1751eee09441e083bd05460b741968fbd05ce1b94453920704d5480e00591f7a42e038206dcf93001647dc7a6921701b547de0ba8f7700723eb418581730016097c7418e8723ee1d3436886d30e760f7c33c840108061a2c7ae8fc1235e480c60551f782e60024225800b04be05d47bb82510d861b7c1ef83e5080209bc7ae88892406259446f849892c709bc135896323ed216e36186d10e9905ce011801502e63eb418181751eee0c5c06f8f4c82e705d47bb817f1eba00f4004817300560054011844b001609447d68b33240648b47e086f50932237c4b2888910b609bc0cc86eb0bc649e2916c1751eee00f412886e904de222c4a7885d235e0662912c5150ab1480e10684379ed210dc7a651f785523e128d7c5e30bca3eec37b850c8fa30cb41a18f8505860a62249c2c3053d00260ba8f770012097c8d783dd0f1e3f041ed817f1eba0fe43e88492a35f10847c2841f1f6a10443e8800904be05d47bb8fad23ee3f04906802302fe3d74599803d0fae05d47bb82510dca1c14154826f235e25a444251f7883e3ed43e8800900163eb40ba8f7707ea139c6dd8d45089e0c747c94d019a0634042418bf4a35f05d47bb82511122228c144894b065a0d447c9876f1f7d250638287208fa305d47bb825f00161f447c9888786163eb23e8cfad02ea3ddc18b87d11e990026005825f02ea3ddc7d68009062e0c2c7a68f930fa302c439e87d0801305d47bb84031f821ba42008f5d007a3eb41f2800b04be0944137888512d2224445189410012221c1f18411083e10847da8f8512963e4c18d80b10fa20be41a78743235b0d7c7df8f530e0e257e02e828e92970d0c22782e905ce1adc003828e910f008c00a8f69086f056419380d6801325040ba8f7704a2100c7e086e907ca10047ae803d04de222c4a7885d110a25a44518fad04be3a0c7438f4d041a10dc4438f8500120aa47de843b07c600540158173030206642f185e51f76252c378850b0a6a1c2c36e494b8d821432443c00b04be10841f1801d05320d9c1b1835b1f7e3ed44728f9280133d3421b84011eba3eb4106894102ea3ddc12884031f821ba41f2803d04de22244b28841110a25a4448800b04be0024443894b0e0e3efc1b08301004610ec1f1494b84be05d47bb825112960c0401180b707c63d4c208805d0519252e0ba8f7704a20cb41af9234910f3d3445188911f5a05d47bb82511f2602a406881230dc20bac92e86b7089e3e6c7da8f530e670da41df46e1865a0efa004cf4d086e10047ae8fad041a25040ba8f7704a2100c7e086e907ca00f4137888b129e21744448965108222144b488a31122002c399800901a2048c3708f9305d60d1c39b8fbe8dc30f0417983be80131b4c36081751eee00f412f8251000e002405481991f26178c2f287431f763efc2868707002a0a3420883e2886f10047ae8fad041a25040ba8f7704a2100c7e086e907ca00f4137888b129e2174005825f05460b7416184371f7a3e141f180150056) (ReplayFast.packedGroup 6 0x132c00648a38d2a1aea44bc693094607f410e48958a622246490896d120522264b38922910f1ebc675478b89621e2a414c1910d0617644108cf3047e09045b18ad90c6217ac491896710e2085c0658cee904f25b44b947d78bd607543cfc92112da21923c5c6910d0617643cb81f70f5e33ac0c8821310de21c44b6896710f6248c10e86030bd51c0e490896d10f51aee32184688d6b17ac491896710e2084a358c709102517c63d187ab0db91436478864d092724fc440446f92da21ba234c6890d5510c643c897111d10f260fb91bf0693084c19ec87912e221b2147c1bd23750a1e31a86a084d70104135426781620dcc8ff4265810222444b48838814b1d0c3b4400d8fea00263e68814800b096c38c925480071f0c929400182ea3ddc0068f9f24e600347cf8001000600141d68266800b000c0028fb5001a3e7c7d684e5014a49ba001c0091f4e05d45998f76800300347cf80051f6a13a4052800d1f3e00147da832d00123e9c0ba8f7700063d4c0008f8506fe17c2000c413054a0ec445c896504ca0002001c00d1f3e00147da832d00123e9c0ba8f7704a2000c7c28413054a01741d89229050d000e052800d1f3e0cb40048fa702ea3ddc00183ef1f820a3c45a896911460cf43cf8f92800702940068f9f065a00247d381751eee09443bd8fbf06e63e4c0559269114e22944b2896b111222fc45b828f1f821ba43c6826f00060f32147c00d1f3e0cb40ba8f7707620acc3eb42898dda1d32052c0051f6a002435d8fa6801b00147da80091f4e1aec0048fa706923f043c681751eee1ba41f7832d04a23a0c74382891f2602947c2825b06ce0d942188fbf1ea602ac17788a712ca22fc4a183c9079a104400686bd0e021c0c2498fbd00de01b43ea9260814b0a247c980091f4e0d247e0878d02ea3ddc1f780051f6a0cb41288413079223044a7889711520a3c7a9836d1f7e1cd438380a4851f02ac02e846905dd0a260048fa706923f043c681751eee0fbc0028fb5065a09441af835b06c23d4c7c28fbf0826017438383c924320a3a132c6b50d62094444a88bf051209941e4434982ea3ddc23783490dca1f5a237c0051f6a0cb40048fa702ea3ddc12886b708623e14209850d1f7e0d841b68f931ea6116c02e828f112625ac452846f1f5914360048fa7000a3ed428686bb889a3eb2286c32d02ea3ddc12884311f0a1adc0048fa7000a3ed420987351f260d7c7a9805d051e224c4b588bd0d762ccc1e4443186b60d9c9058f92869310c42868fbf06ce0d247c2450d8e061f5a218c78b000a3ed419680091f4e05d47bb82511f5a0f9c218830b062e3e4c7a6835f06b63d4c7c2805d08260a3c4488969110a0c0c136921705460f02218c0091f4e05d47bb83e7000a3ed4226832d04a209bc44289691122228c17488ff1f263e141af841312be3d4a052c28f000e0bba002c1751eee02947c988870009029605281751eee0d741b78f9f054a3e12002c0a502ea3ddc128800512ca229c4a58f9f054a3e141be837b1051001605280091f4e05d47bb8889128610c4286836306d63e147df82a90e6a1c1c7de925904a20fbc3c6800504dd143621888bf111202940ba8f771f3e0acc7de80091f4e05d47bb82510fb23f041f7878d04de000c91c83cc814b00247d381751eee09440528f8506c60dbc1be837b1f3e3e4c7df8f53060a1434453896511123d72000c251111222541358001050d0d2638287d6814b3eb44138f9300123e9c0ba8f7707ce0c2c4138f9302ea3ddc1338349110a3d4c4b48381014a3efa002c0050d79209e0048fa702ea3ddc1ae83771f3e3efc3838827112225a4442927300123e9c0ba8f771ebb099c599c3e71f59099e0ba8f7704a2099c134802f008200f43748fbb1eba47a47e048df8e1e237a4b1c0bb0cf125761ae873d05f5252e1b5920b02ea3ddc128832d06d20bac0558f5281c31bd43ff40dd81ba004c07048ff865a0d6c2378f92917722ec44448e18e2a1d0c90982a091bf01a4150442f84be10bc38782c706c60a6a052c735014920a67df8f530a1b1cd41a680ab05d50d3e1b2870f058e48fa1a4c05d068a09441a4828b0d621adc13480d701b50d261288891112625a44b58885114a09a435980da85db045c033862a82e7253c47040db81560d1417540a5868e1c1c91340578d0e17da005c0b70149002602b84211f0a107c7da8009079e1044005825f02ea3ddc12880db1eba2ccc01e81731f2610c41a4830305da0d3c7a680b10e7a0bf41b0835f1f7e3d4c383874d00ba1bb41478fbd11220aa44b4888504d90d260b98f9302ea2ccc7ae8fad08963ddc1288349110a22244b489651122237c286834f1a5e0d848d6450d86363d3421bc20d093110c60ba92571eed0d260ba8f771eba00f4599825124b505ce0ba8f771eba00f45998fad04a20c2c47f8969110a496a06dcfad00ae10847c2841f1f6a104400581751eee094406d8303063a0c9c7c98f4d068623fc4b4843081b73eb400481751eee0d247dd850d1f260c2c005800906923eec2868f9300ae10847c2841f1f6a3eb420881751eee094447f8969110a05cc21b80db0dd220a20b9c1751eee00e40b9450d80a61bdc27884710a1a47a4499c68b0ffd0d267d6805708423e1420f8fb5082205d47bb82510dd601041a48f93061610dc442896911ff))) (q (q (ReplayFast.packedGroup 6 0x4a14452848d093a2bac28684eca57b12742549285088235626aac1f70d264af44b88879237e087c07384411aa94af6474884f09da12346a58d4901ce4a4295dc46f11d54ae61b583baa56f24144b38852a53f207c457c41d0d121a5400682190f1622bc5bb81b50d76190c12286a70b9a359431b871f256a4a7c94152b596ee1a5435586a7048a168c2e685cb1aca35a403e92af8a2214ba457c41d0d2a00340fb86930fde1e2c35d824315de0eb49578d6f0f824a144528813093a133c6a9874f236634d443f828501ca25544578358a55f1a5435d824315de1a2432286a7075a4ac49578d64a563168c34985c71ace35a43a880e70abe4a449358580a55f1a5435d824315de1a2432286a7075a168c0fb807b24f225c443c88d30882354a93cc84f027a032c6b3526b9226213a932c68524d5107600687ef083a49e49328b7d036a4ac443c897110c64abc31892b39af624ce3d68932a56307dc34991bf043a355c2588c7b1afd4abe91c81d51af60614956c63d242d4a363f787c10d32204c93fcf850fbd2dee0c88b7aa4f3003420e878b24ca49fc24692790882355a93cc1f70d261934254887912e223a41d584ec8d6b1a0c35a4d4d8f5e1eb46a65265904610728a3c1910d692b260c8821291a71a4c64091b31ade127494246078b76359a20ecd6d001a1e2c20e8d4525461a2c6b5862d088a2b245bb441d9ada19fc0068a1b03ee1a4c3f7878b24f235bc34c87c1250a2294409849d099e354c69a81bb23660a1443c887d12e2259c431886d123e24dc469841d082e1804303882f25061a849328b770c961f7c1dd87090f0a0a6c8a3482f87e20fac109469f8c5a1a7c6b5928d12651ee60078935105d17de3dc85f6a55706d40ea52a980ee0762945caf11907032c6bb4c818d2613048d94c7b8d3222925a8c693097a46ca564c68b1ad617646b3867f03ee1a4c0da818b25062194433896d12ce21bc490893b042217a42b58286801b1fbc3c5928b0d2a1a240068c7d13ca1aec32192a30d4e31e42468b5115920ea41e0881f19121f049428813093a133c265874f09da31dc63d88e9050a25c4456835901d2320c3af8c8101ba0a6c0658ff6a54b11bc4284b518b46090c2e585cd16a2320c63f81890a2201f431b871f03a214bc94fd1f910d1249e49f892690af23d442b400d8d124a8c34a86430d4e168c35d8241047e4a7c3c592a5099249bc00680e325520ea440f8b7f1aa201dc0c4813b1f1307448f488529ef73f0c7bd82a91f114aa640f8af0a54f218c489c97112254a9634492a30d2a1aec11f8448a5471fbc950c7af0ffd0f3e3f783ce92a325c44a848c184ba230294fc6950d7608fc5bb878b04822bbc03b86890fde250c3ff41db90ce038c4b38853027507460ed860303a1250e3cb87af0f5a35146b581890bb21a0c318894303b54a761208aeea53712fc93a52998d12495634a823f24a94a5e32c865104254a568f488eca42f176c90b52938c06180420e5291819616ac09c528f92aa254a946c67f0d1a1eb46b585d90c5a49948f386a0a4cb1e5c3d692651ad54a2e9409289190e208c63e52898fde134494252878a0217ca942c6990f822052941c1d503b206140c4818b00fa35146b58d650663176c34587b906614a069408d6f104635fa940c81f24f1485e3d69216a4ff11146a7527d8212093a93dc631247117de2ed868b0bed49e640e8d6c916723d4459527783ce41ca93ac285083949ce2ed85f6a4e33a1c0ea51db8d0a032c43391db042106960d2819f005949be34d81c9040608ea936c1fb090e0624109526b81960842934c683031606d43eb52678f9a22d2932c1910bd522f634d88bca4c71a5492a525d8b1e0472042c089010a00b292dc8d124b325b446c52578bb213e42f348cf92e2233a92ac6450d55494e3ad924c925725c4495860ea49b1f1c3e586dc91e723d4479491992aa2462925c7b9126548e60c581d4a46b1a54234522d878a11d2914c69b09a246ea2fbc1a30bed489e3878730a4331bcc13e52178d1617da02bc5db00ad220e47a8882a4271b04398520b8cee1ffa902c87d0836480e4b388d2a3ff07548fbc93b23d3259c4334cf58fbe33b63e187bf0db91e2e676878b103e33d28e4c689235f1fbc3ff478b8f1633b2443c88710f146b631a868d03fa3a0c10e4fc18fe61fc436e4fbf8046037a7dec5df0fe21e527ddc34d23013ed6085859a9f4f176c2fb4cef8bb617ca3c5c78b19dd3e1639b82889eef06d431881d49ed305fc1ed4f5d83f6120c1094f5383aa3d361098e8788de21921a4c1f7036a0d2410e4e83a3920752679c1b5112d33c60e380a38a2e18aa050c0a10022028a677c82319e633ae3f48c678d121ffa5f8c70916c71bb43984b338eb61d8436e478b8f1633d456cc7c10d321eac3f4881312cb1cdc3a647b38f4a1ecc36e495f83161ad62ec86b492971f0445ac6990fd220521e7c3cf08ed221e4b8893690531a5445a4201840203f4119478b910e2fc4676882918ce1eb4678848d0f151f5e31885d90fad250e3cf85ea924724fc47848ff8bb218c40da818d03aa218c432897112da21e4490821d0ca617aa460c73d05f922fe4b8896e905333b445f87ad19e21e5c5f887af19d6123441448bf8d361aec679882119d922f626481c9237522e614b8434916b18f434386aa914b) (ReplayFast.packedGroup 6 0x17ee2ed85fa8beb176c2fa45f98bb617e22b3c4f50acd141e27885068a1313c4284459b8d2e166a357c6950d5d1476279851c8603097418042fb84ba0bea17fc25d05fd0bf612e82fc8b3b1a5c2ce45998d2e16622d0c6970b41206e34c881a90271a6440948178d32205a1f0c25f07c10f8e12f83e287bf097c1ef43db84be0f6a1eec25f07b908e634d823884671a6c11951bb8d3646ea11ac69b046908de34d8236902b1a6440a48198d32206290bc4c924dd3ef63e38fbc869f096c1a75201863248028e3c69b238d484e0e484d304771a6c11d495392a607528d9c5150c5546b628985c90ab145de00e81ac850f06e431a868d03b247dc1435141836a46b27dac20100593d4e02180989e9b05840504d738bb61edc94346b18f961ac26a1c7e900112dd634b85130c552bb67a48ff9055e4062100c69b0401286e29d862a92a706e46a94921920621940e9860b036a14bc63e85c325392446490896d10ca0742458c93f122121e6379873081fb03f4081802c90df06f491448679e9a0742286c0cb1fbd0a3e34a823f051d00363c5800d0c0e21e46b9850d0c7a190c3238a1a8a1b14343f492850f821a64409874f093a35cc43c8607001a1e2c1d58867090613b4477895512a621bc34486a70b4622c4491c7df0e3a1e1a437c78b0c0e143443c87e9250a12740068d7307561a64433848309da23ac4b6886f16fa246c959486796ea358449186890d4e350c27688ed12ce219c5764d43891a1ffc3d78d4296e71a4c0da821c92371a0c0c58f5c90f3192c28687e90d32181c006878b0f824a14409887909064ae41d590d11e4a110422281ed03c23e643158005227a0abc153917f221a237e12c921890f31fa43e086991026208c46f8d608a1b181c006878b0a1a21e431e86430c8e246c50d48798c0e14343c5800d1ea6120c411881f16fe35fc1d586950d1248d4353887909da128c24f8c891ab209040e487c507822bc403b8f251f3218ac29c80a090f348d447488ed12e2259c43c88671f6a354421d8d59237e32241208af100ee23645b981d09f6b23ac4b6886f24da1a146bb4aed83a201dc03e8aed0b9a3572286c607001a35cc7a9848303f61e2c7da8d7f07564a64644869309461104276850d1ab13ed640f86069ea7207c6b14f2b8fda1fac36e4b73830a2dca6b9c8230c0d24164b38904943735cc6b08d7b120e2df248dca1b1042246a6a6c7af08912dee22084da96f31b742f887bf0fbd2dce90b8d7c924706140c592171abd2206440892309d9286e4108d6292df3d744a1d2bb09d921de47a887692372dfc6ba8d7d120f01f446cc683031607447438f5c8d7723a4276469f837a08f404981f28c0f1e2c34f8b770c0e35b434a86890c861a9c2d186bb0b9a171c6b38aef1ad21a14065855f00ee0eb409e885110a725b448685748d77181c6b686950c861a7c5bb878b1aca01f435d87e90f82204c4a18bf10fbd1aee3c58d650d3e181c6b6800d1ab635bc35d86851acd1aee5bb807d0d2a1aec32188531aa610ec6a2926d031221c48f481d090a71f8c348871f16ee01f431b86890d2a1a9c2d181fb096a1ef40dc928310c6219c434897112ce2554497896f10a6241c40592b50a5e14c43bd82410c0a2bbc32d813d0ad2359a303c78b001a356c34f881d1ade1fa49428b770d3a181c6a9800909aa10ec1248d35077635141cb848721a1181e31a867f0d1a06e4941886712ce24ec30382868d3f236434c87e90f82204c34f8d6d11bf1a243ff88b18f56259234fc8d90fd24a1400688b1088231f433f868d0fd24a1424e8d5b03f6354c8d988790c0e25c449b84450d421a7c6a248b18cfe1a3434c87c110261d3c24e864b14361e2c0de800909b2354c69a83bb072e0a1446f8aef0b8a2dcc5bc8d6901d20d6445688b112e224fc49b891b0d4217fc2c14b798d32162c3af862b05363c0a46fc78b1a6a0e5c1dd8d53037a192c6ad8a1b047a237c04981f3088a3da46a28487078a45da46fc78b1aa634d414283970776286c6b285c10e3e2dcc46f862b0e26162c002876b2426450a46fc6711e5a3c0c46f823296e73cac8a080050c552366325800d0f1635bc40e8d6d0d2a1a2435d86a72532090c63e8aef075a4ac46b2807b0882356c6b7929918fa1a5435d824315de192c34486a70b4607ec6a98c8110f225c493c4827904e2362575c7e3096a48b2457c69b0a2617247da48a5872a0a1485845f78c7e17da004c69b09ae00222f4c5d90bd117ce0658214883b157c2ba400d8f161fbc006821903ee107434a8689115e2bac35d86432546091435385cd103e0eac2f981b5114a12749428d511aee35d424681890d0a2dc631b8f52914b06d40fb8693043a21e44b888e910c613b424687ff1a8e353431b92388be700344578aeb083a1a2495186430d2a207c5bf8b7116f22294946848d0d0a2dcc3d68b7b079114062f985010e994a7e3418d5583161f5a575c8af083a003494f878b0fde4af434a868925461aec12183ab15d6191435392bf0b8e355295fc3ab0b461a24951869503ee1a4c3f792bf09da12346a88d470f82229438f88131a821d3c32689518f0e254443c52bf8d2a1a249518aeb0b4607dc34987ef11d223bc4b8895510f221548df821f01ca4afc94288a5099e34c295fcd75251601ec09e4aeb83ee1a4c3f78af115d2)) (q (ReplayFast.packedGroup 6 0x1e52395c72b0db947ce3f487c10eca204a37fc6ff249147ae48c893c9ad735ac2f54d6d8bd235ae8f289390d413026305857e839730240068447039535a62598d6783fa49ba6a2c5130ba915f63b0875b0be1072e2be88a303952dde237821095df47dc46941cb9a8a35ac3458b771812072c5778d6d0b8a234c49c87ad0c7a484467784f71ace359606592e29ab7135c11a4d459ada072c57785c523d5225627c8681112a17a269ac04f0a1125c694d85ea92d3190435549538aea181e48788728afb359c97292d70d4a1a8c2d181cb15de2ddc9738c090196181c6b589710f5a33bc27b92e310ca24544a985ff0c6e35942e38d690abe34d42be49218e5e1cac284460783962bbc6b392d71812032c34292e50d4a1a8c34a8b770316181c6a2861d124221c410881f503f64ba43f78d5a92432ddc31889688c0f4b5c6048b77031618c40e58aef1ace032c97285a30c0e1c743978d6500f213e497189209a8b181c5bb91f31a894bc626892ef8fea2052976c815102612743a782210b024bae48c887e8147019c0514d458c0e2ddc3ef84430f2e35143ebc18d0fad4ba63ff86790dea1cec3a652e783960912972d2d725a71a2496952e38d0a11bc486821125c3195c2b843d18f920f443ca52df898e0f3a96ec20304754b6e01181a6a5b314c4448c8910bcd4b5e0e5824ea5ab1cfc2ca8566a5a3144c2cd52cd9e561ffa0ebc0490a0d072e6b392d103ae181c2db85a91aca35a43208095259907160e581c4a5a7190c35352d19ada075c30385c10b6235946b492cf812a191c966c72f23594b2e27c85e9258715bc6b7c90f124934d63a887551ade34d4946c4d91295075e961928d1ace17340eb860716ee47cc3218d650c6e1aac3438c09250e35aa964c1c300594b1e119820309b94b1627c905ca587075c95f928ca5831d542c152bf8c861aba95ec6570afd4a369468d6c8307070c0c152b988aa196a95ac7e9102d4a1e342818b250d1af63dc86bca5671a24958c6410d4d4a763788508a5371e7c0e94825904a21628a3c0550dfe0a0a6a9c7e9102531f62af857c91a719fc91f41d798122ddc0eb9147251a35b412085cd18fa359431b81f70c0e10fc4a98d5310c6047c4698c810fd235ba946cc09228e2ddc33f8635247e24ec4b4d1e912a7181c5bb843f12a5075e5bb81d71ada18d44b441d799e2075a4b4cb770c0e47cc4b451ff80a614224b4cc0903ae2ddc4b4923f23fe451e3038b770312451a4b4c63d0cfe25a46b652118c7a25c60c2818912e23e9a0ebcc0916ee35ac318868303164a340eb8d6724221a846b682410b9a31f46b281b509f2074c941c79f0bd1075e9468c0916ee35ac0c586830c62181c6b39283012a359427c85e9124a24a48fc883703ae14b2946cc0916ee35ac0c586830c6201cc6b3928324221a846b682410b9a31f46b281b5250f13e42f48929106e49ea908cb771ad6181c49d91e9087e4842941cc0916ee062c34186310c0e4a0c2f4891f1252479408f887712721a846b6824118fa07dc0da821d0436084407180c102d60edc69a84bd098612dc6a98d6f18f6356a941c4f709f247146b252798ea215f2908cd5323fb06e493d51eb96ee181c8f591f3837210fc6a951eb98122ddc8efc683247e24ec8ecd1e924f547163978554929325243905147888635127c7c6f10a0933c631e89688c0f181c60449718f6a35124b6c045009217d2032c0650c5525ae37a86f70fbe18942a849698d0e1a9a0e2c1c50059259e2b7857d1226242a4afc3e9242114062ed850092bb1a0c8a343498d260d224aac68312bd02ce05991fc929f1a6c8f5494d8bb2477a4a2c68d23b124fe3de929a91ff1a4c47f426b8dd609aa49ac69b19e124c612e895c81b7094c06d48e184ba2382497c2ab23e524b61578f8e91eb08fc5f1421f8d26087a1e5c25b2389095e12b83ca879b095c1e643c784ae0f1a145c25305150bae12a82ea85cf095417342e984aa0ba2177c25505dd13ee27784fa89fb13bc27e44ff89de13fa134c25104d109be128826e8aff1a3c2bf45eb8bb217aa2f3c5d90bcd17b62ec85ec84471a4c111421b8d26086a110c6930441202e348880a8b071a3c2c1457d8d1e15f22c0c68f0b0109b6128826c914323d445048cd91ea233243ac93f10e923e64b588f8921f2554487485592aa215244fc955113d22764b3889c9193259c464483392da20ca486c96d1219231e4b688c68cb725c432d48d792e2235a456c9711159239e473894c9203239c480484d926a213241ec935107921764a7885c904b25a4412484792d2211a35ec9450d79196e497865a906724c432d460f925a183a007c833001d0a363828253051949be0dd821d8d26087291fc6350d431a34350523980460f82201c4030f1e060421183de8c9b1a4c3264d738d1635ca358c6990d611a7e324869e9ed3097c7b444698d3211a22b6c03f0ad9002e12e800aa433096c91f426784ba099a8fdc25d23f5483612f920c8a871c542a151cb8d32472a8eac69723a91dbe12e876e85070964141428184b20a02282c4f10a09142e278850a8f2b177c3ca41838bc2060a13ec25904f909fe12c827e84f7096413d429f84b60a7a150c25b05410be612e82f88d5b1a5435646ab8d2a1aaa354c6950d511a9e34a86a6853b096c14e429b84b60a6a14cc25b0531) (ReplayFast.packedGroup 6 0x18c14f48458e2a0a6a24dc49b01a2211447153fd80d20a629fdc4c31c314fe66d180e715f13c1e77e8f27054a3c1a9fbc70f27dd4fd6031829ca7e71c3c14e53db88161ffa638c0e901ca31c22b2c56527b54ece12f829105264ecc36b802ca573114c95c46338c6638c29f8c6e90f1a1e6a656c4b1095612946564841908203429f7c29d00421b729f6c6690cba4a829f5cbff104230029f4c4c1096a32f29f3c05b27ad4f962598e18a7c71c5414e41198d2e1a6c0568118a7c31a5c34a93df82ae175208cc13f02314f7609180d8a7b701741a993d699f333e467f84bb18d14f6638486970d321cdc3b353d78e0e0a2a9eac6970d321db29e9c05d0e0a0a2a9e8c0b70edd4f3e49b932b8c5a4caa08cc05f023122de1b5876c876302ac19988b70761106638a921881af035c17544178832183420b53cd8c8e192c04f53cb816e0dc417e400b8e7a0c74005531f8e6e1c542c7931e916f22dc175490186f20bf241fc901107d10ce3148813102a1c541be843305414f263c783dea71b010c09f938c9c9716ec72553c78b5216bc7274e4b8b62170472553c58c7a1a2c3d68cee8a8f151c37880490a154f0e2f591dd24c943fe31790fea7831bb437a87de910f05f405a802c834317fc30586a1110e0872044c63f011206840f953bf80921bc42a38508a77b1cf437c831f0e994eee2dd91dea72b1a2c9244f6ba72a0acc15682b71ed54e569ca82b505523dfa9cad3951edd4ee69dc916d224a0c148bf53b9a7720c1c1889108a77344541859162a76f4edc8929019062645fa9dbd3b720220c447f953b7862e0c5488a53b5a76a448c1869016a76b0c3c1858ff0a00745ac8018317220d4ece0bf83e2a76316ec9d7c1b923bd4eb60a1815d0b354eae15482ad2219089e11380b5022d4ea602393a78df209fa6b5c62d1ad54e961b9829aa68718b49a153a3890e25729d0c0cb02794e7e39b939d86061d329cdd123202e0c4c8be5345a68a21ea9ccc68b271d4e5e3a182faa72b0abc87a5393837218d49bb43cb809606ba10bc7150795083e1078653042d4e462c0864f0d414e3e3db86f719dd4e3605680d8a717096c12c82e2a713014402a85f49bbf1b34369876a90a7214c49c4dd39bbe171c6e94b7796ee21ea9c3c87b01961a145bb538199de4e047d3538587ba1e4c3c88814848f080c1234777a1ce1ddc87453839f4e33bc0bf938180a6069a9bfc6630cca11e29bec67504754dee3f786788ab71cec2b341c38c76156207ec1c301f908de37682e281fb03f40e3c1c3047208dc0e3855aa6a7493440c40ff81fe04140165253809a4d4a851cfc1102f205492988168a37080c11b41078a36041c2cd4ffba1463fec1f683e92149428e82b90d707e6428a0e1c1ff038608d20c1c1ff03054de61ee87930f1e1ffa417c62d0cfe21ec08f846f23ca24dc10885e90ad61a8220dc82f0835251606582110cae16fc2ba40c78c5a1a0c2de80cb0d42251449c865710a5003e063800ea6ef062433f9271a4e249b29bac58f0ba94dce02180d8a6e3157c2c0536f85e211ca9b6c7ef08ed081610283dea6d706e40da8c9ca593071c96452798b6e157c2889278a59716dc965536981963f32741c18b0c6207dc7415341a682247a843c3e7210d4d9e0848238a6cb173404a86410ab14d8e32085cd0d5d355634181b91aa94d860fb8b72a66f159c33c530981e24cdc11150ff8d0213e49844ffba0b20f9c8274e8383763a0c93748cb8bd6232c1fd4841a40e21027f3cfe726c243fc8ad83171ff54d86182831306223ff287fc30b061a40227f3cfe7221a3fa418790fe9fcf4d847f3831522014d8618483071fd545de008917685071bf4141535f8026008c0d6535d836a3a0c5b9535b80a649229acc6812597157c96553578d0217aa2a4c5490a6e18aa385c70d0e1618aa9aac67b0bd54d2e2db8894a69306d474148bb8d0215d46b785ea84d309a445d849aa4b74d2c92d83eb26914d4e37c832905054d460dc81d4a69743ac9a590dea69f13e42f4534d81560ccc173534b87ce42b29a4c3f52145496e86b83ef2149249e19088c09197249c4655195a10a17948ca4fc583720f1425a87bd15d6496c20d48b7a42a22da7a7cfc51e9e04c48145347831207529a2c46f04294d0e443932a836301dc0e841ab836200540d55341823e320299fd1d910f94cf6009809aa67718bc96547038f2e1ffa061c21d0e0617aa007c0cb018613ec480800ea3df166c8f753398e5e175a99bd2eb0b054cd60c681d4a667106c998c8cf10c54cbe27a8678a65b03c410d532589864c92995c67b0d414ca627c919ca64f18a411d532581ca0882396c1fd096e087a1e7c203079d1c9e393872d0db94c8e37a93218e6e1b7298fc37f0ed54c7632b8574a6371d4463e531980ee0a1a98bc901111d4c563af87590db94c4e7d38cef03424c4637b8508a61f086c429887aa60f204c40a874f093a4c1c2c14c8183ee3202986c1f704394c2e28e862aa613179c6b78576a60f2474441821ea60b21b408f89131813302410d5303823e087a980c44700194bfe37d8504a5fb18942ac52fb8caa15d297cc1f704254bde2af865aa5eb1efc3ca52f381ce087a973c51118f90446083802c821f08ec087811100590f2e03483caa5cb221c35052e38d621cc296bc7e924231f0440943d787ae)))) (q (q (q (ReplayFast.packedGroup 6 0x2bd61d78af4a96b032c4a985f2a7ff13049ff485790ae24a2a59c55f293952c63e791b2a95f39a42fb8de4a947039c2af94a2a95b039c70254ab8a261724a2454a981e24c1aa4cc6412931528e11092eb2945529e3a38566a94b0e6409c54a38b5615faa50c6bf0ed5015e31c8056a93f190428985c70aa50bde3f7847923a20bdc3a6484f909e04eaa3bc1c528ee2dd2a4ec5bf019a15d2a2acf9702711816349855f01ce16aca2a821b0c0a526e419887aa933171c35354978abe511aa4ac4b109523832132c92d00b60992a49c83d010152461cd83ab19f9523e25884ad1b6152362e4859ea91716a40789458a91316a4078822325d65162a43d4871c2e12c47165487894612ec724548580060a7aa41c25b04ba24bc9dc878a9f0f1b3427986d309ea3e1aa40c05f022d1bfe02a86fea8ff1bdc282547d881251ee0288280a8f31bd49f454778f9e1f248de46c78d8e1b543a6547585320a6c036800292db15044b68508a8e702f4180464f8e7a0bfa2bbc25904ba0caa2b9c5730c9e15da94ec53f2539145e37c8280810f145c0438556a8e3017c04c546f97b613e45e446fb8df6013c924546d8f9a2062309c6130cf151ae2af92eca8d31cf417d411182020442a33c2f508f1519637e8280a8c702dc1c54d458aae35142aa54618dee4d6a2b1c5130ac5517e031809ca8bb16742d085130bad516e072821e8a0318ec280540b8952128c6f74cad995a502c66354598eaa4dc2a2bc0110026045aa2ac55f01ce086c975857ea8a70eac1d2878aa5f7194497d545189aa499aa27c4f30bba18aaa26c0d301aa00b2a25c36706c6206a8c1d17b2306179483e540b8946502aa24c5590aa61bc492454478bb21a0441949db93b2276c0164891938e2714016452b912214aa28dc4cd0a3546ee26691baa88b1fa426c8814a88717249685441894a127c61b543d8392134c11c534f8d024d3aa05c49f094a32ea9f7c25b27dd4fde12d93f68be71a142f9534783724d1a9a5c62f269544d63309134912b18bc44a496b8dda25aa9f4c73d28794f1e0b1940aa77712ac9f453a58b624f1a6b5c67b1ad54be633f92f8a1f71a6487d4d5b8e2a4e92219c06d08650f3e0e48d5a84d713241e7425184a209aa498c31d126123861b988e09adb18b433d8d6c9def18e477b4d738c7635ca9dac7ef24954b561e98fbc8b2347d438985910ed5456633c913581724b524b3c55f12cd44562de8577222a4caa87ec203046543ee2ee84f30c961f043154fc381221cc27bdc6390d0e33ba7aacf551ef60abc15a90fc9f0f1da42d042d185a209fa7b5c75114693d567e19159054e44d2497cf6b1eaa24bc87d82b11f0d4d0e27884f30c92155a801d3b5200511ae235867881871a0c06152f38f9a4d0a8a1c4bb25e5214e33e85a70abe214c9955115921e24f27aacf6b1f4244541539142950f1b742788a87104620747aa8a85278a252c2228a7d093a268c4e7944113e6135c52981b9139e4eec53a5441831607dc5b9882f14e950de16988c29eab2a1c40e88231eaa1b729bbc64b0bba13cc3e29343838218aa8ebc48703f6084a82ec8d323ae49b27aac5dd09e6008454286990f821fa482e864b0c5610cc0f08f54a2834d0c10e40c3832207dc0614f5589e24f1453e8a3b1eaa06444e74f5589e24f1400c802b035e1a642ee87c109e6192c315801920a2111c0f18a0905023d54153904ea0bb13c49e28a7d129612743f48a3b1346063482e8a5318f60024531914113e54176316849d0372273c9bb8e8314c613444f94a878dba13c4543905d14922a0440f8aa10d321f044a593c5153650dc27893c515361774279864b0c5608b40e089ff14b6277ca1cc48d287150de54089af286e510453484d104915106318818d03aa2194237891b13bd50de0da81b9286e27faa1fc4f1278950f618e874ca0bb2a044ef84f1278a2a6c00c84f5005613cc40f8aa10fd2252c2229211135e092412781a90316134426c822f14d228cc6ef859b09060e6c0b2907c950f1b7427880190bba00ac27980211502207c55086990f824f144a58a9b287a11144d789df03522a340c5905920ba120c27c8a69150e10ec2688647039a18aaa1ec4f1278a2a045248a9b003200ac4ef81af032250ee2469058a873064434183c8a86f135c52d542794ea13e453e45638202158c2cd52cb8d0a18dc0c592ca9def1a1c2fa4463899e4bba230c4630cb21182395c7250e5525563188954920319142344743816e1d0c4804ef39dee509c78b83111de5509e18394269def3c9c77b830b1e2139fe73f8f26a86b013ca19c6f7249150c649c932aa85f0c3474f541f8022004c09042f985f20bec009941e924f02c4493542d84be097423d542b8f2a1b72496c253125950a60318098a84f0c1477e5425802e037aa11c821152d508602693a6a83f1b0413f48c38de6013413f483582f21e3412b88c3106a1e6aa0ec14d06d20472174c73505d1506e21394198e1e0a6aa0bc78d07993a46a0b8e991d3e0c447485417a82e3bdc18a8efca82f0c4c18b8f26a82b07f45b948e3808e09fa166c2cd11c5504e0409411907a2232a07c731281b1b243a6540b85be0f0273fce7f05623bf2a04c715053d501e2a6809ca80b079c12454038e1e0a7aa00c06300be0e1a9f2d3e519a54ffe25d8de681af035c13748e38e1e) (ReplayFast.packedGroup 6 0x8e2173c31d077508e61a7941b0e1e0a6c2158239078611cc21d8c9f1b0612b46dd425787863fec1a7870f02f20cb41b1835b06ce11cc3ec87dd081e206418c8dc104ae42ac40490a684af0c641e3882d11520ba412b880921d1095e1e3882d1152095c18588e505ce40ba174d0c721c243b418582e886330c644ad90e0878f0f341e3878d08223bac776806c92b7113422d90c484af433476a8ed327e201b44ad841102ee095a41ad5051bc11ace2b287d50f3a42d417c909d07da05e43ec90bf0dd21e343cd895b02ee0f34225844d08a242dc49890ae85f30be4359905085f31bcc17c883520ae10841ff952d05010be6900870f12be0f0c17c8eb71d6a414c22887d90fba419403683eb0876109c239905520b5257e82c86b385f220d218cc44d08a2431a17cc1790de61f643ee8ed91dae0f949f68edf21ae42fc3c686b30f36256c0bb83cd0896113422890b7215e0d7418c82f88d671acc373895f2171435e387806d219f197c33787fe9dbf42d476f90c38e1e01b276bc6f31dad3b66379843b1dad20d637987d90fba3b6490088350876109c21090df2186436486b8473089e0fdc82ac4e71b753b6685983ff1daf0c9413e48358de61c3c14f801105024fb41ff8edb00d91e763ea856520aa42c441a870f1db23b5c3ec87dd21aa01b420884210876433c91b83f102f21e3486982570dce17943ce4835a1621c3c76c8ed720aa1f542b290a10fb21f7486a86e907f201b42088421106a433a036c005053e01b4315495f80aa48dc90483ff06460c6485a90b31fb6257c857456585ba0b2c858426d8aca09b2844d2c709c541c600d8013013941ae86882a5216941a68349197212a0fd41f39088a0d341a4835912907e24462835c3e907ee4472834d06920d60fac8385095a32e42141f79094a32f0fe41f983ed232d556600d80130131065e01f819683e307c42a780a084af1e3412b5411806a5044040555781ea2134455555589620d229b1c24126c5554e078955183760882958c5cd2561553e1219262981319f42de923e9223052c0ff823291fb24449a746079226047c0fb8c0889ff1a1402b8f7b030a13dc303820e820706fc11e81030465065e0cb88fd09fd553620f83da832705e40c94d45aa9235142eb554b8a2a155aaa4c6470c86175aaa3c3ad07562be2aa2c01d0046046aaa1c3db1ed206040f955418cf619f433f8c54aa7f001414f870f0aad5046a088250907f134410192ef239618a43a1823a89f720fc27d553d808e54ee3798280a8f70a14685492d8f1e0f72111c1fd037612cc111440d881a51ea47cc0590062049404048938dc624b427d88f911254c9e009811aa2b34564993452f8c06182c297546385f6518c17f52738c7e49ca3a2c74505fd54e60849216aa6f0a141ac55358e7a1ce423c40d1806e0834068546588165192a99c05d06720a2a856d0ad209e1794854530b80064c2aa98c74505f520960c48348832b20940ca52918abe16ac074858124d749ac948546fa8de2f420bec17d034d4c3e2af85ab01ce1a1406581f7261d54be3fa8812aa5b005400883df0d960a7a14cc42705310b9e05582e6aa57119c3b7429986f60afc14c45c1824617042e18e32aa531a2c3d691aea74707ec9d147478e8e0bf2a93c18b26b9549640e8e46aa4720746fd552188822942a81c7290e463f02a2cd4590976128c72154599c2612c4713540b8b525162656d40b195944d633a913492d7191c4b553558c5a4d52a39c62d2a050f5e3e483d6a69f18bc9a753c38e8e51ca9d9c68327854d662d79358a6271a2c989495f861e257a0bfc17f27654b6631792d8a50f18c494349718c6225c2a8fc7c32a3b1c8c3ef46098c12202aa8dc72f0aad5466411881d1651545e25484b11c15545623b847b06ea138aa64c0e729921602329c0f10ca5544e28b832a9a4b01e469255118bc2177c1ef550781e2541aa87c81d1b994e462d880f10eaa4e44110550d99f603c468e550b8b8a4c62143c07d050d4af6489811f01ce088410f860b2579542637c82710e99529607294a48ac717242b15507895a0882a82c5b11bb54cbe2ee932e8b8317042e28b1e91fb217447e55038cf6179aa80c38307120a5c3ae86dca9ff01ec29751eb8dee3caa329c813102a1d3c24e9391043e194c32b86a123d61602604c55f01ce30229c8c87f023e246449b9390a9fb122470b40ff876e03fc0b354fb8a3218aaa7cc1f724dd53de1da81caa9eb371c2438e12a9e7121c6ca54f18912072a45cc7511889131e26388b8a9df062c2f554ed83163722a75c0170052069aa74d1b101bd539e24494bc8ad315a4a2354e58b8216ec71754e380a206ba9b7c4cf26dd538630a859aa9bf12a42588c36a9bb0ed41788382a9870ed4a6154db84be096c21a540b8962502aa6cc1f703124d72a6bc7a707ad535615593e6a9a730bc0c68c62a9a3097c12e8472a99f123ca5e452d8a22169429654cd80d20a7a93ac1bb097a49d2a65c04b0351532648e88830435531e25b8da886af1d541ab52c18a224b02a62c05f0059530e178832a929b032c27c894ca9830d3417754bf806609b2a5ec685019e0852a2ad455043d52ee3e684d51029450e0fe9142a973032410a54b7a362159a973c5a525cd2a961d7839b1549181e2af86070ae14c0e98188e8a60b039c2af93050429)) (q (ReplayFast.packedGroup 6 0x4b4c3448695093a17fc30086370c62124c5108a1f1aea35f49588d730e5e171c2ed87ad1aee2bc46bc87df29461f0c3df8c890dba08a4915449389b24b5c267875b1aba46e446a84931ad227944f38c7f190a3b642804d5da5ae1d6c50c8a171abe35742be85009037072c223843f088612747cd92431a9e355c5be81b924c249ac6bf84d9099e321c6b081fd282a4d7443e8601103549ae40f81caa4c306140c692ad1af5490e41181caa44f06140c692ad1af93e6e4118ae0909b12341d7866a81e70d1402e8f9b01e6213444c521d8a7e34f28ecc6f11a69465e1b393e2a2e318ac2169484878f109c422403f807e0f1a212c03f08492b9e028840904f5223e03081e301311e6e16392268e4305e4a0b46b98dd2149c15a8ae71116223c92088e70f361ae439042d1808e0b42894c0492621447631287dea233446484f831721894466187830d214943b620582cf092d437e181840924794326864830f21cd437618490c4a1b70c0c06e49618bca00fc0bc878d07e225824b9c2db0141196694a84ec8c1b128c0fe8ed0843f25cc43d84c3264a087c3a9860d0cb2202a27ec6eb09fa4c5c12850b3a1664d3a1e7c3cf0cee002286bc10928793a0e2548e8286931a0c0c584a309060d22866d2c90c55431e3379210922f245448b91e524064a4c2f548b391662472147c4cd051d42fe3f583d08727123c1c984eca177062c2f450b9a55a4f1485bc053262142ce48f891325cd42ae24e90a78f824bba84ec2030cf1417e3ef872b0891416e34194eea0ab1a2495148bb8cae22ea829c18b0c624eca817c4cd25b93f76021809b1fb7006c06c4f978d06062c1084f93a54a083a7b0c68b0cf134c63d68d309e97047c9864eed8486228a775c1bd047a43f210fc0e5043d3b8e3da9272843f130c10f4911837a08f4100891101093b8632f862a9dbf1a243534edd9286085276bced71f2e529276dc1f7019616ac9824ed98afa4b5a76bc4ad28b53b56276843119e53b460c6935c9d6f1bc43ef4eb58c8e2dd263ad1d910e131b632385588dfb163c3b644b78dfa12dc25c8c748dfb31b42618d16881b1bf42064d83880a3da269fc2030fea134423c40db91ba48747cd86b701b50b7e31086150c4e186c38582df0a761cc269ec2dd0e6134ee8b6914d068a411a2bfc55f24d615fa69cd1710a4e3e4a69bc0351e9534ce2da932a9a6320a40f380569a5f544433c4395872a54da1acc3970eaa0d62651cfe70656072a63bcca309f2329a601c5df07c12dbe1d68b209673514c0e583a1074e2b7259bc0b902352c967ee81251ec12c6634c92f280cb06fc0324b11a96e19e257dc29f03c6000a573c6e9297d07060e081bd09b52b865708b6f2602300a570cd3d1806072c4518ae1048231dc57d8ae71a5e2c4421d8d309623072c4518ae1048231dc3218afb15ce34bc0fb84a90c9a3a0c43e8d3b23d233c434387b50b9a3e9c69b8185161318dc9a84ae7831212341e48ae71a612bee3428d3895cf12340c488252aaa128c69f8c7b1a652b8696988a3039e091445186a315ce072c34a83bd1a7203741d780cb103e3a5c69f894b0fd208a4974487790ee183a569cc7b2a624e5c40944e989d24382564c63103ee06449ae4ac38e121cdc5434aad85a6237a4afc02d249e519a4adc5b909f24b62437c68315911fe611e886e8cc7192c3e081bd0d3608fc931865f0cc619943159211245e08ca174c23f05d11e9636e87f907a71e941e992f491fb08bca0e41ef83de078431548e583d2011416d814928e1231e02281ae8f431e8459248358a224c2240dd2032371206610188348f431e8440d881f1672228c122844510322c2241ac4cd23a1206e40d881f1671206e6a18b110f82190c4a58d5325325114969849d09a21d3c5568afb0b462c645618483073613b447588ef118e4a3c49187970f5e2c240c491b4903320642208b1090332c942238ae107562b0c246894b093a13b4474811f237e2b4c94c87a190462cda3cec8cf082d1e269268d528d67062493846af8c861f043ef466b910249ba2b2c18d11f9142e0e48437846a49f411d442f890653c21e3c6e7078d0c66a81881a85cf1bc428542398aca1f543ce823905cd0be629f850485d3191435742e785ce0ba485986ed05f2427401e8ecf1da21f643ee90bf07f21ba418c87310d921b2c385842303020f8c22590b5085e42e42f287a12482222c9ce826e885f1ba41fc803d085e09bc4458173248212643d0820d0bc650d47ed43198fb242fc37483f90dda00f47678ed10a3e0c6485a83c7217214d40c0842f04de222c0b992410f361e843c485e307c650d422584371fb510be18593e9215d0f1e2f2842524861e8218cc7d9217e1f747678ed10876108c5ba85490a6a42ec35790b90bf2179441a42e986320ba438786690cd63b74210842f0536500c1ad801d27da11e41ed43198e1e17842ef866f0ce23b6c210842f05360f8c1ad847885d31f7438782570c5601b40378421053a0d9c37690dd0e6214dc3bc90da85cf3adc75a905720a2108417342398aca1f543ce82391d6e3ad4828870f04ae1bb43ee87310c5614dc037905f053a0d9c3bc906285cf1c3c3ee806c847315943ea879d05f208e435942578c3210ac03642398e1e0f0c7fd825705360a74a0d842b00de08e47718ee124c108e6a0d82e70632) (ReplayFast.packedGroup 6 0x1a5454a844b26ee1a244f287e914bf207c52f464d83462a5452a8fbf0c9a1a54225868913ca1fa440f8a908c9b07f4225881f0abe1a3c326887b0d2a1a244f287e10fd2511c54b4a95904620d454a89af103e27d44d84a958da61b5c36d86cd0d8a4a645434a559046112c4ff86950d1227943f48a01903e28024dac1bd21f520d636b86db0d8a1b4c3668835150e073c52189b514aa207c4fa8ad913c5295640f8a9d13eb1f0452a90c8936b1a740d981b921921f0440f8a94906b207c22588351f7e1a5434489e50fd22a5c1a489e290371b1454345a78b4e206a41ac1a3103e13c450087e9278a1a644fd844b136a279448d868908de27fc4fa893910692a5e27893c515392a2e2788a8a952b2a8452f81c913ed2a4e3a8906295174f1454d4a7989e20064015802700424f144ed4a55929608b44514a4389e200640158ef7137a3dea4fbc7c521911ed63f7913a8bf318f43da85f88347068c53c86d30dae1b6c36686c5150e207c34a8a970c86228c3f487c112961a24a2789d7045a27924ebcc7b25e226ea0d1ca790346207c54b41a3a3522a5432281a3047e11a20d1c4f30bba46a454a8645163229544eb8a7909e227dc8db8a931dee06140d18a43091a0f243428a8aa36f29e427985dd23522a543228b1914aa275c4fb9439088a290a8d4ca7909e2275c8d48a5510422a5c87d93c5088a06f45498a43287227da8d4c64b14f217742798b19284544ee34d8203265d432634a8643289d42fe16c953ca0bb07dc4178c809fc71f1434d81c9289d3efe36b8f9b8db61b1436986cd150d3d0e0fb938726193b6e33786690c5535f632e865f0e1535e639e93ca9aef36c42508e2c9aeb390c3aa8da89ac719fc82e4d61819e032459a4d5f82b603726aec3652431356616a94649aaf121c9168191252d35468648fe28cb71a3c2af865b1215353e317929b269d352e20491a9065535260938f429a8f51943ef4947835e00449934571921e15c2129c2530e0e251a6a0cf71055643da33ac2330cea22ba644c91925cd321e3d687fe8f531ea485f4c85837246da641c1bd047a46ea63fc36d077915fe07383af261e182c2bf490b921615d263cc1bd046a08cc08484dc98eb06f48dd4c0f80963efc0d44c0d831a4aaa605c4ad1431301e39b94a112c90a0e9c4828296ff1a1406581f7268a19325bec22f02392d46923930a8a5718bc27c85a50a2214aa42bc18b00f24d3c42b93a0942f07dc0728a16867b07dc97c833d04392bae2a685d6904f1ef43f18aeb104e202a49fc1b9127d2bc646791b895d312ec4124ae18cfe07dc9728b5095b331d448d4a1fa91216a43059306942f0e740659454937b1ed40d349bb804200ac0e6944e920312f4aa9443189da10c48df457da27a40fc1a2915a87331a6442290c728e9003650b8399143e072c0068ae1001a192c220844525ae1f043c589011dda07b424b89bb137a0f0456c87df125e15f44224ad9a5ae1f0456c4a1f8732285c50f81cb001a2b864118c0c9443007c00b8098943f4b5c4a587c10d321e2c32192d3039628842e68a1f07820eac3ec87ab0f5e09f42248429084e24bc29c862b1e5a3bd41548f0294434b5c3e08a2115b31f6450f4a2191464b4c7a6894b0c861f043ef87ab0f5e09f422484d5084e0eec4974a1f8c8649fa50bc1cb103e285a50cc1f70c62549a50bc399001a303a50ac1e924a2155a509cf69227528460dc92a8941f07ac0ef862a93cf0a6c42287cb1aa52796013802b04124cba46dcaeb03f6121c46d887510dd225603e818b1129256e03d895a932b16f498c495b8d02256a433c07710cd256698184ec92a707ec2438866873310fc1cc44938d0a3b6a1ccc447073249ac249894b1ab1124e22183990926072c935895312b230146038c0f093e11fc1e293852325256622183990926072c9358953129635446b1848d093e0f148c98f6916fe06248454953a14e303c6ac8b7f1aa212340c4868925a6168c4ac85c7256235dc6bc8af10d0a157c0658953041d25664518189091a35d431b934710c6219408f846f237e083c644824125151d6e03c85648d7747f4743891a89270e644a592808733072c22383990926256440f8b7e8927072c4118b7c8733072c40f8493088610fc3ad81cb065a127435d88a312b2138c9138241181e2bc4246839909da23ac2378c83041d256656c8cea91e7256447984ec8d771d6c0e588231afe072c1cd8d57037249840e5849d13ca47a490189e7132a303408f848d0d75279e6ab81b9039635848dc860103a927966ab81b90396127443e88ed132a35844cbc47f09d926569448c87261a303241ac5a711a5206e33e86a08eb7072c24e8d41037249ac6a8875b1046353a3add2d70e9e1f045078a110d12228c969864307361d6c6a587590ebe17c43ef885b0e551d6e2d1875b15d24ac41208d47180a31e40fb88348eb735249488c048c1b0e643ab92908927110c21f84470396206c34e8ae1103e18343ad8493132a265c50f8b7e8eb728445078a1f1aa1183650a8d591426287a249c1cb093a124c3ad84d925ae133c4f2860d1432285c2be8cea8c1b07f4306935d030a06249568c0a93cb27944f38a1f9db233aa3adc1b90396127491381d510c6219408f88d708de1d6c6b1847f181e4a5c916475b893a1334644930d181d124e0dc88a30c86))) (q (q (ReplayFast.packedGroup 6 0x3b4a47ec0430bba178405694c4901b174c5968f1c8c27176c2f081e583ca06a22e8c5db0bc2532a2c6c6110c2510f635f86c10ed1089e2e8822f029a0da412283bf146a089c21e84e2844f08bc1b488fd0b1a053412586a30c3a09143228629077a20343e587c7044e007c01091bc946b08bc0a683690ba2497451a84e32a5e136a51ac22f06d20534122843d077d28ce31792568ba308bc0a685d1049528be51785bf0b762cba517cb2b0b8a393a50bc5bf142d164e34b861b0b2619e22e8c22f029a1742516c5d1049528ae31780c294531cdc3b4480d901a16243534a2595f2208c3448afc88db1cd41a3846c94471f143e084e288db4f9c91182ea88d711b42354419858a10624f4c3af07362bf21eec443087e0f724c0c50525fe3ada449d31525ad179e51689811f7e025c34b84f10d121fa499781f50f824b5c969864313ea4f144a590c90e9e168c2e585c713d228bc24e81b314561a04317821d09f221ec43f91e5251e179c3cb889312452606514881f1469088e1d382229127224c514839d1315224e1cd83af1301095e3148256806b00d444949b184b226c24b0c6e712c114ae340852a904f12d441349958cfa265227ec04109f9287631890ba941b1f345694a0587de4fc2274c4eb09d10f1e1be83c68e430fc43904a0180e634da4fbc63120b507c617081f0884b1b9c21249f38596506a3fbc3772a551f263fb87c893df3e1c04b49e38cda44d24e5c0471ab126fe1919436937b0ca4a1049b5817a529a3a3c0bd0e8d003e277800e93634e2ca41499f8cfa44524c7c62f26b118fe31f9312912f1a0499d47c98f92535a263c7cf098d20d625893fe8c9b19fc3264803891e52e2044c1bd011203f23facb9f031630ba1ebc7f707ad106603191968387013ca1a81c326210dfe1bf84188f6b0de49e847718ee242f419a90ae8ee30cec19790ca8eaf2fd41428c1e8d5b3f547e883111f9d174634486ad1dbe19141224223819204e210dc62925e1068e27884f30aa2052c2ab41218d161ed204bc097044604844f789f31bbe2802090c1210eae068c6ef8a8483473efc34481211f7e190c0d186a7287e29f410d954f0b9a268c4e78a71259629d210dc1211f7e190c35385a3287e29f43ab8695012e068c4c580e70ba218340fa937714a606ec53a855f0d1e086c43d887f288e246440193708eaf04841118a6282433efc11181a30242207c3ab8a6f0d2a4ddc4cf89f70366290c4e58a65267e541ca288a248eaf207c7df869502424ddc04b81a31bbe183454889b125a6173452188348c1b091445145d18d2a13d42ee868926f504861118121149e377c52f41219f7e025c09085d10446207c53745d18c861a543e08897137504860908a9d1f7e146c40f8a970d124a8ca1c8a4c8a37207c4f141219f7e088c0908a25137e13c49e28689145e4a8ca1c8a228243008436682a1004e025c09084a91f7e190c34a822303461b4c078851b09b60c0481c903d050a0d1c502904d088e1dc43e089ba8a37068c07886d30d9a146c3fa80210d9a009c04b812103461b4c3b884e30eae278a28dc1a301e212a401086cd004e025c0908fbf034613c400c86d300564f1434492a3035e377c3b884e30eae409c54b81911499025e52a82230346006401386c50d363dac28d89bd14d2263c54989af136a4ddc5508a5b0956277c54680d90b56032c3068a33099a206480e8a1d0ba2025c2228a0d04fe29241318fec952729547b589bd039e093c4ef81cf131e006401580271516178c0c581a9151a03649b449bd8a36088c4fa881f14de1a243da451b9ed6418c1118a63137a31d44d1898b03460064369802b004e1b3401089cf148629f40d4818b0a36046c26690a7150a1d9c54949bd9316068c2d9822314c600640158027047e268c52181a9139e29f40c580d914ea032c4de8fd8a0c729545404f6b9ed640864518fbe9ed709047df4c75837a009c0108c749def191c2ab4ddf8da61b343e092d708c61daa63acc75023643f228dc1a30a3640849448ddf01d23dac8314b198e3e4aba54ec7c108c52a6e0f782488feb1fd43b59210952b06d40fb932c937b1a8c3da47578eae12fc82645f58d1613c400c802b0bea26f46774a89a2d645841889106934f08f40de89a694f3039c4ac4a558d3a3efa4d3c4d926cd267611e90d69337157c34294b4912f1a6434487e92532279233dc0790cf6191c538467b89e213cc03980792a3629c22c1c0e70fc616cc2c14097812e1cbc9a1464da5ca4c32111c2231f7d181630289df0d062a2a302c67f0cf629e2111c64d034618141118eed1315088e111929913e5088e34a937714a6112c10c80e704461a2496989e50b461f843f485831509181632681a30c0a225a4bac7bd1015225e4f98a750896290c53e85d91346273c0c5868303f6190c7f1802b0dae0f8c00c81a90d1e009c2af8609131603642d580cb24ca3f4c43692b92969182612088a28c0b19340d184f10c124f1434492d30b46268c53e860513164ac44e792cb14e1181627893c514fa1a040da855f03fa1814a6487e10fc61d3c9088a84906b278c54e92cb151118160da86048c13193453a4583910625d443f89190ea212ec30485828c9b13c441a8a9514aa07f47df864d153626749e289f7134e10ec0d9899b112e11fc43d846f10de264a54dc64d1f7e) (ReplayFast.packedGroup 6 0xf49298ef0808b00f477880451cee06b602382d50a2d011606085df0bc20f847898f15008200f477881ad1e02011415f828d00a2544c573428d807a3bc415f80411e1e3c5418a80c11d7a08346028bf52a260adc00894031e3d011601e8ef1057e01120d6c03100823c3c0988f150bbe17841f08f13007a3bc42ed828d07d2011475e8051088e06b2146c0411e1e0aac01e8ef10bb60a3437f8f1f0e0a010478782ab00b63c6c293808110723b4c46e8a4c851b00f477885db0de60a3416b87d928fa3c6c6848a851e450a3601e8ef104db176c37f419b80823c3c155805b007a3bc42ed828d113220f4040851f0a4e217c78d404b87be107c23c4041807a3bc41928040808b00f477883e907d63af42068f22808300f47788041247600f41678ef0808300f47788f2300820b3c01e8ae71de1010601e8ef11d7a0b3c9048f1b00823c7c4618aad1d260ffc78a8f13041a2582020cebd007a3bc416792091e3617940208e770c36184438e85270aae01144de8e92808b176c6b88e4d019e3132020c03d1de2010437c82d0808300f41928ef0807b00f40228ebc807b3b4c0cd8eab007a010478f804b04da0b6c0af84191e020aa4382805d1a6e221446e86e10515106602580411e3e1064548426d809607b40cd8eab007a010478f8a9304c23c3c19582b30086054c69b888511ba09b478082c9285109b638295328337010478f85d100960984549819b00823c7c16d83bf06da2a420cdc149027e0caa041c049286501060258a930606176c17085471e3601043758083008a3af43ec8f230bca1e841fc826f111a1b7c418856d084a147c0509071039e066c06593731d25011602580450c25020e0418ed304c22a4c025815f0655020e527804b809609b4406404b84da020c78e8e770fa23aac09680590c3619b42cd87831e1e1dd416e804b006634dc56f8ae3111a16b4a49426d81063c7473b87d11d5604b402c803304da147c4bf94131a6d25fe3ba86110c36020c13685530de22a4c3c18f0f076a0b7473b85db054e3c04387829d00224922136ca930f063c3c0418f1d1cee1f44755812d00b21dd4181826d1e361494a0882a71e020b9e376879a84db1dd43c18f0f0fb23c8c37487d11d5639dc01985db0de20b9c3cd8d3d00a63c043848ebd054e3c841fc826c8fa31e0c7878afd1cee1dd43c18f0f069e3c0415380331a6e221446e8c1f0fa1020e3c18f0f0eea0b7473b8033010605441a78f01054e34dc44288dd183e0efa041ce771d5601643ba87831e1e0b74025803312fe0efc4068ed31a6e223441e80830a3e175a041c0330ce219b430d861f0106073c12685d504760dac2d0497f8f06296c787480d9cee1e0c787877505ba2cac1df47759cee3c7c5698f1f0eea3c744068a908eeb1dd473b87831e1e2a4c0998c74901b3c7c3ba81231cee00cc15a8d37111a20f4025880d1d5601640418ed3039e093a406cf1f0eea048c02593748eeb39dc01982b51a6e223441e87831e1e012c3ba8f1d0ee63c84406808100b2016c7558f0105861c546ae480d8a3e296c2eb47758a52020402c805b1d563c04161837f0eea3c823c1c80d1e3a1e0c3be8f208f07203478e897f0f063c7a4bfce77101a3c7409b8033056234dc446883d0bb61c2453a825b002e3c0402d80810a3e14941738f1a901b39dc01982b11a6e222c920880d15a625fc5028f1e92ff39dc4068ad31e3e147c6ef8f20901b39dc01982b11a6e223441e8a551d56203474981310102016c780931f14d1203673b82b1006634dc446883d14aa3aac025814526ea29a2025ce7712fe012c78f85d18f023c3a025cf0f146a2a4c1308eb70ba23c8440685cd065600cc1588d37110a23742e88f211ab23c04446883d14aa3aac034825b146a17742f080ad005a012c7b58ebc901b377c78745d1856200cc69b888d107a29547558a350dbe163c7c38f0100b6020404181230262073c74985d11d7a3f644064f6b80660ac469b888d0dbe3dac7ecc53f1e3610943ec8f229ed70ac40198d37111a20f452a8f6a9f0f0b2c1bf4eb78a3e3ada7b5ceab0ba6163c5344eb79e1e00cc1588d37111649046ef8f21140b1c2453a825f0fb23c4c5028f229bbf00cc1588d37110a23746ac8f0105961c3c5b14d598676535251ac65f0c221a9a4bfce77152625fc15182dd07660b0c78f8f0100b600cc69b888d107a2a4c337861d0cbe184435387731e420c9c7498ad311f202047558a35102a1bf2569c5db0a3e149ca3f8f1a92ff39dc569897e9a6f2a4c18191ab0dd21b9479187d91e3d307e196836d06ca3c849f38f0092ff0efc5498b2b12fe307c63ac3271d25307e337861d146a049478c88151d560db479088091a46139c78a497f8cde177456e897f103e2b9476c92110d5e2cbe3848a7496572a4c337861d056a0a9c78f8f01069e512c1b383631d563c8478c8809064e3c5474984e7024a2ca2569c65f0c222b4a57ec14d1da500d6293803495272a4c3cb90ce95a71aac0b286a695273c8c37a87d91e3e2594548c7731e412a360f68ed2950b179475e4a4daa660a2c5268eaa94eb177c2ee86ed264129a63bd8f2094cb0cac0064a5f8e6e1daa52dc1651da5295602c812b0101293e0a98ed2949b08bc19684da83cb176c2f0804503c9141e2ed8506946b04940988eab1da6089c78746138c26)) (q (ReplayFast.packedGroup 6 0x2f32482c9051c023bb44cb8bcc920b31548df887d120a47a434492d31dda4ac42d185cb179a393472c863716324d1c69384431ba9213642681230432208c3068e5c96cf208c72e484d98aa07dc2548445109a37524cbd26728a231ec24e8dab1c4233cc08f88e9073610ec4cb8dd4909f039c95e884e94ab29545b34e75936a11aa58cc63700fa2c62739c9b50cf139c661b8dff1c0e380c9658e0a966f191411f81bd03e5164e03c8f89027901ae035861b0cf2164c59b47938052005c0f381a68f171a6c1ef83db2a221e4c84e432b9fce0cac3c54e4f809a54ea70dc25f04b241a26efcc23172637146e58dc31b9234260c58a9290b353b45c9483990b220e45a14a89a0d2292e51c8a471042292a182ca891a120c2c1824d099a12448a6b8c0110036037a1a0d16f068240ea6aed16320220c3c8bf4d59a2f64034187915e9a6f0c2418a916c85830b0438794cc9a132a241839112860b45ac182917c99f333dc67c830b0622430267cd0a1060e427a67bd0a5218a0c14868459989e613d42cc80969947306c5f680f118b9327e6b48c81176931d630a911c96db34a46398bff14322db2519c68114651e9e34587eb0f4e1ffa60fc8430046004c34593810bf618ec9884c05804a5092601c68f292d2dae5b58f271d320c3c7884b6b96d63c5c18a8e9496d70c241838e9e86730ce489b4b698bb63d82595c017005206ba00ec01d002206ba57ec5b709f215ca141d147050517ee34585fa95cf06440c48bda85070a0c6774ae38e6e474a56fc7eb24721d12569c04704f52a4e27c85b51ad92a46421817d266d2a36178800c950b06d431a864c94eb18b45704a6995b633dc6358bf5142e3412414c829035d296e3658e84896f12dc67c4a5596d213e45b546bd8dc61af2527c649235929362e4876a928f55144a34a358316476c93d4a2983761932511c191018d2586065887511624b842f947479286200a17dc2fd0e8e0bec10386788eef1ddc86848dd8c3a4562283cf7b23fe015a281c48d032221bc8ee934e808318ac020850288db1b9415a91aa8083154c0a6862b02a205242ed86ff0a0e005c0208e711d9a002c024803d069e2cbc0548ecf1dd20a9c23640418bb61bfc766830d00160102283c5db2892141a399c30d061e3bea2a9c14d02a218ac2a98ee68d531afca0645538c56140c0a8865f0292154c0a686a91ce23b94292856b1c5e208c72745038286053474642658f461e52018c03104c908861b482210e12163c52f42218e120da452f88dd0de21c2416e873106d21ccc2f3822701c6127434b810b14462584514880f0eb24c5495f85df0a6a06cc3ec84290f2a136c0c087a50222140c5028823191e369460a8da11b0a08840fb8a31832220ba502cda7193236246d78d912872306a4b0ca27257e25824bfc25d0fee50aa4b0c823146120ae31e862a902320ac51840b58e121cdc3b48811101e4f6437889610462019ca2b80b5272a19e24b0c5350c5618f4a3f48dd91ba165c39981490e1223ec3768d3c9057208c513406780ce20aa399c2dd0e6523ee323855291bb1c241b48a5e8fe7025c3b590a30ecd116e7d48f8d08b63e923f8c7f10fe62ccc9a948c390da180c7a548678312219a446c441161d10e621c8f8090bb0ad48524859832206245de484380264b6a3d8c2e501820c34a7b8ca28207040c7da46ef8c7a1bbc3d887de9077079c8344839831a311a377c6f10dde33ba418c7971195203637c85468fa304947c04783895a128464f477587360ebc579443988724532370c08503e51b7e0c68b4c8a3b162c28e46138312421422d907a846b06f411f82348ba34ac412245ad868a0d348a7454786563f9c00642378df208da272d3470c023212226cf99055e45fa21cc2b521ed10960e48109047510662f08c0287c30f8477f8eef0a820abc73943e185520ad478585411ce90f362ef85e108ce107c1f142f98de20be20ebc54103ad0cde337865f27b50a869d48e7c851b1f643ff427984ba177c2ee873d066d09de18f800c8093176c30d8611286651fc024855883371c242218b628327096419586c682ef1c541be82a081a3177c2ee932280ff08bc124404b8f023cea022c279001900f601e8ef1008a102475e804b008a3c5401e8ef10ce219bc2ed8329137a50d478d83ff08160b5416b8f1308f63c8c73b8f1f083225842f28527085e386a025c0411e1e3c547498315008a00f4778804b002209e402382770f16072c73b82b70556139478f8f011e32109ca01404b8bb6178402581a91e2a3a4c75e820d008a00f477885db07fe102c7898f2312c21bfc78d404b80823c3c78a8e93062a01141f2803d1de219c4337861f0c22073c0258ebd006e08341ff840b08723c4c23d8f2302f2064c3c6885910ba05dc421883b079a23ec2268eab1e322a3473b81f3026208bc06884db000e0dec03f82ab1e01012e01e8ef1081201162f085df0cde19c4022804b08f5011614685e1007a3bc42ed94e31d263c542ef85e107c23c4c0228f19089a3af410683e9184101162ef85e107c23c4c78a80411e1e00f4778804508220a347498315084e3c040cd804700a239dc75e82ab041a0fa4602827317e9066e74980411e1e00f47788517084a0b5478f8e77026200c40cd4045808a0a34749442585ae54ea20cc5db0c36184437f8556851b) (q (ReplayFast.packedGroup 6 0x252c24e84410f7207dc3f284631b6d1f960fb894b093a19aa3dcc9a7088a252c24e8a9d198a32a4286c1fb08c5063e32580930e52550c13286dc830f11146df40eb818a208c22080eb075611142238d0f2872342a075c3ab1046269c2238c72818b03140758643031e061c944928d154a27d4482850d0e03120c2468b908a1b4b5c4a5849d0a1a07ec35e87a30f561d3c2318aa71702266498a8b9925222e5a35ed2d30b464b5c3a7894b093a190c3e088f3124514365548b91032213b4475846f041e032c5d741878c86061c0c7c24508d1061e6a1928d2512190c3e092d725a61d3c2d1818f0d7a061c241848d0a1a33aa0c3c7c10c864b5c3a792d30b46061c4a5849d09d91af61cd8af48a1b1ebc6d9418f831618c40dc93511aaa2b644348797251e248c1d7839b15ed061e47588ef23ca4a3c4fb8797124503ae0c7818710462d7c0758b5a831f061c0628823155e0ebc9448bb309064a340c74463928621ba0c7caaf049e43441de83270a1a2f3a0c3c0c51046118c0c7818718f61af41a48a19095a366a35ecc99198a12845ab418788c6061c23189e9031e429c24e8a1913fe2e3a231c823031e1f044a58cb516b6118a0c7c24f0f824bc494683cf030f062c3188683104627a44a5849d196237b458d935110ca11bc48689451c4503163dc86090f72208c06240ef8c8e1f7a062cb53251a2e2c1cd894b093a1f049788bb30906250c5a98b8503222e743d7818f030e4a345c5839b0fd2252c24e87c125e22ecc24181fb25ae26ac4d78683042a2e1c47488eb11de235c489890d251e03143af8b95001a46f45e787ff04ca19841e188af08ca2f1c32a84f90b6e15ba062c90d17161d3c5d981fb135a26a43418bd5179e1cdc601940b0b52157c062876b0fca1f9c07787870ade1c0435e4b959c422f3a5c3d28d17160e6c4a5849d0f824bc47558bb2970b4a345c5839b129612743e092f11766120c341896e96b31b443b54b539046350c94687c125e21fa44a592d7093a2d646f68b531b212d660c5863103724d446aa8ad910ca1e5c8f287ff0cc21cdc711934f1c3a191c45787df0e461daa3dcc7b9170a2e1c5ca8b59196635543cb8cea972b2e545d29439172e4b4c2e6819a972b0d247418a19215637a25c3c6430f82514463d8b8716b2330464986310316246c0fd848307361ad443992d725a61e5c947874f0b46248a5c3c5e3172a2e1c1cd88a325a610ec2e58165029e06ac5cb8bcb032203c48114b95869228642568d96970b1ee45c28b8f904633725c2c82316b7252c24e8a19179d2d5e6628c9916a7246c24188338736250a3dcd2d70e9e2e8c3dc882316be4b4c2e685cb16ae066c5ad90b303222d4a3dccba325ae1d3c3f487c103ee03ac96985a30b9a172c0cd87b9171e2e1441988ab8abe03c4983860b25d920ce5e1850317311ee68df9439172903ae124894b093a4b5c3e08683104631dc5d9848301d60cb41cd84db08762e740c880ed9286475a075c483104626a44d681f70d261fa434185d9171613543b2837717522f548df81bb0792157c2d4887b030e063c976883308de03ac07687e71c421ee445582eb218931de41189ab135e07dc4a5849d25ae31ec54e8ba9171646fc0dd943910f652245ce846f17aa1ebc96a94cf0ebe46f40064ba3929612742f18a19196a228c96985cd0b9605940cd81ab0336190c3e085e313024b4c2d1818b129612743418eb7192a3244a288ba30736420427c8c77197e11fc4a1926c9d6f062c31892d70e9e1f0463d8a9d19222e8c9a8839b1aaa21a466bc797251e248a65ac94b093a28643e0882308c632641cd89ff196233124ffc9fd13fe062c318894b093a4b5c3f487c118f632e40dc93511aaa4a1c8f4879719ae23b432384ed0fbe123439486b119521cdc3d2446388c6135466286bb1971287e0788a1e9963246c2418942972b21fc5cc8c891729066e96b87af03361aba5c2d45108762e142818b80992b06e49438ad9197d324665a92cb19612e8e64a92cb19212e3e5c78503174508d626c92550cca08d2755c48309d93a7e50b884c9d3306f4817421583f6120c10a4e95a576083a4b4c48f001917462e889689d274f6c1714e8d822a4df48e64e858b524dc262acc551c112a56a4592eb152939de152912296332c6403e886b90d62422485c0111fb5181e06586850abe181c4854851a7422144237890d263a499225ec4bd142d397e7ac8fdd1fa92ba62438ae89cbb16ec570431b8636037272cd45d0ba939362d08e398cc219cc3ff4e2183f6539a700c4910279160e2c19142827b083c952813c9bab19542c04dab81263f0a69fc8d72459349e4118da499e7110c68f4cdb850e347a65bc23d1179293e07892c0904320845274c55904637da5e6c5a1012d2d9e65b9347194d20fe41f8d3e949f208c72348dd8192083a410c8212a49213671c884d16cd086e10d9228909b213472f881f1c71213646e8cdb109a38e246ec7e9001238e462a8e0111ba3754482c7af19d523764828cdb0d12293c71087ef11ba207c72f48dd84061a6c26892f111ba472a527c48d093e2f3452784ed1cbe241466d839b251a36aa527c8231cba241466d8fc5149d2f3624f88231cba241466d88e911da233c8f484e5149f4a645e649978126293a482cb67109b207c72f89050f42213470089970882) (ReplayFast.packedGroup 6 0x140c5e4460f83ee1a0c109887123d23dda290cb6119be33649658ce2882b228c3fa8415048a2ac458a8b0d103247f4246800d10ca11bc6b0820e882b4b4c2f186090b9a172c20a8e711755105620a8e8328722e7a20acb6119be248c66c43a58bc606ac40f87f510461a0c2ec8b3b17ba3794318848d113a33a440c84372a72003430c81b30c5238341d287d70d5e49ec3cb91e9106e1f7c476844905960b74276872f05c241cc7608e571eae1054290860e933311144bd898308760d244c3cb1d162a1aec5584349a5a6168c34185e30c1217342e58cad130e26641a48bd1175651bc5eb8c9f0abe21ec486856e93332d8466f8c951975261e5da8a19198d260e7168bdd123621c48f491fd12fb10ec706497ba0aa4a8c332897b25be38324bdce6117ba3a0c4918ce91cae133421b864705ee18a49e0495d961a2c54a1c8ad692b3120c2468dbe92a3379467494391c190f4e3f783d2929b33a41a48e2c928f085448d45318b7e18bc03d871f09f24e8495b853091bb25a446e800c801f01e40074945840613348e747f583221fd2285c4d30a1522760fb8631091a2272491c1b9250d10de10184cd086d24460658f93238123ce40a849d143d23be38f8530919718bc4a648c381e214442d79306913b3034743886e900716bc52745a79272169a3f2c24f079d023e04782e28d5f1a0c93d879f14390bf617e801304fd198e8e383de8c0f197c5ba45aba0b2438c2f290ea8a1b354c3a4924c85d340fc7dd915a846b31ac56d8d051a0e16ac30340eb88de475a062c5e3018a03ac11a844512960ba43318b7b0bc608d434c87e90d1227941d7894b093a1f0440987650aa614343578483091a28da357c1f7075e252c24e86bd0f2e1f9453c8a408a1b27ac4f6848d0a19198e06280eb05d211144a587e90bc608d434c86630d1227943578b7a8ff315245a847e583ee1f92357ceed0fd251442a989832872261a331c2e912961fa42f182351dda25f44bd8b7b0aa71f0432593c125a6228c40986991db22ccc35785df088e07842a48bf085d311144a5849d0f821fa440985e3046a192c3418a9d18f60ba409183af0aa607dc45192d30b4649749e08447078e07840f681e7077e43ec3fc86631b02064424690231eae049476e466383ee039476b866312b11fe609183bf0b4607dc1d787c10fd2204c3a7894b093a1a0c8df943910f621fc3fc846f251e1c744018923001a1e8c5348749125e096491b85f11126552c2e947f9875e2542331c20d2045154e17483af024631ec54e87c1088a1fa4409894b093a178c11a869911464b4c92e8447078e07b40f383bf0aa606442468f57204613b40928e948aa7048c92e8c8b193a31ac1428f03206a07bc074858b19490ba622282e90aa63bb467581f718f62a744a5849d0f821fa440987970f46198c580848d0fcb21bc461895c8cc746fca1c887f13062bcc4c28919262a2c1c078940b1609154e3e0864b27810ba663d8a9d0f8211143f488131296178c11a8447078e0ba477688a3159a2b2c56783bf158e079c0c8828520e510363658b5885d30e6c1d58c6885731d9404b8b32846b192c3e08699037a198c11f823505d249549b185c70cbe199431582330a7211144a38b36830f3f0490840eb904603ac06287e50882061c20685e3057228144f485530f73111c1df4553849643442468db7195212f46eb41879a86061a231c285142641ca0c3d289081a27a434181871bda36dc6c8848303220e568eb82158942250a0c3d289081a27a4341894b25ae12740c3874f088e0f1c27683bf11d223ac45688d708de08540c88d571b3634541429277216108565858dbf1b12342c10a87b9072a049485881ed1efd10369468441153a092c15c83af12964b5c24e81870eca0e041b59029081a52b465c440d89da23a4475811f11ae11bc8df8ca91aae331215ccad5161650e458941f383f6127c231418f87660032075c82301d603143f2894b05722dec3e082b9030e252c0e090fb0fd2484432586990d06111c11e83cf0732063c0c885530f2e1e8c3d587d90ff2227452c8d0f112638140f981e9081a24bc39b876b0e2618ac02088c58ce208ca0f9ca59047a1a7c0f98dfd12221c7c2d79098913b1eac3d1879721f6192c3e086990fce22745338892913b345414287370ed61c4c782862a8ff3366c6c887e7878a46d446588c50c0618045784553847a0f3c325894b03821fa43e085e30fbe1ac49e08dab2a8607cc59587c10fd209945619210831f08f41e7864b088e0e64a4887c10572252c0e090fb0fd2484434c8d89148e1ee4685818f0f461eac4498ddd0fb2154c0c2869f03e63744488871f0b5e45522a9c23d0e6e1dac389862b0bc219c47818ebb24be154c119418f847a0f3c2238a470c9643ec90887c10fbe1ac49e087310e6e063a15cc94b093a1fa490887c10bc61fe463d8a050572123c246800d1492291c6548db703ee06ec8df8dd710fa522490191e30ebe46f4132844707861ee420b42b98ff231ec2f18a050736252c24e82b903ee118c1cd894b093a10c46db42b98ff231ec2f18a050736252c24e8ca91972064432587c10d0613b447488eb11da233c8f2889d088e31cc1428417252617ac3cb83ef0fbe1c7415c47e5888a03123dcd47b1b6d03ae06280eb10462a743dc8187890612340c347b9888a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25a0fcc28503e7111c69441db84b609741c141b78ea242ca09ec68f25ed04e609c8def0942364a09cc4a7093e3672076c5b900f64e82062c6190c521f7a035c48301d9003e0f98139018a003c40f813d00d63bb496981b7073607e428581db032210d422083c883b732ac586878303b507e60db84410fde3bb434492d312ba07e40c8848d0ffe1e5c1fd41f9883232ac0edca171bb106de64d8d8b287211046c9413d888a01ae45182450a42228c122843b20aa207c1a4400f83e604e4062813d082a0e6c40f860925324b4c2d186830fea01ac2858263082208540078bb5094225ba007c6830fea0e5428581db09da23ac476846f23ca47a448d820f10de27dc50e927b03a229ac0fc8799036e003a0edc1c90a161274250843f03b508562858def042a16ca208c50b173e251c6e043958a162c341ca8b1c84c7142c208860f0d761abc58e406ba5321fd42f181ab0c121a2432186950fde098c0358db9162a123420e907d064e380c218c0cb1fa9107600683bd019203747e8406b84061f140e4921700d618ac75f843f077d098e3fa84a704c6123427688eb11da11bc8f4820f23fa2ac40658bd084c7098c5cf4415903e4a643048683171a362c57f87f5091a10546ce81fb0d76219c6c9843f19fd10563048aff25322e341318d93242e038c4888dac84c71fbc34487031aa904f60f980c5103e415421d8609253204f44c3422382163baa0f9c0c50446098c0f9881f104610520f9c263044604e4062841d103e0e4c411839b088238b46f281f31c19107640f841d0446098c06288231bca06442208e0d094e12341cd84ed11d223ac456846f0862083c59d80cb1cc110c62238eeb1a5a038c085828506b2399a20ec139018a0e4e40f8392883312b42538cba84c71114111c0c50446207c1314223844604e4062881f0726208c6058ce88727208c6d842238726088c09c80c5103e098c411850b1c5a36c46bb883312350e4e1118139018a207c13187f50bc606ac4118de51b620e4c246839b094e19648fe43939b6238341cd9217117a093c085814d0eda399c3aa9082844703141118393103e208c4be4393818a207c4118bdd0d7638b2111c0c50fde080ca168223103e09ac4118e0c84c7208c5ee42238272031440f83d30f5e208c6d88aa117ba129c8fe8e6123d2248c4768e570726191c006951f237904e60628263103e04e496986890b46088c94c8445083212342858cab0fde37643ff80cb0afe1e5c87f8dd28833207c09c8223088a4a6496984190882207c1d78cad0792064465584311b710f2665685a30d060f2465d85b310da21c408f92bd11124c3470386030b8e17a470184f91bfd0f2634183c9198e07cc6554419a5321a2496987ef0ffe1e5c22083fb032232ac6dc8b7f1bb10fee34183fb03ee0f2435a8e030c5e124c6ff85c71c0d0fee2d1868319be032c87f820f19b221cc2e3890f083a338a111c1391146207c0918245027a088c4b488190a15088e40f8139027a1fd409188a3048a4b4c2d18643075e1a0c2ec822308321abc35987c509a60724a6d843f1fc6076c0fd8f5d10da21c423788c9111223ac281879712aa1ad42fe8b9f0c5e2f2427683fb1d1a11745eb92f717a1140e0fd92d30c861a543ef87010a06236403b8d248e031c8c2a485df2379076e5da8dc11a2e219c03b81f503a2076c11d46b3903e168c1d786830c1e16cc6dc8def0c6211bc0fd86b311b223ac0d9807909da37fc24e8e8d1c0e266c70146af8fea104430791fd0372219456c846f041e032c71244198fea178c0d58123001a032406e8fd4844704f43fa81231146091496985a30d121a5434187ef04062064266800d11ba21c443991e910aa243c11180e3242e4b740d9861f0cf21574a4e841924f62eaa20cc6af17a104f634483af0f5e04f424189690ffe1fac20c413d88761ebc96985a30d120ebc09e87ff0fd61064380887310aa215c5d58e030e8e4e8242bc49f12851c060fd891b0be62f4220cc74920aa10645da413d88764b4c2d183af001a03243808bab031604f43a3c07708863442380c00d20aa0ebc34186af176a07ec24f87468d5f062c8fe8e8711b904e6411881f075e1abc09c8e2d088a37940f984411c1907ce24181f28273111420a881902723a62357c1230bc62f74127818b0d5e38b44c1848303564162357cbdd0316048c12785e312f606aca1d8de48273038c08a81388b6736e46f781fb10dd04e61d78d7f1bca399c24580c9032216cc7c981388c1f1c045cf8bab03e62ed2285c483091a370220cc74b20aa1ebc96985a30c8629bc5368e25237a33b442b87df0e46387a131c0c5103e208c4cc826308323bb494c84358882257220cc683167637940c8848d083210547168de5037a267411e81091c1a08cc33286770e061f9a20ccc83082b11044a84263903e208c4cc86830bc61fd40d58263082a1a5432188a325a614841228ab1163a2c3431886b3274606cc0dc8797162a1f14269843f0fbe2b941d589071662152433884191d7e08ec1b28434882b1fd43418e2d17ba25646f281fb0c62253435986b503721e5c706850b074b19949054263903e208c4cc85e303561fd41d288a3082a14841228b0d103210fc0068ae528a60f0424b826320cd1486969881f0fea18242e685cb0a4207dc2818a1909ce183a281cb9f17a2) (ReplayFast.packedGroup 6 0x4c5467092911099043e0bd92d30d12228c044800f08ba09142e885cb109a071496985a3103e043c0cd95171c162f6c7158e551cca06ec24186371632209469584431bc5066e96b819b02fa1d3c0fc8349174e2f145e991bf25d64b9a1a4c1f716e6209443f8dcf1912376a087d0550fde0d24a8b8bdb021e378a1a4c1f70f8205f454e820f021e08a65e28bd311862e22107cdcf1bb6230c6c341c59146091442692d30b961a242e88b5d19c207140f9c81f19cd071666a863725ae066c3a78b67254e4b9a0cfc4a3095a36620bec49d094612a48538dea82f70224007819f104605ec1148441041e0d2495693c500a613c43d6868b0c7a1f14a758843270605f40e286ef087e07dc40f8de517ba34b424683ab03e61274a43948f0fde1f24263847d0e7a2a1a1a4d2ad06921104a75420f93fa083c1a4d2ad278a014c27887ad0d1618f42ed869925ae1fa49cc844112ca1d249888c1f28ee2a42114c82302f63784672848d03ee207c734894b093a13546d7839b069207ce4408b72833f003c044817b033e208c0f94205822252320f9c263255a083ca4a81f32a52137c40f8f691bca383471683c503ce43620f9c263041e5254124952912b2137c870419f83e620840cf41f3904605ec4a5849d040a37846728e09091a07dc33583ab03e5081641181ab049237846728e0917b212340fb94d90cd6062431b87810892394c397906082f7208c21d817b040a1a2c2fb8249041e525495184df21c2120c40f8e2c841f207c674420582f6067e40f8e6882f71fa492587e925ae1f045458ce5153238240fb91bf023e23a40bd8483091e38a46bd874b07a62a7442693151b5e23cc731417b888a252c24e84ed0756110c5b6413988e6081423c410f891a2092075c51311f50226007808902f6083c07593c50f5a1a2496987c5039247d437785330a0d03aea9492ad278a014c27b8185253208a43d692d30c86043c0758a430792067c40f8419278a13dc956818525a6168c09c8a6d090613b41d48a8e821f54a495693c500a613dc0c2929904521eb49698643021e03ae0d3929d0fbe1eec075881f0a1610745da8bab173e0ebc21a441d8a16168c1d7841d086236e47018685122201ac071849d238d10c621a849f1bb213b4342896111e1107628585a31c4a032c27f85931c4e171c70f40eb903e2c745588b15161a2cd40dc91b90d0a03ac468410f903e043a20cd2ad278a014c3d68a4325a6190c94e87df0f8647ac925419fa55a4b4c321838f07461064006802504ba352a087d299045254a41e492ad278a014c3d68a4325a6190c1d7810f0906492c37b8a6d0fda4a7467a410fa55a4f1402984f7030a4a6411487ad14864b4c2d18643021e4a743ef924b09da1fb437b88eb19da3594547410fa55a067c9e28053253208a43d68a4325a6190c24e841d093e2974087441da55a067ca9493c500a64a6411487ad14864b4c3218a6d021f4a743ef8629249619dc08743c9903e0f2220cd2ad278a014c3d6929d0fbe1f0c3df8443237a514a1e4d2ad030a2c7458a8483093e0f2427688eb08de3d743428b3487930eac2218ae4841f4a643d0820f1a8610ec1e4849287f7207c6f1420f87920fec3d092d30b464a64321841d0f8227d44a592d7278212743a7890503f210641d7820f134a2ec45d38b89078a13b435e88e90f46233c46b89131126105c916846117a60d146ea420f83f2062427688eb08de083c065884c883307e43d08dbd0eea07ec20c43c9a5a64a649449055103e06ac3d086891bc60f241d7848d15ce41f4426832708610fee1fd928d0f424a6420e843b092710fc40f81f917b638ac6f18d2b03f6219c22ec685109910763d0881f1c1638ac1d7849f08390fee82a928d25a6206494c8689103e0f263d0800d01920e8c2d18bdb1bc606242c988dd1caa21cca4c890f109a399434294b2875335944754229a51a1a1c2ed869b0f8247c43f4894b102608a4116873f0b2219e20bdc81f0112003c1fd88230792098c0bd85f70a164ab40c28e2d167652bc2208e0d075210d624f84ed00d623a43288d3e82f7208c131869b02f638b21e4c3c90f42208c4a5849d1c520ebc20ec1fb0906106627688eb08de10562f9884c88233ef415c43fb801e54a41fd43a98752111c69643fba5120f264118e68817b048405e4089903e02221a4c44117b107e624183488113182400781f910462a5c34d8e69153e39849568685030a54a471684831eba21b423788cf11d605ec0de8447047a17dca57819d088234b41008089010a38347b4849d078a13b420b82ab1ec505ee7308685255a06147ae846f11d621c48f4886d119e120c9e280530f5a1a2c31e85db17ba0fec6f29381079205ec70687c50fbe1bbc29a850887f710ec7069351093e4a4c27681d10556110c69640bd8fde080ca16869b0d16080c2ed87ef0cf24ab49e280530c7a067c988922b271e33b449a802d017a100491043c9893e1392143c5b5050d0e5631482cb0fbd07e60078263109a1a144a584d72512315424e928d072a208c4ac8de11c5236bc1e2839b00d607e4276439590461ebc3428c55129612747148daf03f6120c1cd84ed1dba23a447580cf119e11bc0068f5d030a110c4f38d29050a105c89e83c3064a103a1a4c48d1b79098e3f4893283f323a40c488cf17b207e420b42158b36)) (q (ReplayFast.packedGroup 6 0x351a42ec7cd13cd10c62188f64825b40ac09690e488632174873412b825610c2235c67908d602ec3b7499b824e40aa4ccc447049d2126424917c8cef19dc868488581b622124c3caf9001e2ada4c1cfdf024a40aa4bec97d202e0494822497d826604b47e5457da08a0d148b5432f865e15f2226c6ef21c901963ea87dd111e286c03242ad889a0ab41558fae90af1d1c42b910c92f73d947ef813321c925be116824892d31f04908836b10291af602a86bd0dfe487c31d8d4692c736a440e8da692c30594487495d97f2208c5ff4959887225560af88d892a336841428df2929b21044a3d2d706d6252a420c841001e348440e8d229287092c487493588721bbc46c49239b4e003c60d491b8e2a356c14e801b18f61dba379c6f324891f26aa487c91a891d06384876d0ed210f43a092d1248924462eb87231a8923a64748fac921f42d47b282a721490bb640b82ec920f170c51748f183c61f4c5ba48eda29e449c1538fb087af0f5c22448eba0660a9c81b48e9a2460a9c8a548e19f5a3d240948f50910322048a548dd91ba467c2948faa91bb148c2928fae91b3429485a82a921cd23468d3916d069a411a464d01b1ff20d1c7fe48c38b5a0d461a1822706a120ae3258448887310e441582a9055e3dc244ecf8d1f620d347a8482ba24a3ebc153914c88c3176c415435188c242d21a1c89d06a2453c1a1916e913b459c8cd834722910d461a8834b226d16b62d6914f226e0d3481b45ad913a16b445cc347209122768b78353207522068d18353208921e61bb806a90e7211489e48678492434242bc2a71f3110c62189008909304b481f4841a7d62fe2419cc49103a312a412c01b0026027a180c9b51cea0c0240cc2f5259105d6098817485670acc15282ad22490ace87b82b32299205e34d90cc8673283447043338672049c1994339a0320ab47fc4333a08e0ab481b432f866640ec197903686670ccc19c4131826e04c480b47278e4e3eb40978f508cef19dc8154813808e50a23facbe10aa62ada3f8c7df0f8a11223e7c4d528d91f2692887de82eb3d2409a8174825704ac7a481271ea104ae09581311f95019604e80a10c9601923ddc2b7055645323ccc22f04991e0e79f8f350bca3b1233bc12b1ec90d0638787dd0ced0cd61a08335066641223bad16d066a469a29cc0630086055c29c47558eaa3dc415b91248eab0acc1588fae8e8f350415882a51f011cfe28f85088e4f04dc09590448e07010c0aa888e85f751a43f782fa8e03058c1b683be85b3153416c46f186fa1fca377c1ed049d00ce019884107511b860ae832701b91af629f921e885b10b4315454b8a9a1aca29cc88f013a14e42a591708d77010c0ab940685a31be419282d08d6b036c442825085b31c2416c88788d67058c2eb46af8dee34d202cc059269a02acaab468f956a2cfc03c8bfa8cef1f5403645858b0a18aa335cdf91b4e0a146904659a92234841cb8da68ca338ec72284f91c65183ea4a8e49098237e22fec04328e1178e45c8c4a8957178ca208c3f095630c2175c73510962124919921527ae0bac15185e986060f022f1cc39189612d461945b981d23112250c5b9094212bc61f45b99826129460e450b8a161d443a98c168b6b4e9472885b71cb516ce71d85938b7e2c9a2c8caab176e01ec5b240e58b224fe407280f1164516465688ccd01d2323a2bfc553158203c455b455381ca039c60b4535831a18c49ab452185720dac2bb450b983a1d5462f45078e7a4f0c180c963060113fe27f8c390976312a281c50f18f913fe25884a3187d13b65b78d1a89cb139471e84a31c49139625884bb1c21134e0fe949a898f3f347f085e51fc912a60678e3a891f0c0c24744a79b8a13e46e1449f801e03240678b208927449c80d830d22dd123e7f3938f243503b61d680ec891b1d44742448389062b7403e8b1e890701e403b8d1888fb1d4c3a88da288e347a49a3446d8196346a230d0e9068e431222ec2b3214910d61d291d084eb09d400644319f32049481f44259032003220ec68308b910663a491bd0e4e552a1cac61907290fee2388ade87a705449ba43c98de2487212bc61f04ad0ea6019846c84cb1efc132439b89a610921a4c32521d90c663418a1c853301a414c4229809e4a72107c66713c5076e0ed950083d707ac50a41f98c623b420f9c7c1063107163768ac2833f1a644eb40f3815603ca0cdcf4f164a04ac6a4417d8d2e1f3ca7d417b837a08f410086e0821f13cc27a8bcc80d71fc440b400f82f6003c698806a811312a4335406b82f6003c3438089255a4f142e890b6801f05ec044800f021e228c96987c508761104344845d048a17442e5884d00d605f40cd848d1736378c6ed8dcf036a12c493c92eb2619066e40f81f717b6378c72a81b503122dc20bec1f728a231ec3f48229033e07e4412820e80d72d74653818903e6514463d9267192e330c24e839b00d5043e0bd8089001e043c0cd8eed0f4205f41a481c5088a07e20e2ceed038a1e821a4d055038a12341fd41c5aa2e0ebc0fb881f0cd6382a0beceed0f420ebc0fb86890d2a252c3f4844502fa071426d89e503f2154c3358a56838b05f454e81c5091a3a7c6c341c5875e07dc74f866b1b1d066e0f98eed0f420ebc4fc89fb0c861f0496b87e9088a154c9e0874f194e325c24686bd0f46) (ReplayFast.packedGroup 6 0x49348ea86f705b6155c2e786e885671bb43c441358e7a0bea05dc13501760cea097d009025e405a05dc31b007e002c087831d026a1cf412e885b277a256442083b7088610fc0f188c128d2008c05d87ef07be11dc159908902ca1ba2159c62905651ba64748880863700fc005831d078217d416d831b0fa223822fad519164e207c59d431b863600fa2c4c01b26790e4e4cd90d08567186431387470fbd068e2c489b4826b00fc9de82b305c20acc0d183930f3215342e7814b16c61c343ec8e4c824f04d4093904487270acc1c9803f063a2bac3cc4393872600fa254cefb1e4a0c4c74e43938dda486a159c1a300c21bb401f873d04ba210439282b3070b1b5c54342b3807e1bb40d1806110821cbc3928443088e1cf412e86dd0f4e06ac159836990660d0e41c8dde8567424c3bd907c83e31cf412e885b150d068e01f873d063a0a22099c8eb1ea104c60d1813322fa04c47d64133826604d47cc41a3a01204c47a441378f7e2a1a084c047133903fe2d587a0807f07c401f84a901fe0e4c1b482d5020b011c37c825904fe145c9e68749088a351ca38809f034633b207fc03f0952232496b81f10df209641c982ad108210fc2218447056604dc3a4827306860e1495686ff00fe05c43b881e3020a042408684df012e173c3f7924f2a2a03fc32383d908310e160d587ad0c7a17d467a4343870a0d0c0f141378726003409b87bb03c50ace01f84a903e21be412c879905661d246a284f10dfe33b43e492ac856700fc0f892d709520ab44208443228e35148e288c2855b0ab4159913c895300fc16b84a925ae00fc0f883930df251f43ec92ad0dfe1e640a785ab104239a440f8e44895307c41c9803f0952011c85f844528e112a62548749007e07c437c947d0fb21f5495686ff0eee1b2c2ef87eb0e6209943ff83ff0cba1e642a4842308920784374477784b21ddc543891111d912a601f82d70951230e3bb85d711d912a600681f1072600fc4de8497026e078c22284a90f770424433824921ba3f7a254c24f167243420f8c7bb118600fc0f888c9064a4b5c168884109522bb2464d253088626f20f8c03f064a4b5c3dd89bf03e205943bcc779095312a4419c00f103e208c6324779a0361de480b41f1807e0c943dd82d307762ab437c87af04fe01444df9209278a07c47ef85ab13ae3912254c00d135e20cc40e84a88f7700fc167803f064a0f0219dc33b23021dcc8bf433b8ef61e048d342b3855a1eec7c0417582ea3e64804813322f904de15988c906120cea01fc03f054623942a38137072605140a0813f05c61f643978443088e151c3578943278a0c0c27ec1ab21ca438c8528f650b56149427e433ba26e0cec8b747718ee20aca4a1ccf700191e663bb88ec826f239401f8393026e078c1a182b3088e1e643b847778ef21e148c0413791ca0e142a38393007e113418184470f3204dc170877691db45f43bd91a2826f111c3cc82a305c61cbc2eb86af1eca42d485290e321ca4344292805b026e5042472c03f11ca230e1db88c291cb2394461c8c303c523a63bf8779234d239601f899911c91cce01e87331d39239601f83b3001a23942d647d19cb21f4433088e891cb1b8447248e98ce60382472c857133200fa42bd0e910131de487247d18e9a1cec72c47478e3617c2381c78521a11ba6874877b21a11aee3b985bfa24a4064186916c8b67447c8b3830d202516b688c8fde8a1b054c83590a4889b03742a3403f807e4b5c420403f807e151c1c9806106d204fc1a84393865e0e1c0f1436980be500419781e286a3055403080430d760734175c78500cb05540308f071e4a0192159d13d22b60d1c8c041cda2fa39dc8a54155856644f49d5917e80c3215c3a3913c807f018401f835103c500fe01f894d00c205541b492b5129a0f040e682eb0baa045449a838d8a96250a175c44d11d107362d18599039a208c40f85bf1cc10b7e2f892cc807f25340308155129a00fc49a4155829a0524487403f86d24ad44a68155007e152c2ea8115128500fe8cc88e92346448c40488e5277e1f6471e908f255a46748d283f91c8e13e401f41558b4616640aa85c50b6501862d6806103c74b5c06bc39312c501862d6838d129a018481b903b209240cc475873505523d4482387d50dda0b7c7578eb10fba1f64315904b0e06078c21486e91f96112418680a900720f9406b41cd8e960732030c06103e3003c411881f128e31920e6c823103e26342868b3a80c3018421c8955126905561e0874b135101861c686ed02aa048c1e08327039a23b480d82df0252018487481ed134907360aa812307821bb41c6877905d60b7c2a5806182463ce479b81f10faa18ac8728061111e078c214822d002a0732175c3270f620bac15381251fd50bae19387b100ba238409185ad1f1a02ac17587d10af203ec10c89428fa3048c2ea47b18fa23fe20aac6ed021e26a44b088ed224e45bc0aa87b12035258608786ed13520ed40068779135a4f1c4b049d7876a20744a389af801a38f40678832935b23a40aa900293571bb4a46940e93530f044c48b270a1a5462096c12d1ec926962a68f4c866b0044a9f40a58e2a0dcc05242e9866a0ba23aac755221a3e6415a917e909345ec293917e8e4f1c9c4248f989307093c4bec9831ec923864be88e09237246c052499da79a))) (q (q (ReplayFast.packedGroup 6 0xe44a587c10fd200fc1708443038e009c3b784d101e5071e3a5825d0e6e17c44bf838d00460bd4aa6418192961f0434c82e302ce09e43ee844702eb25bc31540db81fe00fc39b81750ed61b2c38486f904b2173c04a80da82eb1be412c80390f8200fc39b875f259e163ca8493bd12ca487c1978273278a179c2f8838d025a367c6c28da11b4a305427c8191098a4232096c00f1046306a07fc03f00721d9404b87610fd21a6439b928d0f822a744a5838106ee13542a382590df20ae42f885df10b61e9c13282710dfe360c1ed8181025a02ec0ba8a2d01fd05d62238143849205b2096c5cf0a920dd2093cd3b0efe04562be914a81fb1cdc3848bf10ed6165c47d40ef8d32203c235408b8c8e1af4043c9cb2a95017e3e080ee80b31cdc12c86f90fe500e60968059020e00e421f844700b2017c096803f0e6e021c04a808b02ae0b540a581610a8e03f43b489ef0d5203cc12e81c72112206426e40fd82ae151c1bb825d02c21cdc2e78763022a00344b293b70d8a03f43c08866822b1d2c54386d701fa03ce433878121cd021e01c8059025a0b8c9c58237007e1cdc043858f0ece1b2c06dc0970e6e25941ba85cf0fb61eb437f8418810f016401c812d27160b8c11b805f007e1cdc04392cf0c8e1d9c1ba954b0f5a1bfa043c03900b204b4171921f278a00fc11b896506064ef402f844324a6059c22381230546092410c808680b300fc571805f0e6e1c243b3810d27b21bb4096803900b2110c21f82e105ae1f743ea816b0a8e162c12e837704f207c43158a8729ba1fac132808f83020f6a043c83303560d0c812907d20f641dc1d886b701e5016601f8ae300be1cdc3848767021a15e419686ed024604b401c8443088e10fc17087dd0fb21f54043815b0452162c4b293c506060c8406a80d303560e0c02c808f1c36292a047c7090dda1cdc5978a870dae205a02cc4df10ce112c8628f6500b240aa043c2e1088e110c57187370e121d9c086872f02de021c06a9311278a06ac1b4907d0f0a423a043c7d905ae110c38486ed0e6e216c543825f0f262a2202fc12d007e021c57182d9025a017c01c85f5025600fc0438ae30e6e1da438880bb05aa151c223876d0b0e4f54aa487df0ffa1fec06b839d1e4a40242838679048e0e4a02fc03f0e6e021c3b487110e261b3c3668ae327aa04b401c892701ae0cbc05688c9088e0b8c02f804311fa026c32382ec810f04b401c803f0bea021c1bc808f0a8e0b549ba8174811f021c9c6803f010e023c9ba83290bea04b401c873705c61c2439784470ece0454126890721c9023e043803f06f204b401c844324a61132043c5f5025a00fc39b80db025602ec043874b0aee2bacaa485d50ec604da043c12d0bea036c0958039007e0b542a38377025a00e42fa812b007e02ec16a854704ba0034170844712ca55242eb86c50dee4f04043808f074e18a44a79009049a0e4a06dc5f5025a00e4151844324a603741818321039a0b840a185d70a3e15040938781227a40fc8bd915b0e0a036c3718948824f4534823916d110a049a0a1c039025a17d422192530286073617193390e4d050e1708106825b00e4096800b039a0ee40a68143001a0b3c2d641cd807e04b41b686fd007231fc2fa832705b6111c127897a825b00fc39b812d0ed200e43548327077217d416d8447130504b601c83b3076e17d401f8f8505b6111c0e6824f02590b6637e8106826705140834131a6ea041a089d1a11f5a149c8ce409f8e6e191c4b58c6d0e2604da01cc09f007200fc420813302260ab402f8104822726f439b8ae30e121d9c08681130b1e17d409890bf008e111404c413390821cdc0aa806115c61c2402f83790ece151c0868350813f027c420410786361e143bf917e813f0b640998039007e055415686f9008e0ccc13f831f065e1be4023827f04b21cdc3d7844507fe38e408383752886027c0108ced071a1d8c06b438d9e561e548de4375812e173c67680ee820f38e437c82590e6e04bc67687df0212191c08382eb063745f43c091a085d7392c2da42d9826600fc39b870917e21d9c137d4430cc219cc1464137826e1f7c3d18a8684a304ac33b87271a8a50d402792ad03ce210c06c41cd9a8a1bdc4b24133807200fc39b88410bea04cc0aa82ad04b21be44de804706660c6c3d784452a921f7c04c802119d904ce2fa8039007e04cc4de812b05b202ea099c5f5108200e40308aeb0176073402182ea81f73e341868f70807300e401f80fb0df20c944b240fb81f625644204129a2da0c3489240fb90820f041928934807300fc39b86ed15c64f643848bf1065a0db43b3851312ca0c0c1938325076a17d442087d90072152c71c859a80731f5428985790c8e04cc47087b100ba0f241c6890f043204a4053812501f63dc473e8fab109600e43758b7503de481c0e4826f07ca1122094cfeb054e3d22093d12504a2467a05dc0bb024e04a2199c155055a011c140431b81760ccc09442fb8612405a159c00f16ca346c68c8d211a12347a10ac00f14fd04be27984f5042902ee0978fca807f02ec01f873d04ba4ad415980b706ea23048fd952f0f8e1f2c3a58a86856702ec159803f021e1cf412e8d53249a1bb419d4129a07e04a48be42b3807e097439e80bb063a002c08782b3256a24c41ae952f0776078c46086170c4a) (ReplayFast.packedGroup 6 0x1b743d38429121e25740078d1b1a42347c6378d0d016b16ec53a408b809601fc01c894707760c9405a808b12b20252045c0b5011601fc0258039128e0eec3a58325063a00fc39b80ff0e261d7c08a815f026e236408041378c8e017c093c5510f5a020a08ac03f00721cdc025894700fe0eec3a580ff0ebe0c9418e8439013e04064ae82eb001e045467d40ff825e1dac5bc85f1028902d603f804b0072251c01f87370e122fc4137876a812308544ee408b809601fc01c894707760c9401f8163011610e40488095940e208c5054091809601fc01c894707760c940b1803f011610e42d1874b0e6e02443af85cf06ea191caa587970f5a13dc4ae800f083a347c68d8d211a3a51cc2af92c28123012c03f8039128e0eec1928163007e022c21c874b0e6e07343b5408b8e6e1c245268bf08097012c03f8039007e252c048820f26ea022c2bb8107012a1f0439b870917e22cbc3b586470b2e2dd405a88fb0462515c4474091807e00e44a587c10096024435f86f90dea4f042a38e390c2a55241bb91ee812300fc02589650aee02440838039007e1cdc2ea95490ebe04da048c03f007201fc4b285770f82012c39b870917e2024409785f11c7203cca2292d10ed503ce125870321c9024601f803900fe25942bb870900961cdc2ea8aeb0eca04ac048832f063e01844ae800f15b902462f381f081171d0c40689648097012c01f803900fe022c04a8107041e252c3e087e90d321cdc376870917e23e143b586470aee042c0808b2f012236ac04680f32a261ed423587f7033e09c2079c43b09b626ec3d240918e6e1c243b5810b0b2e1bb407e817109e20242045c03f007201fc4a587c100961a640b5816d020e1bb43848bf11f0a36ac2a7853b0aee2cbc0ba404b80fe00e401f87370f82012c04a858f02961dac2e786bf0e12191c02f82ad0116552c3d6832b24921ed4978941e809700fc01c807f01fe252c3e0804b12ca1be49e085470c960ddc9cb883f049203ca025c03f007201fc07f894b0f821fa434c87370e9615dc093804b048e1dac2e783750ffa1ebc045830106660caa123c03f007201fc07f804b0e6e1d2c2bb81270ebe161c2e48247049a15dc3a5803912961fa403f8699007e1cdc23587fd026e2a1c7de864b104a1fda126c0390fd201fc01f87370a8e011c1408a8707fe0992123c74b007e00e403f80ff0e6e0ab4123404b80963c92123c5770ebe07362e48181826e192c31e82b312b9049e4a587650a421e8c1ba40ff8f821a6439b86ed0e122fc42e485370a9a025c3b5896502ce4a342bb809181220b7a04ac7650ec20e041bc80590a8d01fe03f8095064e037403f8095076e00fc1938965180e1bd471c93ad01df185431293c0812b01fc01c803f01de02541e9894b044e43943bf90e6812b01fc16d8181012a01fc07f83bd063a03bc4708127130d060603f82db007e025403f80ff077a175401c875f01de05be2eb874b0f821f246a2805f255a13c492487a3002e46f207fc0ff00fe0ee404a8039007e1f044b28c070dea4f040a2ce3929c103fe03f816502c60ee400680ef012a00e401f89650fd21bd43ff868b0cca1be437b87c11296111c21f8443278206ac30c823309b616b487390a51eca438c8758467212a1ae2077c2dd00fd025603f8947007101fe01f80ff012a01fa06dc765012e097443c407f81fe041c01f8737028a1dac03f80db01de165c05680390fd21a643e0894b00cf019c3ec87dd1dc21ffa077c07f028a036c01f873701de0b8403f8927065e00e43f481cd0fb228943ff4145828a03fc0834145807e00e43b280db0e6e01fc07780ff1f0a0c0c19081450702252a0a2c2a30e5e4764596914b233a448c82286b522d5036e07f8107007e1cdc06d876b00fe249c07780ff1f0a0c0c06a8145065e050409f82a312424f1422384430fb213f20a2d2cf12424f140968da71b42367c6d294e52651036e07f8107007e00e407f928d12960e0417080db02dd03fe03f8039007e1cdc07780ff0e121d7c9ef82e281ff01fc01c803f0e6e03fc2ea93750bae1d94493832f0bce1f04aa4872f278220445bc40ff807e1cdc03f80ef028a055c0ad82e31f0a08a4190832f01fe110c22387d9278a04b40d585ab1b4903fe03f803f0e6e03bc0ab82e300721d9439785ce81df5424929407f807e060404a82470a8e00fc01c80ff00fe09343da80b7251203bca4082e281df09e401f87430e961ed439b876b0b2a097401c87c11296119c077838504e31ff41c6424d807e1cdc07f876b048e151c12e80390fd2060409787c1129617c471c859b0c2a4f044b28443038d091e16b8181020d07c651282de830301fc07f8039007e06042a385d50bae1d7c2c3825d12961cbc02f87fd01a203ba0c0c03f0df2259412c807f01fe00e401f8737063e17549ba85d70ebe0cbc2f3872f0be2017a048c65f153501fe07f803f0e6e024403f876b012b1c24083407f80fe151c12e80910072252c3f4803f0e6e1d7c04a81010e861fdc3a58265070a224a04ac7c1025e05ac2f88e390b3618549e082e116f101fe0488039012a252c16a807f02e1036e223824880ff111c03f409585aa05aa048c0ff007e1cdc06d80910ed61c2417180950b9d024606d854701fe00e401f875f0b1e162c0c08161012207c47c29397107e03ca0f8c0910a8e)) (q (ReplayFast.packedGroup 6 0x2de467685330cda199c71c829703de3532021c42b0859001601c8041007e019c037809f00c602ec0218f5328be4f342208005053e1c5c3ef87ad286a15449f085390cda396205dc0390082019c037809f25ae17d437783931fbd027e0318373281211047a988130a8d01be037803f067501be033803f00de26f43aa80bb108101be01c83730e6e010409585470df201bc2fa406780720b24033406da37a0372033c039052a010412d806725ae17d408a872680cf00e41be803f0082252c2fa844304a100fe02c86ed00721c3c020825b0e62191c01f8367021e0f043a48067237a33b416f85df084201b201fc05900721c3c37687310082096c04f810f030e17d401f81150e4e018c16684411ea5045608787d11cb21d24080409f8e1e1bb4398864704b61cdc59793d906fa1fcc1c28ced04ae2dd202cc2cb007101060208059013e045419383ba822b016404f803906ce05740ac8856820317c471c409f808200e404f810101e604040208039078e252a080c059013e249c01c89ef00ca0ba40f1409f813e02ee96b803906fa252a052c0ef0b35027e052804100b200e404f833b00721c5439b876706fa016405282670082027c4de885b10821d54031804302ae50249e6812f0f8a4f040ed409f84b61c3c376885b013e043c36e873d0712109c6b89402813f1c3c39b809f0ecd029602c8321008200e4052810f071202ec19d40fd88ba439a05dc7490e96096c3878731237a0b7c3238ced084e177c036c65d00d902963a4805901aa01044de80390e2a1d9c04f80390e2a1d243a5825b070a21045bc875500c64f3204fc6970e2a096c12b809e812b3cac132405980b2010401c80bb012a4ad41b180f2812b02ec02c810f008200e442081010776078c18e83250e92029446880fd056a22740b18094814b506421080a4820302ec02c804100720d6c1da800d0202045435d8492822b125c9d3843b00221aa414f410181760ed4006803906b60164020870f0dda1cc43ea87dd1356040439980fb04ae1fe43bc40fd81fa449a080c64705a2125c13f920908760cd207ed033069a440207dcefd285e3c5a079c85d1aa502ee02080bb00b2078c174873d021e00e412d833b0e1e1bb4a0c93f71e56108413240bb80b2043c020803901760cea069c0630c962bea05dc25b0e1e1bb439887d50fb23cac3ff865d0cbe199412b83410a920e6c2208142815b1cf418f86f905f9029612d870f0dda019c3a6405980721c5439b804100b20d9c3b48367108a1f341e388b480b300e402080a50a8e1be438a873704b62594056837d00b21a5c12b809f070a2de4033864b08420ffc22440ad8e2a211414e93ef0f520044a8940a58e2a0dcc48d409f97e22cbc3ea87dd16e9010601c82c30081025647487732345022e81d830d2065012e07d8f4880830104025803880ff129c6e4406f8e2a096c3b286f0808300e4020807f00de0ce43f487150f82252c221843f038e00840bb406f80720afc39b8715008201fc3b5854705920afc16587e908661c5439b869904b61f044a592cf0886111c21f8177004201bc2f884610d5e38e48bb859b02b6438c87590a521ce3d9482c83f90d7101fe3f480390e2a1cdc12d876506e60df43f98059102a1bdc3a586ed0c2e189400693b90592155c2e7877f0609010601c804113de0194025406799da17c41c6406584b61cdc38a843d14b61b72020c0390082012e165833a8083010401c829504b61cdc42d881b00720a5439b876704b6010405282bf0a8e216c00685f10dba38e4077859b02b633da020c039052a0a44149825b00820c84025810f071251343a4874b1e5646f42f882df04ca0e5433283d909be08cc0ad87988097010401c829504b61cdc1be8767259e1d2c1c280d526224f143a5832101a600e414a829304b6513479591bd05be471c132937f02fe0f54223824910ce41642748342808300e414a825b0082151c39e837306de043c2f8874b1e560e543ff866504760b24223824902cd010615f8038807f02ec2a6812a807301fc02089bd007200fc04f804b00ca055404a813101150196025803900fe010404f894b0f821fa434c803f0e6e1c245f880f30ed6144c03280ad00cd019649389bd01160cbc030954700860192079c03f007201fc020809f009603f494680f281fb26f49ba85d515d61d94030808a809700e403f8041013e26f40258155012a04cc045409580fe01044de8039013e055404a803f0e6e1d943b080970be2017c2e781068117249c1978cfd104633ea025c03900fe010404f894b0fd200fc376808b009604fc1c080fd286a013c08a409f864e251c1dd404b807e3e1401f807f0082022c0978bf10e121bb439b8321065e012c3b5812d2886289c33082de8097010401f87090dda01fc4de80c100721cdc3b2804b0a1a0182025c09512ba0b7c007868b0095022e5f889bd0182055c11485c900c24f144ae800f0097346c6908d1d10a6347a020c03900fe012c0208947077d0106025803900fe00fc4a383bb064a022c0a681510292010421c8095013e040417590e4820301fc04a874b007200fc39b875f030101060a48151029a01fc01c894707761d2c192894b0f821fa434c803f0e6e1c245f880fd04421dac3238513021601040808017295604569ca8c86820313c401f807f0e121d2c01c894b0e6e) (q (ReplayFast.packedGroup 6 0x16ec6e2416d8c6a003c4698d63127611c46f340eb89220012063c00f0d3a08c431a8067103a37340c480eb11a6358c49d8e1923d254a406381ab0392485c45e814f021610dc3b68041213503ae40e85bb1c79031e0078dcd268e37ea05ec5c901d5019e34e8067049e02f40b683cf001e1ebc94682470396031c6fb87a1109a265467940c7801e062c0ea80c727622c3a0eac67f001e2c846f9950b0886346a0e5c69d001e093c5558bb917062ef406580c7073a267c0c285e521aa13dc19384c682db1a74007867f02da17d410b8c09019616f449c846f121a15d42b9865709ee3e5c9e2882080cf07540e580bd001e10ec3f487af251a4b5c1238e390e9208ec1148df7109a38c40338cf28477017c45786b10ed508a60c5800f29ca08a454993af1be108a600793af1be507560e58635001e085c1148821255a10ec0c29523037207542dd8aee8453003c10b843b2762548a10bc81d1c79072e34e8005017a1a34007816d25122eb40fd87af251a4b5c1238bb91c721d2c3a48bbd0b764cac49c81cb041a2a4c10b8bb70d9622bc3b541cb921a2bf497d81cb176d085e96b89a31342224c0e28bbb00be08564c78bb68397511c601855d115e2eea05ec443042e02f410184cd0d3a10dc31486190f5e1f7c37682f6817b08a41dd821704d6003c0e5869d017a4a2410a80d71042548c4208391050a062c354829b20e6102460790f5062e3fda114c217001e4a240b64217801e072c10b8229001e072c11d82150912379c0dc815f103a477c70c8e15048f1fa4925423b8776003c0e58b6517062e845d6823107420a14244887325ad085e10a8489001e4a3410b4229801e072c11484d7042a122410b4231801e05b2114c00f03960854244800f1296085e40e8e18842b1a740024175873a05d2107c2cb0681075e4b681d6820b169408241f1801e12820f1c00f29bd076e0079440839b188c12b41c78fd609920e0c47f0fcd067e31b8b18830f0eb429841818c864f02018c2af006105fe3278fe681e703c407941778c52070440a417581d20d5a0b7c81d19a505b640e8bc082bf16ec708415793be003c54041559bf2003c61a414b97de003c6694047894a011a0a4ccd1001e2fb20a3c62d0c65051614a82e282871c7c295413f801e2d5404f8ccd259601aa09bc41d001e37145dc8df3109a384431893471d0e49b2099cdc7160603a46c2413189463b52082c4f90d020412097c9250cae15c2083c1070d1e01ec5a2412d900e21da093c441190237ca08cc39d1b49045690b86628227390c9658e34821301f4084410f830a4ab4a69410d830a4ab441c41098c6e21ac29641018c6e0402083c1cf00ee1a3a082c51112cd0406340818d09f24a0c60640ff83fa30e207ec1b90fad03ce40192eb0e5900e6656803881bb1304a6c40bb801e02ea069c71f167d02ee40f8b4e814b1c7c7af40a194e6003c4e9409f999e003c5f54095962e003c55d406f95a2003c559406b9992003c5f24069963e003c55f406383ee32f2023c4bb0972323a020c47d1ae900fe0ae83bc807300e49f28dfa807320d49dd8cae800b00e4002803f06ca01040a482c5077d01060208039000a00fc1b2834f008e0dfc1df80f3029a10c44204047807e0b0c01c40418072001401f82bd064a0d941dd403f807200fc002837f008e03cc020806b00d24fcc9fe884100c611042a391fb00de051c377406f917a03f4433406ba4321c5c03493f30211011e0208039000a00fc1b880470a8e018e09f85fd088204fc2fe825b11fa04640694047807e0104023851700720014034810508760b02020c039007e00141bf806b01e601a49f980410eaa2102020c039007e00141bf806b01e601a49f98041053221040f1833f00c6456c8bc834b230101ae03587c50072001401f837f0f9e0a5c03789bd04b621043aa8e7f0dda1cc43238095084210ac3ec944f071a037204ac03f00de26f401c800506fe01ac3e788410eaa1bb43e2829706e2096c0a0810d012e10843ec838d128501ae01f806f137a00e4002837b00d2096ca6694030d7e1b343aa806b108101be01c800506e2151c03782970df200e412d80950dae1b4c54340958df200fc01c825b084210ec04a91bd092d01be0028039007e01a4a01837f0675019e33e828680c70adc3ba405991ba044a020c31f1af100fe01c8005087e0b2c10b833a800b00e401f8059058a001402083be80b300e401f8063000a01649fa93f30e2a0cea032d1b126e5016601c82c9007f00140208039007e0efc02c89ef01ae17d4032812b124e0ba202cc94b078e03ca01fc005008200fc02c8327077901660338059020d019e01f8059008200e412d8d450baa13c437b94350f4e0b0c221889304a217d201fc005008200e412d8059007e04bc47085f525ae1cdc38a876b01fe0404052403f80b200e41618005008200e412d812b0bea4b5c39b871502de216c19c85470df22a1a002c0050072019c1628367021e00fc020825b07821d2c3a48ced00de027c3238b790fbe1c64093409f8072010401f800500ce0b141e0874b0e920d9c03780a103da215a037c25b06ce043c67682c50d66552472c85d516f21f7c33688f1052e3532033c00500ce0c9c02080dc80cf00e40028367021e0d8c01f804104b64ad42fa88e112fa0b0c1e0874b0e923514aa485d71cb2) (ReplayFast.packedGroup 6 0x47a40e981b3037218ac3e289c7001e294a013c6d30dae1b6c36686c5004e003c33d81d5950e027404b84f1003200ac521949f035229c4a138f5a804f027404b84f1003200ac013802103aa093c1228a430c86527c7f189db13a2271c03c81b91a9e27520eac09d012e13c400c802b004e00840ea8a43293e06a44ed89d5258a27420eac9cf1046055a04ed0210596027208bc4eb00090276125809709ea1b4c27980270d9a008404e81170b421da40f090fa813b025c34b937700321b4c36b802b0d9a1b1401092d30b8e1a8c3a681d5059a0c7c17883e313ca1fec41d8447053e0274398892f088a280a166c2cd088e0064222951283ab13c4362809725a61b4c9e2874d0b8e1a5c9bb80190dae177401584f3064a0ecc22283df03aa07bc3e99069130a291451f8a3d1386061c50142cd8032009c06c42cb8dae08fc7cd42c9859232346ce84b11b290b2616484ad27f50b2666384af19790b163f48c86858306e499a42b7875e1e8213cc83b24b509c66808279001e09c2159ce3b001e315a156c00f18a50a76541875114ed0a6e51c800f13810a66503800f136d0a4e6e584871c2d0a462488485091630e2143cc6f001e2f7a140ccfb001e2fca13ccbf908fe2fda138c4871a2505f6364817d0acd09be187915c840f081c17a922084cf47942378f970ad20c62132c1f716ee4d8212bc5b70e3e2252102c205012e17242cc4251847646f2126c7f50aa603a45f442479176414a11ec66f0cd21c2c795423b804a005c06c857684670fac20b423181ce1232114c69309a65052111c4f309e21542063c647018d07aea0588b306b107663a491bd19da54720b8d33303b1059e44f8868811b02340b381710b92507a0b6c5150a32174a0afc6c307bd040e013801b0026008c0814133a23e0fb48c94121a7063a049c04103a9a2257a042c4870679019e69991e7146500768fb92aa80130074a948008803b0024944801d103a003c72380851b9a288c71e4009903a00240078e1900ce098c70a4067801220740078e190f820074033864b0cfe18b422292d7251a36ec3a78d9503220e742e286a11ad6335c49e401d903a0024033800f003a04cc10193c5255a04849448053033a2a0c0818b288267003c1318e18803b019c325881d037a0024007801d25122ca40998eeb047a32dc64184471c8605b46fd8da91a460a142d88da90eda01041cb915702a2451200ec0670c9620740de80090cfe1a740078a611c2a2c5c70c823d08821114223894b25ae4a346f38dbb1a2612743a78d9503220a140af801d01261a7c11495431c26384411187970fb207ac48b85028447071c96b81c5838a017a00ec009001e207470c928d1b2a019c2238d1314c2111453184411bce0a1496b864b07321f040de869b1c1e007438f862b165e3c32100c4471a3d07fe0c88a92827b01ec4774103837a08f408141339c32088c59440098012096c12f8067001e54842228a39078a0804131928d14f62cac513819120ea0a142238a06801304cc13180088267019c004869d001e17dc0ff4009810a04f411987e900121a740b481fb00ce06f4007864b12961f04946849d0476111c4f38133090e08c46fb884d1a4e347c1e285f3050a1e744364231890e07ec118413382460efc6da8d851a060e7414288a51e0608bc5ba8133206908ee0fd867f0d3a003c0a385c10d4224e4237823b090e21bc20a423b801e1a742e087c1024637246c2839d0bae129c6e289810196407c1939186846704f404281fb001e2084a878487046308ec437413d846202143f4800904661a7422581fb00ce06f433f800f12964a3496b849d088e279c3a78247047a08a400284871a0237246da8dc51b0a0a141cb85d90b7604f49e742478896003c3d08b03161e2be456e83bf072e06441e28462827b233c456841706aa0f1422f8dc5027a371a118c0670466192434e844b010a05a40de869b0bea110411e869f045208c47b480970ce2071c06391bc8467080404287e900121a742258067037a1a6c0078233134e0014a3f84871b9228ec2538db51b0a192c22387c125ae279c680801d050a3c24315423384021fa40048067001e1e840348b0f0c96252c3e0928d25ae2be422383c71642260456e83bf09f20e5c142913e8403021434e800f03ff0014243950e82d310bc0024085888a019a00ec1bd047a0804389922f046607fc042817b0796007428e8168846308f463c4229821619d20eac02b09e24f140d7416d8d364ff44629474818f1f0c8d9406783aa019c34e80c7049e08c4123821b02da1714114424783aa019c34e80c7001e093c33f8aab04362eb4086826323ae2ef411dc46f0b8a50c2118c1d50d3a031c3f24229801e02549c98b0e83ab019c11886350d3a031c007867f045217d40ea9522845308c4033869d018e093c45e85f5001e20742e28d631c31019e34e80c7001e093c0338b03172608a41e7800f1b6a17149d782631b9108a6033800f2a1d07569a391e91276072e2e2923e818f031c94480c704c6019c06387e9001207540e5816d0b7604da0eac0c72512003c03380c70fd200245d081cb0cfe2eb424383c5045220e45de862d129607545dc94e5093a2edc9a7891f11ae11d432a88968453098c06341d59062191c3e087df0e5e11220e5c00f00ce2e4c06387e9001236d41318dc9275e))))) (q (q (q (ReplayFast.packedGroup 6 0xbc4168419f8b5e067a207c5b9182906a60d4840e88270aa47c141078246109c0078106880b104c7ce407180e200b219ac4050669109e2418590883311146e64415862244c2209c3111ee90fee188912e87df00245fc40ab8e6a02aca6043e39cd639b433c43db9cf639e433c43d99e5a3cbc33c437d85aa0df21eac291073212242408c2287a737e40048c3287972c9c0048abc879332bc63d8cbc85d720ac3ef42c98d360baa023c2c9096e0eac02343c1808e0b221dec64705bd0eee91f91f705810ee64118c4283af47fc2a280830bde075a1dad10f0f021dec895870922590ece2dd8592855b16ec2d882ad0b7616c471b43b185861c6a1d1c00f169d0e6e3168c030b4d0e66610800f1b750e5624c800f09290e4e70b800f18790bfe17f94fd18910e46101922108f213249e440d381a62d120bdc64b02f50a4e0078009052600121c6c2cb08c10c0e8bc90130612459a176c7bf0f86064a006c2ed001902661818098807f0c0c01f401b8606006a103c207001905fe181817e85070c0c141423b8476003216fc2df001905a618181688207040c00642d185a2003209ac30302690e2618188e2870b0c0c7c24383886a00321c0c94500190dfe18194e886fb0c0c569437b860630121bac3030d510dc618183fa85430c0c150436f86062ce21b6c3030c9d0da618188de86b30c0c6af4357860635e21a8c303180d0a261818288869b0c0c8a3434b860631fa1a1c30315590d061818744867f0c0ca31433da986003219dc30313610ce61819230866b0c0c91e4333860651a2197c30310b50cae18186c686530c0c24b432786064822192c74900190c8e194800c86430c94006427384e6003218fc32300190c76193800c86370c7400642f385e6003217fc303238509f6181827c84ff0c0c13f427b860609ea17ec30307750bde18183bc85eb0c0c17f42f18e96003206ac0d500190bb63f587fb05bd07663438639255a1eb49e287a705d2319c02987ed2622076428042eb839252c20c9c19300190ba637b87b71ef50b863f1822885bf1d2c0ec42d98dbe30b211ec23d062a0c1c7a2423d9e8e0c3c7c54019803208f20ecc01903b10b4600c838c80db006403642cd80322de20bdc01902f50b2e00c8cec858b00644494111803204420f9c01903e50a6e00c87a484f3006439542518032221a111c0191db107f600c931483ab006479541af80321eca0d3c0190be1069600c81a4832700648de418980321b72016c0190059055e3b98fae80371afc36082ff00360a7a098cccb001e2f9a023c047298e334a06fc0190c56205c11591e081b3442c18b90068143149c01840898032031c2f840258032417c00fc0250142294451c801f04b200a400b825f139a00244f881bb01b204c453d81af0c5a064406f81571506252c24e80890185055e4e68191001227c482e8a72826303640128a3904b2097c3d6827881bf00244f881bb04b2096c12f92ad20ae41448278a7b07de104c31680c281b300944e6801f001227c40508a5114721a74014801704b6097c0d3810d0492075482b841320a102860128a39003e1a7412c8029002e097c22089cd034e00241248ffa81131e5c41d40259046007e04880250052007c00b80d9001e0284448829b011226440c987e91a86228c63d92671366272424e818903f204c44ec838f01bd028600b80290112069c12c825f05360364007899120d21e5c012801f03724ab44ed87d70d020282044c0d9001e064c3f488a3047e26cc0c48441138a3bb44bb81570111062612e825f03ea07f423d89c88113006406c829b001e064c36c86cf04be0224245847f001a2724128936f0f71055e344838f0746055c00640d9832629fc51c81891312273411180d913e21a241658a612a42121c0fb84b324de21ec23782c510de29ea165cc7b29a229442678a27097a29ca111ca3904b200a400b825f034e3fec06c8244831329fc0c48a7f04ba097c77681d5044612742398a60844728e44e6848704ba00a400b825f1342069c30981d48327074c0488193031327c406cca390052005c451823f034e2734120823f131226840c48259002e009412f80a101b2032c7e78fd307ce3f520c9c1d31472064c04882590052005c12f81d50446386c41d88288447074c0c981d52a4206ec4e68a3901221eb44518a7b048606444c48f4314e507564e68a390052005c0d389a115924ab453d41d3903e072a098c47f0261064e0c981cb9506003c4f0419384ba097c24e84730326298425a84bb14a227c40e487c529b5064e12e825f093a11cc00784a51391037e0528017004a33c406f815b0475055e00c86d90d9e553c12840a584ba064a04ecc11001e361204dc757182102663f79530812f0c5c884402b87864882013c689293100667df8019012e172c9694019813a00644d1800f132500860c681d080331b4c36b86db0d9a1b1454380210032009c4e7809d114609144fa851a804f0614278800f0316062453e85f9147500864bc800f1315006604e809709e2006401586cd0d8a00840138099013626e403b81d123d224ec0ab8a43293e06a44e887310149055e0ab86050395026e0108019013a009c04c86d30dae1b6c36686c5001e282403b81d4804f027404b8697003217742798021004e01cc04d86470e5e088c2d185c702ae181431a86a11276) (ReplayFast.packedGroup 6 0x3442e982790e26552c21f8447051a518411a80b3251202241ee80e581ca065e0cb8ec307e63be20cbc3e907ce3ae2061c447048902fe0b6871a8167065c4a5406f84da01bc32186890d4e034c2e987e903a204b467587a30f824f040c986b102da076437d855723e21a6496b80b300ca07942f081ed0446252c5be87af06461e5c12292891a861e2c11a80c303ea02fc12a83af001e3c9423f8c1284db190c3e093c119d604b43d182c480df01bc34481d119d604b41368a650e7a1a643f4894b04460c02136c68904c6190c3538ceb03a2034c09680d193961f6496b87a303261bfc2e987130aad01be32187c12782034c096865f0bbe431c35381fd00de06b42e9406fa18e190c675812d01a2034c33792850bbe1f049e082b90cbe47c40fe8b7d0e2a2cbc2ed85e103a21e5c53283cd0f5e01bc21f82e3088e231c11a80c303ea02fc12a800f075e2d0460c818d1d7d09565c18d8d081e35546d2423584f6119c04d8dc91aaa36d20fac0bf073a3c9477a83f31d7d02fe2ed87a1015a063476387811d7d01be67587af0cde4a141e680d30cbe47c45be81f5253207b44978281046a030c05f8c7100dd07d62248d430489074632181818f824f049cf92d6827f11742548315062e3bd2079c13f0261034e150864319d61e5c09687c10d321fa434488a3030207644a592d725a6088c3d787a30c123bb42e8849d0e9e4e7c2d1816102b6053c2e581930d621c5438980d305c610fc139827709b601c431581b3080611ec0fa80f304f60ac40e882b71832213462d9489013d07465a38b3d168222ac5a440f3801e03cc2358bb716aa28ac5c940f3801e4a7c07940d3a5ae1d3c4a5849d0fd21f0434c844918f610a431580d3001e050c0e880f3909a09b404f40d384aa09ec15880f3056e2cfc06983ab1e5903ce60c8c5b013e03cc61d42b791fe06345f490b302610ac60358c4d11fe2d12150c8a302ca4b4a0a1c46b16ca2ee45db8143177509b650c8da5152a38fa12acbe318862d0c60a8c45036a157c07885a925d9074650c813100d6095c637409d84f6026c04e8dc51606285c6504197845a09120cac969077d04b6482801e81cb3ccc77d83ed1d89030e7578ead07ce3aa205fc0e5001e15fa056caab001e2a8a04ac8010bea009e348881f131207643d080270f5e10ec82a8c67161e2c5c22287e1155606e455e81fb24f621941338b20804f207c0568aab111a02543cb8689103e02b4555925500de2af4581898903b21e8496985a303763204260887f018624642ff862f00d2009c591931b1641025640f80ad15562af4581898903b21e8463384410fde2c3c46d8094815b207c581898903b21e8432181cf0c6202b455e81ab017e02547e293a3161e1e5c3e281c918ce1f7c9e08018817f190c55e818d0fde080c63387970f5627dc49488cd106e0b04587921709924db4a9a8479078610ac005843f039e2b740e883fd084e0ac475f82c8815b073c3064075836a2b24288812d10dd01c6338866d017e01c2017c02f059e26f2017c2cf005e0ca4190402f859e176c0d6885f0ce219bc1f2840907fe102c1908075007a11ec017800f090602b479a87831d3a3ccc76282a10dce347c06781791c6201f40cb40ad801e176c18784891d423a2c2f28e1480eb1be4190827f002619c433780ad06da0d7423b402f8df209fc01786710bb606b442f866f04aa0b9423d826d1e6a1e0c74e8f331d8a0a842778c4d17fa02a40bc807500fa0652136c5db061e3a847458ea71d3617942288c3a82331e8415b8118835b09b40d6428d848a4d9412441ad866e06b414644839d963a9c1068f3e890319c433785df0bc211e423d84c907bd11f600794f301390a36308861b0aae19bc32f828c88eb0eac1cb8c1487130b541c44471807a11c474e83071d2d11c618783091e4911ae5de800f1695119e04d8b9286170c2c747445f88ce440c18b845e88bb117425444678b660c3c22f44539ab20c2418a916884df114c13744639ab20c1c8004435a00a10d480c44618606114c805445f8b663ffc1858fec88bb3a5c1888e8e88ab45f418b911288470c447f742fba2d60bec8be40d989260364187830b1fe9023e3ee862b0846023a229c315060e3ffa226d0ad062e131a038c61f0c361784038408b8116114a028c6f900a209fa04bc5bf012e0c3c22644539f923f1c1858fca889b0c2c7f9443d8dea4e7221ac307202109ee04d8c22812f025c802415f84f609f400a815e873f4edc1cf84331fd20ad47a34433862e40c40928f6e88630ca42a3442f8fde34bc9b64235846a2fd2216d34f1ade2bf2074c73d2739026e007809b15720e644118c2d25a64b5c13185cb0b9a1d3c6158c29184e0414612409b801e208c616812307321a64074801f001e0ebc67587c125ae228c11182450e6e069c38a87130882111c0f783bf01363c0a1ccc00f103e30ba074c00f085e03a42d192d281d3007c00780e91852207c61787e90f82484467581810f4607f2074c00f184e003c21686091572207c61787e90abe15e434d801f0d124b4c0ec8ceb12964a24946921111464de42e98c2b045a0e64608874f16fa0d4419280e9011216047568eaf122a114c22a8c02885f208c616442d801e207c6a18c2e82fb19b40be424d8246093209ec5c302790b0631882c08857097c3c7818885a3)) (q (ReplayFast.packedGroup 6 0x69c165897102da06cc3158e6f12e63afa043c68312a501fe06483a71c010136022800f01a6075c00d807100ca370c6e48dc5008f032c216404583ae006c038806525a6003c2e580451b8637246e2898f1b8d011600d81d7035601c4022804725a6228c0ad81650a8e01942e5824101e61074007804d00fe38fc5de8e47152a2ba46d2833d1c2901fe0eb806525a6172c451824101e601140ad81650a8e006c0d58071008e0134007807f042a2eea03fc1d700ca4b4c2e588a3048203cc022815b02ca151c00d81ab00e2011c026800f02262b2431881f70d262014133807590ca4aaa026c41d001e38f44268bb915d22b2470884c3151a3682023d2d31146056c0b285470e7a003c356939d019e1eac6e28c6706e241a2022c1d7003601c40d5806511464b4c007885f008a0ce402680470482172c079869303ee01fc0678dc51c7a21347178e37177212442ec863100e901fe0078fd71faa124403f4047803601141948339009a075c03881ab001e034c06483a7059e3f42022c1d700ca098400d80710356228c969800f008a034c02392531e9a01a47a080cb1c5e2ee468d84ed03621c7c0b382ba80e3003c0868858808f228c122801f25a6190c34a827304ea0b5416b82bf0ba6021c3d187d3032602fc0b6858f0b0e494c13b807101bd011600f88a325a6190c12085cb01e6011421f82d7008e1e5c17687de808f003c11a80471c6249a45db4047801e20e40238bc108d62eec0db8bb8808f003c31b92691c8e03746fb4045a5a6172c451824101e6003c22480450f2e050c93481b51c7e347c0cf8e30808b1f1496988a302c2053c0b285cb0482007c3218695001e319c3ef866f0fd61fbc13b81930e161c3c3848429070e01040229181228a41048b2834508f901160238fb922a6466c15582708037019496988a303ae190c34a800f08761ebc8e48c671c7219bc3f6801b04b21be422181d5059626f422287df2186021c7a687090e1a4e7402282770642174c06f814f01e600e426f838b00823ee48c29153209a0aaca86401b8f5e319c3f6866f074a472421d806525a6228c3448695088611147a680ad018e036412085cb02ca0dd49ce84df0a8e47b400d833e81b3003c069806906de17a40648f46818f075c3d7864308764724222817f0886319c3f6866f00ca4b4c4518695001e0bc40ea82cb0fbe430c38480870ba609040b2814f01e600e426f838b076a01048c29153209a0a94a8640879c72319c96988a30c86172c12287ed010e0752056c7af18ce1fb43f58e3925a6228c321815b0dc20d642e9824504760bc40c98087859614643ef8edb0e1208ac2d04065a5a6228c34481d7001e4ac406980d9015a0d6403287af04fa0bc40c44065a5a6228c1ac86892562190c34a801f010e01940068c6680cb007c48587970f46064c28a87230aae07b49b981ab1ea6008c21f83df046a03943fd8064810f007c321827d0f4608940438192815b075c00786892562034c06c80c704fa1ebc056427d84b21be414c40ad8c86089404382250f561e8c12c819304fa111c21f80ac844b1e8c12c872f0e460da40c940c78d124ac40eb80c70e521cbc3918189003e089414c41898f5e0a64222817f84be005c01481a8818f075c00786892562034c06c8643018e06243d791c9088a319c63a84430aae55640bf8a21001905fe2f4817e8313036400f829d0d124ac44518695015a078422381ed1dee186c63a80890f46062214ec6892562190c3e2843f0fbe08963d181a70313064c2f4873d0a8d02b600f86892562190c00784490312319c63a87ef001a155c05683a707aa0b6c80441898356007c00787970f4608d40c98839092202b47ea40c78d124ac4a4c88a325a6190c34a86bf0d961b3c3e185152a96031c14c81ed0f2e1ebc2e881ab0ff606242a389b50cf21784112829d0eda0de4909429d801e02fc14e82970081062616d83bf0892484c14b87010e35036637b9433002e0a643d1804f25a614fc37f82b1032606249cf873d012f03643b98096856350cc00986892932156c37b801705321fec3d787a30f2e013c029801525a61504299853f0dfe168c34a80c70cf20ac4223843f044b0f7c0728234818f1f0c45186890d2a19c406381ef044a1742158c6950cf20ac438a829d0ee63a8c763820d1e750ac600782b705623b1c74583e108d90ade0078e9d087211b2158c00f041a0f8c7478ea3056a0fcc681429d9d4a3cf41068ec88533190c63381d506ea00320ebc6430d2a003c2ed868719e21eb47d38cef00a6076417483a50d9e096c12c801f2622110c0eb929d29320a6414e91ed1ea90abe27c8afd1ade0c62150c50714c9074622f85b2831b07440c6428d88aa403a140c0d3161e01bc4a58b27093a098c3d08abd0502064456881f7037608744178b2085030254594806f079503f63cb80fc84ab1e5c29a410788a6118a056c49f04a901a60838427015a01a4007807d0d1d09e63f7834084db139c0024255957a033462141f5855e43ca0f2c1e522720a9c7ca41e5856a0aa47be41d183a245441538fb683a30ad4209418da25643e41578f72825b0fbc69040d3812a2ca2068c01f0596110417540b3831a06c2037c06f04da02ca037c94700dd02ce03780d319d61e5c09686430d320bdc1df82db0fd2484420688a303b24b4c3d783250326) (ReplayFast.packedGroup 6 0x1c07c4075886a34dc6ae4065860609bc230406380ca07ec031406581fe2f8a026c1490b7604c2022cc33050a305201cc9511a3500b621082bf02bd006e419801b103a00ae0068c4a803b34840078bfe80373124006c019003a006c007800d0f5e03ac6e5401b803a0064007800d0f5e372c3d68e4503221a0c3d1801b02921a6c0488e490ff60c940c980050526080c1c08da70ea600b40de84470cb21104223864b1b4e02443d78dcb0f5a39143cb8155097e19ac015891f0bda13dc32887230112552c0d6951103d2065a015c8ad119e0d5420b82e5005500b60078019003a00343fd801b02921ebc14983811b4e01146e587ad1c8a06443cb8bbf0c6227dc48f8929122620dc016935102a900b645e9217049e038c085940b1c81003600c801d003605240168039001a024422281bd0882192c34d800f1c920c9417882930596111c3f783810fbe1ffc6d394190cd62b8c32f8d7d0ea6455c2a48b62801b00e4022800f0032007472486910122006c0a48bbf001a3914026832505e20014165820b00ca38cc32383bd0fbe1cbc0358e1705261f8c21d826702aa21948fe406b8d9601d2032c019001e007400d8149012200e40068e45009a011406583cb177e062c0168e49112e095c965934f0caa2104720891f021622fc0328e170fde0e0490b8da702aa1d4c25f897480cb112c2218292801b18f49e2868b255a01940298509001a1ffa026c00f003a00645df8039008a00b4048801b02920134323832505e200341de82cb0d961f7c397806b00eb0a6c1eb406b9c721764342800f1c92385c14981fb0fc60f4432d81551c8206e44578a3501a50136007801d00322efc0c58045085a38ca01cc045003200740078169019e385ca948e450072192c3238bbf055e38ca01cc019001e00740b48e172a52391402280cf0d0a00b40758dcb007221d445885750cae11140078f97177d00e600c801d001e05a470b801b029203ac6e5826b02aa00b472488d512ae110c42083a1007211143ef8bbf0c5224fc21b8da68073080c38e86ed0f0e4e743a99535099a369a016c01b003200740a4800f008a16dc1d985a91c66390471c88ae803b006c007800902dd006e007801b005a19fc410881d255a061401c8bc10c6a007435085bb0089007631a801c8073006c0168821255a061434587ad103a08640078ee308823734a9181bb235e00e40428e18805b006c00c800f1c9239143d6868b005a39043a8804d1dc611046e58155104e46bc70b404d801e006400d8e450d161eb431e8091177e013485c4069a3fe4ab2016c019001e006c72293c5255a014c016850900cb1bdc9e2402d801e00640168bbf0036391434587ad0c7a0244026c045009a1274a4387ef276a0482026c685255a06143d6863d04ca033c3d382de805b1a5c00c800f003639149e292ad00a606140488441033a183c0aa81bb009a35cc2898447008a3d0c06985630b92265c1028111005a1d040df875d0719013600c800f003639143d6863e808f13dc05e401b801e006c00c8047177e3924022844102aa01342ff80651c821d442d48c7d123a220c6404065801e006c00c8047177e01343178e33008a11040aa81bb0c1e1a0c72484451b9606447a180d301261ef40fb8c81017a21ec43e84f708de4794901841b0bd901360078019008e392400d8bbf088205549a0800f003600640238bbf009a11146e5404d8032011c007801b177e392422081550f7a06ec3078683032217ac00283eb240a3202023c045003607dc00c800f0b7618b440e932b178224dc49c811f08de479402384412a4635a4570926f1c32035c24e8383297a124420c4047801e1e5c3d793570322373200dc01b008b006400782170565006e318818b269206d40fb86930032003c9b0801b08de47941338f97063220142b591df1c91006e318818b00e900660eb800f0d12019400d80452a9e034c00c8047032237140078dc3030e111c6814047801e391c0078e31008e21fc42a884d01da0802023c00f253201346674019801e1a24022954f01a64a6400d806525a6075c0238069109a4a6400786830c5e00643f78c670f2e17ac48f811f1c7a049c66540198c5e1a0c344954f2532228c0358871111217ac3cb84410032079c223803909be0e9c2f4907e80d71a0c94c800f00d632848eb8cbc80d718bc34192d30b4607dc1088213019200643cb85eb123e249408f91f900d6111c138406b8e3e01ec29784e52619006600f88a30c86319c3f682f103c2111c00c80d080d3075c34492d300ca011494c800f2a9e034c71780478b46003c0238e3500d607dc932886d023e32042208df0808f003c0238ccf1c8e07dc932886d023e013664084411bed011e065868511964d3c27c812e808b006c03281d7001e01c402280d3010e032c023846b085a2eda023c00f008a034c04380cb0d0a0134451824503ae006c038806525a6168c02387ef18ce1e5c0348e3100f201fc1c0811910a101a60658631048d011e043804d001e011406981d7003601c40d58065008e38d40348e30808f032c0078079008e38542438e5e810f0134022800f01a6075c00d807103560194426800f015a38ba034ce0f1f8a021c6f8843f00d102b60078bb90d06228c122801f25a6168c3218695001e01e403f80871c221fbc1c08c671b420c941788797073a))) (q (q (ReplayFast.packedGroup 6 0x1fc0388afd006e13e418a82fd21a50236023801b25ae1cdc22283e500fa00cca7282632a82051ca3f894b000a110c21d808700e201fc27c86a11272243457e8037273a042c18783170df2441201bc4f915fa15bc10680370ac230cc5fc8b432a16126a043ce3108d6336c6fb407f952601c66208df1275e2eda023c07d0066006c13180470072370c13d8dc900e22a4a023c03329ca006c131807f18f62a749448039008e361203fc64b0f821fa400280d107aa1f7c178844725c501f601994e50036098caa08147129612743e087e9000a310c0048131150a19345dc81bb0c9611146f9804d18f652ec06540339046003c00d807d04c600ca03ec0850b6e313a019c07d011a023c0c2947f001e006c042809118c2252c96b84f90e9e00cc877822700fe041462e407fa5ae1d643af81a71c7201fc2cd86c31a7a31d2019c01b128e4b5c00780050bae173c0a8816302ba048c0b287590ebe40b47f08f67034e029c05690a9089a0bc40198d3d21e101f6046808f28fe045c007801b0d32021463087c125ae13e486991871e52175c2e7858b02c207bc7ce82d9169a092403e8443010d023e0078c4e811b003c627801b022e003c042809118c21f0496b898f269e1d3c62e892512521d643af928f106e069c3c3871d0e3e1f7c00e864b087e2d34584815480cf07543ff404d803e1a5c3f4894b0f824b5c13191f3093a1d643af81a727821ffc71c87df058a4e7c32f89f3038e107c022844716c604842898a0f03de01342688195013a00e41408da71bf22294690404d8ebe36aca5588af288603540468221071e011c01c866b0471011e6e58dc504f632846e480b51b6901163e087df04c606ac224872f05ae01145c98dc31b8a03bc9b5827b250e3722022c26328fe001401c810d0ca241bc1fa909680730f9400287e9011e02f44a59211088e127401c8291022618b40228c331872310c2dd932b01a224dc3ff811f05e2197c6b4812109b22f8a022c487001238446f380f30b7628a201cc039153a252c268808f088e0f943f4849d0c961f0405e801f000a2fe46198be3182a098c0dd8c470c5a011462181e100ce03c49c88c410ffe181c6224039953a252c268844b011e111c3f49211078e127405e8005008a50140f6811304961fa40c8803907920a1c647804d050a0e5c83c816520e500e60c887c103ee00e46c68df311e616ec0ff8df51ada011c6f8403983ee06449378a310072046205ec441011f023c6a18249087e0112047c94b093a001413181132a8218b405e84870012023c54e80bf17722d545d08e5d170502fe004862d15920f2402683ba817b18b46218c33017e2d0a047c62d2a820f9424381371bce02fc5d640459046044c00283e51296011424e844909960f3c079806303f22d0c2438bac808b00144118113008a0f9400f92d70f82110417587970f561e8c11181fd055a4cac6b580d1126e064410d811f186630545f18901188901163f4869907ca007c37686b10e62252c96b87c10882192c3ec83c7273e2cbc1688045153a550c29d808e808b0f9400f92d7165e1bb49cf87e90d621cc43ec84410f82048452f821b1d6a077c022819120ca41441fa8039209e288ca9d8e4f06420234140404597f202f4022823881e34b5c3d587a3044607f460a8045188a03c40f541218f82112417581770c961ac49228b7514bd046643d887d23ca480c119935482270014131894b093a311caa0884d0b76121c004809f1c2a2a7463d8da51bee53e443e811f240624dc46986a10c0211ac22392751a3d0446142823880cf019c1fb8a9281b31dfc06c410b86ee0cca07fc027003500f601e8733061e0c2a07cc1f1078103de07b8133211503de07b906d07d2446a07bc3f3210d03ce65e848717c503be13d809b0012372a076c6e505522502075c2cf0bd20c7a06fc43b28050376292856b09f623e2016c3ff005903669cd828d06220c547f840d78d162da42c693ed05063bca068c01b0fd200143e0894b24221ebc13187ab0f46127400f81fd0572550406580851046305462280d101ae22ac5f140d180361ebc00f87e924221e8c3d581fd000a1f044a5849d0572098caa080cb1046311460a8c39188e09ec042879700c6115c9958d6b00ce24dc0c28839188222b434f80d081af1ebc002801b0fd21f044a5849d003e48443d187ab03fa0ae41319541019609ec4118c3909ae24b46228c15010a1e5c623932b1ad60e6c49b818510721164456818302f603460ba8abc8197003c004847d00c6031c0648cbd090e3282064c1a12951031e00794f48187110c2f440bf8b760eea05ec47517f102b619082cf05f9024e30b92fc804f009c39e843d004e007c0ec806f18ce0dc413c8013067202b49af9069012502b60138c6704f2004c19c8371114601bc41d8093873200346114027a5a6228c1ac802711464b4c0b285e9087e01bc049800d004e228c969816505ee17a425582dd059e025c1b581d08127228c969802702ca17a417b832f0fde10fc09c84cd0185009e218843f004e1fbc2a38339002a319c1c8806f0df210c4969832f114604e427180c3029e4e7c15f8386804f01bc006854706fa228c1ea80930956019426f822f048204ac0138ac4812710fc2184089989630cc2608be2810f0074411812c810b0ee4159407f8b3603bc0fe400781ee) (ReplayFast.packedGroup 6 0xca404b802f01be0162017c01b240201741b18473057a1be413f80150026004419493ed06ca17a4017816506ea4e74051829f245650f41044007812e006c7a480b900963e3412c86f90152031c091803b1f020af4028832904fe3d6400891971f621cd402e832d06c60d947d48f51014e101c7d980ad1096229c055844b1eca059402c8fad0f3615ec0f9859f28b2001a056cf59012e3eac00d920f0ada15ac05640a79f1a3e9422d82ef115220b439083491f65017600d82bd05f900ee06380b91f1a012c7a480a71f4a032401d90df1eb100ee7d9878d012e3eac37386f909de00ec0bc83f100ba17940678199273e21847d8873504a5032605c804b0692006a053c0c70172012c04b801b0192101c1a180a6819302e402583351eb2031c37c8f8d012e3eac7a4801b1f66179402e80cf273e3ec41a385fb18320edc1ff832880bb025c7d58fb3024602a437c801b0ada23dc4238f6502ca05347d68f51068a017407a857b273e3ec2063c0b900960306038801a817b0b742f440b9813a006c04b80590172006c05e80bf876e026600d800528f2026463340bd80360bdc1b081571f61029e05380588173029c2f440ad9f5a029e0b28f64812f025c05380532559029e05680a3014e4c42020c50b001e0102056c0ad0036030c07f40ad8036251c17b40978dee025c28240a5a26e0c347fc4097814a1bdc026853f0dfe006c9f4939f012d02963578375065e0cac05180a700d902460ea837e80c3155c01c401b8036001202ac2ad056616a4720800f18b9006e02a801b25a6056c4514055a1b6006a026d2b30009006e0568547014a487c0528039015a006c03a80910172149c026401b8036018402a80938b9a001202ac0ad0a8e1be405a80ad05ae151a026cf4906123e3200dc055070a02b417d8093014a00e400d804d0a4a02e680a830922d102d61ba8730814b018405380a38d120012049c055015a151c16b832680ab01840b580ad0a8e1be42388b6b014a016402a834d243e1bfc049863b244a028c0ea833104a2069405c80d6815b1cf404e80ad00b21bdc9ce40ad813a1cf403080050b9a00e49ce93bd0dee4edc3c08090814f4ac4002409fa5a6001204ec6ed01d10186042812b013a151c39e835700c2006411b939c813b1be49ce8739000a0114633409b8dc201aa04acf6521ce149c871409190923e62047c797004314d43cf802080b3155402c8038811b151c748813f0269021e2898038810b0214004806f01a502160078009012a01bc562407f8c8200e203ecc5f001e390a038c2cf0bd101ae49782e30031017e11e8527020d013611e8f990efa3ec2023c443003100e60238039001e00a46284047903e00e2022c7af004d00e66208037801a00a60378008803b1c7c2e194fe8033002400e802910020062019c6410b9a3b7a014c01d001e01bc691401d97f201bc40f8c00803745f47cc852522f5002600480330c8e060400d40098066002401b811704da003c002801b010a00a44a592d704c631842ec8681007230f423f809b088a1ebc221843b05e22d3471c805f077a071c200801d0eca251c94680db18ba2fb4124855f04521164860401d82aa007449184db081a0a14457824f047100e696b87c10fd21a64323928918f62a745f68155124606ec01c85130ebe1d640c981a705e2177c02f862b0e5e01ac0ef81e10222007201ccbed18ba328c2d4946a806f208c004c033003600a40048e3b18924b5c13186471c8a00dc2bc91f3009a01fc02384450f5e4a241e98bbf1c720e4c0dc88af03f628d459340378066002400d92d7189238ec01480051c8200dc944928d05fe0e4c20684871b961ebc1de40378b521f0462487e919a207dc01b88ab1b4d00de1318e45129612746248005153a0e4c2438a191b9611145df4009803600dc01480090eca1d3c131928d007201142228dc91942371413d82ad00e1011600d80370052002411180330c8e1f049e08411273e252c1bb894704c61d943f494bb008a0ffc53280c100fa310c6228853188d01f600d80290012252c24e928d04c600dc3b287e929761d3c156807d010e2ee203eca8500fa32ba043c26316aa01c45de407d83722a148ef809e80531fa412f80170052096400f84450f5e492c0d44009806e006c0198009188619f44a587c10c8e01f402687590ebe11143d7844308764f045a18e3917f230cc14d950b09b622bc55e407d8036002462185bb182a00dc019840d188a01f494480d106a20ef203ec263188e18b43e085bb0fd2194c5f14009803600dc004807f129612743e0867f0fd20ab403e8e37026236840fb80c880ff00cc32387c1129615e402687590ebe011c26d93c1053501f62dd807d006e006c019840d00fe1ebc0e2407f8012006c01c8ca080fb006c4a5849d0066191c13187c10cfe00dc3a787e903ee2a14038846b1b4a1114064804d1c7d01c633f894b093a07dc0d08a850066191c9959141126e06ec4898c7d008e37d45d084450099011e0198647000a31ec21d804d018d00de96b801a806700cc01b8e330036098c7228e3b129612740028c49008e372c24381910726263c9448e4119a20134564864b177d011e62482631c8a11145df82570886007201bc01b04c651fc0198005028e5504a72807d008e0f94222808d18f64a2454e824908861a840438939121a)) (q (ReplayFast.packedGroup 6 0x17e82a800c807300dc621403381ce08c49759550800b017c0028038801b00340148032801b200440f800d1871024601e88a2811b048c08d408b82460efa042c1230489020e091811c8103172c04240798482021203ac001084901c6000820680db0004192406980020bc2032c51f0a0900e62ac803880bf154401c405d8a7e00e202dc54100710166299803880a71c8c01c40518e5200e2025c54d0071012629e8038808b145401c400f9c7a003c62c403b87462f0201acdfb001e30da019ce19001e30fa018c4bb05c100b600082ec804f00e42e68084804b18a430c81230002009401387df005a1e8c00f8192804f009c17c92d303c2093a013d2ad00a6077494e92d3049d009635f80250e4601a47c740258c4e188c30f8619000a006c01281e100320634021802d08910096365801b03c2110c1ee843f004a1e5c92887ad01ee08d2012c6cb0d9218a430c80248037096437f81d90011002e0008192800f1a643e5862a800b44a42a0808319e20022000c009000e0004002800b0e7a0bd400d9559273a1bd4675844301fd006e025800700020014005873d05ea006c0f686aa8037190432285888017002c028801b0a8d001600080650fde012c00580510a8e1cf4070939c8003002c00480510036151c39e939d0dda012c04686f70002001c04286f50ffe09e405b819b0d4a00141cf8f7b0066009c2218c75088a0dbc2ab8a55086600e403c8f468037002437c804b273a1fb402287fe8017436c003c00900aa0904018801b00a200ec21884710a8e2dac003804b00de415496980352562053c005403b813a001a018c00705ae006c00386ed00a203a42a3401b8096001c00d8259137a494c39286ed03aa4a8200dc00700aa056c0a0801b070a1bb42ce873b2739006e003805502b61bb4028939d0e7a00c2003c0550036056c0a980070d5e013c37b81c30092188428a837b00960242003c0550036054c002815b00a2155401c8007060e016402d825d0075016e69c85230a523e4202cc00500a2001c183855500720cec01d917522e614947ca403b80a2012c058873d124e09e400087ff137a494c0d782951d25001e2aa8039007601640038f9e80b3148c2948f9c8077155402e80388003155401c80050002016c01d85251f420c447bc403b882a4622000c55500720014000803b0a520fec003403b880a0012000c5230a4e000200dc01b001100ce019803b08464032019d01522420c4c8bd401b80b2014401993b70096023402a80d900724edc2a381610d4a01ac247837328fe1e043b9801b1f4500ce004803300ca01449de805f00e9019637c838880bf001401c921f277a017a02ed18d1f4214948c4405ba2660c448c6405980660022028c051009a059402ac8a30011014600480c3004d0136969800880971a24004403f8b8e00e201ec243010900be179802e80770c5418b9110806b04d407c84e100c900c69698030805f00bc004403180aa0c12017c6431dbe00bc36886d50d92151c0ad8cf9032500be36886d50d9201b42a3402d8f5e031200dd18f0a4e462a005cb630e1e1bcc1c34007a30e149c8c640058036001404b8007137e01640ae80ea800f001404b801b000e002c1b3802d007e0162016c367058e0bf2005c007070a001404b809b00b1001e002801b0016001c05e815921d1001e04b8005000e006a005c0970036002c02c80bd000a006c0ac880880170014370801a800f1b8402c4005805a025c0029121000e00d4005802f2005002e002802d006a00c4003800b20660494042803b003500d604c8031000e002c016800520660494042801b0e7a0edc1ad803d00310016002800b0062001c04b801b009a02142f482f70096049406682dd05860cb481b8035208d01360268005003602fc00c404d800a1cf4016801b05460bf41ad803d851210e2002c031001600b4003801b011600f407d8125010a013415182b5054e0bf409480a506ce0b9c387948d039a083c32387c5000a1fe476f404d8062001c005802d01160494042830d012e45a43758a0100360374801803b82ca4462005c031000e025c016801b001600ec1968365013e054404285e9019a014418680a5009a45a2028c0cd224243dc026c03505ba04a201dc01b001600c401682f7029a4462018c097003600c47e5803b069e0d9402c815105ed00ee00d80311f96025c01d8059203205441a58773203500ee003802d1fd63fe4153805b003600c47e5800b1ffa025c80a8a01070a406c38383470516226441e80bd024605440408525202d00c604b9015000e006c01881230bd200ec01c852705ba406201dc01b0062048c2f4851f05ba006c0168feb0062048c2f482f7065a406415182c31ff24f4c44d88e701d900c600d8085013e05947ef402d8182027c0168007012e405402e90190a4e024c01c402d805a001c00d803100760b4c2f4805d0036001c01680310076013416986f9016900ee04b801b00b21be4038812302a2410c823903727d24e7c05088b9207500c600386f9005a025c00d8125010a014404a805902ca00ec9cf90b500620d4c1a2916e806304940188d508077006c04280970076016204ac007024a021404f805d80361be416980930169014637c93e90035012e04282f7024a0d7c821403b82ca0252017c525009a00e2016c02d00360af437c827f0022) (q (ReplayFast.packedGroup 6 0x1f49e281b5013a004400780b9000e011a005c0050016002200ac009000a01e445140138012001434480930025002e040804c800b00140054013806a002a003c109000d00460808006801f13e4003400d903e002e004800b00de00aa005c0090016026400688010c8a004c451823f014a004402d8583014200546b3821d013e180c3058edf001e10fc01f8903003a006200ac87b001f001c8f2925900260034451800b013202942c180a1047e016c40080110c8a028c3f18edf03b2111401f809b01724d3c51983f107ee1192006c055000e003c005880101320024012803d014a191476f805f1a6202e404d844700320eb4220809f006e00cc006803f0141003e00480070d12006c00588010132025c322801300e248d476f87ff12664a6405287970136087c8f284471466022c01f800e8027002c04880988017001c02a81cf1002028c00492d303b2026c2ec8681001601e40408027012a02c405090b30abe0434018806a8017001c00480a303b2026c340800b013e004c02f801b017203f463340138146002440081d90136002c04f87bd005e004c00c84430172321499882c080272004051800903b2026c005802f0fc6027c3de81b90c62176496985a30d220eb403b8a1110c621a402e88bf125621541e2880b0a1e04ec05c874f0162038c3d78e4c8017001c3218689087e10ec3e28019017201dc059856510ca002c8f282550fbd001e0328038800b001c2238004801f01043b680b701064102003c00900de0064002864500020ebc34484451a624b4c451801f0172168c001823f00ca207c04e814b001a00fc003807d088201cc0f1884e801b1c7c03d862f09f2256c9a5813d07f2242445082ba800f001c005c06300a2014c033400780160182002c035000e1c740048001075e00a440f87730396003c321868925a60764001809d00260014005806100e6005400b87af001a1ffa00bc09d001e000405c80b50356008423f90930f2e460c055876c802b006c02f8c67011e02e2009c0650e3e1d6c00c8443017100363ef87ed00d20b2a005cc75008a1ebc3d18088800b01fc01f8004800f00d401680090d2a00041d786890036190c02f92d31146007c05c808518ce24cc00b86f500da1e8c0d582cb000e008c0058013045a003433c4013aa2201649de80e4801b19b42c2855a8017005c00d80150026013c0d18056800f017c00f86890036319c3d1800b1146021400b800d25a6190c21f800703920064045804300ee05f41ed89a507b100d601480ba805b002440f802d00320004037803b0396003c34481d925a6110c21f809d000602e405481ab006a0124340847f03820f148ca402d903e002403786430076072c00780770d120764969809d0c62012c21d87af006a1ffc50887eb001600b443487df23f2014c27c813c80970274007803b017202a40d5875b08fe3d640259090800b021c002406b80be02e2032c00900de207c00740638f46014c005405d837205c2008c44b00c90036008800c8047008c006405b8896018a02cc4810019015e217800c809f0454006404988964de2021c103001900be22580ac804b0a3c006401b8fde003200bc2030019005623c800c802711dc006400789920032001c0030bb6005c0049461000e0054013805d0092006c2f0861d00221f7c3d780b9241a0392001c6f7000e005c02e805b0092006c001818f028a4e2c01782cc8007002403786f7000e005400b8027007e1a5402e805900b6012400d80190026003403688a3010a010c001806b0636030c227818d045a22dc3158f550596074c0584003914601b403786f70d2a096c1668297000602b411680248087002403780190026228c03686f7000e005c013869500ba016402d804900361d5421c825b06c6010c16680ad004a000a009c009000e005400b80270023228c03a8084800f004400a80170012009c01f80590092004c52f876d000e1c4423488b5045a0212009c04f0dee005c00480270116017402c80490026110c00f401380da0b2c1d882cc8023176c00b8009004e013c01f805b063a50cc0088013011a01bc020876d018d013e00b8009004e01c401f805d00b6006c035804f0c3a176c06285431aa602f2027c0090d2a006c00b805b00ba01ac02480590086009c0388057007e013c67580410eda3e8c8c79181222e46441d486e507ea222c0538173072a112c0ed84dd2309013e00b8009004e01b43448015007e1a54024801b0ff648d402780850542151c1018e7280af0a8c05f40158012005c0249235003600542ed86f726b6110422280c12a22039200ac009002e1a5402c801b03ce07bc22084450fa60052027c04f27ba02bc588401581721a5402b90692a2207bc3c883df002a50ca063ce891d66049475240c5a86a151a061c1e51eda07d488440c1888a02e205fc0bf1e5a3bd415a8e78817f010ca3a40bd80823cc200bc017001102ae0c787f080cb02ac04a4017802e1bdc39f4017802e1bdc0ec80648113007c0054037806e022205cc03704f502de01b824c816b00dc08740b1806e178a056c037095502ae01b84fe815300dca6940a7806e09a2052c03711e9028e01b89cc814300dc622409f806e30ca04ec03718c5026e01b8c46813300dc5a14097806e305204ac03717c501c601b83af073a3052011c023279201c2049c03d24c5) (ReplayFast.packedGroup 0 0x1340008009000a009a000c00d0012004c005801500024b4c03780030296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33063 : (runProg 6 (evenMask 217) (s33063,get4 s33063 0) p33063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h92 h94 h96 h102 h118 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33063 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3211,Z6964,(R u1 Z3 1)⟩,⟨(R u109 Z659 109),Z4252,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1336 92),(R Z5087 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2213 43),(R Z5681 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z164,Z3465,Z7231,Z164⟩,⟨Z933,(R Z4572 u96 96),Z933,Z933⟩,⟨Z1521,(R Z5214 u102 102),Z1521,Z1521⟩,⟨(R u45 Z2334 45),Z6005,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z330,Z3641,(R Z7414 u94 94),Z330⟩,⟨Z1094,Z4826,Z1094,Z1094⟩,⟨Z1771,Z5341,Z1771,Z1771⟩,⟨Z2575,Z6350,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z446 65),Z3996,(R Z7657 u94 94),(R u65 Z446 65)⟩,⟨Z1194,Z4966,Z1194,Z1194⟩,⟨Z2020,Z5509,Z2020,Z2020⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z6797 u94 94),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3274 64),(R Z7037 u16 16),(R u65 Z27 65)⟩,⟨(R Z749 u16 16),Z4368,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 Z1388 92),(R Z5116 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2235 107),(R Z5726 u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z192,Z3515,(R Z7295 u16 16),Z192⟩,⟨Z988,Z4708,Z988,Z988⟩,⟨Z1574,(R Z5237 u96 96),Z1574,Z1574⟩,⟨(R Z2457 u16 16),Z6074,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z352,Z3708,(R Z7454 u94 94),Z352⟩,⟨(R u118 Z1131 118),(R (R Z4860 u96 96) u102 102),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1841,(R Z5377 u96 96),Z1841,Z1841⟩,⟨(R Z2652 u60 60),Z6438,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z500,(R Z4082 u96 96),(R Z7782 u94 94),Z500⟩,⟨(R u56 Z1214 56),(R Z4992 u96 96),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2048,(R (R Z5543 u96 96) u102 102),Z2048,Z2048⟩,⟨(R (R Z2972 u60 60) u62 62),Z6824,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,Z7115,(R u1 Z45 1)⟩,⟨Z812,Z4442,Z812,Z812⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5148 u78 78) u96 96),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u107 Z2273 107),(R Z5769 u96 96),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z247,Z3559,(R Z7320 u16 16),Z247⟩,⟨Z1019,(R Z4761 u78 78),Z1019,Z1019⟩,⟨Z1591,(R Z5260 u102 102),Z1591,Z1591⟩,⟨(R u113 Z2507 113),Z6187,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z381,Z3765,Z7506,Z381⟩,⟨Z1158,(R Z4907 u78 78),Z1158,Z1158⟩,⟨Z1876,Z5431,Z1876,Z1876⟩,⟨(R u113 Z2719 113),Z6714,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4138 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z5020 u96 96),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u56 Z2066 56),Z5607,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6872,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3420,(R Z7183 u16 16),(R u65 Z116 65)⟩,⟨Z883,(R Z4514 u96 96),Z883,Z883⟩,⟨Z1487,(R Z5178 u78 78),Z1487,Z1487⟩,⟨(R u109 Z2315 109),(R Z5831 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3602,(R (R Z7362 u16 16) u94 94),(R (R Z299 u78 78) u102 102)⟩,⟨(R u92 Z1035 92),Z4793,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z1622 u96 96),Z5292,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2524 49),(R Z6262 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z397,Z3848,Z7572,Z397⟩,⟨Z1178,Z4936,Z1178,Z1178⟩,⟨(R u45 Z1899 45),Z5459,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2831,(R Z6767 u16 16),Z2831,Z2831⟩⟩,⟨⟨(R u92 Z597 92),(R Z4186 u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1305,(R Z5059 u78 78),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5638,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3105,(R Z6925 u16 16),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3220 64),(R Z6973 u94 94),(R u1 Z12 1)⟩,⟨(R Z665 u78 78),(R Z4276 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1347 92),(R (R Z5092 u78 78) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2222 43),Z5693,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z178,Z3491,Z7246,Z178⟩,⟨Z958,Z4620,Z958,Z958⟩,⟨Z1527,Z5221,Z1527,Z1527⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6018,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z334,Z3660,Z7418,Z334⟩,⟨Z1098,Z4832,Z1098,Z1098⟩,⟨(R Z1780 u102 102),Z5346,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2602 113),Z6374,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z471,(R Z4010 u96 96),Z7668,Z471⟩,⟨Z1198,Z4973,Z1198,Z1198⟩,⟨Z2026,Z5516,Z2026,Z2026⟩,⟨Z2893,Z6803,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3320,(R Z7056 u16 16),(R u65 Z31 65)⟩,⟨Z753,(R Z4384 u96 96),Z753,Z753⟩,⟨(R u92 Z1392 92),(R Z5120 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2240 107),Z5738,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3522,(R Z7300 u16 16),(R u1 Z200 1)⟩,⟨Z993,Z4740,Z993,Z993⟩,⟨Z1578,Z5242,Z1578,Z1578⟩,⟨Z2483,Z6110,Z2483,Z2483⟩⟩,⟨⟨Z357,Z3715,(R Z7459 u94 94),Z357⟩,⟨(R u118 Z1140 118),(R Z4867 u96 96),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1856,Z5403,Z1856,Z1856⟩,⟨(R u124 Z2668 124),Z6466,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4101,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1218,Z4997,Z1218,Z1218⟩,⟨(R u56 Z2052 56),(R Z5550 u96 96),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u126 Z2979 126),(R Z6848 u94 94),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,(R Z7142 u94 94),(R u65 Z65 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4452,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R (R u92 Z1460 92) u96 96),(R (R Z5152 u78 78) u96 96),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u107 Z2277 107),(R Z5782 u96 96),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z261,Z3566,(R Z7327 u16 16),Z261⟩,⟨(R u92 Z1023 92),Z4769,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1610,(R Z5268 u96 96),Z1610,Z1610⟩,⟨(R u113 Z2511 113),Z6222,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z385,Z3793,(R Z7531 u94 94),Z385⟩,⟨Z1162,(R Z4914 u78 78),Z1162,Z1162⟩,⟨Z1880,(R Z5435 u102 102),Z1880,Z1880⟩,⟨(R u126 (R u118 Z2769 118) 126),(R Z6722 u94 94),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4146 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1276,Z5028,Z1276,Z1276⟩,⟨Z2082,(R Z5611 u96 96),Z2082,Z2082⟩,⟨(R u107 Z3041 107),Z6888,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3436,Z7191,(R u65 Z126 65)⟩,⟨Z905,Z4536,Z905,Z905⟩,⟨Z1504,Z5194,Z1504,Z1504⟩,⟨(R u109 Z2320 109),Z5856,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z310,Z3614,(R (R Z7367 u16 16) u94 94),Z310⟩,⟨Z1064,Z4800,Z1064,Z1064⟩,⟨(R u64 Z1634 64),Z5306,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2531 49),(R Z6282 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z401,Z3866,(R Z7598 u94 94),Z401⟩,⟨Z1182,(R Z4944 u102 102),Z1182,Z1182⟩,⟨Z1950,(R Z5466 u96 96),Z1950,Z1950⟩,⟨(R Z2835 u120 120),(R Z6773 u16 16),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u92 Z605 92),Z4200,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1313,(R Z5066 u78 78),Z1313,Z1313⟩,⟨Z2177,(R Z5655 u102 102),Z2177,Z2177⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6934,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3255,Z6977,(R u65 Z19 65)⟩,⟨(R Z693 u16 16),Z4320,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1360,(R Z5102 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2226 107),(R (R Z5709 u96 96) u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z184,Z3498,(R Z7260 u94 94),Z184⟩,⟨Z967,(R Z4648 u102 102),Z967,Z967⟩,⟨Z1536,Z5226,Z1536,Z1536⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6044,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z343,Z3677,Z7427,Z343⟩,⟨Z1106,Z4843,Z1106,Z1106⟩,⟨(R u43 Z1789 43),Z5362,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2612 113),Z6404,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z478,(R Z4050 u78 78),Z7685,Z478⟩,⟨Z1202,Z4980,Z1202,Z1202⟩,⟨Z2034,Z5527,Z2034,Z2034⟩,⟨(R u113 Z2934 113),Z6811,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,Z7070,(R u1 Z36 1)⟩,⟨Z767,Z4402,Z767,Z767⟩,⟨Z1400,(R Z5127 u78 78),Z1400,Z1400⟩,⟨(R u43 Z2246 43),(R Z5755 u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3542,(R Z7308 u16 16),(R u65 Z226 65)⟩,⟨Z1001,Z4750,Z1001,Z1001⟩,⟨Z1582,Z5249,Z1582,Z1582⟩,⟨(R u49 Z2490 49),(R Z6136 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z365,Z3735,Z7469,Z365⟩,⟨Z1150,Z4875,Z1150,Z1150⟩,⟨Z1863,Z5419,Z1863,Z1863⟩,⟨(R Z2677 u120 120),Z6482,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z511 u78 78),Z4120,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1222,Z5006,Z1222,Z1222⟩,⟨(R u56 Z2057 56),Z5580,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u124 Z2986 124),(R Z6853 u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3393,(R Z7174 u16 16),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4474 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1471,(R Z5164 u78 78),Z1471,Z1471⟩,⟨(R u45 Z2300 45),Z5797,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z268,Z3574,(R (R Z7334 u16 16) u94 94),Z268⟩,⟨Z1027,(R Z4774 u96 96),Z1027,Z1027⟩,⟨Z1614,(R Z5272 u96 96),Z1614,Z1614⟩,⟨(R u113 Z2515 113),(R Z6240 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z389,Z3826,Z7541,Z389⟩,⟨Z1166,Z4922,Z1166,Z1166⟩,⟨Z1884,Z5442,Z1884,Z1884⟩,⟨(R u56 Z2795 56),(R Z6739 u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4156 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1284,(R Z5035 u102 102),Z1284,Z1284⟩,⟨(R Z2097 u102 102),Z5620,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u124 Z3080 124),Z6905,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z139,Z3454,Z7200,Z139⟩,⟨Z920,(R Z4556 u96 96),Z920,Z920⟩,⟨Z1510,Z5201,Z1510,Z1510⟩,⟨(R u109 Z2324 109),(R Z5966 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z320,Z3618,(R Z7378 u16 16),Z320⟩,⟨Z1070,Z4812,Z1070,Z1070⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5321,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),Z6298,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z405,Z3881,Z7612,Z405⟩,⟨Z1186,Z4953,Z1186,Z1186⟩,⟨Z1965,Z5475,Z1965,Z1965⟩,⟨Z2839,(R Z6784 u94 94),Z2839,Z2839⟩⟩,⟨⟨(R u92 Z611 92),(R Z4214 u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1317,(R Z5073 u78 78),Z1317,Z1317⟩,⟨Z2201,(R Z5663 u96 96),Z2201,Z2201⟩,⟨(R u109 Z3143 109),Z6940,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3262 u128 128),(R Z7004 u94 94),(R u65 Z23 65)⟩,⟨Z724,Z4328,Z724,Z724⟩,⟨(R Z1382 u28 28),(R Z5109 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2230 107),(R Z5716 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z188,Z3505,Z7278,Z188⟩,⟨Z983,Z4674,Z983,Z983⟩,⟨(R Z1544 u62 62),Z5230,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6056,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z348,Z3684,(R Z7435 u94 94),Z348⟩,⟨Z1122,Z4853,Z1122,Z1122⟩,⟨(R u107 Z1827 107),(R Z5373 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z6418,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z484,Z4070,(R Z7770 u94 94),Z484⟩,⟨Z1209,Z4984,Z1209,Z1209⟩,⟨Z2043,Z5536,Z2043,Z2043⟩,⟨Z2966,(R Z6820 u94 94),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,Z7087,(R u1 Z41 1)⟩,⟨Z775,(R Z4430 u96 96),Z775,Z775⟩,⟨(R u92 Z1442 92),(R (R Z5138 u78 78) u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2269 107),(R (R Z5762 u96 96) u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3547,(R Z7313 u16 16),(R u65 Z233 65)⟩,⟨(R Z1011 u28 28),(R Z4755 u78 78),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1587,Z5253,Z1587,Z1587⟩,⟨(R u49 Z2496 49),Z6174,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3759,Z7496,(R Z377 u16 16)⟩,⟨Z1154,Z4893,Z1154,Z1154⟩,⟨Z1870,(R Z5423 u102 102),Z1870,Z1870⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6580 u94 94),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4128 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1239,(R (R Z5013 u96 96) u102 102),Z1239,Z1239⟩,⟨Z2062,Z5597,Z2062,Z2062⟩,⟨(R u126 Z2991 126),Z6860,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R (R Z7179 u16 16) u94 94),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4494,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1475,(R (R Z5171 u78 78) u102 102),Z1475,Z1475⟩,⟨(R u45 Z2311 45),(R Z5817 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3591,(R Z7345 u16 16),(R (R Z295 u78 78) u102 102)⟩,⟨Z1031,Z4784,Z1031,Z1031⟩,⟨Z1618,Z5284,Z1618,Z1618⟩,⟨(R u113 Z2519 113),(R Z6248 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z393,Z3832,Z7558,Z393⟩,⟨Z1173,(R Z4929 u102 102),Z1173,Z1173⟩,⟨Z1888,Z5453,Z1888,Z1888⟩,⟨Z2827,(R Z6755 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4166 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1299,Z5042,Z1299,Z1299⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5631 u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6911,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨Z159,Z3460,Z7209,Z159⟩,⟨Z926,(R Z4564 u96 96),Z926,Z926⟩,⟨(R Z1516 u94 94),Z5209,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2328 109),Z5982,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z325,Z3633,Z7403,Z325⟩,⟨Z1089,(R Z4816 u96 96),Z1089,Z1089⟩,⟨Z1742,Z5329,Z1742,Z1742⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6306,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3980 u78 78),(R Z7652 u94 94),(R u1 Z414 1)⟩,⟨Z1190,(R Z4958 u102 102),Z1190,Z1190⟩,⟨Z1996,Z5493,Z1996,Z1996⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6788,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u45 Z625 45),Z4230,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1327,(R (R Z5078 u78 78) u96 96),Z1327,Z1327⟩,⟨Z2205,(R Z5667 u96 96),Z2205,Z2205⟩,⟨(R u109 Z3151 109),(R Z6950 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3213 64),Z6965,(R u1 Z5 1)⟩,⟨(R u109 Z660 109),Z4264,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1337 92),(R Z5088 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2214 43),(R Z5686 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z165,Z3467,Z7235,Z165⟩,⟨Z934,(R Z4586 u96 96),Z934,Z934⟩,⟨Z1522,Z5215,Z1522,Z1522⟩,⟨(R u45 Z2336 45),Z6006,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z331,Z3653,Z7415,Z331⟩,⟨Z1095,(R Z4828 u96 96),Z1095,Z1095⟩,⟨Z1772,(R Z5342 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2576 49),Z6354,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z455,Z3998,(R Z7658 u94 94),Z455⟩,⟨Z1195,(R Z4969 u96 96),Z1195,Z1195⟩,⟨Z2021,Z5510,Z2021,Z2021⟩,⟨(R u56 Z2859 56),Z6798,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 (R u56 Z3284 56) 64),Z7041,(R u65 Z28 65)⟩,⟨Z750,Z4372,Z750,Z750⟩,⟨(R u92 Z1389 92),(R (R Z5117 u78 78) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2237 107),(R Z5727 u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z193,Z3517,(R Z7296 u16 16),Z193⟩,⟨Z989,(R Z4733 u78 78),Z989,Z989⟩,⟨Z1575,Z5238,Z1575,Z1575⟩,⟨Z2476,Z6082,Z2476,Z2476⟩⟩,⟨⟨Z353,Z3710,(R Z7455 u94 94),Z353⟩,⟨Z1133,(R Z4861 u96 96),Z1133,Z1133⟩,⟨Z1849,(R Z5381 u96 96),Z1849,Z1849⟩,⟨(R u124 Z2662 124),Z6442,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z501,(R Z4084 u96 96),(R Z7784 u94 94),Z501⟩,⟨Z1215,Z4993,Z1215,Z1215⟩,⟨Z2049,(R Z5544 u96 96),Z2049,Z2049⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6826,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3376,(R Z7138 u94 94),(R u65 Z62 65)⟩,⟨Z821,Z4444,Z821,Z821⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R (R Z5149 u78 78) u96 96) u102 102),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z5773 u96 96),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z249,Z3561,(R Z7321 u16 16),Z249⟩,⟨(R u92 Z1020 92),(R Z4762 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1592,Z5262,Z1592,Z1592⟩,⟨(R u113 Z2508 113),Z6190,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z382,Z3769,Z7507,Z382⟩,⟨Z1159,(R (R Z4911 u78 78) u96 96),Z1159,Z1159⟩,⟨Z1877,Z5432,Z1877,Z1877⟩,⟨(R u113 Z2720 113),(R Z6715 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4140 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1254,Z5022,Z1254,Z1254⟩,⟨(R u56 Z2068 56),(R Z5608 u96 96),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6875,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,(R Z7185 u16 16),(R u65 Z117 65)⟩,⟨Z894,(R Z4516 u96 96),Z894,Z894⟩,⟨Z1488,(R Z5182 u78 78),Z1488,Z1488⟩,⟨(R u109 Z2316 109),Z5838,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z300,Z3603,(R (R Z7363 u16 16) u94 94),Z300⟩,⟨Z1038,Z4794,Z1038,Z1038⟩,⟨(R Z1623 u96 96),Z5297,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2525 49),(R Z6264 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z398,Z3849,Z7573,Z398⟩,⟨Z1179,Z4937,Z1179,Z1179⟩,⟨(R u109 Z1931 109),Z5463,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2832,(R Z6768 u16 16),Z2832,Z2832⟩⟩,⟨⟨(R u92 Z599 92),(R Z4188 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1306,(R (R Z5063 u78 78) u96 96),Z1306,Z1306⟩,⟨Z2155,Z5642,Z2155,Z2155⟩,⟨(R u45 Z3121 45),(R Z6927 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3237,Z6974,(R u1 Z14 1)⟩,⟨Z679,Z4294,Z679,Z679⟩,⟨(R u92 Z1348 92),(R Z5096 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2223 43),Z5697,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z179,Z3493,(R Z7257 u94 94),Z179⟩,⟨Z959,(R Z4624 u102 102),Z959,Z959⟩,⟨Z1530,Z5222,Z1530,Z1530⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6034,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z335,Z3671,Z7420,Z335⟩,⟨Z1100,Z4833,Z1100,Z1100⟩,⟨Z1781,Z5347,Z1781,Z1781⟩,⟨(R u113 Z2603 113),Z6378,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z472,(R Z4012 u96 96),Z7670,Z472⟩,⟨Z1199,Z4974,Z1199,Z1199⟩,⟨Z2028,Z5520,Z2028,Z2028⟩,⟨(R u49 Z2898 49),Z6806,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3322,(R (R Z7059 u16 16) u94 94),(R u65 Z32 65)⟩,⟨Z755,Z4388,Z755,Z755⟩,⟨(R u92 Z1394 92),(R Z5121 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2241 107),Z5742,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3524,(R Z7304 u16 16),(R u1 Z206 1)⟩,⟨Z995,(R Z4741 u96 96),Z995,Z995⟩,⟨Z1579,Z5246,Z1579,Z1579⟩,⟨(R Z2484 u128 128),Z6118,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z359,Z3716,Z7463,Z359⟩,⟨(R Z1142 u94 94),(R Z4868 u102 102),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1858,Z5407,Z1858,Z1858⟩,⟨(R u124 Z2669 124),Z6470,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z508 u78 78),Z4102,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u56 Z1219 56),Z5001,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2053,(R Z5560 u102 102),Z2053,Z2053⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z6849 u94 94),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R Z7143 u94 94),(R u65 Z66 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4466,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1466,(R (R Z5156 u78 78) u96 96),Z1466,Z1466⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5789 u102 102),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z262,Z3569,(R Z7329 u16 16),Z262⟩,⟨(R u92 Z1024 92),Z4770,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1611,(R (R Z5269 u96 96) u102 102),Z1611,Z1611⟩,⟨(R u113 Z2512 113),Z6226,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z386,Z3794,(R Z7533 u94 94),Z386⟩,⟨Z1163,(R Z4915 u78 78),Z1163,Z1163⟩,⟨Z1881,Z5436,Z1881,Z1881⟩,⟨(R u126 (R u118 Z2778 118) 126),Z6724,(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4148 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1278,(R Z5029 u102 102),Z1278,Z1278⟩,⟨Z2084,(R Z5612 u96 96),Z2084,Z2084⟩,⟨(R u107 Z3042 107),(R Z6892 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,(R Z7193 u94 94),(R u65 Z127 65)⟩,⟨Z906,Z4549,Z906,Z906⟩,⟨Z1506,Z5195,Z1506,Z1506⟩,⟨(R u109 Z2321 109),Z5954,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z315,Z3615,(R (R Z7368 u16 16) u94 94),Z315⟩,⟨Z1065,Z4801,Z1065,Z1065⟩,⟨(R u64 Z1640 64),Z5314,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2532 49),(R Z6286 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z402,Z3868,(R Z7599 u94 94),Z402⟩,⟨Z1183,Z4946,Z1183,Z1183⟩,⟨Z1956,(R Z5467 u96 96),Z1956,Z1956⟩,⟨(R Z2836 u120 120),Z6779,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u92 Z607 92),Z4202,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1314,(R Z5067 u78 78),Z1314,Z1314⟩,⟨Z2178,Z5657,Z2178,Z2178⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z6937 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3258 u128 128),(R Z7001 u94 94),(R u65 Z20 65)⟩,⟨(R Z694 u16 16),Z4322,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1371,(R Z5104 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2227 107),(R Z5710 u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z185,Z3500,(R Z7262 u94 94),Z185⟩,⟨Z968,Z4652,Z968,Z968⟩,⟨Z1540,(R Z5227 u102 102),Z1540,Z1540⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6050,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z345,Z3680,Z7428,Z345⟩,⟨Z1107,Z4844,Z1107,Z1107⟩,⟨(R u107 Z1815 107),(R Z5363 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),Z6406,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z480,(R Z4052 u78 78),(R Z7697 u94 94),Z480⟩,⟨Z1203,(R Z4981 u96 96),Z1203,Z1203⟩,⟨Z2035,Z5531,Z2035,Z2035⟩,⟨(R u113 Z2937 113),Z6812,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3327,(R Z7073 u94 94),(R u1 Z38 1)⟩,⟨Z772,Z4404,Z772,Z772⟩,⟨Z1403,(R (R Z5128 u78 78) u96 96),Z1403,Z1403⟩,⟨(R u43 Z2247 43),(R Z5756 u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3543,(R Z7309 u16 16),(R u65 Z227 65)⟩,⟨Z1002,(R Z4751 u78 78),Z1002,Z1002⟩,⟨Z1584,(R Z5250 u102 102),Z1584,Z1584⟩,⟨(R u49 Z2491 49),Z6158,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z366,Z3741,Z7474,Z366⟩,⟨Z1151,(R Z4876 u102 102),Z1151,Z1151⟩,⟨Z1864,Z5420,Z1864,Z1864⟩,⟨Z2681,(R Z6498 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z512,(R Z4122 u78 78),Z512,Z512⟩,⟨Z1228,Z5007,Z1228,Z1228⟩,⟨(R u56 Z2059 56),Z5587,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u124 Z2987 124),(R Z6854 u94 94),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3394,(R Z7175 u16 16),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4476 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1472,(R (R Z5165 u78 78) u102 102),Z1472,Z1472⟩,⟨(R u45 Z2301 45),Z5802,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z276,Z3575,(R Z7336 u16 16),Z276⟩,⟨Z1028,Z4778,Z1028,Z1028⟩,⟨Z1615,(R Z5276 u96 96),Z1615,Z1615⟩,⟨(R u113 Z2516 113),(R Z6242 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z390,Z3829,Z7543,Z390⟩,⟨Z1167,Z4924,Z1167,Z1167⟩,⟨Z1885,(R Z5444 u96 96),Z1885,Z1885⟩,⟨(R u56 Z2796 56),Z6742,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4158 u78 78) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1287,Z5036,Z1287,Z1287⟩,⟨(R (R Z2098 u102 102) u120 120),Z5624,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6906,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨Z141,Z3455,Z7203,Z141⟩,⟨Z921,(R (R Z4558 u96 96) u102 102),Z921,Z921⟩,⟨(R Z1513 u94 94),Z5203,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2325 109),Z5970,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z321,Z3619,Z7398,Z321⟩,⟨Z1072,Z4813,Z1072,Z1072⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5322,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z6300,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z406,Z3882,Z7613,Z406⟩,⟨Z1187,Z4954,Z1187,Z1187⟩,⟨(R Z1966 u54 54),Z5476,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6785,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z613,(R Z4216 u96 96),Z613,Z613⟩,⟨Z1324,(R Z5074 u78 78),Z1324,Z1324⟩,⟨Z2202,(R (R Z5664 u96 96) u102 102),Z2202,Z2202⟩,⟨(R u109 Z3145 109),Z6941,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3263,(R Z7006 u94 94),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),(R Z4330 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1383 u28 28),(R Z5110 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2232 107),Z5719,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z189,Z3506,Z7280,Z189⟩,⟨Z984,Z4676,Z984,Z984⟩,⟨(R Z1545 u62 62),Z5234,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6058,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z349,Z3686,Z7436,Z349⟩,⟨Z1124,Z4854,Z1124,Z1124⟩,⟨(R u107 Z1828 107),(R (R Z5374 u96 96) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,Z6422,Z2626,Z2626⟩⟩,⟨⟨Z485,Z4072,(R Z7773 u94 94),Z485⟩,⟨(R u56 Z1210 56),Z4985,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2044,Z5537,Z2044,Z2044⟩,⟨(R (R Z2968 u60 60) u62 62),Z6821,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3355,(R Z7098 u94 94),(R u1 Z42 1)⟩,⟨Z776,(R Z4432 u96 96),Z776,Z776⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z5142 u78 78),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u107 Z2270 107),(R (R Z5763 u96 96) u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3553,(R Z7314 u16 16),(R u65 Z237 65)⟩,⟨(R Z1015 u28 28),(R Z4757 u78 78),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1588,Z5257,Z1588,Z1588⟩,⟨(R u49 Z2499 49),Z6178,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3760,Z7501,(R Z378 u16 16)⟩,⟨Z1155,Z4897,Z1155,Z1155⟩,⟨Z1873,Z5425,Z1873,Z1873⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6582 u94 94),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4130 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1249 u96 96) u120 120),(R Z5014 u96 96),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨(R u56 Z2063 56),(R Z5598 u96 96),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2999,Z6863,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3415,(R Z7180 u16 16),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4496,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1477,(R Z5172 u78 78),Z1477,Z1477⟩,⟨(R u45 Z2312 45),(R Z5818 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z296 u102 102),Z3595,(R Z7347 u16 16),(R Z296 u102 102)⟩,⟨(R u92 Z1032 92),Z4786,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R Z1619 u96 96),(R Z5286 u102 102),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u113 Z2520 113),(R Z6250 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z394,Z3842,(R Z7569 u94 94),Z394⟩,⟨Z1175,Z4930,Z1175,Z1175⟩,⟨Z1889,(R Z5454 u96 96),Z1889,Z1889⟩,⟨Z2828,Z6757,Z2828,Z2828⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4168 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1301,Z5046,Z1301,Z1301⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5632,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R Z6918 u16 16),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨Z160,Z3462,(R Z7218 u94 94),Z160⟩,⟨Z930,(R Z4566 u96 96),Z930,Z930⟩,⟨(R Z1517 u94 94),Z5210,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2330 45),Z5984,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z326,Z3635,Z7406,Z326⟩,⟨Z1090,Z4820,Z1090,Z1090⟩,⟨Z1754,(R Z5330 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2556 113),(R Z6314 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3982,(R Z7653 u94 94),(R u65 Z434 65)⟩,⟨Z1191,Z4960,Z1191,Z1191⟩,⟨Z2006,Z5494,Z2006,Z2006⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6790,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4232,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1330 u28 28),(R Z5079 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2206,(R Z5671 u96 96),Z2206,Z2206⟩,⟨(R u126 (R u118 Z3189 118) 126),Z6959,(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3215 64),Z6966,(R u1 Z7 1)⟩,⟨(R u109 Z663 109),Z4272,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1341,(R Z5089 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2216 43),Z5688,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z172,Z3488,(R Z7239 u94 94),Z172⟩,⟨Z941,(R Z4588 u96 96),Z941,Z941⟩,⟨Z1524,Z5216,Z1524,Z1524⟩,⟨(R u45 Z2338 45),Z6007,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z332,Z3654,Z7416,Z332⟩,⟨Z1096,(R Z4830 u102 102),Z1096,Z1096⟩,⟨(R Z1778 u102 102),(R Z5344 u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2579 49),(R Z6366 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z459,Z4000,Z7664,Z459⟩,⟨Z1196,Z4970,Z1196,Z1196⟩,⟨Z2023,(R Z5511 u96 96),Z2023,Z2023⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6800,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,(R Z7044 u94 94),(R u65 Z29 65)⟩,⟨Z751,Z4380,Z751,Z751⟩,⟨(R u92 Z1390 92),(R Z5118 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2238 107),(R Z5731 u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z194,Z3519,(R (R Z7298 u16 16) u94 94),Z194⟩,⟨Z990,Z4737,Z990,Z990⟩,⟨Z1576,Z5240,Z1576,Z1576⟩,⟨Z2479,Z6090,Z2479,Z2479⟩⟩,⟨⟨Z354,Z3712,(R Z7456 u94 94),Z354⟩,⟨(R u118 Z1134 118),(R Z4862 u96 96),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1850,Z5389,Z1850,Z1850⟩,⟨(R u124 Z2663 124),(R Z6458 u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z505,Z4098,(R Z7785 u94 94),Z505⟩,⟨(R u56 Z1216 56),(R Z4994 u102 102),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2050,(R Z5545 u96 96),Z2050,Z2050⟩,⟨(R u124 Z2976 124),(R Z6830 u94 94),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3378,(R Z7139 u94 94),(R u65 Z63 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4448,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5150 u78 78) u96 96),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u107 Z2275 107),(R Z5774 u96 96),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z256,Z3563,(R (R Z7323 u16 16) u94 94),Z256⟩,⟨Z1021,(R Z4767 u78 78),Z1021,Z1021⟩,⟨Z1594,Z5263,Z1594,Z1594⟩,⟨(R u113 Z2509 113),(R Z6198 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z383,Z3773,Z7509,Z383⟩,⟨Z1160,(R Z4912 u78 78),Z1160,Z1160⟩,⟨Z1878,(R Z5433 u96 96),Z1878,Z1878⟩,⟨(R u113 Z2725 113),Z6718,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4142 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1255,Z5023,Z1255,Z1255⟩,⟨(R u56 Z2069 56),(R (R Z5609 u96 96) u102 102),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6885 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,(R Z7186 u16 16),(R u65 Z118 65)⟩,⟨Z898,Z4532,Z898,Z898⟩,⟨Z1489,(R Z5186 u78 78),Z1489,Z1489⟩,⟨(R u109 Z2317 109),Z5842,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z308,Z3606,(R (R Z7364 u16 16) u94 94),Z308⟩,⟨Z1042,Z4798,Z1042,Z1042⟩,⟨Z1627,Z5298,Z1627,Z1627⟩,⟨(R u49 Z2526 49),(R Z6266 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z399,Z3854,Z7575,Z399⟩,⟨Z1180,(R Z4942 u96 96),Z1180,Z1180⟩,⟨(R u109 Z1936 109),(R Z5464 u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2833,(R (R Z6770 u16 16) u94 94),Z2833,Z2833⟩⟩,⟨⟨Z602,Z4194,Z602,Z602⟩,⟨Z1307,(R Z5064 u78 78),Z1307,Z1307⟩,⟨Z2175,Z5646,Z2175,Z2175⟩,⟨(R u45 Z3124 45),(R Z6930 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3250,Z6975,(R u1 Z16 1)⟩,⟨Z688,Z4296,Z688,Z688⟩,⟨Z1353,(R Z5097 u78 78),Z1353,Z1353⟩,⟨(R u43 Z2224 43),Z5701,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z180,Z3495,(R Z7258 u94 94),Z180⟩,⟨Z960,(R Z4632 u102 102),Z960,Z960⟩,⟨Z1531,Z5224,Z1531,Z1531⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6038 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z336,Z3672,(R Z7425 u94 94),Z336⟩,⟨Z1101,Z4837,Z1101,Z1101⟩,⟨(R Z1782 u102 102),(R Z5353 u96 96),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2604 113),Z6382,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z475,Z4030,Z7673,Z475⟩,⟨Z1200,Z4978,Z1200,Z1200⟩,⟨Z2029,(R Z5522 u96 96),Z2029,Z2029⟩,⟨(R u49 Z2902 49),(R Z6809 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3324,(R Z7061 u16 16),(R u65 Z34 65)⟩,⟨Z756,(R Z4392 u102 102),Z756,Z756⟩,⟨(R u92 Z1395 92),(R Z5122 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2243 43),Z5746,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3536,(R Z7305 u16 16),(R u65 Z221 65)⟩,⟨Z996,Z4745,Z996,Z996⟩,⟨Z1580,Z5247,Z1580,Z1580⟩,⟨(R Z2485 u128 128),Z6126,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z360,Z3724,Z7465,Z360⟩,⟨Z1148,Z4869,Z1148,Z1148⟩,⟨Z1859,Z5411,Z1859,Z1859⟩,⟨Z2670,Z6474,Z2670,Z2670⟩⟩,⟨⟨Z509,Z4103,Z509,Z509⟩,⟨(R u56 Z1220 56),(R Z5002 u96 96),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2054,(R Z5565 u102 102),Z2054,Z2054⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z6850 u94 94),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,Z7149,(R u65 Z67 65)⟩,⟨(R Z828 u96 96),Z4468,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1467,(R Z5159 u78 78),Z1467,Z1467⟩,⟨(R u45 Z2297 45),(R Z5790 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z263,Z3570,(R Z7330 u16 16),Z263⟩,⟨Z1025,Z4771,Z1025,Z1025⟩,⟨Z1612,(R Z5270 u96 96),Z1612,Z1612⟩,⟨(R u113 Z2513 113),(R Z6234 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z387,Z3800,(R Z7534 u94 94),Z387⟩,⟨Z1164,(R Z4916 u78 78),Z1164,Z1164⟩,⟨Z1882,Z5437,Z1882,Z1882⟩,⟨(R (R u118 (R Z2783 u102 102) 118) u120 120),Z6725,(R (R u118 (R Z2783 u102 102) 118) u120 120),(R (R u118 (R Z2783 u102 102) 118) u120 120)⟩⟩,⟨⟨Z559,(R (R Z4150 u78 78) u96 96),Z559,Z559⟩,⟨Z1279,(R Z5030 u102 102),Z1279,Z1279⟩,⟨Z2093,(R Z5616 u96 96),Z2093,Z2093⟩,⟨(R u107 Z3044 107),(R Z6901 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,Z7194,(R u65 Z128 65)⟩,⟨Z907,Z4550,Z907,Z907⟩,⟨Z1507,Z5197,Z1507,Z1507⟩,⟨(R u109 Z2322 109),Z5956,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z318,Z3616,(R Z7374 u16 16),Z318⟩,⟨Z1067,Z4802,Z1067,Z1067⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5317 u96 96),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6288 u16 16),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z403,Z3875,(R Z7600 u94 94),Z403⟩,⟨Z1184,Z4947,Z1184,Z1184⟩,⟨Z1961,(R Z5468 u96 96),Z1961,Z1961⟩,⟨(R Z2837 u120 120),Z6780,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u92 Z608 92),Z4210,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1315,(R Z5068 u78 78),Z1315,Z1315⟩,⟨Z2180,Z5658,Z2180,Z2180⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6938,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3260 u128 128),(R Z7002 u94 94),(R u65 Z21 65)⟩,⟨(R Z695 u16 16),Z4324,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1378,(R (R Z5105 u78 78) u96 96),Z1378,Z1378⟩,⟨(R u107 Z2228 107),(R Z5711 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z186,Z3501,(R Z7263 u94 94),Z186⟩,⟨Z969,Z4656,Z969,Z969⟩,⟨(R Z1541 u62 62),Z5228,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6052,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z346,Z3682,Z7429,Z346⟩,⟨Z1109,Z4848,Z1109,Z1109⟩,⟨(R u107 Z1818 107),Z5368,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),(R Z6414 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z481,Z4062,(R Z7698 u94 94),Z481⟩,⟨Z1207,Z4982,Z1207,Z1207⟩,⟨Z2038,(R Z5532 u96 96),Z2038,Z2038⟩,⟨Z2942,Z6813,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,Z7083,(R u1 Z39 1)⟩,⟨Z773,Z4420,Z773,Z773⟩,⟨Z1412,(R Z5133 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2249 43),(R Z5760 u96 96),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3545,(R (R Z7311 u16 16) u94 94),(R u65 Z231 65)⟩,⟨Z1005,(R Z4752 u78 78),Z1005,Z1005⟩,⟨Z1585,Z5251,Z1585,Z1585⟩,⟨(R u49 Z2492 49),(R Z6170 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z369,Z3756,Z7480,Z369⟩,⟨Z1152,(R Z4882 u102 102),Z1152,Z1152⟩,⟨Z1866,(R Z5421 u96 96),Z1866,Z1866⟩,⟨(R u49 Z2694 49),(R Z6574 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4124 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1230,Z5011,Z1230,Z1230⟩,⟨Z2060,(R Z5588 u96 96),Z2060,Z2060⟩,⟨(R u124 Z2988 124),Z6857,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3395,(R Z7176 u16 16),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4488,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1473,(R (R Z5166 u78 78) u102 102),Z1473,Z1473⟩,⟨(R u45 Z2309 45),Z5806,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z285,Z3578,(R Z7341 u16 16),Z285⟩,⟨(R u92 Z1029 92),Z4779,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1616,Z5279,Z1616,Z1616⟩,⟨(R u113 Z2517 113),(R Z6244 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z391,Z3830,Z7552,Z391⟩,⟨Z1170,(R Z4927 u96 96),Z1170,Z1170⟩,⟨Z1886,Z5447,Z1886,Z1886⟩,⟨(R u56 Z2797 56),(R Z6748 u16 16),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4160 u78 78) u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1290,Z5037,Z1290,Z1290⟩,⟨(R (R Z2099 u102 102) u120 120),(R Z5626 u102 102),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z6908 u94 94),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨Z151,Z3456,Z7204,Z151⟩,⟨Z922,(R (R Z4560 u96 96) u102 102),Z922,Z922⟩,⟨(R Z1514 u94 94),Z5207,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2326 109),Z5974,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z323,Z3620,Z7399,Z323⟩,⟨Z1076,Z4814,Z1076,Z1076⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5326,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6302,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u1 Z408 1),Z3886,Z7618,(R u1 Z408 1)⟩,⟨Z1188,Z4955,Z1188,Z1188⟩,⟨(R Z1967 u54 54),Z5480,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u56 Z2846 56),Z6786,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z618,(R Z4224 u102 102),Z618,Z618⟩,⟨Z1325,(R Z5075 u78 78),Z1325,Z1325⟩,⟨Z2203,(R Z5665 u96 96),Z2203,Z2203⟩,⟨(R u109 Z3147 109),Z6943,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u56 Z3272 56) 64),Z7010,(R u65 Z25 65)⟩,⟨(R Z747 u16 16),Z4352,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1385 u28 28),(R Z5114 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2233 107),Z5720,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z190,Z3510,(R Z7293 u16 16),Z190⟩,⟨Z985,Z4692,Z985,Z985⟩,⟨Z1572,Z5235,Z1572,Z1572⟩,⟨Z2435,(R Z6066 u94 94),Z2435,Z2435⟩⟩,⟨⟨Z350,Z3688,Z7442,Z350⟩,⟨(R u118 Z1125 118),Z4858,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1833,(R Z5375 u96 96),Z1833,Z1833⟩,⟨Z2628,Z6426,Z2628,Z2628⟩⟩,⟨⟨Z489,Z4076,(R Z7776 u94 94),Z489⟩,⟨(R u56 Z1211 56),Z4986,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2046,Z5541,Z2046,Z2046⟩,⟨(R Z2970 u60 60),Z6822,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,Z7099,(R u1 Z43 1)⟩,⟨Z808,Z4436,Z808,Z808⟩,⟨(R u92 Z1447 92),(R Z5143 u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z5767 u96 96) u102 102),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3555,(R Z7317 u16 16),(R u65 Z239 65)⟩,⟨Z1016,(R (R Z4758 u78 78) u96 96),Z1016,Z1016⟩,⟨Z1589,(R Z5258 u96 96),Z1589,Z1589⟩,⟨(R u49 Z2505 49),Z6182,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3761,(R Z7503 u94 94),(R Z379 u16 16)⟩,⟨Z1156,(R Z4904 u78 78),Z1156,Z1156⟩,⟨Z1874,Z5426,Z1874,Z1874⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6590 u94 94),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4132 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z5015 u96 96),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2064,Z5602,Z2064,Z2064⟩,⟨(R u43 Z3018 43),Z6869,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,(R Z7181 u16 16),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4510,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1479,(R Z5173 u78 78),Z1479,Z1479⟩,⟨(R u109 Z2313 109),(R Z5823 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3598,(R Z7350 u16 16),(R (R Z297 u78 78) u102 102)⟩,⟨(R u92 Z1033 92),(R Z4789 u96 96),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1620 u96 96),(R Z5287 u102 102),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u113 Z2521 113),(R Z6252 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z395,Z3845,Z7570,Z395⟩,⟨Z1176,Z4931,Z1176,Z1176⟩,⟨Z1890,Z5455,Z1890,Z1890⟩,⟨Z2829,Z6758,Z2829,Z2829⟩⟩,⟨⟨Z592,(R Z4170 u78 78),Z592,Z592⟩,⟨Z1302,Z5050,Z1302,Z1302⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5633,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z6920 u16 16),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨Z161,Z3463,(R Z7229 u94 94),Z161⟩,⟨Z931,(R Z4568 u96 96),Z931,Z931⟩,⟨Z1518,(R Z5212 u96 96),Z1518,Z1518⟩,⟨(R u45 Z2331 45),(R Z5994 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z328,Z3637,Z7408,Z328⟩,⟨Z1091,Z4821,Z1091,Z1091⟩,⟨Z1755,Z5335,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z6316 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3984,(R Z7654 u94 94),(R u65 Z437 65)⟩,⟨Z1192,Z4961,Z1192,Z1192⟩,⟨Z2017,Z5498,Z2017,Z2017⟩,⟨(R u56 Z2850 56),Z6793,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u45 Z634 45),Z4234,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1331 u28 28),(R Z5082 u78 78),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u43 Z2211 43),Z5675,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u126 (R u118 Z3201 118) 126),(R Z6962 u94 94),(R u126 (R u118 Z3201 118) 126),(R u126 (R u118 Z3201 118) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3218 64),Z6968,(R u1 Z8 1)⟩,⟨(R u109 Z664 109),(R Z4274 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1342,(R Z5091 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2217 43),Z5692,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z177,Z3489,Z7240,Z177⟩,⟨Z957,Z4604,Z957,Z957⟩,⟨Z1525,Z5217,Z1525,Z1525⟩,⟨(R u109 Z2356 109),Z6008,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z333,Z3656,Z7417,Z333⟩,⟨Z1097,Z4831,Z1097,Z1097⟩,⟨(R Z1779 u102 102),Z5345,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2588 49),(R Z6368 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z466,Z4002,Z7667,Z466⟩,⟨Z1197,(R Z4971 u102 102),Z1197,Z1197⟩,⟨Z2025,Z5515,Z2025,Z2025⟩,⟨(R u56 (R Z2863 u54 54) 56),Z6801,(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3318,Z7045,(R u65 Z30 65)⟩,⟨Z752,(R Z4382 u96 96),Z752,Z752⟩,⟨(R u92 Z1391 92),(R (R Z5119 u78 78) u102 102),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2239 107),Z5737,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3521,(R Z7299 u16 16),(R u1 Z195 1)⟩,⟨Z992,Z4738,Z992,Z992⟩,⟨Z1577,Z5241,Z1577,Z1577⟩,⟨(R Z2482 u128 128),Z6094,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z356,Z3713,(R Z7458 u94 94),Z356⟩,⟨(R u118 Z1137 118),(R Z4863 u96 96),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1853,(R Z5391 u102 102),Z1853,Z1853⟩,⟨Z2664,(R Z6460 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R Z506 u78 78),Z4100,(R Z7788 u94 94),(R Z506 u78 78)⟩,⟨(R u56 Z1217 56),Z4996,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2051,(R Z5546 u96 96),Z2051,Z2051⟩,⟨(R u126 Z2978 126),Z6833,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,(R Z7140 u94 94),(R u65 Z64 65)⟩,⟨(R Z825 u78 78),Z4450,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R (R Z5151 u78 78) u96 96),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5778 u96 96),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z258,Z3564,(R Z7324 u16 16),Z258⟩,⟨Z1022,Z4768,Z1022,Z1022⟩,⟨Z1609,Z5267,Z1609,Z1609⟩,⟨(R u113 Z2510 113),Z6214,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z384,Z3774,Z7510,Z384⟩,⟨Z1161,(R (R Z4913 u78 78) u102 102),Z1161,Z1161⟩,⟨Z1879,Z5434,Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z6719,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4144 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1275,Z5024,Z1275,Z1275⟩,⟨Z2080,(R Z5610 u96 96),Z2080,Z2080⟩,⟨(R u107 Z3037 107),Z6886,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,Z7190,(R u65 Z125 65)⟩,⟨Z904,Z4534,Z904,Z904⟩,⟨Z1503,Z5193,Z1503,Z1503⟩,⟨(R u109 Z2319 109),Z5846,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z309,Z3613,(R (R Z7365 u16 16) u94 94),Z309⟩,⟨Z1063,Z4799,Z1063,Z1063⟩,⟨(R u64 Z1629 64),Z5302,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2530 49),(R Z6270 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z400,Z3861,(R Z7597 u94 94),Z400⟩,⟨Z1181,Z4943,Z1181,Z1181⟩,⟨(R Z1939 u102 102),(R (R Z5465 u96 96) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2834 u120 120),(R Z6772 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u92 Z603 92),Z4196,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1312,(R (R Z5065 u78 78) u102 102),Z1312,Z1312⟩,⟨Z2176,(R Z5653 u96 96),Z2176,Z2176⟩,⟨(R u45 Z3125 45),Z6933,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3252,Z6976,(R u1 Z18 1)⟩,⟨(R Z692 u16 16),Z4318,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1358 u94 94),(R Z5101 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2225 43),(R Z5708 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z183,Z3496,(R Z7259 u94 94),Z183⟩,⟨Z962,(R Z4646 u102 102),Z962,Z962⟩,⟨Z1533,(R Z5225 u96 96),Z1533,Z1533⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6042,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z340,Z3675,Z7426,Z340⟩,⟨Z1103,(R Z4839 u96 96),Z1103,Z1103⟩,⟨Z1784,Z5358,Z1784,Z1784⟩,⟨(R u113 Z2605 113),Z6402,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z477,Z4032,Z7679,Z477⟩,⟨Z1201,Z4979,Z1201,Z1201⟩,⟨Z2032,Z5526,Z2032,Z2032⟩,⟨(R u113 Z2928 113),Z6810,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z35,Z3325,(R Z7065 u16 16),Z35⟩,⟨Z758,Z4400,Z758,Z758⟩,⟨Z1397,(R Z5126 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2244 43),(R (R Z5753 u96 96) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3540,(R Z7307 u16 16),(R u65 Z225 65)⟩,⟨Z999,Z4746,Z999,Z999⟩,⟨Z1581,(R Z5248 u96 96),Z1581,Z1581⟩,⟨(R Z2486 u128 128),(R Z6134 u94 94),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z363,Z3733,Z7468,Z363⟩,⟨Z1149,Z4871,Z1149,Z1149⟩,⟨Z1862,Z5418,Z1862,Z1862⟩,⟨(R u124 Z2674 124),Z6476,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4104,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u56 Z1221 56),(R Z5004 u102 102),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2055 56),Z5572,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z6851 u94 94),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,(R Z7173 u16 16),(R u65 Z68 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4472,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1468,(R Z5160 u78 78),Z1468,Z1468⟩,⟨(R u45 Z2299 45),(R Z5791 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z267,Z3572,(R Z7332 u16 16),Z267⟩,⟨(R u92 Z1026 92),Z4772,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1613,(R Z5271 u96 96),Z1613,Z1613⟩,⟨(R u113 Z2514 113),(R Z6238 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z388,Z3823,(R Z7536 u94 94),Z388⟩,⟨Z1165,(R Z4920 u78 78),Z1165,Z1165⟩,⟨Z1883,Z5438,Z1883,Z1883⟩,⟨Z2787,(R Z6732 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z565,(R (R Z4152 u78 78) u96 96),Z565,Z565⟩,⟨Z1281,(R Z5031 u102 102),Z1281,Z1281⟩,⟨(R (R Z2096 u102 102) u120 120),Z5619,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u107 Z3045 107),Z6902,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,Z7195,(R u65 Z130 65)⟩,⟨Z908,Z4552,Z908,Z908⟩,⟨Z1509,(R Z5198 u96 96),Z1509,Z1509⟩,⟨(R u109 Z2323 109),Z5962,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z319,Z3617,(R Z7377 u16 16),Z319⟩,⟨Z1068,(R Z4803 u96 96),Z1068,Z1068⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5319 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),Z6294,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z404,Z3880,(R Z7602 u94 94),Z404⟩,⟨Z1185,Z4952,Z1185,Z1185⟩,⟨(R Z1964 u54 54),(R Z5472 u96 96),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R Z2838 u120 120),Z6781,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u92 Z610 92),Z4212,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1316,(R Z5072 u78 78),Z1316,Z1316⟩,⟨Z2199,Z5662,Z2199,Z2199⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6939,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3261 u128 128),(R Z7003 u94 94),(R u65 Z22 65)⟩,⟨(R Z697 u16 16),Z4326,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1381 u28 28),(R Z5108 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2229 107),(R Z5712 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z187,Z3503,Z7276,Z187⟩,⟨Z980,Z4672,Z980,Z980⟩,⟨(R Z1543 u62 62),Z5229,(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6054,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z347,Z3683,Z7431,Z347⟩,⟨Z1112,(R Z4849 u96 96),Z1112,Z1112⟩,⟨(R u107 Z1819 107),Z5372,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R Z6416 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z483,Z4064,(R Z7703 u94 94),Z483⟩,⟨(R u56 Z1208 56),(R Z4983 u102 102),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2041,(R Z5534 u102 102),Z2041,Z2041⟩,⟨Z2946,Z6815,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,(R Z7086 u94 94),(R u1 Z40 1)⟩,⟨Z774,Z4426,Z774,Z774⟩,⟨(R u92 Z1441 92),(R Z5137 u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u43 Z2251 43),(R (R Z5761 u96 96) u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3546,(R Z7312 u16 16),(R u65 Z232 65)⟩,⟨Z1008,(R Z4754 u78 78),Z1008,Z1008⟩,⟨Z1586,Z5252,Z1586,Z1586⟩,⟨(R u49 Z2495 49),(R Z6172 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z372,Z3758,(R Z7492 u94 94),Z372⟩,⟨Z1153,Z4889,Z1153,Z1153⟩,⟨Z1869,Z5422,Z1869,Z1869⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6578 u94 94),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4126 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1233,(R Z5012 u96 96),Z1233,Z1233⟩,⟨(R u56 Z2061 56),Z5593,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u126 Z2989 126),Z6858,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨Z88,Z3399,(R Z7177 u16 16),Z88⟩,⟨(R u49 (R u1 Z850 1) 49),Z4490,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1474,(R (R Z5167 u78 78) u102 102),Z1474,Z1474⟩,⟨(R u45 Z2310 45),Z5810,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3589,(R (R Z7344 u16 16) u94 94),(R Z294 u78 78)⟩,⟨(R u92 Z1030 92),Z4783,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1617,Z5280,Z1617,Z1617⟩,⟨(R u113 Z2518 113),(R Z6246 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z392,Z3831,Z7554,Z392⟩,⟨Z1172,Z4928,Z1172,Z1172⟩,⟨Z1887,Z5449,Z1887,Z1887⟩,⟨Z2807,Z6752,Z2807,Z2807⟩⟩,⟨⟨(R Z589 u28 28),(R Z4164 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1293,Z5041,Z1293,Z1293⟩,⟨(R (R Z2101 u102 102) u120 120),(R Z5627 u102 102),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u124 Z3092 124),Z6910,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨Z158,Z3458,(R Z7206 u94 94),Z158⟩,⟨Z923,(R Z4562 u96 96),Z923,Z923⟩,⟨(R Z1515 u94 94),Z5208,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2327 109),Z5978,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z324,Z3632,(R Z7402 u94 94),Z324⟩,⟨Z1083,Z4815,Z1083,Z1083⟩,⟨Z1731,Z5327,Z1731,Z1731⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6304,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3978 u78 78),(R Z7634 u94 94),(R u1 Z411 1)⟩,⟨Z1189,(R Z4956 u96 96),Z1189,Z1189⟩,⟨(R Z1969 u54 54),(R Z5487 u102 102),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u56 Z2847 56),Z6787,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u45 Z622 45),Z4228,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1326,(R Z5077 u78 78),Z1326,Z1326⟩,⟨Z2204,(R Z5666 u96 96),Z2204,Z2204⟩,⟨(R u109 Z3150 109),Z6947,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 (R u56 Z3273 56) 64),Z7016,(R u65 Z26 65)⟩,⟨(R Z748 u16 16),Z4366,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1387 92),(R Z5115 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2234 107),Z5724,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z191,Z3512,(R Z7294 u16 16),Z191⟩,⟨Z986,Z4706,Z986,Z986⟩,⟨Z1573,Z5236,Z1573,Z1573⟩,⟨(R u64 Z2452 64),(R Z6068 u94 94),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z351,Z3707,(R Z7453 u94 94),Z351⟩,⟨(R u118 Z1128 118),(R Z4859 u96 96),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1837,(R Z5376 u96 96),Z1837,Z1837⟩,⟨(R u56 Z2647 56),Z6430,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z495,Z4080,(R Z7777 u94 94),Z495⟩,⟨Z1213,Z4990,Z1213,Z1213⟩,⟨Z2047,(R Z5542 u96 96),Z2047,Z2047⟩,⟨(R Z2971 u62 62),Z6823,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R Z7109 u94 94),(R u1 Z44 1)⟩,⟨Z810,(R Z4440 u102 102),Z810,Z810⟩,⟨(R u124 (R u92 Z1448 92) 124),(R Z5147 u78 78),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u107 Z2272 107),(R Z5768 u96 96),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z244,Z3557,(R Z7318 u16 16),Z244⟩,⟨(R u92 Z1017 92),(R Z4759 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1590,Z5259,Z1590,Z1590⟩,⟨(R u113 Z2506 113),Z6186,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z380,Z3763,Z7505,Z380⟩,⟨Z1157,(R Z4905 u78 78),Z1157,Z1157⟩,⟨Z1875,Z5430,Z1875,Z1875⟩,⟨(R u113 Z2718 113),(R Z6594 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4136 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1252 u96 96) u120 120),(R Z5016 u96 96),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨(R u56 Z2065 56),Z5603,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6871,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3418,(R Z7182 u16 16),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4512,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1484,(R Z5177 u78 78),Z1484,Z1484⟩,⟨(R u109 Z2314 109),(R Z5827 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3601,(R Z7351 u16 16),(R (R Z298 u78 78) u102 102)⟩,⟨Z1034,Z4792,Z1034,Z1034⟩,⟨(R Z1621 u96 96),(R Z5291 u102 102),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2522,(R (R Z6258 u16 16) u94 94),Z2522,Z2522⟩⟩,⟨⟨Z396,Z3847,Z7571,Z396⟩,⟨Z1177,Z4932,Z1177,Z1177⟩,⟨(R u45 Z1892 45),Z5458,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2830,Z6759,Z2830,Z2830⟩⟩,⟨⟨(R u92 Z594 92),(R Z4172 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1304,(R Z5057 u78 78),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5637,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z6923 u16 16) u94 94),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨Z162,Z3464,Z7230,Z162⟩,⟨Z932,(R Z4570 u96 96),Z932,Z932⟩,⟨Z1520,Z5213,Z1520,Z1520⟩,⟨(R u45 Z2333 45),(R Z5996 u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z329,Z3639,Z7411,Z329⟩,⟨Z1093,Z4825,Z1093,Z1093⟩,⟨Z1756,Z5339,Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z6326,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3986,(R Z7655 u94 94),(R u65 Z440 65)⟩,⟨Z1193,Z4965,Z1193,Z1193⟩,⟨Z2018,Z5502,Z2018,Z2018⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6794,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4236,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1335 92),(R Z5083 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2212 43),Z5679,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),Z6963,(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33063 ok33063)
