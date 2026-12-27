import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s25558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 59927477723173) (lf 819742002056183838) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893165191) (lf 1044951123436044330) (lf 13893165191) (lf 13893165191)) (node (lf 13503516619794991923246) (lf 1062942977796046890) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13892837519) (lf 92369916510248) (lf 13892837519) (lf 13892837519)) (node (lf 32439284424723) (lf 8265096200508301541416) (lf 32439284424723) (lf 32439284424723)) (node (lf 15101206729) (lf 6125057697579801018376) (lf 15101206729) (lf 15101206729)) (node (lf 66528306077753) (lf 1044942872669356092) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1532059) (lf 954870336271843392) (lf 1532059) (lf 1532059)) (node (lf 12416639145) (lf 8265042160611307880494) (lf 12416639145) (lf 12416639145)) (node (lf 1007691) (lf 765690006005432334) (lf 1007691) (lf 1007691)) (lf 3318163)) (node (node (lf 57727112241189) (lf 8264925054926368129048) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405471) (lf 950352988990685192) (lf 106115691405471) (lf 106115691405471)) (node (lf 15638241477) (lf 936838887815741476) (lf 15638241477) (lf 15638241477)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 878297595049787416) (lf 2483200005) (lf 2483200005)) (node (lf 61027123585067) (lf 900806795349000222) (lf 61027123585067) (lf 61027123585067)) (node (lf 128106595147913) (lf 1062965522348212272) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248919785) (lf 8781713122063677227050) (lf 17248919785) (lf 17248919785))) (node (node (lf 3422724115) (lf 123156241842220) (lf 3422724115) (lf 3422724115)) (node (lf 16443187379) (lf 1116992771199516716) (lf 16443187379) (lf 16443187379)) (node (lf 972894631594852500) (lf 6494019600652427411464) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445854497302006923448) (lf 1099009158747635772) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6509813785) (lf 116561319460940) (lf 6509813785) (lf 6509813785)) (node (lf 136901614182553) (lf 8265096208204882935862) (lf 136901614182553) (lf 136901614182553)) (node (lf 778319) (lf 6789140490831622602772) (lf 778319) (lf 778319)) (lf 3522841)) (node (node (lf 57728185999369) (lf 8265006119719660945432) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356260913) (lf 1004407180038225934) (lf 35738356260913) (lf 35738356260913)) (node (lf 16040911047) (lf 9445795905419894161444) (lf 16040911047) (lf 16040911047)) (lf 3293521))) (node (node (node (lf 7305658333200028598407) (lf 1116999920173121560) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 92367432810536) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 122609505796156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852679219) (lf 1153018270220517424) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080579607) (lf 927837191689322542) (lf 2080579607) (lf 2080579607)) (node (lf 34638307680295) (lf 927851479636181036) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827015) (lf 7674674271766769500168) (lf 1827015) (lf 1827015)) (lf 17181917428)) (node (node (lf 55528357437477) (lf 6198817661073102192664) (lf 55528357437477) (lf 55528357437477)) (node (lf 1126004372998078618) (lf 8265042170506912530496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876647) (lf 9445480653445977653284) (lf 876647) (lf 876647)) (lf 3326247)) (node (node (lf 101716705222793) (lf 1008889887871205400) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115691389105) (lf 116009483075620) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638257865) (lf 8707691956389057855526) (lf 15638257865) (lf 15638257865)) (lf 3440993))) (node (node (node (lf 13490135177) (lf 954870333990141982) (lf 13490135177) (lf 13490135177)) (node (lf 35737416622121) (lf 7379562412976084877352) (lf 35737416622121) (lf 35737416622121)) (node (lf 8191291231262545068174) (lf 1062977070374420584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114389) (lf 882806686598266936) (lf 16712114389) (lf 16712114389))) (node (node (lf 3825410069) (lf 878307492936286266) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 1117015860944044076) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 8707745983091911983112) (lf 8120901657) (lf 8120901657)) (lf 2105593)) (node (node (lf 100617059377319) (lf 756688305382555672) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823350956087) (lf 1008916274136842312) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990819) (lf 7674638258362913259556) (lf 1990819) (lf 1990819)) (lf 3424567)) (node (node (lf 90068884532267569981440010) (lf 864777994169057310) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 46734412161093) (lf 1062972118746890278) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040960235) (lf 7010555475006696325162) (lf 16040960235) (lf 16040960235)) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 3441023) (lf 155655) (lf 155655)) (node (lf 34637904994347) (lf 8264979101420431556638) (lf 34637904994347) (lf 34637904994347)) (node (lf 57729796874311) (lf 1071972721200316458) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040714415) (lf 7231979454286396899370) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198828687) (lf 102265520603180) (lf 113811198828687) (lf 113811198828687)) (node (lf 11289920813158002606098) (lf 819750793317302316) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 696403) (lf 738665109706276872) (lf 696403) (lf 696403)) (node (lf 113643749955258445145505848) (lf 1153029265336860732) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1269909) (lf 1116999922857476160) (lf 1269909) (lf 1269909)) (node (lf 136902151184567) (lf 9150593962542034059310) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826971) (lf 882783596854083598) (lf 1826971) (lf 1826971)) (lf 3227913)) (node (node (lf 31338833174537) (lf 7600878297068635340824) (lf 31338833174537) (lf 31338833174537)) (node (lf 105015911309487) (lf 122604673794056) (lf 105015911309487) (lf 105015911309487)) (node (lf 15906676901) (lf 1153011673150750756) (lf 15906676901) (lf 15906676901)) (lf 3293511))) (node (node (node (lf 1006706695) (lf 864774695634100248) (lf 1006706695) (lf 1006706695)) (node (lf 61027123585039) (lf 8265069173412979130398) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262142083443769540) (lf 1153037514895786032) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17248919729) (lf 828759092486406192) (lf 17248919729) (lf 17248919729))) (node (node (lf 46730922074131) (lf 10939777068) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416491669) (lf 927843783054671916) (lf 12416491669) (lf 12416491669)) (node (lf 974937) (lf 7231889363602151653384) (lf 974937) (lf 974937)) (node (lf 8523833403) (lf 8560172060188781084734) (lf 8523833403) (lf 8523833403))) (node (node (lf 158336117375006) (lf 13087260748) (lf 158336117375006) (lf 158336117375006)) (node (lf 34638710399019) (lf 8265006138411358617658) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827023) (lf 8707691946493453205524) (lf 1827023) (lf 1827023)) (lf 3244321)) (node (node (lf 128104447402149) (lf 7600959361861928157208) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592305) (lf 950352989795991572) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266164902) (lf 8560054953404329705510) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473749))) (node (node (node (lf 9740205143286557491204) (lf 89620801224734) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105015105872015) (lf 7379481348182792060968) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124504285802504260) (lf 130856849883196) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 2007157) (lf 8707746005082144538672) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 1008901984982138926) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091751) (lf 109959619084332) (lf 105015777091751) (lf 105015777091751)) (node (lf 1630359) (lf 882780298319200264) (lf 1630359) (lf 1630359)) (lf 70927023792239)) (node (node (lf 10773348921001831055364) (lf 7379409281792660979736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738222026797) (lf 1008911876090331200) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892581) (lf 7010528450110397169700) (lf 1892581) (lf 1892581)) (lf 3457325)) (node (node (lf 8560118009301034123428) (lf 6862945487022662680606) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115624272048) (lf 1044957720103157796) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638241481) (lf 1044926379994873894) (lf 15638241481) (lf 15638241481)) (lf 3539297))) (node (node (node (lf 1171471) (lf 107212987940894) (lf 1171471) (lf 1171471)) (node (lf 1369121227842879528) (lf 8265006128515753967656) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1712209) (lf 1153051261945249900) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 1153022668267028536) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252196339615170568) (lf 954870335869190202) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772715033) (lf 7084369475098456277038) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564368537) (lf 9002947931467330224136) (lf 14564368537) (lf 14564368537)) (lf 2105537)) (node (node (lf 100617059360903) (lf 783709901133545496) (lf 100617059360903) (lf 100617059360903)) (node (lf 34638576148527) (lf 9150593976835685220424) (lf 34638576148527) (lf 34638576148527)) (node (lf 7315726437) (lf 9445525689442251440164) (lf 7315726437) (lf 7315726437)) (lf 3277113)) (node (node (lf 128654538793122) (lf 1116979577059901470) (lf 128654538793122) (lf 128654538793122)) (node (lf 116561655931074) (lf 1004399485335765034) (lf 116561655931074) (lf 116561655931074)) (node (lf 16846282987) (lf 8707655929791062081578) (lf 16846282987) (lf 16846282987)) (lf 3178869)))) (node (node (node (node (lf 1204359) (lf 95668450910254) (lf 1204359) (lf 1204359)) (node (lf 61026184060967) (lf 7600923336363444011038) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120437257) (lf 1153044111562899498) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248936173) (lf 7674728333653995716650) (lf 17248936173) (lf 17248936173))) (node (node (lf 1712271) (lf 109962102112300) (lf 1712271) (lf 1712271)) (node (lf 16308953267) (lf 1008901980485435436) (lf 16308953267) (lf 16308953267)) (node (lf 1728659) (lf 8707601867903835865096) (lf 1728659) (lf 1728659)) (node (lf 141303956283577) (lf 1153035862406725692) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86441664369572064459407374) (lf 927851487487967304) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953526441) (lf 8264979114614571089974) (lf 12953526441) (lf 12953526441)) (node (lf 2056395) (lf 1098956382189092878) (lf 2056395) (lf 2056395)) (lf 3293455)) (node (node (lf 26940786647049) (lf 7084387477402337886232) (lf 26940786647049) (lf 26940786647049)) (node (lf 7084410014100092207262) (lf 1062972116733624328) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7449944167) (lf 8707745998485074772004) (lf 7449944167) (lf 7449944167)) (lf 3391821))) (node (node (node (lf 2617368583) (lf 900809545872900120) (lf 2617368583) (lf 2617368583)) (node (lf 97318524510351) (lf 1008893186406088734) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443769480) (lf 1004407182856798264) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638077617) (lf 9445561724836340236336) (lf 15638077617) (lf 15638077617))) (node (node (lf 10268876947) (lf 837765199141748782) (lf 10268876947) (lf 10268876947)) (node (lf 101167016476820) (lf 900825483422728236) (lf 101167016476820) (lf 101167016476820)) (node (lf 1777875) (lf 8781415865796572561416) (lf 1777875) (lf 1777875)) (node (lf 2056427) (lf 8707800059272789360708) (lf 2056427) (lf 2056427))) (node (node (lf 352291) (lf 113262784921678) (lf 352291) (lf 352291)) (node (lf 34638576115755) (lf 1008908577555447866) (lf 34638576115755) (lf 34638576115755)) (node (lf 106390194929471084095537232) (lf 1153002877057728532) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3227941)) (node (node (lf 101716168335497) (lf 900803496814116888) (lf 101716168335497) (lf 101716168335497)) (node (lf 70922862567481) (lf 950352990869733412) (lf 70922862567481) (lf 70922862567481)) (node (lf 66527500509225) (lf 8560081975002093977638) (lf 66527500509225) (lf 66527500509225)) (lf 3424599))) (node (node (node (lf 9740205152083657170948) (lf 878301993499017246) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7010555477762724118670) (lf 7084369471799921393704) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197523471) (lf 140746079068220) (lf 61028197523471) (lf 61028197523471)) (node (lf 13724918087124272316500) (lf 9445777897618454413360) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159251) (lf 95668451393582) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 136347495530540) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 1071931485487333384) (lf 6510288981) (lf 6510288981)) (lf 115457138711704186097745982)) (node (node (lf 1368103) (lf 8264852997332330070040) (lf 1368103) (lf 1368103)) (node (lf 173727132655660) (lf 9150512907644345892928) (lf 173727132655660) (lf 173727132655660)) (node (lf 1925351) (lf 8707628904894762926116) (lf 1925351) (lf 1925351)) (lf 3244337)) (node (node (lf 1400875) (lf 7600815249972386922526) (lf 1400875) (lf 1400875)) (node (lf 1153027620231119024) (lf 1153044111160246308) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16712016041) (lf 7231979452087373643814) (lf 16712016041) (lf 16712016041)) (lf 3178857))) (node (node (node (lf 9961448981879698046982) (lf 900827139132686376) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879702697) (lf 7600959370658021179432) (lf 11879702697) (lf 11879702697)) (node (lf 53331750395977) (lf 7231763262812585050120) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130803) (lf 8707908139066776682552) (lf 16712130803) (lf 16712130803))) (node (node (lf 972878684850667668) (lf 107214866989114) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 66524816023593) (lf 8264979110216524578862) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885001) (lf 6272631653468280750094) (lf 16711885001) (lf 16711885001)) (lf 141303956119745)) (node (node (lf 8486322024707362447522) (lf 83567984345112) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823216705583) (lf 116556688949324) (lf 69823216705583) (lf 69823216705583)) (node (lf 7852630117) (lf 7674674287159932289060) (lf 7852630117) (lf 7852630117)) (lf 3244349)) (node (node (lf 33538393350187) (lf 7084333437505344225310) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630279) (lf 116009885728810) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 8707664936990316838954) (lf 15772246187) (lf 15772246187)) (lf 3252619)))) (node (node (node (node (lf 106663500726406) (lf 878294296514854936) (lf 106663500726406) (lf 106663500726406)) (node (lf 34637770743847) (lf 864777998329970718) (lf 34637770743847) (lf 34637770743847)) (node (lf 99135164195684672269221896) (lf 1004407182319927344) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927409) (lf 8560226092389193351210) (lf 16040927409) (lf 16040927409))) (node (node (lf 1450121) (lf 113260637044780) (lf 1450121) (lf 1450121)) (node (lf 133603213598867) (lf 864791188308672556) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762089264516544363790356) (lf 747672308961034248) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445854497302812360920) (lf 1153049056546455612) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 999903581552459918) (lf 109962102554696) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16711622825) (lf 8265006136212335362102) (lf 16711622825) (lf 16711622825)) (node (lf 6510321749) (lf 8560226076996030562318) (lf 6510321749) (lf 6510321749)) (lf 3375385)) (node (node (lf 57727112224777) (lf 7379562404179991855128) (lf 57727112224777) (lf 57727112224777)) (node (lf 864796144030826654) (lf 950352989393338382) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577798375) (lf 8707908128071660404772) (lf 16577798375) (lf 16577798375)) (lf 3408207))) (node (node (node (lf 13355786375) (lf 927848735823216664) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221927) (lf 927833887449907240) (lf 131403519221927) (lf 131403519221927)) (node (lf 7181279307) (lf 1062972119954849848) (lf 7181279307) (lf 7181279307)) (node (lf 1071986469257216176) (lf 1044931877553012784) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1253525) (lf 900815593925050414) (lf 1253525) (lf 1253525)) (node (lf 1499191) (lf 1008911876090232876) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 8707655911099364409352) (lf 1777815) (lf 1777815)) (node (lf 17249034477) (lf 8781713142954398154832) (lf 17249034477) (lf 17249034477))) (node (node (lf 1400995) (lf 1117015865977405536) (lf 1400995) (lf 1400995)) (node (lf 105015911211163) (lf 1116994970625966138) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589668560) (lf 747687702123823140) (lf 140752589668560) (lf 140752589668560)) (lf 3162407)) (node (node (lf 128104984289445) (lf 8265069170114444247064) (lf 128104984289445) (lf 128104984289445)) (node (lf 70922862534705) (lf 792723700746420260) (lf 70922862534705) (lf 70922862534705)) (node (lf 108807751456828358694338600) (lf 8560090982201348735014) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440987))) (node (node (node (lf 92919001325703) (lf 900809546275553310) (lf 92919001325703) (lf 92919001325703)) (node (lf 8781505959783715618958) (lf 819747499614322728) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929432590) (lf 1153044112905076798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712114419) (lf 1062947375842558002) (lf 16712114419) (lf 16712114419))) (node (node (lf 6715326495144419672198) (lf 927848737836482614) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 1117005965339246636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 7674701293364533772296) (lf 6510288969) (lf 6510288969)) (lf 70927023808609)) (node (node (lf 88858040197222780681601030) (lf 6715371531134182948888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244511) (lf 954868682575216704) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990891) (lf 6789194542823244169252) (lf 1990891) (lf 1990891)) (lf 3195187)) (node (node (lf 90067113590792198824411146) (lf 756691607272882206) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1614019) (lf 1004403883113906214) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 8707908129171172032550) (lf 1925227) (lf 1925227)) (lf 3342697))) (node (node (node (lf 10671480967) (lf 1008898686447255592) (lf 10671480967) (lf 10671480967)) (node (lf 12953460905) (lf 927833887450169384) (lf 12953460905) (lf 12953460905)) (node (lf 14027448521) (lf 666607515668217864) (lf 14027448521) (lf 14027448521)) (node (lf 1117028513516142774) (lf 1062953972912341052) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1269787) (lf 107215269232704) (lf 1269787) (lf 1269787)) (node (lf 11511308769138242404392) (lf 8265006131814288850990) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 761931) (lf 8560027918612425900046) (lf 761931) (lf 761931)) (lf 3219847)) (node (node (lf 1384489) (lf 1116976278525018136) (lf 1384489) (lf 1384489)) (node (lf 69823216672799) (lf 1008922873220038740) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564517) (lf 9002839860469435924516) (lf 7852564517) (lf 7852564517)) (lf 3473729)) (node (node (lf 59927477723179) (lf 6863008537417445982238) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893181639) (lf 1004407181917274154) (lf 13893181639) (lf 13893181639)) (node (lf 1941733) (lf 855777391849996330) (lf 1941733) (lf 1941733)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 11068532865974057410596) (lf 7084387480700872769566) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8486430125394151096454) (lf 1044957720505810986) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943791) (lf 1071950177185005610) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 95668450738220) (lf 13892968591) (lf 13892968591)) (node (lf 63225878470707) (lf 9150593959243499175976) (lf 63225878470707) (lf 63225878470707)) (node (lf 15101206729) (lf 6272631650169745866760) (lf 15101206729) (lf 15101206729)) (node (lf 70926621024313) (lf 1062957271447273532) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10671579283) (lf 1008911880586788928) (lf 10671579283) (lf 10671579283)) (node (lf 12416639129) (lf 1008901980485681198) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608356753915930) (lf 7010528438015769264142) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326211)) (node (node (lf 31339370061863) (lf 6863008534118911098904) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691372719) (lf 1004396184519131144) (lf 106115691372719) (lf 106115691372719)) (node (lf 15638241445) (lf 1044925280483246116) (lf 15638241445) (lf 15638241445)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 819744752580083736) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810447) (lf 954849988058906654) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906181) (lf 1062972119417978928) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709713) (lf 9003074050948594499626) (lf 15906709713) (lf 15906709713))) (node (node (lf 12013707411) (lf 123158389325868) (lf 12013707411) (lf 12013707411)) (node (lf 12013838485) (lf 100064014286892) (lf 12013838485) (lf 12013838485)) (node (lf 1098997070630109332) (lf 6789167505832317108232) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445854496202495295672) (lf 1153052355081388092) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6510092319) (lf 123158389325900) (lf 6510092319) (lf 6510092319)) (node (lf 9150449853405433495704) (lf 1008906380545622070) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1040479) (lf 6789167512429386874900) (lf 1040479) (lf 1040479)) (lf 3359007)) (node (node (lf 97318121824421) (lf 9150449835259330035736) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362592317) (lf 1044957718626762766) (lf 4362592317) (lf 4362592317)) (node (lf 16040911015) (lf 6494019617145101828134) (lf 16040911015) (lf 16040911015)) (lf 3342673))) (node (node (node (lf 1122313) (lf 89620399243288) (lf 1122313) (lf 1122313)) (node (lf 105015105904783) (lf 6715398561528040243240) (lf 105015105904783) (lf 105015105904783)) (node (lf 12249052440094493458500) (lf 127558314950716) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16443662515) (lf 8707718983484380266544) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 927848737299611694) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 954873077803057196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023647) (lf 8707691939896383438856) (lf 2023647) (lf 2023647)) (lf 17181917420)) (node (node (lf 10773096719422698307588) (lf 711652306961285144) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1126004372998013082) (lf 9150485886046581620800) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942183) (lf 6494019616045590200356) (lf 942183) (lf 942183)) (lf 3162411)) (node (node (lf 128105521225897) (lf 756691601769955358) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197744825) (lf 122606552842276) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257833) (lf 9445561719338782097446) (lf 15638257833) (lf 15638257833)) (lf 3473761))) (node (node (node (lf 13490266249) (lf 1008895937332641822) (lf 13490266249) (lf 13490266249)) (node (lf 35737416605737) (lf 864783492532666408) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125297806) (lf 1071984269629177960) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2040053) (lf 936849882932019256) (lf 2040053) (lf 2040053))) (node (node (lf 31337759285257) (lf 900827140340645946) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 123153758814252) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272277) (lf 8560226073697495678984) (lf 15101272277) (lf 15101272277)) (lf 17249018081)) (node (node (lf 96218610196615) (lf 7822176175558769311768) (lf 96218610196615) (lf 96218610196615)) (node (lf 35738356146207) (lf 8265069196502723313736) (lf 35738356146207) (lf 35738356146207)) (node (lf 1597603) (lf 8560081973902582349860) (lf 1597603) (lf 1597603)) (lf 3506487)) (node (node (lf 129205167055019) (lf 900806791724892190) (lf 129205167055019) (lf 129205167055019)) (node (lf 55531042086981) (lf 1071979318001647654) (lf 55531042086981) (lf 55531042086981)) (node (lf 16846266603) (lf 7231916403891613597738) (lf 16846266603) (lf 16846266603)) (lf 3309935)))) (node (node (node (node (lf 548871) (lf 3473791) (lf 548871) (lf 548871)) (node (lf 26941189349391) (lf 837756400565698590) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535120453641) (lf 1071979318270083114) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143362735) (lf 7674701312056231444522) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 927837191354310790) (lf 107214866432044) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11289920815357025861650) (lf 837765192095219756) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1745107) (lf 7231862342004387381256) (lf 1745107) (lf 1745107)) (node (lf 113643749955257345633878072) (lf 1044949469739221052) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1261716) (lf 105564056043584) (lf 1261716) (lf 1261716)) (node (lf 101717107875993) (lf 1008901982499110958) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728715) (lf 1044913185855340558) (lf 1728715) (lf 1728715)) (lf 3293449)) (node (node (lf 57728185999399) (lf 8264961083723387158552) (lf 57728185999399) (lf 57728185999399)) (node (lf 105015911309471) (lf 950373879711924232) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443547845) (lf 8707718976887310499876) (lf 16443547845) (lf 16443547845)) (lf 3408201))) (node (node (node (lf 1543577607) (lf 864780748853870616) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122169870) (lf 927828393113272350) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7969930299079227113608) (lf 1153044111965552688) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906513073) (lf 7010591507102250238000) (lf 15906513073) (lf 15906513073))) (node (node (lf 46730922074117) (lf 13087260716) (lf 46730922074117) (lf 46730922074117)) (node (lf 16443187365) (lf 1008908577555300396) (lf 16443187365) (lf 16443187365)) (node (lf 974919) (lf 7674611221371986198536) (lf 974919) (lf 974919)) (node (lf 8255332411) (lf 9445615775728450175038) (lf 8255332411) (lf 8255332411))) (node (node (lf 1335331) (lf 954876383787122766) (lf 1335331) (lf 1335331)) (node (lf 33539064487979) (lf 9150449853951027707962) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826975) (lf 855765297222090772) (lf 1826975) (lf 1826975)) (lf 3293473)) (node (node (lf 101716705222823) (lf 7822320290746845429784) (lf 101716705222823) (lf 101716705222823)) (node (lf 70922862583857) (lf 1004399483859370004) (lf 70922862583857) (lf 70922862583857)) (node (lf 1908841) (lf 6789194543922755797030) (lf 1908841) (lf 1908841)) (lf 3539285))) (node (node (node (lf 9740205152082650513412) (lf 107212987269150) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131404458746023) (lf 8264925063722461151272) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806791) (lf 134155384815676) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528306159701) (lf 9445615768031868780592) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268893319) (lf 1008913530592428078) (lf 10268893319) (lf 10268893319)) (node (lf 135802505339063) (lf 113254932774956) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023575) (lf 936823494652952584) (lf 2023575) (lf 2023575)) (lf 70927023726655)) (node (node (lf 10773348923200854310916) (lf 711652309108768792) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1423172670715281452) (lf 1116998268757835840) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1925349) (lf 7231889378995314442276) (lf 1925349) (lf 1925349)) (lf 3522863)) (node (node (lf 8560081976655523119240) (lf 7084306415907579953182) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1153027620231119024) (lf 1062965521542905892) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241449) (lf 1062940778772791334) (lf 15638241449) (lf 15638241449)) (lf 3162467))) (node (node (node (lf 43432789794827) (lf 92369915838504) (lf 43432789794827) (lf 43432789794827)) (node (lf 1369129474381430824) (lf 9150449844055423057960) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 44535523156041) (lf 6272532570977943535624) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523817079) (lf 8707718987882426777656) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715094446217) (lf 1008908582051905594) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279136297) (lf 8264961095818015064110) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272265) (lf 9445669789237164769288) (lf 15101272265) (lf 15101272265)) (lf 17248821441)) (node (node (lf 127005875364007) (lf 819738698689380376) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638576148511) (lf 1008916276150272072) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852597349) (lf 9445534696641506197540) (lf 7852597349) (lf 7852597349)) (lf 3391803)) (node (node (lf 128655344099490) (lf 86869874671646) (lf 128655344099490) (lf 128655344099490)) (node (lf 125357748953282) (lf 950357389318963242) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040943819) (lf 8781442906086034505770) (lf 16040943819) (lf 16040943819)) (lf 3195253)))) (node (node (node (node (lf 1597575) (lf 123158389325859) (lf 1597575) (lf 1597575)) (node (lf 34637904994319) (lf 7822284265248361283614) (lf 34637904994319) (lf 34637904994319)) (node (lf 57729259970569) (lf 1004403883784994864) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960209) (lf 8560172049193664806954) (lf 16040960209) (lf 16040960209))) (node (node (lf 11879440521) (lf 109964249595948) (lf 11879440521) (lf 11879440521)) (node (lf 12550824083) (lf 1116988373152940076) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 9445471630853560107016) (lf 1744981) (lf 1744981)) (node (lf 136905641238745) (lf 1062977062656868412) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 105014031999119) (lf 1008916278633300040) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953526425) (lf 837769594705231926) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 1152999578522845198) (lf 1663131) (lf 1663131)) (lf 3326223)) (node (node (lf 57727649128485) (lf 7600896311467144855576) (lf 57727649128485) (lf 57727649128485)) (node (lf 864796144299327662) (lf 1153044109281198088) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7047274535) (lf 8560226089090658467876) (lf 7047274535) (lf 7047274535)) (lf 3440973))) (node (node (node (lf 9597689991) (lf 900827138058944536) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221931) (lf 864783491727196200) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262142083443753096) (lf 936849883133509688) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17248690353) (lf 855780690384879664) (lf 17248690353) (lf 17248690353))) (node (node (lf 117108257235091) (lf 878304193596047406) (lf 117108257235091) (lf 117108257235091)) (node (lf 134152768077988) (lf 105558217064492) (lf 134152768077988) (lf 134152768077988)) (node (lf 1827033) (lf 792708305234821128) (lf 1827033) (lf 1827033)) (node (lf 2056379) (lf 9445669822222513602628) (lf 2056379) (lf 2056379))) (node (node (lf 417827) (lf 1008922875703066708) (lf 417827) (lf 417827)) (node (lf 32439015923739) (lf 8265096210403906191418) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564909264) (lf 6272640672762163413028) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3260709)) (node (node (lf 128105521160359) (lf 954846689524023320) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362575921) (lf 1004396186398179364) (lf 4362575921) (lf 4362575921)) (node (lf 13282196222757368004680) (lf 8707655927592038826022) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490135))) (node (node (node (lf 10268778631) (lf 878304192522305566) (lf 10268778631) (lf 10268778631)) (node (lf 8781505959783715651750) (lf 7379517376979811090472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465414) (lf 140752454680636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1675403390463279188) (lf 9003074054247129382960) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10671546503) (lf 107214061682734) (lf 10671546503) (lf 10671546503)) (node (lf 105015642742935) (lf 8456339500) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 1098953083654209544) (lf 5973385289) (lf 5973385289)) (lf 115457138711701987074490430)) (node (node (lf 30239724216359) (lf 9150296712871999160344) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 927847084810944576) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 8781415881189735350308) (lf 1990887) (lf 1990887)) (lf 3309873)) (node (node (lf 32438747504683) (lf 7822176178857304195102) (lf 32438747504683) (lf 32438747504683)) (node (lf 140750441873584) (lf 950352991003951142) (lf 140750441873584) (lf 140750441873584)) (node (lf 15638012073) (lf 7674701309857208188966) (lf 15638012073) (lf 15638012073)) (lf 3211625))) (node (node (node (lf 9961593105863866925062) (lf 107213658619944) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12953460911) (lf 8265042157312772997160) (lf 12953460911) (lf 12953460911)) (node (lf 1513254010252525640) (lf 7674485120582419595272) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16712130791) (lf 882809985133166652) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822186296669536392) (lf 900825489529700416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023577) (lf 837765196658720814) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564270233) (lf 6493992582353198022670) (lf 14564270233) (lf 14564270233)) (lf 17248821441)) (node (node (lf 8486285992611741450374) (lf 927825091356885016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216705567) (lf 1117015860944044108) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693637) (lf 8560118002699601379364) (lf 7315693637) (lf 7315693637)) (lf 3277117)) (node (node (lf 59926672416811) (lf 7600842271570151194654) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302198343) (lf 122606955495466) (lf 5302198343) (lf 5302198343)) (node (lf 1941613) (lf 828755793951522858) (lf 1941613) (lf 1941613)) (lf 3375481)))) (node (node (node (node (lf 1409359877) (lf 89620398571544) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 7600959365160463040542) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135754527527676485861384) (lf 1004410480854859824) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17248936145) (lf 8707800044979138199594) (lf 17248936145) (lf 17248936145))) (node (node (lf 1712265) (lf 113262784528428) (lf 1712265) (lf 1712265)) (node (lf 8929061901273685835922) (lf 100060658843692) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 7674593206973476683784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445854497302812360888) (lf 1071986461069115452) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 999903581552427150) (lf 109964250038344) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 16711622809) (lf 864791192469504054) (lf 16711622809) (lf 16711622809)) (node (lf 6510321741) (lf 8781695092272004923406) (lf 6510321741) (lf 6510321741)) (lf 3408153)) (node (node (lf 31339370061833) (lf 864774696439644184) (lf 31339370061833) (lf 31339370061833)) (node (lf 860289795624386718) (lf 1004396184921784334) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15638257863) (lf 8781695104366632828964) (lf 15638257863) (lf 15638257863)) (lf 3440975))) (node (node (node (lf 11208351879) (lf 954870333587488792) (lf 11208351879) (lf 11208351879)) (node (lf 105015240155279) (lf 954855485616783400) (lf 105015240155279) (lf 105015240155279)) (node (lf 128656686538946) (lf 1153044112502423608) (lf 128656686538946) (lf 128656686538946)) (node (lf 1153052362329948336) (lf 1062946276330930224) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14295441557) (lf 900827139535339566) (lf 14295441557) (lf 14295441557)) (node (lf 34638441930803) (lf 1116998268757737516) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728711) (lf 9445525674049088651272) (lf 1728711) (lf 1728711)) (lf 16846332141)) (node (node (lf 1466531) (lf 123156242088032) (lf 1466531) (lf 1466531)) (node (lf 138001528610987) (lf 900825483691229248) (lf 138001528610987) (lf 138001528610987)) (node (lf 1153045214564909264) (lf 7674593222366639472676) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211559)) (node (node (lf 101716168319113) (lf 8265096191712208519192) (lf 101716168319113) (lf 101716168319113)) (node (lf 8657575993) (lf 1004399484933111844) (lf 8657575993) (lf 8657575993)) (node (lf 13282196222757367775272) (lf 828753594928267302) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 900827138461597726) (lf 110511187370119) (lf 110511187370119)) (node (lf 1450033) (lf 7084387486198430908456) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 1099000917779185732) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662549) (lf 1153019369732145202) (lf 16443662549) (lf 16443662549))) (node (node (lf 1253401) (lf 1008906383028650038) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 113258154016812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967257) (lf 8560145008904202862600) (lf 8120967257) (lf 8120967257)) (lf 70927023808577)) (node (node (lf 88859811120685952419553314) (lf 6862945483724127797272) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823350956091) (lf 9150593972437638709312) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925315) (lf 792723698397610020) (lf 1925315) (lf 1925315)) (lf 3227955)) (node (node (lf 90068884532267570048622626) (lf 783713199668428830) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1630403) (lf 122606687060006) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 9445777892120896274470) (lf 7449976939) (lf 7449976939)) (lf 3178861))) (node (node (node (lf 11745222791) (lf 1008913530189774888) (lf 11745222791) (lf 11745222791)) (node (lf 12953460905) (lf 1008898681950797864) (lf 12953460905) (lf 12953460905)) (node (lf 15101206735) (lf 7010429355525432049672) (lf 15101206735) (lf 15101206735)) (node (lf 2039929) (lf 1098982770468175932) (lf 2039929) (lf 2039929))) (node (node (lf 3959676955) (lf 927847087293972544) (lf 3959676955) (lf 3959676955)) (node (lf 11511308769138242404376) (lf 9150449847353957941294) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1007709) (lf 8707601871202370748430) (lf 1007709) (lf 1007709)) (lf 3252619)) (node (node (lf 26940786663461) (lf 83571339788312) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216607263) (lf 1117009264277127252) (lf 69823216607263) (lf 69823216607263)) (node (lf 6778560549) (lf 9445561718239270469668) (lf 6778560549) (lf 6778560549)) (lf 3522881)) (node (node (lf 33538393350181) (lf 7084369466302363254814) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503794375) (lf 950367284923760682) (lf 15503794375) (lf 15503794375)) (node (lf 1957999) (lf 882798990016872490) (lf 1957999) (lf 1957999)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 1433647) (lf 7379535385880762466334) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 1062965521945559082) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 1098971775351881770) (lf 16040911055) (lf 16040911055))) (node (node (lf 96217938911367) (lf 100066497314860) (lf 96217938911367) (lf 96217938911367)) (node (lf 11289668611578869858322) (lf 1008898683964227624) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1712329) (lf 6493992579054663139336) (lf 1712329) (lf 1712329)) (node (lf 113643749955258445950812216) (lf 1071964470836232252) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550660251) (lf 1008913531800387648) (lf 12550660251) (lf 12550660251)) (node (lf 16711622839) (lf 8265069182209072152622) (lf 16711622839) (lf 16711622839)) (node (lf 1827019) (lf 8707628892800135020558) (lf 1827019) (lf 1827019)) (lf 3547567)) (node (node (lf 26940786663433) (lf 7084369463003828371480) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691372703) (lf 1004399483054063624) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443613413) (lf 1062939679261163556) (lf 16443613413) (lf 16443613413)) (lf 3293509))) (node (node (node (lf 4630814725) (lf 878301993096364056) (lf 4630814725) (lf 4630814725)) (node (lf 61027123585063) (lf 1008893184392658974) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595131529) (lf 1071979318672736304) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709681) (lf 9445795908718429044778) (lf 15906709681) (lf 15906709681))) (node (node (lf 7748434236364146507923) (lf 136350381572140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443138213) (lf 864793387331960876) (lf 16443138213) (lf 16443138213)) (node (lf 1098995421161226388) (lf 765686707470549000) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 1153055653616320572) (lf 2056315) (lf 2056315))) (node (node (lf 6510092313) (lf 136352529055820) (lf 6510092313) (lf 6510092313)) (node (lf 1531963) (lf 7379562422871689527354) (lf 1531963) (lf 1531963)) (node (lf 778271) (lf 792714902304587796) (lf 778271) (lf 778271)) (lf 3440927)) (node (node (lf 101716168335525) (lf 864774699795087384) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356228145) (lf 1062972117136277518) (lf 35738356228145) (lf 35738356228145)) (node (lf 16577781927) (lf 765703200144965670) (lf 16577781927) (lf 16577781927)) (lf 3375445))) (node (node (node (lf 40134926082057) (lf 107212585287704) (lf 40134926082057) (lf 40134926082057)) (node (lf 131404458746027) (lf 6862972514117985091624) (lf 131404458746027) (lf 131404458746027)) (node (lf 12249124497688531386436) (lf 129756532932668) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16577880243) (lf 7674728336952530599984) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691241495) (lf 954858789453594670) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407757334) (lf 1008916274136809516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826967) (lf 9445561702846107680776) (lf 1826967) (lf 1826967)) (lf 16779215084)) (node (node (lf 10773348923201055662114) (lf 6862900447727854010392) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1126002723126591642) (lf 900825487046672448) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942187) (lf 6789167521225479897124) (lf 942187) (lf 942187)) (lf 3195179)) (node (node (lf 128105521160329) (lf 6420223629252828135454) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197744817) (lf 1004407181514620964) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835915945) (lf 882796790993616934) (lf 136904835915945) (lf 136904835915945)) (lf 3490145))) (node (node (node (lf 900812294652502150) (lf 1008913529518686238) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11215908654132681343016) (lf 7600923341861002149928) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8781650092566125265038) (lf 1153049062921994344) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007269) (lf 1044936275599523896) (lf 2007269) (lf 2007269))) (node (node (lf 3825410057) (lf 107214866579514) (lf 3825410057) (lf 3825410057)) (node (lf 35737953558553) (lf 136347898544172) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368585) (lf 8707800026287440527368) (lf 14564368585) (lf 14564368585)) (lf 17249018049)) (node (node (lf 127005338443943) (lf 8264898033328603856920) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956079) (lf 9150512912042392404040) (lf 69823350956079) (lf 69823350956079)) (node (lf 8929278100447367282850) (lf 8707655926492527198244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178809)) (node (node (lf 102266259726498) (lf 954849988058644510) (lf 102266259726498) (lf 102266259726498)) (node (lf 97926681079912863791333380) (lf 1153044111294464038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726091) (lf 7674638261661448142890) (lf 15906726091) (lf 15906726091)) (lf 3342703)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 61026184060971) (lf 7379562407478526738462) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729259986953) (lf 1098994318964588586) (lf 57729259986953) (lf 57729259986953)) (node (lf 1076488969238724782) (lf 8707718980185845383210) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1171593) (lf 105564055535660) (lf 1171593) (lf 1171593)) (node (lf 12550856883) (lf 864786790262095916) (lf 12550856883) (lf 12550856883)) (node (lf 1728707) (lf 7674584199774221926408) (lf 1728707) (lf 1728707)) (node (lf 141303956300009) (lf 1062963868517138492) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302559) (lf 107215269642304) (lf 1302559) (lf 1302559)) (node (lf 136901614297257) (lf 1116988373556199470) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056403) (lf 1062927584633257998) (lf 2056403) (lf 2056403)) (lf 3326217)) (node (node (lf 57727112241161) (lf 9150404799263056248856) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911243935) (lf 1004417075240370184) (lf 105015911243935) (lf 105015911243935)) (node (lf 16443547813) (lf 7674728330355460833316) (lf 16443547813) (lf 16443547813)) (lf 3424585))) (node (node (node (lf 2617319431) (lf 864774695835664408) (lf 2617319431) (lf 2617319431)) (node (lf 97318524510375) (lf 8265096195010743402526) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560226109437932765320) (lf 122607492366386) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17248886993) (lf 8560118009296671146032) (lf 17248886993) (lf 17248886993))) (node (node (lf 1243039678052057092) (lf 819750800632234030) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16443187349) (lf 1116994970222805036) (lf 16443187349) (lf 16443187349)) (node (lf 581655) (lf 8560054936911655288840) (lf 581655) (lf 581655)) (node (lf 8255266875) (lf 8560226103384309628990) (lf 8255266875) (lf 8255266875))) (node (node (lf 303139) (lf 1008919579315667022) (lf 303139) (lf 303139)) (node (lf 33539064487963) (lf 864793391492759610) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843297) (lf 882786895388966932) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 97318121824393) (lf 8265042148516679974936) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738222010417) (lf 122605479100436) (lf 35738222010417) (lf 35738222010417)) (node (lf 66527500754985) (lf 792724797909237798) (lf 66527500754985) (lf 66527500754985)) (lf 3359063))) (node (node (node (lf 79791760605869319544422404) (lf 878297595452440606) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403384938639) (lf 783718702595293224) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523106831) (lf 140746078969916) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528306045013) (lf 8707800048277673082928) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282175639) (lf 1116988376039227438) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 116553870311468) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002143725928598) (lf 1044909887320457224) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 115457138711704186634747998)) (node (node (lf 15369314469) (lf 7600770210677578252312) (lf 15369314469) (lf 15369314469)) (node (lf 173727132655674) (lf 105561572606016) (lf 173727132655674) (lf 173727132655674)) (node (lf 1876163) (lf 7674611236765148987428) (lf 1876163) (lf 1876163)) (lf 3178801)) (node (node (lf 8560118009301034123400) (lf 7379454321087469649950) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140750441922744) (lf 1062972118612672548) (lf 140750441922744) (lf 140750441922744)) (node (lf 136904835899561) (lf 1071947978161750054) (lf 136904835899561) (lf 136904835899561)) (lf 3260771))) (node (node (node (lf 43432789794823) (lf 107213658357800) (lf 43432789794823) (lf 43432789794823)) (node (lf 1369129474381414440) (lf 864783495888109608) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 53331750412365) (lf 639585917903945736) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 7674728341350577111096) (lf 8121147447) (lf 8121147447))) (node (node (lf 828746454143238280) (lf 1008913531397734458) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524279136281) (lf 819750798149206062) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711950553) (lf 8707908112678497615880) (lf 16711950553) (lf 16711950553)) (lf 17249018081)) (node (node (lf 127005338427527) (lf 837753097467297816) (lf 127005338427527) (lf 127005338427527)) (node (lf 69823216705591) (lf 1008922871206674508) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047258181) (lf 828752495416639524) (lf 7047258181) (lf 7047258181)) (lf 3178813)) (node (node (lf 1053944579064422562) (lf 6715398556030482104350) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1026937276696404162) (lf 950360687853895722) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040943787) (lf 9002803834970951778346) (lf 16040943787) (lf 16040943787)) (lf 3277173)))) (node (node (node (node (lf 1335443) (lf 123156241842243) (lf 1335443) (lf 1335443)) (node (lf 61027123601455) (lf 8265006123018195828766) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729796874249) (lf 116010288382000) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960177) (lf 8707746001783609655338) (lf 16040960177) (lf 16040960177))) (node (node (lf 14026924169) (lf 10939367468) (lf 14026924169) (lf 14026924169)) (node (lf 16308986035) (lf 95665967710252) (lf 16308986035) (lf 16308986035)) (node (lf 64327135043605) (lf 6272640657369000624136) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238713) (lf 1071984262045827132) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 999886538786652302) (lf 1008916280780783688) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16711688377) (lf 864791189114060854) (lf 16711688377) (lf 16711688377)) (node (lf 2056347) (lf 7674728318260832927758) (lf 2056347) (lf 2056347)) (lf 3178773)) (node (node (lf 31338833158153) (lf 7822257240352062128152) (lf 31338833158153) (lf 31338833158153)) (node (lf 864796144299327646) (lf 1004392886386851854) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7449927719) (lf 8707800041680603316260) (lf 7449927719) (lf 7449927719)) (lf 3457357))) (node (node (node (lf 10134560903) (lf 107212584878104) (lf 10134560903) (lf 10134560903)) (node (lf 105015240155303) (lf 900812289283031080) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663051) (lf 1044957721445335096) (lf 1663051) (lf 1663051)) (node (lf 1153052362330144976) (lf 882802288551755824) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1220755) (lf 864786796906020910) (lf 1220755) (lf 1220755)) (node (lf 134152365310100) (lf 927847081589604396) (lf 134152365310100) (lf 134152365310100)) (node (lf 1777863) (lf 7674638242969750470664) (lf 1777863) (lf 1777863)) (node (lf 16846315707) (lf 8707908145663846449220) (lf 16846315707) (lf 16846315707))) (node (node (lf 1351843) (lf 1008922877850550356) (lf 1351843) (lf 1351843)) (node (lf 94905178124558541550600218) (lf 9150593969139103825978) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709958062288) (lf 6494001601647080685604) (lf 123709958062288) (lf 123709958062288)) (lf 3309861)) (node (node (lf 128104447402121) (lf 1008889885857775640) (lf 128104447402121) (lf 128104447402121)) (node (lf 8657575997) (lf 792723699941113892) (lf 8657575997) (lf 8657575997)) (node (lf 13282196222757368004648) (lf 9445525690541763067942) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359067))) (node (node (node (lf 11342520455) (lf 864780749256523806) (lf 11342520455) (lf 11342520455)) (node (lf 8781442908838841073806) (lf 8264961092519480180776) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100948774286038799349235726) (lf 1062972120357503038) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1675405039932047444) (lf 9445795912016963928112) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 12282224791) (lf 878304194132918326) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 954876376337989676) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 1152996279987961864) (lf 8120901717) (lf 8120901717)) (lf 115457101795695841518534718)) (node (node (lf 30239321546759) (lf 711652312464211992) (lf 30239321546759) (lf 30239321546759)) (node (lf 35738356244535) (lf 8265096213702441074752) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892547) (lf 9445498667844487168036) (lf 1892547) (lf 1892547)) (lf 3326257)) (node (node (lf 32438613270539) (lf 8264898036627138740254) (lf 32438613270539) (lf 32438613270539)) (node (lf 1597507) (lf 1004396186532397094) (lf 1597507) (lf 1597507)) (node (lf 136904835670185) (lf 8560226090190170095654) (lf 136904835670185) (lf 136904835670185)) (lf 3228009))) (node (node (node (lf 9961593105864873598986) (lf 927833893154439208) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12953460911) (lf 9150485872852442087464) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791076936) (lf 8781289765007005958152) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16712130743) (lf 936853181466918972) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878684850667656) (lf 900827140743299136) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 66524279021593) (lf 864786791067549742) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711884953) (lf 6789140487533087719438) (lf 16711884953) (lf 16711884953)) (lf 3162371)) (node (node (lf 8486322021408760414342) (lf 954846689523761176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638307647519) (lf 123153758814284) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693605) (lf 8707691955289546227748) (lf 7315693605) (lf 7315693605)) (lf 3350935)) (node (node (lf 33538124898341) (lf 8264925058224903012382) (lf 33538124898341) (lf 33538124898341)) (node (lf 6912811079) (lf 855777393259298858) (lf 6912811079) (lf 6912811079)) (node (lf 1639370194860933164) (lf 7010591503803715354666) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3408249)))) (node (node (node (node (lf 2483101701) (lf 107212584615960) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810471) (lf 8265042151815214858270) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614661) (lf 1004417077924724784) (lf 114912455614661) (lf 114912455614661)) (node (lf 17248936113) (lf 8781587021274110623786) (lf 17248936113) (lf 17248936113))) (node (node (lf 1712305) (lf 116559171977260) (lf 1712305) (lf 1712305)) (node (lf 12416606373) (lf 927841584031383596) (lf 12416606373) (lf 12416606373)) (node (lf 134704470204565) (lf 8560036922513145774088) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812229816) (lf 1099008059235991612) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8191210140077751713934) (lf 113262784528460) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 136902151184553) (lf 8265042165009354391606) (lf 136902151184553) (lf 136902151184553)) (node (lf 6241820749) (lf 6272631656766815633428) (lf 6241820749) (lf 6241820749)) (lf 3424537)) (node (node (lf 57728186064937) (lf 7600923333064909127704) (lf 57728186064937) (lf 57728186064937)) (node (lf 1581121) (lf 1004399483456716814) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 9445777891021384646692) (lf 15638257831) (lf 15638257831)) (lf 3457359))) (node (node (node (lf 11208417415) (lf 1008895936929988632) (lf 11208417415) (lf 11208417415)) (node (lf 105015105904807) (lf 1008898681950535720) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535388921925) (lf 122608297689148) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153052362061512880) (lf 1071953475719888944) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1745045) (lf 95668450983982) (lf 1745045) (lf 1745045)) (node (lf 31339772796967) (lf 105561572507692) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023635) (lf 7674647250169005228040) (lf 2023635) (lf 2023635)) (lf 17248985325)) (node (node (lf 1351717) (lf 123158389571680) (lf 1351717) (lf 1351717)) (node (lf 855786745484361882) (lf 7600959383852160712768) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 843877) (lf 8560036937906308562980) (lf 843877) (lf 843877)) (lf 3227943)) (node (node (lf 128105521160357) (lf 954846692342661144) (lf 128105521160357) (lf 128105521160357)) (node (lf 8657575985) (lf 950360687451242532) (lf 8657575985) (lf 8657575985)) (node (lf 13282196222757233557544) (lf 7674674288259443916838) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3375457))) (node (node (node (lf 110512261111943) (lf 107212987531294) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189365801) (lf 8264979106917989695528) (lf 26941189365801) (lf 26941189365801)) (node (lf 131405532717199) (lf 1062972121565462608) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007283) (lf 8707718984583891894322) (lf 2007283) (lf 2007283))) (node (node (lf 1677910025) (lf 1008913531129298998) (lf 1677910025) (lf 1677910025)) (node (lf 9076626847213796245654) (lf 1008922871206674476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 8781505937789120135176) (lf 6510288921) (lf 6510288921)) (lf 70927023611969)) (node (node (lf 88859811084653856798556166) (lf 7084306412609045069848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211759) (lf 1008911878103760960) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925283) (lf 7010555471708161441828) (lf 1925283) (lf 1925283)) (lf 3277107)) (node (node (lf 90068884478223274941366282) (lf 819741997224263710) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663171) (lf 1004407181648838694) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 6789194546121779052586) (lf 7315742763) (lf 7315742763)) (lf 3195245))) (node (node (node (lf 13892706439) (lf 1116985077504344104) (lf 13892706439) (lf 13892706439)) (node (lf 1450153) (lf 8265069178910537269288) (lf 1450153) (lf 1450153)) (node (lf 15101206735) (lf 7674512142180183867400) (lf 15101206735) (lf 15101206735)) (node (lf 70926621139049) (lf 1153025966801928252) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 1302683) (lf 927848738507571264) (lf 1302683) (lf 1302683)) (node (lf 11511308769138242289688) (lf 864786794422992942) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 778315) (lf 747675607495917582) (lf 778315) (lf 778315)) (lf 3285391)) (node (node (lf 31338833174565) (lf 7084333434206809341976) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691405495) (lf 1004392885984198664) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906709733) (lf 855774093315112996) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 59926672416805) (lf 7379517371482252951582) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512007) (lf 950373881993625642) (lf 13490512007) (lf 13490512007)) (node (lf 61029808201775) (lf 936842186350624810) (lf 61029808201775) (lf 61029808201775)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3408255) (lf 90119) (lf 90119)) (node (lf 26941189349415) (lf 7600896314765679738910) (lf 26941189349415) (lf 26941189349415)) (node (lf 40136939708425) (lf 1062972119015325738) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 1153014971685634090) (lf 16040911023) (lf 16040911023))) (node (node (lf 113811198697607) (lf 107214597963820) (lf 113811198697607) (lf 113811198697607)) (node (lf 11289920815357227327522) (lf 1116985075021316136) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1843409) (lf 6789140484234552836104) (lf 1843409) (lf 1843409)) (node (lf 113643491687329514818043960) (lf 1098986069003108412) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627475) (lf 1116998271643877440) (lf 12550627475) (lf 12550627475)) (node (lf 106115288719529) (lf 8265096203806836424750) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056415) (lf 792711603769704462) (lf 2056415) (lf 2056415)) (lf 3178761)) (node (node (lf 57727649128487) (lf 7379517368183718068248) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691307167) (lf 1004403881100640264) (lf 106115691307167) (lf 106115691307167)) (node (lf 15906676933) (lf 1071946878650122276) (lf 15906676933) (lf 15906676933)) (lf 3342661))) (node (node (node (lf 1105927) (lf 878304192119652376) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 86869874933790) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 1099000916437008432) (lf 128107668906121) (lf 128107668906121)) (node (lf 17248919761) (lf 801737494722134064) (lf 17248919761) (lf 17248919761))) (node (node (lf 1220629) (lf 136352529055788) (lf 1220629) (lf 1220629)) (node (lf 16443138197) (lf 102259682132012) (lf 16443138197) (lf 16443138197)) (node (lf 729159) (lf 7010528434717234380808) (lf 729159) (lf 729159)) (node (lf 8523833451) (lf 7674728344649111994430) (lf 8523833451) (lf 8523833451))) (node (node (lf 158336117096472) (lf 10939777100) (lf 158336117096472) (lf 158336117096472)) (node (lf 34638710399027) (lf 864793388137316410) (lf 34638710399027) (lf 34638710399027)) (node (lf 1843423) (lf 828743699323617300) (lf 1843423) (lf 1843423)) (lf 3490079)) (node (node (lf 92919941079177) (lf 900803493458673688) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362592313) (lf 1071979316391034894) (lf 4362592313) (lf 4362592313)) (node (lf 15503777959) (lf 7674611237864660615206) (lf 15503777959) (lf 15503777959)) (lf 3391829))) (node (node (node (lf 9740061028098481635332) (lf 756694358199435294) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403384971407) (lf 7084333443002902364200) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285802504266) (lf 129757338239036) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9224480056519836713138) (lf 8560172052492199690288) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 954870335063883822) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957927) (lf 1117002666804314156) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023623) (lf 855758700152324104) (lf 2023623) (lf 2023623)) (lf 17181868268)) (node (node (lf 88255274378863047984037892) (lf 7084261376612771282968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224227823600260169882) (lf 954868679756578880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 765702100633337892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244331)) (node (node (lf 6789194545579406164104) (lf 6715371534432717832222) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197695665) (lf 1004417077119418404) (lf 141300197695665) (lf 141300197695665)) (node (lf 16712016101) (lf 936839987327369254) (lf 16712016101) (lf 16712016101)) (lf 3514795))) (node (node (node (lf 2885804043) (lf 1116999920575774750) (lf 2885804043) (lf 2885804043)) (node (lf 11215908654132681343016) (lf 7822284270745919422504) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8781650092016033906830) (lf 1071986468652433516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007253) (lf 1062950674377441336) (lf 2007253) (lf 2007253))) (node (node (lf 5972893705) (lf 927848738104918074) (lf 5972893705) (lf 5972893705)) (node (lf 66524816023607) (lf 6863008546213539004462) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885013) (lf 8781587002582412951560) (lf 16711885013) (lf 16711885013)) (lf 2105569)) (node (node (lf 100616656707719) (lf 9150341748868272947224) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823350956063) (lf 8265096218100487585864) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876069) (lf 8781442902787499622436) (lf 1876069) (lf 1876069)) (lf 3211577)) (node (node (lf 1053944579064422562) (lf 1008893184392396830) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 97926681115941660810297348) (lf 950356289807319082) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 8560081977201117233194) (lf 15906726059) (lf 15906726059)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 864777994974527518) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874309) (lf 1153037514493132842) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960233) (lf 9445588743135569625130) (lf 16040960233) (lf 16040960233))) (node (node (lf 1450127) (lf 107215269134380) (lf 1450127) (lf 1450127)) (node (lf 12282388627) (lf 95662612267052) (lf 12282388627) (lf 12282388627)) (node (lf 1990867) (lf 8560027915313891016712) (lf 1990867) (lf 1990867)) (node (lf 141303956283625) (lf 1071971067906097212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4228112399) (lf 109964249628744) (lf 4228112399) (lf 4228112399)) (node (lf 136901614297241) (lf 7084387493895012302902) (lf 136901614297241) (lf 136901614297241)) (node (lf 1728667) (lf 1071934784022216718) (lf 1728667) (lf 1728667)) (lf 3162383)) (node (node (lf 31339370061861) (lf 819738703521300504) (lf 31339370061861) (lf 31339370061861)) (node (lf 105015642808479) (lf 1044957718224109576) (lf 105015642808479) (lf 105015642808479)) (node (lf 15369543845) (lf 8560172045895129923620) (lf 15369543845) (lf 15369543845)) (lf 3375437))) (node (node (node (lf 4764803079) (lf 878307490654584856) (lf 4764803079) (lf 4764803079)) (node (lf 105015240155307) (lf 9150593953745941037086) (lf 105015240155307) (lf 105015240155307)) (node (lf 8560262138234951729288) (lf 122607895019576) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17248886961) (lf 8707691961886615994416) (lf 17248886961) (lf 17248886961))) (node (node (lf 10268876947) (lf 878301994572759086) (lf 10268876947) (lf 10268876947)) (node (lf 16443023509) (lf 102263037575212) (lf 16443023509) (lf 16443023509)) (node (lf 103367511432038938879508502) (lf 8707628889501600137224) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056435) (lf 9445777905315035807806) (lf 2056435) (lf 2056435))) (node (node (lf 319523) (lf 1117005970372755534) (lf 319523) (lf 319523)) (node (lf 67624059232307) (lf 8265042167208377647162) (lf 67624059232307) (lf 67624059232307)) (node (lf 8657838161) (lf 1062930883168141332) (lf 8657838161) (lf 8657838161)) (lf 3195173)) (node (node (lf 128104984289447) (lf 9150485864056349065240) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362575929) (lf 1004393987374891044) (lf 4362575929) (lf 4362575929)) (node (lf 66527500738601) (lf 7674638259462424887334) (lf 66527500738601) (lf 66527500738601)) (lf 3408215))) (node (node (node (lf 9740205152083657170950) (lf 819744752982736926) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131404458745999) (lf 6863008542915004121128) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028331806735) (lf 140751649374268) (lf 61028331806735) (lf 61028331806735)) (node (lf 1675405039932162148) (lf 8707908134668730171440) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10671546515) (lf 1116999921649516590) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669479) (lf 123151745384492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 1062924286098374664) (lf 1777753) (lf 1777753)) (lf 115457138711704186634616894)) (node (node (lf 125355601207458) (lf 7822131139562495524888) (lf 125355601207458) (lf 125355601207458)) (node (lf 173726931304492) (lf 8265069192104676802624) (lf 173726931304492) (lf 173726931304492)) (node (lf 1876131) (lf 8560054952304818077732) (lf 1876131) (lf 1876131)) (lf 3211569)) (node (node (lf 8560118009301034107016) (lf 756691603917439006) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 140750441922736) (lf 1071979317867429924) (lf 140750441922736) (lf 140750441922736)) (node (lf 16712016073) (lf 1153012772662378534) (lf 16712016073) (lf 16712016073)) (lf 3309923))) (node (node (node (lf 43433863667727) (lf 783718705078321192) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702697) (lf 900812289551695912) (lf 11879702697) (lf 11879702697)) (node (lf 53331750412361) (lf 7010402333927667777544) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800631) (lf 9445615772429915291704) (lf 8523800631) (lf 8523800631))) (node (node (lf 972861642219094152) (lf 1116999922454822970) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953443865) (lf 7084387489496965791790) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272217) (lf 9445777875628221857800) (lf 15101272217) (lf 15101272217)) (lf 17249018049)) (node (node (lf 6715398561535624495238) (lf 864774695634173976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 34638576082975) (lf 1117009263874179148) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047258149) (lf 7231952429390097743908) (lf 7047258149) (lf 7047258149)) (lf 3195197)) (node (node (lf 26941055131685) (lf 6862972508620426952734) (lf 26941055131685) (lf 26941055131685)) (node (lf 125358554259650) (lf 1004403883382341674) (lf 125358554259650) (lf 125358554259650)) (node (lf 16846250155) (lf 9445525692740786323498) (lf 16846250155) (lf 16846250155)) (lf 3309941)))) (node (node (node (node (lf 1597587) (lf 878288798956634136) (lf 1597587) (lf 1597587)) (node (lf 61026184060943) (lf 9150449838557864919070) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135754527527676485877828) (lf 122607358148656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17248936169) (lf 9445615764733333897258) (lf 17248936169) (lf 17248936169))) (node (node (lf 14027202703) (lf 13086851116) (lf 14027202703) (lf 14027202703)) (node (lf 133603213631667) (lf 837769590141796396) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 6494001586253917896712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956185273) (lf 1099005860212703292) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 999903581552459926) (lf 1117002671837872200) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12416524441) (lf 7822284278442500816950) (lf 12416524441) (lf 12416524441)) (node (lf 1126021966727823514) (lf 8781532962685419290638) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3293461)) (node (node (lf 57728185999397) (lf 8264979098121896673304) (lf 57728185999397) (lf 57728185999397)) (node (lf 864796144299262110) (lf 1004393985898496014) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16040927463) (lf 8781587017975575740452) (lf 16040927463) (lf 16040927463)) (lf 3359055))) (node (node (node (lf 11208302727) (lf 927831143637172248) (lf 11208302727) (lf 11208302727)) (node (lf 97318524477583) (lf 92364077367336) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302231115) (lf 1062965522885083192) (lf 5302231115) (lf 5302231115)) (node (lf 1153052362330144944) (lf 936845484885508144) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 14295408787) (lf 878307492130979886) (lf 14295408787) (lf 14295408787)) (node (lf 134152767963284) (lf 954868679756480556) (lf 134152767963284) (lf 134152767963284)) (node (lf 2023641) (lf 8560081958509419560968) (lf 2023641) (lf 2023641)) (node (lf 16846250171) (lf 8707908152260916215888) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368227) (lf 1117015863829921888) (lf 1368227) (lf 1368227)) (node (lf 105015911276715) (lf 1008908579568877626) (lf 105015911276715) (lf 105015911276715)) (node (lf 140752589668568) (lf 6789149506826970382372) (lf 140752589668568) (lf 140752589668568)) (lf 3326245)) (node (node (lf 101716705222821) (lf 7822347312344609701912) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362543153) (lf 950356289404665892) (lf 4362543153) (lf 4362543153)) (node (lf 13282128667113555558440) (lf 7674647266661679644710) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391835))) (node (node (node (lf 13490004103) (lf 878307491057238046) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959783715651726) (lf 9150404808059149271080) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465358) (lf 1071979319612260414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114419) (lf 7674674294856513683506) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282159239) (lf 878307492667850806) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 1008919572671741996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 7231979435594699227144) (lf 5973385241) (lf 5973385241)) (lf 2105473)) (node (node (lf 56628540153895) (lf 756688303235072024) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356244527) (lf 9150539929242110165056) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892515) (lf 6567833613938326896676) (lf 1892515) (lf 1892515)) (lf 3162419)) (node (node (lf 58827831894059) (lf 9150341752166807830558) (lf 58827831894059) (lf 58827831894059)) (node (lf 565315) (lf 1004399485067329574) (lf 565315) (lf 565315)) (node (lf 9150634525732254580904) (lf 9002947947960004640806) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309929))) (node (node (node (lf 9961593105864873598982) (lf 954870334661230632) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1450159) (lf 900812292907139112) (lf 1450159) (lf 1450159)) (node (lf 14027448521) (lf 6272559592575707807752) (lf 14027448521) (lf 14027448521)) (node (lf 16577880247) (lf 1044939574134423612) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878684850651272) (lf 105564055633984) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11511056563710617518104) (lf 7600923345159537033262) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9150593986187708924056) (lf 738668408241160206) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3187075)) (node (node (lf 8486322024707295297670) (lf 1008889885857513496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216672815) (lf 9150593983432754987092) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852564549) (lf 8781478931584518651940) (lf 7852564549) (lf 7852564549)) (lf 3375425)) (node (node (lf 59926403964965) (lf 783713205037154334) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217785703672605851654) (lf 950363986388828202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941739) (lf 8707691958588081111082) (lf 1941739) (lf 1941739)) (lf 3424633)))) (node (node (node (node (lf 4630585349) (lf 783715955561054232) (lf 4630585349) (lf 4630585349)) (node (lf 34637770743823) (lf 9150485867354883948574) (lf 34637770743823) (lf 34637770743823)) (node (lf 128106595147973) (lf 1044957720908464176) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040730801) (lf 8707908131370195288106) (lf 16040730801) (lf 16040730801))) (node (node (lf 114361021612168) (lf 116561319460908) (lf 114361021612168) (lf 114361021612168)) (node (lf 12416606357) (lf 1008906378532012076) (lf 12416606357) (lf 12416606357)) (node (lf 1098997070630109380) (lf 8707610875103090622472) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9187586568371679461560) (lf 1153051255569743932) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4362330137) (lf 116559171977292) (lf 4362330137) (lf 4362330137)) (node (lf 136902151184537) (lf 1008906378532192310) (lf 136902151184537) (lf 136902151184537)) (node (lf 794719) (lf 6493992585651732906004) (lf 794719) (lf 794719)) (lf 3490073)) (node (node (lf 57727649128457) (lf 7822284261949826400280) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738356260921) (lf 122605076447246) (lf 35738356260921) (lf 35738356260921)) (node (lf 16577847527) (lf 8781713118765142343716) (lf 16577847527) (lf 16577847527)) (lf 3244369))) (node (node (node (lf 13356032135) (lf 1008913529116033048) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 1116985074618040360) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 122608700391484) (lf 59928820162629) (lf 59928820162629)) (node (lf 1153051262549885104) (lf 1098975073886765104) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1237015) (lf 107214061273134) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 109956263641132) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728663) (lf 828737102253850632) (lf 1728663) (lf 1728663)) (lf 140754267570412)) (node (node (lf 24741763391493) (lf 136352529105016) (lf 24741763391493) (lf 24741763391493)) (node (lf 1126004372998078634) (lf 7822320312737077985344) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 876645) (lf 8707610890496253411364) (lf 876645) (lf 876645)) (lf 3309863)) (node (node (lf 128104447385737) (lf 9150593950447406153752) (lf 128104447385737) (lf 128104447385737)) (node (lf 96718788228421268288241712) (lf 1004403882979688484) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16712016103) (lf 8560118003799113007142) (lf 16712016103) (lf 16712016103)) (lf 3408225))) (node (node (node (lf 11342651529) (lf 927848736225869854) (lf 11342651529) (lf 11342651529)) (node (lf 35737416622125) (lf 837761898123837480) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297862) (lf 1153037517043269712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114405) (lf 855785088431390776) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677893641) (lf 1116999922186387510) (lf 1677893641) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 116556688949292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 7674728314962298044424) (lf 8120901705) (lf 8120901705)) (lf 70926620958785)) (node (node (lf 88859811120682653817520134) (lf 7379454317788934766616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356211743) (lf 1116998269160849472) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990851) (lf 7231916400593078714404) (lf 1990851) (lf 1990851)) (lf 3359031)) (node (node (lf 90068884532266470469812234) (lf 837756396002181150) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1613893) (lf 1044957720237375526) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 792726996932493354) (lf 7449960491) (lf 7449960491)) (lf 3211631))) (node (node (node (lf 11745353871) (lf 1116999921246863400) (lf 11745353871) (lf 11745353871)) (node (lf 1581233) (lf 927833890671411240) (lf 1581233) (lf 1581233)) (node (lf 1712335) (lf 8707529810309797806088) (lf 1712335) (lf 1712335)) (node (lf 70926621122665) (lf 936856480001851452) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1269907) (lf 954868685058244672) (lf 1269907) (lf 1269907)) (node (lf 12953526455) (lf 7600959373956556062766) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 6494019603950962294798) (lf 680011) (lf 680011)) (lf 3293443)) (node (node (lf 22542605918217) (lf 7600842268271616311320) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691405487) (lf 1004393985495842824) (lf 106115691405487) (lf 106115691405487)) (node (lf 16443580645) (lf 882795691481989156) (lf 16443580645) (lf 16443580645)) (lf 3178821)) (node (node (lf 59927477755949) (lf 7600878300367170224158) (lf 59927477755949) (lf 59927477755949)) (node (lf 15503843527) (lf 1004417077522071594) (lf 15503843527) (lf 15503843527)) (node (lf 69826438094895) (lf 1044928579018129450) (lf 69826438094895) (lf 69826438094895)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p25558 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c63e82af05460aa46748cbd198215dc320828b0eae1d6437b86f90fd21cec327868119c606a464d82bd02b10fbe1ec83ef017a199c7854f1985760af466c823d19353c5617d826a8927124c24a8f1719bd3c2e1ec83ef1df23c4a056c641014202b22fac135029e17d40898cb50e2b162467281ff199502b6056828b0e2a1c863fe87568e0b1c1439045f588661f6c363843319d23c5466085f50c821fba2facf15198217d43f7c29d197917d63ed843319d2332c67285711e3231f478a8cc10266028478586f70eae0a2c144832506560c9c15c8cab19b20f0c77a85830b1e338c66f83d70bea339c12283928e03194c05687010fdd3c2e2198ce90fb633942b88f1918fa1fa478586528fb704d42c4814e8beb176c2c885f50a8e1f6c3fe87ca9e333c541548cc09e2f0f641f747ed8fc21fb23eec5f504ce3c0c3ee4f15822632d466583ad026a053c2c1858919c6067451986e90c7d3c3601d81729e071ffc3a74efd840a044c65a813504223b246734ef5826a053a778c7fd0e711cf637d873c8cab178c2f285168ca332ac65a8ee304120b4466c42fb8e721ff43a642198e9a09a20efc7ff0e89044e08981a303be336411a81350432053a0efc11305f63bc40ef42199dfa31f42c68ce90226068c7798583085a3c4477a8cc119c61a042b385491dfe32ac17d8cdf00460f5c09a817102e6009c01d8c7300ce08643b38cd905a232f40508641001e194432a86f484330ae477e8c7d0b1a33a408981a31de6160c2168f111dea330467186810ace0bec0ef8cd905a2086277fc1a3026a08b40a7854b03d10bee0d18135026204cc6558cbd045a053c2a4854b02e20a3417d4ef1826a0c943b38cab045a07923b3c32919950bee11681e683bf3bf408981a31de6337c7788ce91dea330409a814f0b06338c34081df05f6332a10cccbd0c82086432887570cab1ff43f442fb98fa12542bb8cc1073e19543f586f90ece3af417d41df8b1233942a4811303463bd46608135057205d40b8803b040a08b46398cab1996019c0fc839f03be0d2a778c113034610ce09a858d029d044e0898cca843302841424113822633647818ce904320c9c7864219843210cc6554eeb8dfa1d725c6c101068110ce64d8ef51982044c66c82bf1e0633a42c6812f1dfa31f409a814f02f206e41528ce3197a164c05082850eb21be439d815b040a089477442199dea33040898cd919360afc7818ce90b1a04bc77e8c7d026a0864194814f02f206e41528ce3197a164c050815b1e020a120efc1d91dfe1db2089cf0319d23bac6658ce5022632ac0fc85dd193604bc77e8c7d1dea33041528cbd01420af419582850eb61bec3a38ef103bd044e7818ce90b1a326c77e8ef5198204d4117814f02f206e41528ce3197a0af463e8cbd0142164c0978b8b171a07a40f2855b0be217b4192833919ce0a143ac86f90e76056c2198227004e31cc00c80a50992044c22f808a9dd7332c7818ce90b1a04d478a8cab029e05e47818ce9026a16341528cbd0656326c0978ef519820af477e8c7d01420a143ac86f90e76053c0dc8ce30b26023c7754f158bce08bc0f44f0d854a32f2781cc9b026a3c3467181b91e053c3677a8cc10d0215ac0c585931e1a16d2789c3d90b1e0faa788c493092a337c787c3d90b1e0fb2786cef519821a042b58efd18fa1f4c37c87eb0caa3c2e249849519be3c261ec858f07dd3c1e2f381ea8e2f1be43f586548e031c0438b4f05826a3c0e2c1814e9dff1ff43a14efd826a3bf46728589029e06e415182af19c632f4674856b1dfd3c0639d87ff0eb13bf677a8cc1026a0a8c1578ccb197a33a409986410ae23bfc0a785490a96160c67186810c9e1fa437b87390eae3bf464d8f01050e0c9419581eb19553c0615c82bb02e208d466c4efd8266062c15e8efc9dff19040998ef5198205e40d181b91936338c15e86810c9e1fa437b87390eae3bf62198efb80120a2277cc4e509451e0e3f887829def08bc0f24ef5836e3bcc66f8135029e0aa414e82ab0a96159c63e8cbd19d2332c05084950266190432987e90dee1d5c145832506560c9c6558cd9045e079a779c1350b1e053a778c067011e31ca777c2ab19d11cc63f88730804315d4010814a9ddb17c40f54eeb99ba31ca774cce71dcf17b40f44ee589c614d266ec1310062086c0ae4723900a1c8a4acc2f105ce0bcc4ac4cb185d60bd44c24ca7805a164c0ae4c6f86220f4a635c6050ac907b62f381ec844331bc1108c75043e32c2110c229044231aa637cca718de088c66e4ee3993632d41038caa8907149c27584830a6901e603c8edc9dc3061c0bd8c8e9dbf149c27686ed8dda14da76ec0fd02293b362948ecc9db717bc0f44ed9868a3b5e35b86b50ac93b1676280188867164c0af442d886612d4216449d87b212742c583ee9dab17ac2f485169da703fc00c4ed189e603d23d3c7bf0b7b20043d345bb8b7a14f42dd4ecf886e110a575c38d07162baa766c3f908c93b2e35986c49d9317b40f6433f861e13d407a40f783ca07a408085ef0be2145a076c0f7097203b219ec33f0a2a0cf2763c5910bbe1802762c0cf02060472761c24d02ed3b060828116942f1384176868492a7254c50b8b5b0242268a4a9c953145e047c4df4ebf81fa045a4a9c1250246254a75ecc7d01c2330275dc12d028d) (q (ReplayFast.packedGroup 6 0x6232cc52709da196238ac7bd0dfb201440146fb8a4619bc1b086ce8df302e408546f7819e006237ac0bb02151bce291866f06f21b3a378c1e30ac91a8e092812312ae270c27a80c90a5601e4057831b01e102be05780188d370fe421846598de214da1c5c38b01aa3b02328c0cd01e1191632b865f0ac917d63e387268b4f1f143e387fa8b4b149c7724147804a051a2b8c2411dcd151602587390ffa1c1a2a0c5a70b4a1332002c1370b4e001229fc55d0aa200dc0b943ef8ff61f1c38f41eb827207aa0a4c12d02910d36781872e850b167414242d58d0616d2160c5e703d10a1601d817684cf1f843b942318f761e12104c23103d1076e778872c829704b40a541d7853e042a089c3fd003102b61eb849507cd003627284cc800b00fc0ba4003850a17d400681a5198200146558113196a000c0eb8209015a33643288ccb075a076a001cccb022632d42fa800d034a33041d6800d000a32ac14285df19ce177467285410a7e17d40d48ce3034a33040018179022632d413386110ea233ac37d86830faa16d2142c5f5001a06a467181a51982044c65a83ef0b22339c66583ad05820b541528cd9069a0b4419280ad0509124e34d84b70d450fbe66585f5001a06a467181a51982000c0bc8113196a0eb416082a519d215ac34082d519b20b4405682670b6a1d441a8c7f10fa90d3600682d1015a17d40d28cc10352338c6748681000604d412585a3151a2a4c0bb801105361914377869a815b00340028cab022632d409a80ac85ab00146558113196a08243b382848583044c65a85f5001a069466083ad000a32ac65e832b050a08240ed8cd8850b17d40898cb5001a06942498cc083b717d40a6800d0352338c0d28cc1000a32ac0018113196a04d4102820d0416339c63985a3007605dc16a81db154a0e144ef82850c7e1bbc3798aad15561a040908ce912da0abc07642858006222c00685a30bea05340d48ce3034a330409a85e10c2215946758683155a196434d41db86fa223c76c81d9820e0062056c20d0416339c63985a300763b0a006c0ad053a32f42fa8179000a044c771800d0e861bdc3a6800304d232d2006cc9b0bea02b40de8ce30b2600140898ee31956000c0bc800d0656332a006c13103b607642a28007001a0574780828a815b044c6608cb505820a1400281131dc6326c65580030bea05e466580ad19ca17741a883ee815b17d408981cd0c1e339c0898cb5000a3b8c66085f5069a000c0bc8cab19360a142ef80ad07df04c439c874302ba001c0ee434d82260b0465a428599960fbc2fa81131936150466080051dc632ac098800302f232d41d6834d03ba001c1428158869b044c65a8cc1075a0fbc2fa8c9b000a3b8c655813102f21d0c3a286f70df21d9439d82f702b2001c1a68cbd05463af21a8c6f70eda0d421f7c00502263b8c66085f5039a150464d859519ce332c65a83ad057e3364655813100060fbc37b874303ba019c639824f0c2e0f4c54643ef9982332c3b683ee89270eb40028cab0262000c0ed87430dee1db41a543ef822632d41d6800306a10d3600281131dc6326c6558131000617d40bc85410a86164c0ee8ce30e8a1d1c0de86f90df6330439d875b057a3bec0ac400b8dea003a002c113196a002c660800505830eb46654005858233640028c9b047a17d40d48113026a07a42f385ed0c7100161608cd90016330400185f502f2044c65a8135000a0af465e8337054a3bf467481eb0bb2179c67285710fb9001609782c119b2002c66080030bea05e40898cb5069a08141218c73050a00121a6c2c119b2000c0898cb5026a07940f485ed19ce0844546837d15110b061a686f70e720fbc2fa800302f2044c65a813503d607a4192820504ce1d3c37c876f05810fbe0058cc10bea05e40898cb50bce17b46738639042a06a464d812f057e16540ad434d8e9a000c2fa8179022632d41a685ed19ce0854133434d8eda000c09a81eb064a0b061a58cca850f041c1a04005840a3c2c0188cd9000a0572142c739015b1ff43a68264801702b42f6800a815b17d40de81130016179c31c400b80160c9409a81ea80171fbc00585f5034a326c09782ab055233a463e864101420a2a005c5f502f2069464d81bd19c6164c3ac86f90e7602b40898cb5026a002c1088ee880173bbc2fa81a519361d6437c873b025e05e40de8ce30b26057400580ad0eba1bf43e681350ad619042a385d903d102b6097820502b60574160803119b2090c6394003822632d438a85f502f2044c65a8135199607c40ff8cab19ca179c0f581e9064a08140018ce9055e0aac1528c7d198232f41d68133014202b464d823d19b20aec14287570dee1d3413540ad826608142fa8179057a0a143ac86f90e763c2c0ad8cd9000b16541228ce68007332c0898cb503fe33940f88cab0bce04d40f5832503d208145c583ef19be000c2fa8005198206940de829d0552326c2168cbd18fa04bc78880ac800b2e2c2f383ef19be15dc09a81eb064a07a42fa8179000a1bdc39c8757050e32f4151833718fa33642498f0b193606a41a68ce30fa61a0438b4f0b840a04bc15f815b02b216540188ce7048e31ca1a6c5f502f206a41208ce319ce1a042c885b4850f04cc3208f19050d00160898cb5075a179c09a81eb064a1db41a640038bea05e40008003000a) (ReplayFast.packedGroup 6 0xa22145c13305150576097815c82b704bc0ad41dd826207720f0c13103c10f961eb83e487cf0f5c1f34145825a051222ac52108a9126e244849a892f122424b45318a3e14c2367c5230d9d044629281108da3148c36846cd8a461b3236ac5230da9116e290845a88b3148422c44538a42114a22bc52108ad050e09681428f131f1c3c447098fe21c223ddc7ff0fd51e063ff87808e5f1ffc39747958fce1e523a4c7e70e9112be3fc84ae8f731fe43fb47af90021eba3c8c8010f211ec640287b08eeb1dd43f247b78eea1f623d1c7750f451e1e3ba878687ef1eec1fb47a18f761e82395c7bb0e551c463dd87108e171eec38547698fc21da23dac7fd0f69002e3fe800a8e1f1ff438745478f9a151a3dac7cb0a8d1ece3e785468a071ee428147b18f6a140a3d7c7b70a0512be3d884ae8f131ecc25747038f5e12ba1fbc78907ed003e381800e82bf04bc0af4f6581fa032408b46d38a461b4a50bc66d142d3ca627a8f289e6713cc7994651861e1942351c5270d450a1609b8284841304e41044f0d826e3c322b8c1390ae101e629580789dbb14ac76e41ed827207b276dc1391db53b2609c8ec887db0f641f64647891e191a052c491014905d609b817482ef04dc0bb41e58272079229cc5270a7114d6293853482e704dc0b94171826e05c20b7c13702dd129624584a48943122c250443b87ba10ea1f4c3d907d132361ec83ea88c314a4230453b8a4e14ea201c3db0805079e09c81e683d304e40f444638a52118a22fc52908bd1196294846488cf14a423340038006323214dc13b05350cfe066833e823714ac08d41158a56045208bc52b022d3c1e09c8f069ddb04e47764f63803202bc06380ee92df3d7c4b74f618dae2e2a7afc527090e1b9c29c411d8a56047263ec66318fa124a75fc52b1d7d128e273848b017a128a7aec52b00f2023400c80cf1db93d6e1fc847908613d66446888f1ea53d5e27886e10b9e1a627aac07f020a0e3408cc52b02313d4e37086631e061b047a68f3a9ea328ec342496f92de2ae27a7c52b01fa01e477d4f1d9e3a2aea77dc75d0215290624580bd1df525be4b78121148214ac4f04f4d8bf219943634a41911a223c0908a4113c13d2e51f810a81e3132c0784f49831a34e2059c0f101ea02cc75e4f47884213327a2c5ab08513d0e242806101de3d0626484308d3b198c34e4f3f8ef60efa79ec5b10d113cee35886af0ac93ce628a86c48f1b1fe43c64f378bf23cd62fb85649e67032403080ee9e6311ac5674f2f8d121fcc401c8050a46200c3674f2d8cea198c182869c9e571aa4291836d0cde1b3a794c675061e1a823b7c52b07f211e43b742eb85d63c9e33686888ecb13a43b244998912126229bc5270a6d3c2e2738f0a9e4b04d41594f238d42166c266477d8dc21df20a7c14f05651bfe00787bb0dfd1d9633387649e4315f42b24f1f84ee121404f4f1d8db22af278dc4c901dd3c6629384ef0a6d1e5e40287969e231acc33186c0858304e41604efd86ee3bf2785c48b09453c0e33985bf0d313c0633286c48efb1b1c3be869c894719842514ec18a563b023b2c48b0ec91df62fc85f70f091d2e3be874a9dfb054c16242d99dd21a1216bc2d709960b6277dc66709450e2e295838a9df301ec04f4eef89de326e066830319351b8e29386eb0dc53ba62de87f49d7b014c00c4ceb8dd209fc1e94a3d89163be23b5c8010ed51d7e402875e938704044abc6ed10db0ab4085486b81720c4c6718743813203b232cc65910d621b475e86eb147a33ac4e1812112ae1be405c83130e8603b275ecebd147a3b9629386e29d7b196467589c30242255c13f8ebc9dc702e476cc10102153af6671865899d721ac4368cbd8a56290607e810b00f228fe05a801894771bf43f947ad900a1eb42574a338a4e32f2299c6490d091206293848109d614ca3bdc77d0ef5196651986591386047c0918957147a28e62778a358a4e121c29a46598cb228f43738a34946f202c3cec7e70f3928d632c8a3d0eb314ac37146598a56290432c8a3f146621ac436851f09b604944ab80c900f23b74034808114721d6427484f3147628d428c846f07e614c43de88050f2e115421b8a369483196451f8a330db62902674c6670d81339e18980ec99c70c4c1e94cbd8dae1b8e24385388d471bac29b46598d4628f432c86e28f8b3b5c65e474581fa1d12351c7c50dca1a8a66fc0b901d933062478516997b0e241a08343052e1bc265ac053015d326e05c80f08f8b198c3e2849310d621b463ec5bf151a1abc3604b8b8a4e13b429b4aad88fe1192351ca3310d621b43514a8d8b8e15943f7c5f70d621afa3eec52b07023b0204ac09501e91f5628a86c08f8b0c5437147618ff21d8238ec7f90e391e1633986710ac91d7605b80188ddb1acc36046e394661b8c4e1811f0246255c51e84f50a4e1bb2371ca330eba1f143c286e314791f1629587850a6e28f23c2ca330f0a04944ab478590d621b407e852b0192045403c87588ee7088c71e476f810211823b6c48b0945127e245849e8ecf1f1c3e247658176128a3aec4f509da255c0928a3c8eb70a3419e4759815e02340774757851a0d023a3c4f501e11d16295838501aa045a393c4f50e4d1d0e0298ed28ca313d4328407981a601e239cc4f10b9e1a82393c0b901e21c7e06387178196))) (q (ReplayFast.packedGroup 6 0x40fe151810a92b7149c2958a5d139204844ad503d855e042a81dc5a31e1940e6294852b0076022a81bd037186a304c0c98bbea06f40dc60f8197177540de0c7819d179140d61b8837b13bd40ce11f81e8a063007475d502f807e00ec23042098bce0822816c5df041a09a47d781dca05300c4814502b848e07a2814c59305f7083c13482fb02b91e1e02587870e19409e1c38fe2a04b1b9434e46d18bfe1b42811c3f308de1152810c1210246267a80fc4e70cc2127a80ec60507fe117a212c42515192ab62788aac892f134c24b501b89b211bc2984f89901620343ce876708a6129c29844a1817613a4250876d0b1632340308f88a03316042128c8c846708cc0f450178b621962804c0bb0941325e2c3858b0d8d105e23884169903325c0c98187033e320264bd0090332060464b5009a012321280ad0151bfe360c0f78e38a02b40540f881fb1a9d40566b181f51bcd404e051829aa02309fc1e7500f8302061c6ad4d5d9bc235740fa8e32a01b40348078d8b03fe35f2807c1fb03fa39e2806cd5d1c860804719500b826a04e46aa45a78b4e1a22804c18d1a691f1e2d187c69eb7174c7ad50078a3614c2802c137026a072a7bbc5e508753bee272843089ff17fc1f984371eee1b521fbced31df5046e08183f7023510e603d801887ef034c00c402f89fe10dc21c87ad0f6600bc1fb500381023d767ae809ea003018c04f4fff829216dc7fec7b70e6d3e5e1c083ce882f0f841f985191f2e3b3c3c987910f1a1efc20b867f0a613fee35488029ff301547694ff79f621b027fac09f090a0fa27f9c10502313fc6200807d08c13d467dd898f13061b643548f509fb7018c7ed41038206033c08b4ee782063b9a7f7c0fd02153fb62db8feb80963fa638587d69fcf10dc22b4fe58d660d0237bc0d30ded3f8e03f81189fc30e1c03f811a9f233e443444eaf951a3aba7efc0ff1fbb10ec28b44978a3a0f8424b4fdb8ba612142164fd99bda37bc33f8de69faf07bc0fe81fb1c013f560fa81f71c753f4e7e98fd506f60dc44fc4fd593da0dcc5734fd39fa20db41bc89ee9fa30dd41b4837714153f2e26d8fca9f9f020c04f4fcd8da61c542984fcb89aa13844dd4fc98a3a126a7e3c59b0b3213327e2c461049e117a7d3c57f1f4d3f0e09881ef028d3f060fa81fb1bdd3e6e7cd80e89007200c2984fbf8a320b627dec3e109313d467a886ce8b4f169c2984fbb8cd619b44c74fb98cd619b45914fb785820d127dac47b0a713ece2a581e89f6314540854faf83be1d3a3fbc6c10d8e144435787f69f5b0de41bd8a889007200c3de47f78fee117a7d5c4f10b9e10a27d4c59d02ed11062698440801f1e1c0074fa78afa1b1a7d2c58303523bd27d1c6a906e21b3a7cfcf9f0d8d3e8656986d915a13e7e31284929f3b0f7428b4f9b808610b27bac3e11cfd3bbe1be8ab6957b05840e44ab782021acc3ab4ab582c6071a559c5e10ac92a962ea86a092df078c1a1447d832238c20a5c14b0f0e1cda20dc41b08fa1b5c78c896e9533174424949e18b0e323223ec96f08fa02ec23e841b12de13bc250876d0b16120c646447d956e25bc05c8ab30a3a12244b7841b09de2af476c8aa50d52148c29a810b1dde03e407e8a9913c21bcc40387af086e11f455a4497892e3dd42244f978a3a3b3c7ba84969f231e243fd4f438cde12bc404488d862e03b220dc88d083625bc447c0bb09d23d0a446c96f00c2106c4b784e9017622344478f889e3b131c2184ab9886e1ec220dc41b1e3a2ae27c5c4b7099603ba7acc6490d813c7678e896f09ea3d627c2c58b07d93dce1f98c7c9cdf13d42e883210d41106e7c2841a9cdb1464268847107c23dca55dc07d00312ac608e8085810a006220dcf8b15622ae455b851909a225bc559847107c214c43df87c10b7a1ee43c684970c923e4455d8f9701da010c20d868107d239b473786271f313e4655b8f8b15622acc55c851909a211c429887bd0dfa25bc3288f9115311f1e01d87c69f333ce40854f9792de0c5c181865915320bae2d882ea9f2b017c0764f9380f202ba7c8ced9154a3cac55e45cd8b9a15927c7c0c91db91f0e3ce87c29f1b160478b4f8b92de13cc446888f00c23e147c4c0ef1f0f032c7b14f85817225ba16cc2d909353e0e05e84a0946f114c51b86cc9f0317cc22446778cee0a443234f7f8a021b3229dc4e30a753d9e3798a3b142d03460688f6688bb3b5422e843a9e4f0bb47934f7d87f21182781cf031ef73cec3604f7987e611523fec0d70ff91e9e3d384969eef28dc229444187c212642208f758f2a1ea27b9c4990b7a1efc2984f6f80f23dba7b8c7911d9d3dbe0488f6d8dee3b727b5c115020a0e4a556caad085d3da602a80189ecf0a3c0524f4389421db42c58c8c9dd33ba424b4efd89da14d21a6cebb069a09b2773c0cf01493b862528f13056d0cbe19787b09d8b1bfc3d94ec38b023232658c16105bd329e2f681ea98fb10dc2294c6b854606a416e4aad898e1a7a546c58107d920160a68f169003035c3ffc03909991ff606880188ff316fc54640b389d202ca3fbc5e118d51fc63708c7c8fd714ac76240f7827203da3f3c4f31e851f963378efc8fc314a455641478af6051a3ecc1391dcd1f3e1788cb08f9b061477047cb831a329a010c12d0041056609781588f8f04dc76142898266) (q (ReplayFast.packedGroup 6 0x1304259843117c231846338c5d17222e945f2c415044e29224abc95b0a12255a5c9c62f0c4a2f44634820118a52dfe5bf862f17ca2f440bf8b92971f256c2848507053a3bd47d9834496ff2dfc5d78bc9031a2df25bfd0e716fe06045c750e782fe06645ef50e5851a0e62859c95b1e2242ca632cc6521c3256c1ce850903ae4142837d06f214d414628485070a560d041a282c920a1307660e81fb188142ce29390b2a1b70aa408550d5823e2592658c1251281319686a8cb121ba319487090db21b207fc0fd8bcca1b714a426085270966188431385f90766310c6208a411e2e436c61f50e18dae14a426085270966305c5ea86210c4e17e45228c1f14823c5c60d90db8852103c82950d58cb232c64ad850721ba319452c86210d8a0ab476c4c65853a0aa41558cb098572f94615817b030a061c5e88b93037e319285fc13921aa07aa658c5070d8a1f6c15a495b8a560e74658839521b60c0c18082c90a12141c87090bf021621b415486c51e0e188452c865912b60d2460b8bf321c707bc5e150e18a560e74658839704ee437286fc5090a0e41a286ed0dd07660ed461550dd982e0ef46294c3ba1ba0ed41d78c3aa1bb30bc1dd8c52a1b742fc82f50d9988e305c0fe8bc2a1af130426290c2a1ab156c00c50cf8a12042a85fccb10a560e7413b8396a113314c60881f918d132c68448cb102f2433c62a85090a4e14ac85f810a98ab435462a8f0717f207d43ed8bc4a1ab07e41008bf9178a434e0f590d18a963bd2867c3a32111431e308825697ab141c61186c504022f52844c39d187a420c863907b987a0e9c6174cb1873a130c2629089187a4174841907b219632c2844d08918630e8c1d78c30a1130e742848507219642241da8c590c52433643686c4a18307fc0f890c0a197420c180907a98b7159c2bd85791e2e316a864d0b10291431e1818527218e4324091836713814326295894506b62552863c5270a56049408f8a0906b628c2862c1251285430e0208018a18331547838bf8a17714ac1178eff217542fe05c90bd128604944f350bd823e048c4bb50bb85be0e6285cc2c9073142de2ce8170a16b0ab436050b3a1661b6c36e8a82a167149c54286df150d423643d88791d79105e26f8416837f160c0df5051847a0e620dfc1bf1de917760da85dc986b141c2848345048a41448404b87a11a2efc5c38199186942c63858734a15f141c362506fa0de2e3c0c88bc8a0df064c83750ad8b4605d25d3c5dd174d304e60990ad177606545c250ad8336063c5be4c1398262efc0c88b8687930e0c1e450ab824220ba854c55502da0062853cbbb170a066460f50a58b3a05d282fd0a50766417a852cc17076e30ba851c0370066095284fca1307c22832841c52b2106427c83c90a1a0e6286284fd0830a5627ec58d909d86e62c3a010c7310041426e5ec8c13177605f45eb4bd9a1362ebc0c78bd8a137060c0bd8bbe8bbb167401b817483bb17740ee42df8986131416f82dd044a412a837c19f16f941a643686c0a0bb14ac82e906920de41da84cc5a302e12f561558bba97372f54113821d17352f565cb822317a9413e26184c5209d425e01d816ea0d3425c82ed06920b9425e2959077140642561bd8b2ca127424c5eb8b8502fe2eea849d09302f606145be509396fe06445d750778a562bf483b8757212627c41b089eca1270d9c1bc8ae8a0bb14ac82e8af306ce27ba82ec52b06b20d6c4fb4aed8a563f4c4fb905d15d942462278ec68eaf14242838756a11f2f0c60b817b17b5423684681a1032a2f22846cb8f032e2df283fc59d20fd416e81b905b211e304c0be81952119416e81b817917762efc0c1819b175e416c5be508f82f205ec0c7819117b2416c5c3508d82f240dc5eb905b1709422e01b8172a0e300dc0b7505b806e297e2ce817294b3296452f8baf03262f7a52fc18702f62f2252ccbbb183e06045eb4a45983a189c61549d98052012a4e3c9c713b20dd452c49c786f60ddc4e349c9948a27241bd836f14bd272629589d906e22722812c3152049293e29582ff149e416c4e3837314b12e9e307825883b7076c83142258a560cdc1cb4215974e41c410a8224a0e341c460c4ba7974e315c1098c24865f0cb4197508998320ecc61e50878af2190432750838a56420c842c36706c20d6c4fc50838a56420c58983591401420e295835506be282a840c5090a0e130c262852b06820b741cc507f82e6004c2b2507b8a564164295907b139641f61b98a6ca0f714ac1ac835b13b141e61bc836d140541de2958aef13e20dcc57e5039847e40e283ac02d20a941ce1b58b2c844b08141148225173a40e45eb5071840a085c1088ba120722f72837c36f06e22862836c5a302e541ae3a78268a0d314ac1b2836306ae282a833c02d02bd41962c885b6a0c700c41139054a09714ac8258398a0c311b4401505f875e304a82ec36b15e5416e295836d06d60d544ec83111431293e29589c9149e297a522c52b148a29341b989c4a0b3296c4e4836714bd415e072804684333bc410c50558b2a0572816c0672059412e82583969fa714ac7e9505394e629c42368a6e85f700c417d50518a5217b42d1860ca09f0bfc16f504d85560b72527c379149d412e2848507051a0d12824ca6914ca411e2368a62a08b1c243a8504382ba16dc820c7b70e81) (ReplayFast.packedGroup 6 0x106c07a81fb03de43645f9853f85823c1c1c48756829b0894010841b01ea053410ac52b072a420c4bf414d804208540a6813b0526006486780b907890a46295890d10ae0de446b4215852203d4010841b044a1424283852b00aa071c0b1803b073225fc82e9077068615c410a414d852203d4010841b044a14ac158814d0a7e04e41cc823d038e017c02a83c5147d0a460bc80210a120c5c1e2810b053e02d414880210836089428485070682432c4e442918a12141c295839507321c041a281e30032015414849c98a12141c61e8c19068243024bfcbc5187a07ec60c4603983a2f1a261c6070c06159213cc39702c20b720a6c5070a120d14010841b044a130c262852b0a7e25fc16e839481eb142486d814d04f204d4010841b044a142428384c10986131429584b3219e03d415182af016a27240d48c6b078a14fc1cc8395068a090c861453f8a12141c1a0853e878b149c29583c4939308942848507039a42bc4bf82c11e0e08f41a0497f8042106c11285090a0e14ac1a2853f209605841ca453f8986131416d897e829b09e40a681350042106c11285090a0e130c262852b034e06ec0df90cf055e02e4151853f068a0b741ca897fa10630648608c3c8a7f130c28386470a121304293852b215e179c7838341186a16a42b283c5920a42ac42b42918a12141c26084c5003207ac0f4834120a2090c02042799dea16242c690ae844b09dc112422f821e2862112c5090a0e08941e283530686417413c83c50a12141c11283530686417434e82ff209e04dc26184c505b60a443b889c912fe27745f78bb3032a08bc0cb8b83180614fc2be907e93bb142428383530686272404c8b8713ba07d45c48195185d27765e181f90c4a2f324bfc3c50a12141c11283530686417434e82ff0986131481f82da8d3b14ac7e98aed13ba3f441b78b12878b0f141128a7d011e2e821e2c2250a12141c53c83c50d3a0d0c5fc8c3d03ea2f140db8c548d3b08941e0904a878b29e403482250d3a0f1452489f304462e6c5f78c11171e301c4bf8bb30c4a300c2c88683032e15bc2da87d30e5e052400e8b7e9723068c77a4b8f8a0e17cc3614b7f81322e0a524c69d14f2089430a822f14922fe453ec27f2095292610d8a7d03f22f6c5248bc294fb18545f08bcd1493068c53e49f39816312410d81f503f22f8c5e78c6712ff068c3ed43c5844a0f145fc861d14910f1611283c520951a7653c822517222e3c34e897f089e18a43198c5d17fe07e4620497f8a521424293852b13e62c1409086f912fd1a761128a790d3a31646298c112112412c0fa8b7f17a11a7601084c309661a74293827f17272be457e86d915f52e4628386150c3a1b0a5c7ca79044a315c6058c49209607d40fc8bcf18ce2dfe2c482791de92df60d18f0494fb14a42d190d10c1929e6010827f083529261118c568ee314ac3b889db152a3eb41b9875715151dc62958a4913d61dc43ab903494930dec1b78375155e1d5c55149dd8a562bb47e88fd31401256e15183408ee314ac4f589db06ee2772112c2250a12141c16081e50682042c15390ae85bf17fc5a842258042149c262852b09660b7c3b88eff0582256c1e28397044a18bc828809901ea2e1c522c9cb14d204844ae495b8a0e1b0a402c0e512b91dc604787708f9714ac1cc830521011dc60f4855b02723bdc19b8509098a026486b80b501490b7e16f81b704f242ea16fc52b0ee209e41cc830105bd1dc63b883c50a0e0b043614771835606b481c82250ee20ac409c8a4903d10086295839d12b60084380905f0f96201452282710732412c14682df02ce07a41588a498ab628fa522cc3120f5255e1608342900b008461d905f100a18a485748058f96008482f81a312b60e74152827121011f2e0108c3b20be18a485784330042417c61d87cb0c5e02645c347cb804230ec82f86290042417c04e80991876130425990af0c5e10c430e843320be023c04e8659100a2e7c6248c41089e1f2a402c3af177e080461c47cb8a52149c53e8a7108e229e23b8c4c1098a14ac0208b7d02ce0e62380c5090a0e0d3e09d8139068908be1178bf303ee311a117c1f50402301a010c22f21ba255c2598a4100420d3c14e82a9055606f40dd8805185a2eb46258c43171230fc32080a1092a15ac00f8700869f00842598957148205e45e1834f0c22188435e86270bf231246218c5b18823c5c2c88c3f081e00947ff434f8a12141c86640218966255c5208a49040a256c11783250a0e0ecc3e586c517aa308c15582ad069e2eec5d580210ee11f2e36b81790c22188435e85f9148a309460f8c271e2e16442b58c1b081e16dc3e887d31de21cbc3e58bbb004a05223e5c1a503762f5c5c2812f825e1f2a5bec4c1098a058c0204a4992b6255c180839d0a12141c295839903ad08be4ab830112b60e7428485070a56042c117829f07320d020ebc1d70681255e4ab86d721664384632827701322e3c1da8b89178605fc5ed495798ca0264632895b12ae08be284850702160a7c1a0822f0689255e8708c65098212cc04e808f171e2dfc32c8b930862255c314861d172229245d78bc916fa2f1c5ca8be5179d292626084b3086219642ba820118822e2400e81490e5a1cd4778870b149210545ef8ba320c6318a524c5290a5627345248a71009601bc0168b969723)))) (q (q (ReplayFast.packedGroup 6 0x21ae06487dc902713bc35147cd8d520d6c3e5c66b0d9d1ece232840100310036245800c88a711bc1f984528d0f19b417686868f27041408a477187b23e0a392c43720451c6e07e8fe28dff03f481346e58cc61b1a356c4dd09ae24d2355c5550a9a11342eb45af81721942271c4e3093d01ae374806a898b02f43338f9881b314a4527406b90d601aa054c5150d8501ae675806b0a2a02a4055c86d0d8d01ae67582ff0d82043400b801301b216bc13f83cf06a633ac1ee8ee506660f642af848d07b615542a68679098a3f6c77a81d71386199c266806b0736133c0908fc5108a209c35486ac815317cc2d7827f079e0d4c67583dd1dca0ccc2af848d002e0f6c2aa8013021a141c35286b31f620bfc06c839b0cf202ac7e284cd0c7a133c2d586ab107e24e4054893d11ba1bcc51d8f268d5702f435640ab814e16bc13f83cf06a633ac17083dd1dca0ccc2af848d002e0f6c2aa8013021a03641cd8679049e3f14266809f099e1aac27286ad107e24e4491893d126a03047dc851d091202aa356c1211082211441d8fbb106a20e436c851920c11aae7728333017a13da2d7c27f079e33ac00b8555002604342d786ed0d8e184c17f90bf01220e6c12a831102e916be2428ceb05fe13122d6c31119d513160868017002603646758ee50666157c2aa8679062212341ed854d1dea075c33384f70999113624289c8889732043b887cd1a7a064464e43d587b20f6c279842e86671b9418a86631f3e0f4a054c6d707ba0f6c0098a79107e228c13f806b0d8e1b0437689230be63c1c352851511da24f42918ceb079e042c170831506220bfc1548353014e02f449c887b11ba05d47dc893509c2030c244851d00da02ac64090150c1e117c4968437015203a4196878f088e0ccc36a85ff0896232c25783870a0603ec43243338a46201c40487af0ec203ec3f28865204e232a196c75f0f620b14161832d066605fc6a340a9886e148c38c871b0dfa1eb43c880a88157148c1ee83db0086023407484610e321c6c49686fd0f5a1e4421b80a98daa112c223406d8c46026c640901480d720fc53e88650182149433389350912198c49c84e10c92228c1ee801707b6004c491851d19d60f3c170831105fe0aac43689c306a621ec46e817501f2145447690bf0cda1b0c2f98aed0e4a1e4c088806900da184c3078461202a24b403584370e32111c22687ac80db01a412a84c5119501ae034887b0a3a20fc06085250912138440983d507ba0f6c2d685af1902010c3e580e908c202a4055892d086e01ac03685030dfe1aac35687b295db19b43dc87610d0e0b141618181030e403c1958d4294fb3fbc15683d294f31b5c43543398672145a10ac215079d296635986c284f70c4413d83d2949f0f742468a4982021acc28b49f388d21c044eec9dd08da11c448849dd923a11bc48744e989d240224e4c3d907b60184279842a92ff25fc36f86dd127d25fe48486d91219255e2358f748f97004c24280648ee3320465b8d6302fe36c2380c3d907b63eaa34ec4f51e591a3e0dc8f048c0713d424683db0cea033426645cd824221022e2c12110ad15fe10a83448a7f047c432450986fe0f3a262c3dd07b601a4037846712590f2647c83e112010f162688530853f17142e642258bda40aa0ebc22503ae03d437483d285230a4414f8bf303f62eca14fc1f121c50a4660b8bbb03ea2fa210ac2c106fe3c1a0ebc5090a0e41a410a80f50622196411285090a0e0f0c4bf81d7149d085607a8225042a426c8498a5905fe0a441e1829f011a0f143b8861704b10f1660c8bc502f62f7214fc5090a0e05344bf808d0c1e09644ab869c8523089410a90df2135085610a86e901e908560bc8225042a41bc2ce80f518260bfc0ba8013026e141c360865d0cca3cd4361421581ea085414883c321bd0a460bc803701ea085417f81750b4615542a8816f026e08942848507011a095c00c81eb05260d0210ac0f5044a416c81b83c90bb9078e2bf868f0bad053686c814d03f60804611414d977607fc5e640f5898a078c1128021083603d429f82150e0205342848507021602e405a83c500322724046803701362f648478a590c060a7c19181fb03fe0d141a087cb172a2f341228291179d272626282250042106c07a853f042a424c609829f20a113161128021083603d429f814d0a4e29a42948a65098a411c30144c5804214fc0a6852714d214ac4e584c50966026c090895d017203ba0f1c2250042106c07a853f029a14a460b8bbb03ea08045f48c23058208140f1823d048609145eb8b9d184a165401889c9170a424c00e8a6502ba113c39d86030e5e188c0a4856f183d27261128021083603d45dd8c1703ea2fa41008c230582078c1228c2504862e7429f814d0a522774532844f139127761128021083603d45dd8c1703ea2fa41008c230582078c1228c2504862e7411e8a590522272604d8602852300842948527089e2d3c29786211855078e1128021083603d45dd8c1703ea2fa41008c23058214fc10a81e30e0205342848507068225fc14982950522272400c807b13ba2e9c01b8a5893bb424c85390a91e4127262958a6d13960de452847578b0e3c5a29fc2250042106c07a8757182e2eec0fa820117d214fc61147578042106c07a8757178607c40ff8bb30a7e2f323abc2250042) (q (ReplayFast.packedGroup 6 0x15fe23b80f90c961ba44c18101187a1acc36182a70afe0d024c1c525132e03ec4cb86e90cda0ae4675901105c227041cd86a91e560c444038809017a25943dc8fcb13761a2402885b1175e26b2325c9fd08ee0bb427080f9018a19b415c80a7017a260c1bc898f0a3a0b64324864b0dd21b0480886a507361bcc1028807101216f43dc871d0ec21f3432982c4931f0de417684e1018a19b45998f2b0dd2202413d87b90e3a1d8454087cd01d206341624983817a09fc17684e10cda0ae40538b79127a24ec28e82d90dd23d3432490110d8e1b041cd81091e0e1abc79d8f4b098625060b6882380f6095223bc0f908ee04845f489fd0dd2209441184db04fe40444c78fbb073604244c18f4b090a1fde02b8ef888ef03e44a0898b138211dc777899688ef20f441f8525014e03ec1b986a90f96201c2de80bd1f9626ec28e80511f923ef421b8649135a1ba47a689b908ee0fe43fb494181f225044fec6e9138633aa4a0c94117d22c424a0c9fd0cd609fc06084e1014e250435487cb10121ee438e8ceb05c20bfc15483110d1203a452a819f03321ba46b44a07886a2eaa4fecbe9164525061a987238dd24042299c53306e60dec5784533966e0dbc58540f981f214cc39189511db21ba45048a311e5620243dc8941142d1c8e29980f91db21c8a4d4ca3d18451c8e391883d107e26a2391c72311d623b44d4c2b913511c8e39189fc9403381c6f781fb1aa91c8e35487231ecd27f615c893d127626a63749011073609d43748f4d1f62280408586c30cba3b4c2fb8f07098601ec2b2816d04a9261e51e8c8d0949255626182549283042c32487d4906f182404184628ff72cbc2d88a5c8a6703e42998be9163a33ac7d88a0105c20c444fe864914aa2c84345c5b10a3a0f84345453381f22fa446e88db0dd23d342428fb11402042c361865d1da617dc02b85650b8230b2043c087003103e64c3866d09b6146c07c85330ff6252423885310f821ee467582e1062225023fdc2b909b609fc41b900708d211c4236885910b6286c3748ed90ff514ce15c84db024209fc76c8533200e11a4238846d106620c44d486e90ff7042c76983cf0a26100462a45338cda1f043dc853281f3261c33682b909b6146c07c87fb04fe25543748ed9079e25141a9839b0d522e9c40147fb89b609fc76c8837200e11b450387fb1011281e15c86e902160f3c289839b175a281c7958a2a906f1f043fdc7b90e46285a1efc3df092a3e6a07cc0f90e47192450040f98cda136c07c87f30d0a0b8467540f9818a048413f8ed90cda0ae426d87230ebe1ba47a68ceb1f62042c03583cf05c21b0436180f90a260d4c1cd8685058a19747838111175a1fec0a880690ece095480384c308da20da500c6e91fed250679e89408edb199c3b649fd8dd233a24c4c0ff01a1261e4c3898917d227f42388a00930f262426d8c4b0cd63b640908be91307146c4c18c0b130d312e67582ff0242263a4c4c98917d30bfc67549ff97d2387a4c4cc4b08da121413f89890242315c4ff49899312315e1fc86e902163b641e7851318ab3f141cd4c4b84fe136c50081210dd23b647d88ceb079e1b0417083530c923d42500c4db0a3614c43e087b9140219ac299c6e91f6233ac36082e10a65310613a83ce987b1ba43764c3b81fa1be2613c0c91dba02346134c399f263cca61ac0bd1fdd30c60408edc985f01e400c4c2d94821d5c2164c2b89e6326a613c0b919cd30963358c1e8f4f11c41f087a70a611db63b684e51dc1308e78984a4983f11c4401405b80c213cc02d8f62983b04d41584c1b87fa0a2a60cced31e9529062728a409827015c2184c11817a199c7704c0b88e2301e1b98ffa9807059c0e64bff875e0edc71d809d1d192c4e1af83591625151e842854714152fe627082f30d112fce6b28a791bd12fbe336866b16350cc66868cfb03ea3412194c3291c1a39741958e7886530ca470083271be10ca619883291cb12fa66fb86811c452f961ed848d09992f8e2488fde8d1713543454847908e048c43c4be189723e1a5efc29317bb031c0524bdb9c8e0ecc7404bd99c6a357c1008e4881e312dc0784bd7819601025eac27708fe3f3a5e8c13b026e0b725e7cd2b1ce6125473d4bcd896a3c6a5c3cb87075e0edc7204b879c620ecc73446ab8d560ebc1d383b71c651aae3558e2b0766397a355c3a9074638a2326c3fd00810f5603086ab07a9151e1ac8b86851710c47c6842a80a3122428e87ae809f1934325828b1dd6151a000c04f00020142345cee90d150c5e18b8f9497930adc15886430535213e42788510031016e065805b01dd2f1e05c809b01d92f167c08f9897870e347604bbb82022ece05e810a975f10d421b89b9175b020c5d5c4791ef92e9e238894908d211b44a680830c123b325d2ceaf1d552e8e02b83fd085a10bc23c84b11fb92e861c48ab6973b12d429a4b9b81aa0e3c75f4b8584ee05845c24b97890a4002329c653031a03a25cac349077d194e2b5859301d204bc39d87410f761edc32985b7171f14747de4b8786aa0d6c50044ad80d2020c08889b9095a10dc2358454970b174c031830103992e0e09b907e96ff061c814468789c21a1a576c137215129f61b0907894f307bc7ea47cd89c23c9a1e2c6db0f9908ce28c83c4828f17b4119412d825a051a51dc1391ded) (ReplayFast.packedGroup 6 0x135424480c50cda14942d8868b05d62eb47c887f30fea0fd43af86fd0b7a0b0c3e58fbd0d4e013a019c03300310bae26f82ea9383047c0918997804226d20f0c22303c1041e0838bde926743440f4427984f20b6a3fdc36315cd1eb62358f728f53121431f479586f24272027c0a1009d008607c8a3900411de61f08b2087db161c1f6476b89d20f64250465384c60efa07cc653004203e43a4c0b90e9111e61fc847905151d2603084f30eca2f34242828a81f3008405c802101f20b8417880ed1f2a21ec43c8053183103e60108ed901f21d943a483670de604343b58395062e0fa43bc8795165e2aac3fd8a5d07c23aa41318ba51e0a18843178bd88f2b0d9c33583c5175a20243dc86850c922f3c1a4901715891de63798b6716662ebc540476b80423b64066876b0df20c0c64d83e90a262f1c07680f1096a014c0468bd11da611844768915114624b41a489568ed724cc49a830313123af40764749821a24f449d8b7916d602e437c8ee307c20fa407f8ebd18b62cdc57180ed06920c0c1ca8e728ca7008407c8903120a2d743b28b5509aa02e437c8ee3062e03d428780ff1d7a2ca453480ed179a3e2c5f082e1099a2eb427985b1168117d600087090e5112b6332865d0ac911163738fb480433d7c01043358c12118a16cc5f1087509463a4877883a312ac63e411387b6044a088c6b302022e841468fb6818303dc1c8403983de3622010c03901821acc08080f91342008441e883f0a4a3b645dd8f4b014e3f2c4dd851d0222262c33682e7018a0b643248f591d961d5c2f9851d091217dc3148621174626b41f08fbd17b61e943d487ad0f2a10242224111977626ec7e58ed9014e1acc0808021107a20fc5d0828d068a2704160866b1d96192415682d90ca60bc44b24039818225dc07c80c11342265c4e083c5101e1dec40685f510121d84403876b0d5219ac07d8c55021a0d2419a81d103a6260401c898b072a0b9c06282c5077e04440a8825b00d2094201cc0c1132e03e44d089c1078a201c07d876b0d5231541a4833503a626040e88525095a0b841788965170a00e460889b91376014621b8050895b074c4c081d10692203c3bd880d0bea202c3ce80fb077e096c13181f312ca2e141808161135a39a473384ad0c220952060c11f01811db6525825f0cb1053e1b383631615030607c814f05c20bd41768a691632030407c8ba116521db405e80b5174e2d523b6c0f917422ca43b68b5513122e9e07d80f9120a240c2928c5916ba19ac35486cf100e01440b48437169d030607c814f05da2c6417a8a6905c2030407c80f5120a240c329c6b302020a341a28f4b0ffa03dc0b384bd05b9030607c80c1029d05a6630801881832ca407d8c4b15f20bb458c82f514d2241448180c1021a2d741cb866b1f460384072880d0bea0444034806f169e05a405a80190ffa01540b38c5c82d326247b48c7a829f05a407c84e11db22eec0538b550a3a194c5d08b190cda0b6432486ed1d962e8458c8903120a04047a5807b0cf62d741bc8c6504ee17e4313809f006e428c02a8259066e0c8c0a7465381f22eec5aa851d02023b6405384e1021a1acc5ae866b05b21924765864d85820e461a290e5068505a61c880f909c2319c59480fb018204345ae866b0d522eb43e58807101220342de87b90e3a1d842fa868502221924034816916320e5416282c30506192410282770ca6029c5d341699206241432689891f32042c28a8f070d820064308816904ee0952326c9051206138405380bd016a26f45aa87fd0032010c28e8fbd02d219345a04ba79f32042c28a8f07218e1b021c8c0f9174e319c58c866d021a0e4457c8b2901f603045ae8f2b101220343b085f5058a1f94088820f043629a40f2827d1bc12e9e07c8c6715f22ca407d80c109c214940868b5d072e19ac35487cb101220342fa811100d201bc5a7841b15f22ca40e98ba703ca2fd41808e0f095e29a41f8825d0fc218746f04c6781f2316a632c66b0d6617ec36988090f721a1432486ed0c221b12631c4791d9900e613b8bd508fe182404187e100720954766816100c931863fe816700aa01f462ec4010081316e62c8b2906ce2cda62cc35906e62d7262bc11f132d31564d08359132d312e625836306b22bc2625cb2906de2be233cc5550abe19e45f24c2387ba02ba07cc0f918170c4c6754bc581720c5a07cc6e301f12ebe2d88bac81f3043407c4bad8cd61aa41b98f2e975709446538258974f07946fa4ab58c922f1252ac16f02e200f42a04a2b8212145a4c3c0bd130d26f627080c101d126de0fd8da08893015455a4445888a13e4224499580f6058c12a4843932a210a4c3c4c50216145467486bd1307260c4c349a9813a14e24cac0e101ca31fa4c9c58b1e2d263e15589a8930716142c384a4908734a406f8cc28de7135426f8b668c9710dc23685ff1f121b4a2bfc3fd086111de3248fc8887b13947ad40f993fa03e423b857f014e048426d866d0572192c1bc88430dd233ac808839b216a12241bc851b018a1494352851110061bcc234846d100e20242de84af09320fc421e8fc500a203ec4c948438c9602f428d89950dd233ac3549011055a200c1cd86c108e211b428889ab175a26da3fbc46d200d192e05e827f014e26f442288431cda1ba44d89011090a04241cd87f71e95))) (q (q (ReplayFast.packedGroup 6 0x1b745704cc38052104c0258fe90b753306388873e996f1a0420a81a10b7532ae11c906c8eeb164c2db904119b91c4e2ca844f00e618043ba8712801704c4033802900153276192829a815b008c0564a8381422a0a64dc02d0b2606340af4c818302164c0189042974708e40b94a3d991a28f478b4a278b723fa40264927924e289c0918ba2924f24a44938cbc954b13c433a830d154931fe3ae8f0a98eb31d427e445788ae08ca280c6d909b611bc28090230f2e1e743de880b0a6213ec3e5450189b619ac28084f9100508ae12f822a8cef1abc33b4c7b80ae0062229d01b0bfe1ef43cb86fd1efe114a63ac7a50f2e1eb2639c6dd06ca03e22f5c5eb087531ae1b885ff0d521b52634c4f10861319e6ff8dc90436342a62ecc5d1a31319668d8d17082631d2630c6db0cd61b4a62ecc73082634524fcce11082632aa4f6c4131b19031e7518e07043a373a058c0c701621d1a446c66306322a621a3c13b02720d1a1afc0b911190d761af835d13f20d5c4f6435d86aa0d744f7435f86b20d7a62cc88f07d12ba609b813904a90dae57789f106d62ba2548cf5f15213156047811494f331547eb8a791bbd31566ad8d8503e6351a1e3c209078e1b1a625c1b321491e0600d856b082612541f387810b7131060d78a5e983b0e1c6204c13807e05ca29ac4ef0a6930460648c0781721d1e18d8746847708ec127863c88af115c3de4bf5860a1fc25f7c0d51d7d2f8674f8d8903ee381a08bc0d5022d2f7e11f859d1e190f9621f841107c911ce227847297b712e41668bce97af109c7a34bcf800a05d401e84cc83b7076c0a44bcd9ed60e625e3c2cf0bb904b600f812d00952e3e2b7814895070af45c749d782fa052243ec5810bad1b8e5e389670dc629ac08f887c8dc7275c3718a8293af2f1c4b3812110fb275c03c80fd10fe21f47a54bc7978e275c43f887d0d992f1e51c8a830246302c53547918f22110a5d7ccd508263a225d6c3fb085d04b6858812c8b4f136c2d34ba7839e072401b81768edb1db4130826315212e3e778872120ce150c144444387c2110a4edc5690b2610542db4969952225a44ed4b3f8bde07aa59dc52b01fa20b2593ce67057a3962366cf931fdd115e3cb86fd08ad074637e87970bfe0744366415d8062083c0ae4b259ab235cc0c38d36962f03f408c4b158cde0b12589c5ef03cd2ae6290851b15712ad633786dd100511661ce86db009d115e22c845709563dfa503c4c9022927062f881e893131b6454a4969931204844b449899816048c20d47d58faa1be2187c0cd0cea0c3c5e845479626151a22ec51308b91bce26d86f289fb134c5c7402f89fa00ba036c09d00d91fe637087f8930b017c84644ff88d613fa4c1c341068a090c1cc444985d21f92137c26f08911f1637783150795074623681d08f830e243e087c48b9317244c1436f86de2c3a4c1c5c10ac920b62468f9c90573a7470281f31c7d1fd609d8c1c8fa7131c02047c182d609623c0c7810fa51ebe05a89888ecb159476b8cc08457074c115474987fe1f82325c667017a260c36343f987f22c8218bc7c320350bae1378ef8809f269c02782eb1ebe2d22175c021009f14b402740f98a36192a027c9a701f21d2402789a705d6014c3d7804f05d6269c26f851b08e214c43df879100a61d9405c831707c22ad43d34317920223fc60c42eb89be013c4d382eb169a1e6c58a837901720c5c0768ee314c60b8459385b10d522d82175c4df009e269c238851b0a621f043dc87f50cda0bac5e28a6d180e3b8c52d47f589be146c23885310f821ee40278765134e1fd473680a701da0b841818bef0d1216c418b8a508feb2c5c3cdc30319bd1e363cd878d08311ebe47c88f718311d260278ee3134e013c3d784d5105619ac3a48b3b168223cc59286f90a3a301c28980ff08d211b43fa482b8e922d123d7c7650e922cfa1fac37b15f1013e0278f5f134e03e44c38fcb07ea20bc41589a51336267c60c851b09121ebc4c886b31db220a40538fdb1cda26621fac9a707e911de09d813505620acc053847690533c5c3ab8f00869f04844cc40c182020d3a027cf5f130e03044d389c117de3f2c07c8121204220bc415882d105225744d289851336122428c8c1906f21ebc027899113321acc76c848500ae029c7df86490d823b2c3108c2c933b1e548398b1a8183261c07a89a7021a3d7c7e580f902424084417882b134a266c244851918321ebc4c88ed90182029c25884bb1cda2664242805705151ebe335852501f60dcc35488030f9611c44cc846d100e26743d7807d140d03063598101174203024e0c7cf12ba0bb452849bb803a15d40a4498b85ce0bcc4c547fb87c226ea0b3c16700810d7e1af87fa934f27045e289a6974b1dd43a049a7934e3d7c0918a7b804229ea4d3c9c11dc63d7c17889a70b62137c091802117462eb45984ba39ebe2dd25b0c66b1e5d27067af89c0934f3d7c4d341078162041a4d3c9a70e922d82589c36716252d86091802116c1269e08f89c1090614b401089a6972f061483a4b858eba28f25b3c27d172d2cce09d813906792cbe08f89ac9643020c30487e088330fcc235841895fb00ec0ba4ae786de2bf2540c121133503e607c8b488feb2cf447a80191d7a01f4200902f17ad1a9e0898c1287eb0fd409080f887eb04845a4404f8a3a) (ReplayFast.packedGroup 6 0x262461884cb07e2146c28c8ad1112e2b3437083ea87e330c406484b907e2106c092845b92f2207440d8f5287e330c406780c90996132425c808100f20fc440e881b00310fc608d8f2b101a1d9c26e853108d211841ee8019204a22920e8ca331ebe0fc454f8887110a2a8c54d8a970d9a25ac26e89730f7a074454e847f0102400c58b827704fe0e4a0e8c6a90236074454483c18dfe0f021f8ca3300f214ac7af811b173603543a28edd1d7e30c420d806906a6220c2538acf15562a445708ad70dc21aa42ff86751a561b44405879d1a523f9c22d8ac508d20fc427885cf154a1334218876d012630a2253c0d51dba01a43a2841b18622e6c03c8f5f0236129c5688895112e2a3c5658c7f0bfe2b3422b8d05187204944b844a781aa3afc1a98edd00d230c45cd8a33094e2b6444c889b17e9129e08d846d094e1e5c3ce87bd1016401c25480f90d9e1aa454544a7886e11b428d811b1fce11542ff84a709563fec54548839ebe046c5718ae5115222ac5698adb0cea31fc370846d086e2b7c11987bd0f2e1c9422a8ac907e213c42428c5f09991f2e7af88830f962b8c55188a911562b4c26d80d50e8a25cc76e8c3108361ef40348adb0f2e1c945648125187225ea3e5ca331ebe19ac3e58aab152e2a9c5cd80d50e8a2a2c618841b18e62aa23e5c7cb06a60dc475f871b01aa2a223e5cf5f0f96262645088a319791f2e08d86a90f9620343b384db12e62a6c44a889701aa1d1476e8c31083601a45658501024a2afc61c897092e7046c803846d08e2262454e889911362b043a28c39083604944b9498980f230c406a80cf110e221400c48838cda3d7c08d8a3313122a4c4418cbd07ba228c59d888b1126225c3b784db0d4a0db428d90611135220e336811b11422244444889509b63cac354836d0a362024401876108da2264618808107f202fc0648b671106206c224865895273d7c3368a3309be2a4c54a8cbc9527046c4518b3b1116225c3528a92952b046c4508889112a1aa4549c36d0a36307a519c07901fa14ac3598a4f1db23d5406080190922028c07b8344931322a44558cbc92ef202c3ce87ac92d305f471646778cba19da4aac6750ba20c3435048a78cde31ca3f8c07f072519f60648bc2823728cc08d4525826e04d40e443bb877638a208dc525023619f420d8cdd0dba13d445588a91ea50e0e1c1908a8fcb09d41c383d08de31bc412b467d8cfa046e292841b1146228466e811b0fe119f6292841b0dba2a4a2e4c37706da2a2a292c11b19d514566df81931b55140e6d68d070436377a27fc24b213110d60908848878f0b2484c42ff8242279208dc6d705fe2e2c08d42ff85fe106c1e384350dba25ec61d812313d510d61e3811b063625da1e3c2ff08360f1c45088a3086a32f44f3443581b642f21f5c4e7203e198434c85811eae0faa1e3c2ff0783049420d437fa03e198464b8f02866b0a841e342ff862a046e7af811b066a339c32c8ae10b622b1417f8d8d0dae09d445188a10b5612143d48c1900ae30b217fcd8d0dae404417f837f0dae0e6c28186ec86ff339c32c8f5f05fe046c54f8a91066a2b842d88ac50cfa36342d582e10dae09fc242863d0bf62b8c1bb83cf07022aac35486d510121d843f280c3062625da08dcd8d0dae0dfc60e811b1ebe36341898cfb1a2d0dfe1bf8f5f1a2a0bfc6c689fd197a10d208dcd8d13fa1b6408d8a951ebe363436b83131a2e30746f8411b99ce196417f8f5f1542054c10286d9066a16c4564867f1b1a16ac36b852f02360f04242863d213236bc6eb8193055634ea08dc52f09fe339c32c82ff1ebe2a840a986d9155e0da410283350b622b2468a811b090a374a27fc20505fe363421ac39b0e450cd67af8cdf1ebe0cd4451837f91561b6445343359ebe345417f8aa1066a339c32c86d706fe2b8c5488df502a613fc39183c1086a140c61e86c70d822aac1cd81ed0d5e3dbc809863d213237246dc832b1b5113fe27f86230c621b1c28183ce89ff2a445708fb915c613fc281872289ff3e9c36087ef0d4a14443578f3b159e172480e8ac509fe2b5a1bfcf5f1a2a0bfc550833519ce196436b8525187a1b1c36087ef0bf207b435285110a2a1abc79d8fa10216404c391835307820e6c4c4815306fe42dc31185c9203a255436c866f15b213fc5634955955e2b2456d846f1b8e36dc1958da686ff3dbc36b863d21320dfa292cf5f05fe2a8419a86d70a060f3c1568ed902163fbc28a89690d863f4431586250a5e3ab2281c2ad086b3b647f7839a86ff14bc6ea43358dae09d41e7838706fe0d4c13a8f5f1a2a0bfc55082e10dae0c4c7a6864b1a2e33ec6f485250242228c5718aab15ba1aa407d848918322b3c03d851d12aa140c21a8d2b15ae11fc19a495581861ee43b08687162a19240a886c10d5e2cfc4aa411b82e2425c2aa811a9a2b3454452450984ea14226fac35306ee0f3c13a8a9095432a8454f4d179a2e25da6f8c1211bd10bfe17f8d8c9bd327ac36c89e69b1b106c7af8cdc9a5710dc5674d298f5a2b3a68dc0bf1fc1346617f841a9a2f25e436c897a95432a8436c8aa29a2b228436c88a899f733ec5704d059a0a11bc7984d05958a11b455f4ce78632339a549c12512f526264c48a9299cf3d7c6734cfb824227a2673c31119bf106c66eccdd15ca1b7c5714cdd8db6)) (q (ReplayFast.packedGroup 6 0x1bf41e28926894b048c42e4455817a129205fc92304560114276836d08d610dc49c83f3134e219405f8edd00d211543ce880b0a3d02fe49c84df0a4212e405f80d509fa237228fc3c5127913f63b8866d02ae24d2277c12310cd13b6115836d09da25fc49c44ed8dbe127e36d893c86db13b41158909008a25fc27e849f09de0db227ec46d11f113be28d88f886db2424486866b0d5225fc26d880306da0dc446b8b9b116d13b67af890489bb074c20d449f809e215a221c4d10f4d08ae199844304562432221c4431dbe08ac0228333120a20bc26e84ed10ae127c46b80c30cde241402288f9094e277429083d9086e146c80f89010912129c47a83f30f221c0a206c40d1d7d127e29580d5093e14dc278890111ea2e6c45b85ff099e23e2276c44304560ccc4178edf0242241223bc51d08ed110e76f822b008a0c7c221844d11e9110e482846f07b2407c480851911f210dc276878f088513b61ec901f120212243cb872500d23e3c48688570d5203ec55c422b9dbe13f427784ed0456011441f851f127a10dc07d852107b21aa42748935091214743d8878f089a24541f0846b1d9d147e276892289fb13b41158c111dbe20fa277c4ed1dbe2192276c3d909da13bc091901f09fa21844f9851f0e2a08ca28fc01700261b844348f2b0d3a213a27ec6dd10d113be276822b0246205a276c4ed045601141ec901f1822211441d86a906b6134428c89f304662ad43de88250dfa127c36884f1104220cc370838f1d560f8441a44ed8dba14ac115839d064a211430184d781923d94206c7f11db908ae092822b1ec211dc1158045081a3d84290848909ae24f4253891507e6248c21b851d08d6133c3c886c90bfe1c0c06184ae89c7198c18c8492899f0f8426b8c750f5a037c3c6440d823e1032253c4850e0108ae08f822b081b3b7c206422b894e0d6c35480451dbe08ac40786d11e5612be09288cb17362372115c3d9203e011476f86ad094e0d6c290877b0e96049423b84891146133c48a83f3095e237406a8b9b1dba232c03485ff0455133e1a483d909e2127c46e82e5077e098c7ed887a895f030c7a18f2a894f3b7c092893c88ef0f6480f8934881b049443243df824a14fa022c045126103a6293810110590116022883907be23f4253853509de147c022883907be23f429a849b11ce133c46c86a90df6202433782e5018611dc38c87f30a460f642708a170d121924271892b091212bc07e810b014e03a420684831221133e29a84770f4a1fcc28f804510720f7c47e83d901aa133c49782f30cd61384342864909c624ac07e810b014e120c48e84fd1221133e33a84ce88ef14d428f83df11fa1bf42de885f0936239c354835b078a3cac367892f11b219a4276847689371acc24d45bd808a20e41ef811f11f914d6022883907be14d447e453789ce19d45f2451f808a20e41ef88fd0a3e14d6092892c8a3f0f7c47e89310db613ba253c11f10bd01161ef88fd008a217c253892d1e321b5c4d384ef9dbe24ba165c10107290116253892d09de149c0648be50a3e23645f78edd0596011228fc4a7125a13bc06485270572304433c44a787be23f461d812310bd126e295810510590f7e1ef86b31676129a24cc527149d0f7e1ef892d0dd614dc29c84b9094e10260488edc87bf0ccc497853511b219b4473851f09b601ac42f89310d520db436c86cf100e202440685bd0f721c743b385c91256122428c823308d23fbc05380b90936126441c82ed01861f3425785ab08120f7c48845c980d630d442f45358e8a129a267c52709da2f92253c06b10bd127e33a84778a5603545f2431f863e33aa1f1c50d0a0e13321e1c5e720650e1e5858357166d0e163f7849f07b215921bfc2371e190cb62ed8712815b15ac20980ac862b3b442798f40812b02541ec901e858714840abc46b07e6122428e83e11ee21c0a04ac4e706fd005604a8ceb0622005204ac385070e22bc4568cbc808b13bc04a8534805f32240c28d38802b0e041c38353094e32f42a7881110de234445885230cde1aa445e8c27186a207c4628f1701860ba426b801507860c5446680451e562d84017880903021d8458a402f826a04ec0178d6a808b1b647af88c8805f04d46c4832b2015005628e84d709120ba40618139026a04ac00a82b908ee2f243d287ab014e1d7c38282c3058a03a41418157008a0cb40bf802f07c635ba253c387070222cc613882111a61aa433783dd01fa0d4c45f8c35118e135c28e810b19d6029c1e18315119e3b9446586d9100639b423688bb0ede230a22dc45b1a4e039463c445b81c2037c65f43eb80f23db212bc52b00fe3d548138fe104e60fac28784b909962f3c2a885a303d6095a1f5c07f1eaa09cc5d543cd831e36d219ac1c71f52073a08cc1050d660e0408c83cd06820d0c19a8f96878304944b640f986ee03e20e8c7cb1ebe07445718ae5115222ac366897b024a0ccc20d41d18f9607441f583c11ebe262408d8f2b101a1d9c44180fd0236129c2e487f7099e1be422d488382363cac406876709ba129c3fb85c9912a225c65e44a79132226c65e43c194663d7c555888b11122abc5538aa90d9a25b41e083530e3617221e0c66f023603e41e08a8a87d7074451980791862033c25383eb1116222400c44a79862033c03c88a907e322ac00c43eb9ebe) (ReplayFast.packedGroup 6 0x82c03381dc846735ec6b9867f1af108ae03f81e482af08ac0ab8b250306062c6b1422b845614540c781971b6108ae69b8d35033a34f20abc17b030225a208ac575206103a60bd82650ea21cc439e8ebb0a7a057205fc2471d91011608a80bf008a055c33d806b120a25fc02740bf817e1acc07480bf008a047c091831c822b126405fc04500d602fc36b8045009e055a05fc0bf0466045402288ed11c23c641154233817e04544708123008904560358045817e08cc02288ed022a12e451a4115817e08cc02288ed0dce0c2407e80bf008a08cc4768115012214e2119c49b061103e607c83a7076e390a07cce2f075239aa022c30904660e140ab80bf008a03e424d88e30e8a235433682750dfe22ca13ac46f07e623c422985ff09f60d5207cc0f907023fcc3ee84b907b20f6c242808d085503e605f838502ae0114478866b0e8a1bfc46a88b301f22392119c309017e126c4708275017e0c2424d8157008a03247b28edd06a601a411988e30a0223c2119c1570cf608ca1e8c5ff06ca1b4a1c2c1570cf625fc0ab86d9017e23c436b8118861321a40ab801700260e14427866d0612219405f8853008a1b641e880170026213c374885d01f2142442643d181ea293a1c2c0bf10a6293c77780f486fb0df442b4309817e1264429422b823e209a0abc1571dbe08aa0abc157070a2414184806b10c90e160ab8309017e23b4432811f063b3b8c41f430984563b7c05f81570a56293c476415784560c240ab831d024a3044422431d863a24341c0827f0f890c7605f88f084eb04944134157808a08ac1848385017e102413a81570bfe22cc03f81251f1e209a0abc15708da146c21b8f8907a21b4c639836111662e6c46a4275808a02fc0ab846d0a3610dc1ec88e104ea3e241e886d306a6407c474845700d22c5a13ac52b091a15542fd85ff1166005413f86ef00fe3f843f2825909960c745ed41578a420f6436e88e1094e407c47188e909b209d42ff86c91166346c0ab4275899e09d2204c49b06110f56410844d11750f46236851b095212ac29887c318f90e1605f849b11c90df60928816861308ac05f8045094e27741c2830910ba214c43485ff109a129c42d837d10ae1bbc284437d8a3610dc1ec81250dba205c80d84e90f7e1e444304309808a02fc11584a713ba0f640908123081210dc28d844909b209d41ea8309105e13a419f89010792010c3c8878b08310c2613f86ef06120df41e843d5824604841ea841712190f562538121024611241ea84088893112447a440991f20c7c41a43d580d6136409181210a420f6441788d709d20314337815712010e16253838508120f64090812300d623d447c882f086e146c1ea4449863e20ca20bc31f10891026253885d10b621a428d87ad0f2e1ef480d86dd13fa215a1eac7ad09d21e643c88900870b214c090812304eb09d4413427b87c222ea13ac31f11c108ae05f88ef045609d433e827b10cd0b9e091890884f708ac173827b127109d613a893905cf02fc24c88ee84eb011405f88ef0456233c492827510ce09ee0918c0b121109d64358909127e0e2c45388de845702fc4778499127221040908867017e126c47740bf817e01ac13a822b10ce0b9c13a822b017e0114420893f0dd21d1460e88df119e030c3378c6b10121d84224827b10fd0d5627c8a36865f0084491427584ea01ac05f4275817e011419783551026219443483850dd209d21c2c46d10b909d61ec84e910c2204c432851909aa1aa433586d910060d4c1b883cf04ea213212ec15304ba368a1aac32f102e138405f804510d21aa43358f5f0e46217443283530a361b64830432f865e02fc19280450ab615542a686e9183a079c3068355202233ac13f801503a218f40e98385037a3bd21c2c36d070a17fc49e846d12510e167018deb03f6354a1b6cdfd1bca07ec6a643558aaa156c05f86e9183a1834197822b008a024476e8b17097200542ad83250dd230740f38b3b0aaa1534242809d19d607440e983550622175a1aac6e90abe158c2aa854d0c6e1aec1c28fd90622097443d887310ee105c438432f817e1bac351853909721022173cc0b017d08ce030835f07a902fe27680bf06da0114173844d09b61b7c11942e785ce0ae427680bf06da0f642778483107e0bcc7ed887b023e127c43280d51d7e12bc49e835304c20f14407877b172a228a173c4ed017e0db4173844d064a120c46e883f13160d54242849f023e219427083d907b62cec49e840d0d4a2d8425c8f4485cf13b405f836d0456011427782e7024a2092173c35505ce19b426d86df064a005c2af829b0a420f642aa8013024a3f6c242883502ea0c8c40c84370a3611b43fb8e570b4e36f461987bd0f92061c1978f3e89df113405f44ed84560db42768939017e113429a44ed890602fa119c2330fee049441a42338f7a1bf41e28526817f3d7c1b6822b008a13b405f8917122a136c48d83c5101a1d9c3fb890e817f02fc119804509da13643fb87bd0f2e1c94034836d0456147c2778f8f0a6b0494420451f89b21fdc3de86fd078a1e5c39280690a3e3e3c293c1251089147e26c87f70f7a1e5c3928069024a048c40b841707b213a47c789a710c108ce02280bf09da0db4115823289fb381c72081f31d3d08ce23783d9124a13f43de8233024a2484274883489fb))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c5f5404d80122ec46068b81097612f42588ef305523bd45fd8bed0b06300434f842f0d02068402640e380122ec40718bed036e03bc7828c0081df2ea40048bb101c62fb40db8ef317f6125404c84bf096203bc25d84b1013216ac2178b8117f6104c24580df1355038e04c8b811752006c0048bb1091612fc25882e101c603cc0ac8179034606e45e98c01005a164c2b586810f022fec7878405144d056604c8b8101c600245d8848b1de62fec24a8963031206845e98b7d180105262c9815c828b15bc0c085930b6d050e287810a827b09b40928000823b08445cb40e98b2e058204bc48b01d1002608e813d02862e0400e80090af2025c0a487350e1618bc600808f173200a404e82390095050e04c8096827b025c0a1813d1801050e08e862f012d04f60cc80991701047600486490a1a1b02004cc0d00122fb4287886c812f2f9c04b8c0103262fc40fd800917da196418883b30835025e5f881fb0236303c0048bed012e2f4c0bd8659038a2e0400e8617181208445cb873b0e5e050a04bcbf103f600245f681b30cb206445c085dd05922fdc1d08d18801300245e98bf1012e2f9c1d681fb031e056408e87330e5e1da43a78265040a05145cc821317ee106c32c83811702039409e4161891e12342be8ab2828b16745f88be7075a0a1478682b9036a0bdc0728b80823b025c5f3818f17e207ec0a18145023a15d46024159812e2f9c0c78bf103f630042b781450e5e1d3c1d6826c823b122c012875717f5025e0048bd3026e123c24680971812168c18e8b81003a06540b0839d023a17842b285670afa16140a48c01181a1ccc340876901ca0bf208ec161073a00245e9809718120c745c08195003a04745f8845302861ccc3b481ad035e056485b41ad80122f4c04b8c09063a2e0400e819502c22fc422981430e661fb41338769073a123c2488c01035a2fec1188c0d0d02421c17c8bea8463122c4c941ad80122f4c04b8c09063a2e0400e819517e2114c0a187350462301420983e517fa02445cc8029025905865f883af00122f4c04b8c09063a2e042d1813705c2123c24684bb097a12c40b085e10aca15f42c285871802303434f8bfb085e1a042098b4282c32fc4229841a82b30ae411b40978976142c2fd809702b204740d6827302c22e040ca8a7f149a17f411a862f180105860ac81ad04e604740048bd3211616740b08c0084e704740048bd305c212f42588c0f04e6422c2ce8c010d42065c3418a8684e72fc460783b11702065413f8a6c835b00245e98179035a06bc5c08c01003a15bc2c88b8f0e6e1edc13982d5181d09ce0048bd3035e30040bc81ad170200745c787370f6e15bc2c885b70c6608e620a8bfc846f039417b415984fe056411b8c0e846b15bc2458234846f18bc6008591032e15bc0048bd3091605840d68235970200745c787370f6e16d42db8681080a104c6068f8517f505860cb8bf10c52114c32c4159823a2fc40048bd3076205640b0859d035e422c5c08195148e17fc53241618dae0b8425e84b118021a8434182df15f505662fd850b0976025e233809708bd04761398bf100122f4c11a8bf7073e143c2868343097e08dc08e8b9904723024247849102b20a6c0b0810f139628640cb86cb180218bc607415997ee0e7c17084bd097e2fac16d832705762c3a09ecb81003a2f9c0c782e1027a073c1448c05137607f439a81590e16009c0234289803a122c3ab8bfb0af6052439a870b000210443118bfc82b3063c170813d02861ccc39787690e9e0bdc13282b9040a0cd2074c40508260fa45fd404d882629d2004c48b08ee11cc39a870b009a2fec0128009057a2fac09d80e900662e04016815881d32fc4239804d17f600945cc828901322f9c1d781fb041e03a2144c473009a2fec0128b9900621cd43858b8102b305f482b400988e601345fd80250e6a1c2c39687211de205f40048b81005a05642128b99041e2f9c04e8288884b2e045fd80910513012c2088bfc801302645f38009041e1172004c15b02b2150c004803105122e645f5813b0065013639b87b70e6a1c2c0be848b093230042128a8d1702101400e802d01ca013224cc48b0b2616dc2da84050d023e14606447382fa122c239848b08ef15ec2ba8bfb0eae3012239c9d7028a00945fd875708a62fc222ec08d173100ce24684910065115e2298bcb03f22ec2229c20103ea301213dc43f04f511362ca906308932e9430043d595061c1a1b0c92716990cee33a839886730cec19c431d835a0c7213dc3e508221e0c3cf847280d7011423f83d511a61124465806b116e1b7402283db07ba117c2fd88bf0a3609ec46784db0a621ef437e812318c20f14426836111660e2c457427b917e234c22488cb00d622dc36e83d9203e1b8438088c704f63aca035c04507ba0f6c230808100d621321eac449119601141ee83db08c20204426812107aa11c445f4449888a01121f3c41319c90d2e20983e685f30be41a582b91939110e2658bda86d70d741b540958dc20252220c6e90a110f962b983e48833146c22141dd83e6077220bc51b08ed0f1e12583c68813142c22e43f395d21f021d3c51d08810bae02a82ea870b0d9c3ca4383817a263a1c0c59d036a0e0c2ee435581c6013218ec03719550c261c98015073509d63ab8efb13c10936126903a83bb) (q (ReplayFast.packedGroup 6 0x403c0a4cf1502910d762028c8d06ba07c46bf840f0826360404d8c8886bb352c207841306da026c641412985aa09fc3748be9015616b414282fd0bf2405409481fb03de0d742028c8d1bf6103c209836d013632921aec6e917d202ac2d68285025207bc0fd827f05aa40541ae84850c7a0de414a84ff079d0de60c9856f028a1f4477881491a020234652801d06690d76055827f05aa1ba45f485ad050a4054094819303de07ec2b782fd0bf232344af8dfb004a0d7431e8379052a0cd40a28ca50fa2023477881491a010de652984ff2132095c6fc8a7706df0de44e6435d84fe121c309809114e609741e7831d802a04844e64129815609fc16a86e917d216b414290150ade0bf42fc85f3063a04a4144801d06ba11a4243848508fe32341e983cf05c20d4c1b78413066a0daa1b7ce3503ea378a1b5ca7314e2257c5378a53086e146c06184470f1e1d7c58a8a7686bb09fc16a86e917d202ac2d6828502520a2400e9015063a15bc17e85f90c7a0d5419a829509fe1c8a1aac405082a104c6468e44866b00b42c98fec82531ba45f482d504fe405418e856f05fa17e401c839d013602341e983cf0c7a0f1c14a8593066a0db467f852f06aa16dc64087d70e561e8423a806f02510d56202840f191a378a19ac56f03ea341c0958775080a103c6468e34863b09fc0c08199052a0a2404d9071079e092c31e4289996607d4650428584fe046c32c8289063a39440c081991b6a0a1465d431d84fe064c0c8817b19de0a146ed428984fe36746b4819f030e324c6a08285813600dc1e7804d0c790a0e67b8d5b0416351a140c4b5096e16a212ece03042e34020eac6b3068905f600f8cc282ab0f7414240ab84fe1ba405582f907a505060aa81410bba05f4718817b1b8505f60be83cc82ab35ec6b4819b0306324c2ee8d40815709fc37480ab07a505060a08cc5031e32ea0a0c19508f904fe1b681f11ac102ae18880aa825737f40f78e3681570cd4055860f0bee0c7413f82d50dd200e41938be91dca27f41aa8137025604fc0fa828903f60db4297887911b605fc12e8ca111920234574413f827604fc6a18d611aae14bc19588ea827f04dc14d81f11aa60db4108852f119221e45748185011a320a095c1370256356c14d8d871b02084429788c910f22ba40c2808d191104ae09b812b06da36946ef852f02f621e2095c12b026e04ec0f78e271c6e38f46d6852f0bbe1654475881510f2236c0ea8281050604fc0a081551d8900e6500835d007239021aecfc103e235a21aac6e91f4e0d540dc4335863a02ac30783270bee1ba47d38f5f066a0d742a981b886bb1ba40558f5f063a17dc3078335064e3e9c2b283558b3a0b545f4827f0e4627f460c8cbd10460e6a19ac81b1142074421a432787b60f7422f804481571ba405480aa863b09fc374862301521b1c43683d285fb29e417e831d03e207fc6a8431d9aca07e46a142fd94f23f5c1008bf285f306f4782428785260a1a16fc3db07ba011423f82de85cb3c1c17242f78c0e170431e42d58dd227f416a82e5967e1b0a171c1e9088207aa16fc45f044a18244e0846085b70ae42b242d58dd20af613f821483db07b458986c285770aec6b68df303de38a215dc2bb1bba07ec6a242bb83ea07c46ac42b98d5e196c360429f9a0a2b5c565847115810a6e6998d3503e234e214ac2891b4a07bc6d6428983f607d46d1428587b6099c02240339e2a00ca139c609008a130a132c2650a6627d41b88a3080a31484028426d8b863cea134c20f1b49099e23f846084cb14cc50440e184ca037c0708ca284cb31dc0728d22847316fc3224237886e0e9a077c9c701de290a11ac96107c2258a118c2950c8d084e1ae836b04260da41ba8a0284270dbc4fd41ad835a256417782e31319077613083be837312b47bd41af88f63bf20d6c1ad12ba25644b341ad835a29441768a6a835b0b944ac8a568347195c323416183e6082c0ee8faf04d1057e53c811a828732640a18dc882bb1f1c6e7415b8436088c6e641599966063471c4143833234e206cc0d9008904ce1c68ab081e708fc0f240ef949a0de44e24033842200ca074c1870291038e2c8856b033a1a042da40978592092484b404d8b46092c0bb40338b2a056a004c0091762050c1578c0d05462fac32082a917da038c5f38135091601340bc80f30eae2fec2bb8097006606fc0d38b9918022f4c0a486810e761eec327409781d200245d8814305522fb41578c0d170204cc60080ef0d02025c05c80e5135d04ce28680091762050c15786c10c4203ca074c04d00122ec40a182af181a122c079875717f615dc1eb82a317d6190409982a9026a123c24684bd096219ec34f829f0c9e06a407485d90fd22f4c60485950f6903ce0048bb102860abc28686c4809b00245d8814305522fb41578bf101c62f9c3ed804d180a07fc0718be700122ec40df8659033a3002077c48b097612c4784842e81c700245d880e3086602645c080091762038c1578ba9003605e40d181b703722f4c5f68c01005a164c0778bfb08260d543838ef102be0af41528bea81df00b40048bb1055e2ea400d848b1e1e1014152835507aa2faa071c09900122ec42458c0d01c601340bc81a3036e06e45e98bed180215ac3408f091802164c5c0802d00122ec45fd84130b721f44778815f057a) (ReplayFast.packedGroup 6 0x1366898edd01a6085c1078ea3009a373a26dcb0316020f8458344a1975e3a62233c5f5024d0e1e660807686ef20fc41e83f706d30fa41868e88838724f423341c19692240c4828b4107ee0fa426d41b7872639f41c3836906ee2be20d5c179038607040db81ab1d3233546c48dcf0ade40c47fe814488cf24ec5ba83f707d213ec7444369966e2c8c1b48b0a84cb005413241ad835a0c8c734430d936a1fec4d64279954a0c344aa8a99143a139c7c284f284e32d240108b5a84cb3b94138826508ce09dc2d784dd08ce390433a826509421744186895515322af425c82a504f1128633a8a69060a39a439c819b03061282233c46709c22852280cb4909b62d0226ec305170d128666a8dcf006e0192229c4dd15f109c6138804f12a624dc49c84a109fe13b41f48e8884e3099450a8a31145e2824233835b078a19ac73e8809101e1ee43bd82711c822e1c1648dcf08a625445fc818706022752138c25b04e20efc17889d489ff12140364453944a218c43284a1145a30ac50e83e908a513ee5bc83e116d513e653d86e289e7114c51644ef80722282276cb7316ee0f845b444e1872a267473e44db88a62d5226ac04f12a50576103820b041a057223dcb3508f62c22132c39704ca39f2267cb2b009e280a261c04f128d12be84f8a0e88973b2c3628b3f05f90dde1b883771621053e0a7844b14610576751815d1a2512ae022808102a912a63408e38893f18b40e7449b86ca0d6c4f741dd85e20772196c2270659126619387b287ab09f41ea41ad873a06b213dc01f04f50d2e2b6834a888712fc2214441831a276a118c6b50461068e33881a287cb007c1f244098a0a1022196c03106590e1e2208386891b15bc640447d84464242239c113086111362278227089904ce37b813287a317fc4bb83d085270a4c77344378dba2ce218bc317086e11ca1cdc3db07ba0e6a23dc1d315c111e6022847f064d11de13986f088e711ac7bc4467872a151c73e43478dc22232099c105071a0d1c099446188c2011222fc5bf0c791176022843888a70f8474444518772397a225c36506ce27d2223c30d153111061b2835b15e10b7616e8435899a10962a08c12822f0e3c08b43d58ba61ea21e6cd070ee6377a1d6cb770db62de21d3c4f300c211e21d0c47f106d0de61fd860c86df0de41b786d916ad05060a08156873f0b0401c439b88ce01121c0c6e10ff2124a1bcc6dd06df2d6436f8b7a86db0db41b78a231242247c65e436d968e3d7c5b6836d1446248448f86cd024a26ca1b7cf5f16da048460589b286db0db40918b6c86db3b7c5b7845916e108d611a895e84930924786436b85b20ce21aec2d90ec90d567148d6d02f636ea195c6050e910b567a48c88858b0984720428599aa36240cc8e988257055413e8f69013d04a637181290255001684c80050fc10a0e14186df0dba2c32141cb0b0db62c2212bc8810dba21e211dc08108fe118c3f08513140d04fe11d86d916962d0c09f8b5684772d145ac8b4d027f11c424b412b94d629a436c8a6c82531b7c36d8a8481cf2cb459486d916550056374827f19c6005206ec29502f605fc14440ab86da02ac0fa812a815704fc6c0406d80c213cc7b1876b1835012635982a50689005613f86e9002a3d346378ef4802b09fc37480ab05aa2fa42d68285202a04a412b823b002a18f40248cf3011a0934225404984fe0b5409482571ab61ba45f480ab0b5a0a1480a823b002a04fc31e8d4305fa17dc2fc803900d20d540aa8f5f079e14bc4fe80490372181c1844049827623ac1958d56802b09fc5dc8bb505aa350c17e85f90dd200e45f48487090a11fc3098091013601b46468d6707a60f3c6798c8502a2357c170835300ce088c2b68413003e00542c8804916d626b458e8b630d92037407384510f121d8c1624049809216cc36c89b102422882024c0290fa21f5c387870b00e20484024423b85aa09fc09482571a861ba45f480ab0b5a0a1417e85f90be640541418c85047611a4243848508fe024464683d3079e33cc6af82e106a615b4209877506d508ee12b8129015616b43748be904760a121aac2050436426414d423b84fe0b546ad813f0dd2405417e85f9050632141aa8d4300723d7c1e7809f047614bc525896514e6074c06f842d14ba347c24e86ec85070b5413f8d431ab60bf42fb85f90dd200e45f4809b011a3d7c1e7863d027e0554679852f09fe21e414d821b1496181c0dc4257825202ac13f82d50dd22fa42d68285202a0e741418257013602341e7863d19e213fc14d831d830e0526107814884af0a0c13f82d50dd202ac5f485ad050a405417e85f902520d7401c839d1906067c12b831d041e33c47af809119060bf41b6852f10f2259453980df085a34743ab8275016e044a18ec19f0701095e055827f05aa1ba45f485ad050a405414181291906067c17e85f906ba0a6c002831d0c7a09d427f9099085a095c1b78d48863b17cc5f4827f0dd211a4243848508fe0f4c1e782e106a60daa141c27f05aa1ba40558be90b5a0a1480a82fd0bf204a41ae839d03e20de4644819f07360a6c1cf8487090a02444af8a73079e0a0c18e439f800a09fc374863d09fe426413a82571afa10b41b7ca7706de294a1cdc19f040e0e0678a812e86f309fc80a839d013602341e983cf0c7a0a0c67b83c70536))) (q (q (ReplayFast.packedGroup 6 0x278474480c30c1e3a640c9840f019a381c01c820b014903361608571040a12346e740c38c7a0c9c6c48e41006205e40c7817b1cd2373c09b80370bba00640328ed3058e03ac5ee40319d46023468980311c82381c01c902c806315f4748808d1a263a8c2278e41042e0c9c09c82c10bce3c1c7ae82e302021bb476c83f3047232d42ee84d51b9e418c0188386814b3f0c397906a804f009c05280ad84fa1f6a052c02719aa362400e80a51d2202b474c8285082a15bc0478d13005202fe864804a815b189401340a5813a009e66a8027014a02b461680a51d2233540568e99082a1f6c5e281790b1204d47898e89003e15b419a8dcf034a39a431e85e10b4600541a381b9122e20cc17988f4815b1f6c0bc8e4105f206a46e7860f1d4604741088ef10e9a2e1c13540a58fb605e40488d130c463a643098ea3014a3c4c5208f08814b33547448baf009b007c2b689d91fd24192013ce4119aa313c6298d89003a064405f8e91004e3a6420a856f066a373c09b804d085a0f643ab858704ea13241fd83fd02263b4c3ae8b850caa02943218564809b009c74c8cd51b12007405f8e91082a39040c8856f066a373c4f08e89015a013468983c30071009e6c48e4119aa314c2be80c3004e00e409c82c10bce3c1c08085c105be0fe41ae40c3817e362466a8c4f18a63b0c744804d00720b0478381010d66145c7e782d8809b15ec748804d1c82064400e852d1126224414f9003069a048c4f140bf8122344c3118e99015a12144f040ad9b1215bc66a80291c82064400e8e89175e276409687070e1a00e477887b701d241946e785711d45009e0c885d30cb1003e0078099004d011e16784cc804f003c013809b037e18fa013ce41001e313c6298d89004e05e40c7819302f639a474c8dcf006e17745e382cd17ae0c0c03240279d3e39046c481fd0aea003c04d86590c7e390480c81c51d12009405f400f99aa009c023868f1d32030c0bc818d034210cc7798ef51b9e39a47528e890a923bfc14e82a907ae007c1bf8e071cb634c4689813100ce02840568029001d030e347813519aa3a7c061809d085a0f6478484e50afe0fda061c09d011e3a4468980290185011e0138cd51c82011c0bc819f1e0a3a62023c04709fa031e52c82e481873c4c0268e89003e1e1c1f24047808e18fc7208e9f1d3202446898b7f02c2373c70385710c6d024e01685450239011e17c83d3170e106a013ccd51d3e00ac6c480271c82011c00e81fd0322045439a870b080a15d40618000808f3354013802b1b1239040c88e9f03fa045439a870b0e5e1d3c0498e4103fa064408a87350e1615d400e802b0122344c0148047018704941a640bf970e0d32049ce411d22013409e40279b12335474f8c4f18a6009c0fb8e07012605fc05f40939d3e362401381f71c0e3354049840503ee381c0a38ea3003a313c629808f1a2600a402587071de2418c05fcdcf045a03da049c093028e11a405f8e891d8618d205fc04d1d3e10fc13e8a6e804f009c049c09d1d21009e6c48cd5189e314c23480931d12009c0bc828502fe06547618423083e373c734828b0b3a110c00682cf04ee2952013c57519aa007408a87350e6e1c2c3db80bf0a9216042c58e991d4a105422085b7196e012c6e785911cd2009c75181ab174502fe66a8c8d080a012c014808f1a25024e6c4857519aa00740a583e4809b10542088e991d863a22015cee5017e024c03c838b1eaa00ac0b78dcf009a046458c8af902a629a2026cf550202013410480c918a901361ce838b1e22031a015c093017e12ac1c58079021a04046268c5102f209f47cb8e41036e07040e18b87076e013406d86f500be0c8409383e919aa1ca4744801f08ce1c2410784ed09be2ebc20380470cde00ac7c8404d87163d54255827d1c8201e47cb81b703820ea473e804d03860ddc06180cc809b390423f80812006013446440cd95d6097c54f40c38cde030c0678b0311922c1458083f7019a2c1a067c25f159e2b5c1e88ac4818f06b41918b19134229a41748e68812702fc00a8f11018e024c13b89c3170d033626982c2818f09c450a4093819e07740a7815d0676024c5528955088e39bc2738f85022d024e11584dd189e314c1828e690e72024c066826109ce03dc3508619018e0b4c21a4261823e0da2066ca4b05de2602049c73909ea0334794830f0ca20cfc79184cd10020b7431886190146024c24c840284570c1439c84a307d214020aec14f03ba09c40ae827d170e0c2c26a415d82ba09c427c82c509f209c41158e6905de0bc44df80b90e8508ae18184d484131db472041dd819e28944fa8a15029e0774517827913aa0c1473482ef0b5e25420eec1dd13aa09f4720825f13cd0776518835304c20bc40ee8e411cd21ddc16486fd1b9e318410e82271c0e29641048d12841f2c7c3bc8b1c82bb2c0c0108b08829f0e6406741179d120c3408f80d396922d541f08b40819f39f4067814f07ea2d72067c14f142902fe772826501fa01e405f82770dfe01fc08b840d02aa033c00c90bf026a13ba05fc265017e034c0ae8e41170e0c043b6415d81aa0572069c0d304c906de7ed83d500c6174c80283f70ead057607e8c54817f034c06a874518623b7457c8b5d16522d3c2ff8ea3017e114c70340d3836e09fc8088e4106120574026822b1c0d) (ReplayFast.packedGroup 6 0x72c02a81391e0e006408082990681095e056800f0c1e18540d181cb068e085600786130236185405582150a5e240c49d86db126d0856007811b0c2a0a4430386090bf2178479d8be31ed1068e056800f0c1e18540c781a305821824022800f0bf2178409c81290c0e086a0d1c00f015a183c30a818f023617e409486130bc202ac0af82710c12181c022904904ae086a056c21505a618f404d800f015a08540d182d30fb6073478382a91db106ae14283610db61b745b941a385a608540d5800f057a0854169818f001e02b409485e7027217e423c87850c7a11fc78382c101221acc12c833703463cdc2d484bb09820daa169c00f015a08e613b82c0842b02b400782150c460c9c2f3857d02720b743ed4215801e02b4174821504710af615e80ac84ab0ef41dd423984aa02b400785e7027215f431183270471095612a80ad05a60154007814f02723c1c0808f4a85a7003c312814f04aa02b409481391e0e0b040468f5504b20e2476c8cb50646254c3e7835484ab0954174802f015a003c3118327042a173c00786230ba215f42f38139012a0b4c53182db07da299c7ba8a6085d318940074255801e189412a821501590956007857d015a189401781290b8604e4007814f0bce06e20acc589025b0d1c77a40dd82b204b46d640ad81ba02b412a82e384a6003a12ac0ad001e03742e887da84a7138c3ed412d82b204b464c421d812218f20cbc183030e3992056c197015a003c06e8c6f0fb506b62c481350bee06e20cbc0ad01ba003c12a814f035a17dc2c481350122065a0d6c7db001d065e16e863c815b003c05680dd81ba06b40cb85d1035706ac31e41dd813618f20cbc0dd032e06b463741c78a5e240a0cbc1ad01ba003c08d82550122023431e80ab0ba614bc4f0819702c208740ee825f168210446e282111d09065e007811b035a095404880ab0a5e037431e808d038e0a442fb847904a601fc041807b032e0c2c1ca86b30182003c2fb82df97c600620cbc07f12a6065c49d86db1205065e0418439032e2f8a12ac15f04aa058216ec5c3037106b613e80dc824f049c2d4415b978230540f7800881bb00540ad81ad01ba11e400785f70bf2046c138815f012218f405582db82520b4c2e78a6914c611c453040dd801e056c0c786230afa06b42fb80dd02be0c9c134823902c108766d68ddf043a38f20d6c15b001e09540d684790106024431e857d0bee046c055904905a704a412b82398b7e08e47bd41ad82b60954046802e831f063c6d6900f1c7100be0d6802f1b59037608d808d035a037469c421b8c8a3dea0adc08f02b609dc138800f0c4a086a08bc1170799046608c8e391c52068465941138226356c65981991c7105f66598d071c5238d471c868302f90b3e0ca82c903890b1629782648587132c3e9428b84223c5408e4035806a1ffa0afc15f0a0505660ac8187030a33320d6c02f035a356a142cb4d16921b645a5428389e231a434d837884bb37cc73381f71ad901ce039825c83bb32940ee8cd084f3361c0fb8e02838b071474a8d0b045239da136c0731d02097620a8cc88383414c039c40f08223332007c00f00e6070412e420f841e3a4a132ce8b1b020664665421b8132050a0e0c0a90d8e40f413f81c0841b322466781f71949070613e81470d8617a428886c70152186430f811b038609dc04c808f021614bc24e842d0382168c306902f02e5070610681c1028609c45398c6704361054652425d80e609fc12e41c383863a3212ec07304fa09720cbcfa704d906560ca8d83191206846b6419584ca06540cb8ccc84e3291c52686dd149509a646888c90dba22d2132ce65033232fa130ce951bfe088c685425d80e6003c36186af0d62144452c86c701520b9404e827708f2023c31a810b08c63e9c24e8b8302b6058433082390b9e22e446088c512ae22f2115cdf91afa07dc73c4227817a3c220e2c1c5033233446368229198d07166c38cf7045235f20a1c1c5028507060e08dca841f360c0fb8dfe838b07140c0818d19110836686820999ee07dc6804207994a33441118c6c83bb087464c41c59b0633340bf8dc882b7056c6e68da5044633f20adc1c502b6087468741c59c06089c68041c39bfa07dc6c041c19a7207dc6d241b782fa32ca0d6c17f196506ae04d81ca831f063c0bd81871b05063e69c81931b9105861418b9282bf057c680820719f903be0778e7482bf082c134415d8392168c5d3414f92fe24f448286db1271052e1c18f0882930eac228413d9dea1634363407380e602a481e86c68263176c226412d833e06146e44127896a1a6208cc119199a066c7324119833e067465f411784ba08341058d0e822b07f47494113822632240cf8d828227064c0c88ccc805f00bc0c8817b193103ae108905481b716442ca8dc8819f0ce40f2404d88260132066c595089241d2061c1391dae2cfa052c3bd04d501ce00780c702bd00c613587510e12415a015c02900e5009e2c4813505b5003e015800f006202640134031804e390401887db037e05e40d381bb1d32373c0468d13170e0522018ce41004e14b46c4809b011a344c052840500c600c43078e990326033401c8658806318f419380571b1239046278c530842109c018818f02f639a46e78bc7189604dc3fe84cc814b009c0468d1301363a446c48e410a5a)) (q (ReplayFast.packedGroup 6 0x27947c78069113e227408d8c3901022b0c1b6823b062e2b52136c12304d3005420d426592ea227c44e8cbd05fd09860ff81f31bfe38143408df284af13f40f881ff1c4909565f082551b4207e46aa425583ea0804712425383f233c2070c0e1108607e422d408381061172127c50d0a0e3f1c79d424785a20aca02ec05d0afd028e15b80a3056508ee28d851906d905ae59a8a0900422cc2028c05102d508d60da8e98845f26fc4cb8950843b13e44ea421b82763c92103c2e50071057e4c5815e83bb095c37b41a38922068a026c19f0099059e2b4906481af035c0b341cf8136023412b83ea838b0e6c1f941c1831a0cd2036c9c900d9022614a829a810b02240228084836f1adc4b74005800a39020dac6d7000906ce5a986d916a105b6304823a82d7201c63540f1823e2892032cb2117aa100403240d1824605aa064c0c901fa02e426b80d1060603c40768bd102d906b62d1863c82fb1bdc206416f8f5e30ba06ac35b01a9025676e8095162d05b62558ebc82d704944a241658916139c21a415d87c2266204bc547012d056e1b3849a829329ac02789ca81bb130c4d140d586e60dc44f840a5939641f452d4097812e428458d4097870a29f44fd409581aa0e4a039cb9d08c9009e2d283e8801f13242124005801e023c002400f829201cc0528005001e00ec52f824d0439003e039802702d6003c05287db000a08fc126803b026e17dc2fc811b0522056c0418479087605ba013c00f014a1f6c0398005047e025c01d813715fa42940898129012a1d5c08d802701ba06b204bc073000a02941e98097079d0296002808d000a0594007807302ba05b41e18091007604dc2fc811b02b60a4405281b30c7a168c204814f02df3cec14c40a582ca0014007807302ba05b41e18091023602ac29785f70bf204dc0e782550b3a174c48285651d86029415c824f04a505b604883d303660c1c3e3863c82cb05740398005001e06a40d280910c7a0f4c2d185e1029e091a0aec005011a0c640ae40ad84da02b20aec5d105c6073a0a4c08d000902965b48b6b0db62d02023c2cd008d009e01390150826094a013c2691965001600780270fb6059404c816d0582189430a827f000a05840a48261040e0664094400582ca09fc007861500e6009c04e809902da189416087db026e02543ab842d000a3ca40528265058a0b3c0ae40a582fa098410380a5082608d453980ef824a2982002c42d04ae04dc0b78005007a2f341f580ef04ca0b140e2815d84da2c02077c42d02ba03ba0b6c27702cb003c01387db02ca05b41608117036a18f404d811302fb0054138416d82ca003c01387db02da06d431e809b022605f20dac00f0c4601cc2ce8155026e3cdc33b81b482db05540078073026e17e42fb821b02da30620dac5dd013d0596007802700e6168c30981652116027a0bec015025105960b2807304821824007860f0b4617840aa80270fb604dc2fc80151e76046c0948291022600dc16f416580e6003c2d185e102aa04dc2fc821a82bb09c40e080a48293361c67b82231a8d02960528e84804f09f401340a59a12088c6fd402782ba01cc01381b30c7a121400789e1029211fc0aa81370bf202941608f0705b2059411e84771eaa123c15c81b5036e0af486e817c836f3a146848e351ce60ef4365822e836b003c1608073026e059478385f70c8a1bb2052c00f00e604dc0aa815d0bee17e401381b30c7a12144f08149023611fc0d881a502f2045c80a829104a6029433d816102c6059479d82de814b07743db8755014a06dc683417d94923c1a0a4c311004f057403981b502ba05540bc800f059618f40e784850b1232341e9817d004e05241604027801e05540ae82cb039e18f424283d302b205e42c48c8d02fa095408b826b0ea20d440398137001e17dc0b08165004e12b415e8e871d0a3a040718e608597003c311809e84d332940f78c8884a735fc1348e348293003c2f38f1300e604dc0b2823d004e094c0a482bd1d0a3a047308e730d061b2c5af42bd81a6093c141cb450db22d0a0eec56d0b7616d4209859119a106d60da81dc82bb01cc00786130506057210ac01f06950576039800f042a04dc2d181551e6e183c15e867702b90af62d185e1048d0856039824b07960904007860f0b4617840aa813704a60af410a81ce857b003c0398613034e027a14cc1a300310a0e0d8809e84a7191424941a381fe145a0afc9a105da2c6206ec4f1175902b67458ccb082639fa039c01502be023405681a3001e183c06e811b02be0894129807281bb003c05681a30236057c11280730c2a183c06e8129039a0aac1548ff680e7185430780dd0c26178480a80ab039604a414189e100e606b65308a770dba29ca0d1c15f011a046c0d180ad0c1201140d6424f83560f841b780d2848f162409a81b88347003c05686150c1e037430480450c0e057c123824f0c26178405581cb025217e4824871b108e086a0afc299001e068c056860f0c2a094c0b082c102bd0a660d1800f015a184c12b81ad8c0e06b400741a3801e02b4309825703450a1607e82ca84d307bc6fd425787b60f7423041a3801e02b430786150346072c30982570582046c055815f02c209a404a875700c614bc57c84db077a38d212bc00f0bf202b430786150346181c12b8139048a09cc2fc81391e76) (ReplayFast.packedGroup 6 0xc3662281fd1829002622b8009188a07dc5e04231832e08c2185c30507310c1e1838e4c86131ebc191430386120c2c1818c84861707f40ff8c88861332e464881fb199d0c1e1008d608607080465941e18bbe019c0f042ff8076006217ec36f16a90bce23f8f7685df2a045a442ed929e049451642e981a22822169c2e905a6390c0f88e0c85a707fc16942e99cf237e40f98e3285cf04141c68fe485cb16a40b242e3836a313a16fc56d08260702042c38f01090b761348c0683df002416e81f103de2f0216ecc1503ea2eda16dce670d023a4a169c1f91bc10b3e16982cf1c9d0b4e0f881ff1c3d0b4615482cc808b011416881f9105612a471442d19bda37743408de6859f07e46f342cd82161f6c77a858d1e710b2e0da8e9e80cb3a346c081fd1c6d016e1fc80648027004c02d4133802604ca162c013185d0af60098f4e810f004c04342b9802613fa159c013147d030e00980c2853f004c1c041b9802606e214dc0131e6d0a660098f68852b004c55d4271802612b2136c01318f509a6009871e84cb004c65e425780263062127c0131ff105a600981688477004c7a5423380261ff20ecc01303b108b600983f683cf004c7b740b3802602ca0e8c0131e7506be009877c832f004c322418b80263b4a0bec0131dad05de00987ea82cb004c2b2401980260062057c013015d05560f889fe808b393c0228e2e82a7054c6cc81f51c3d054e10081f91a9d04560a98d83022a38e20a9c15303f6080472741539b3207fc6b1414f83e2320a06ace2f01aa393a06fc0df0306065c0c381ff1ce1037e06f8dd9033a370206fc1ff03e6369206cc1f91bc503560c58db28193004c75e402b81aa2b9c50c400f84ee2efc5de809d011e35c467a80f7004235140078223005635da007c0c91aee113c00740c99a8a0084015c615019235d2007c02b1af614bc6a28d77001e18946b98ec70fc61e8423a8405081e27846b7400f9aee00ac6a2806704fa09dc2348d750c6a0cb404c8d37190e003c06c402b9a8a019c30e80df1aee1f8c227822301321c440158c86828f29240f240df8c5e18746b9847d1aed03665df859d0c4a186485b8a5f1aea35dc01e827b1ade2a3443e867502c9003e04e8d71001e18bc312848101be35d2007c09d013210b47798bbd177e35c413b80d9001e35d4272875681b3023c04e8099085a3bcc67a8bbf177a321c6b9831504fe09dc00784b909d6139427880d9029e35dc0a3861d1a8a35ec119852f12a61e4c23d414f9de6113c78b8fb31a8a019c23e82230fc61c44015400f801e10c206fc01301b217cc09b80df0b02108c317827714be00f412786be81bf023c7828cf50132053c64340d9811e026421980d9190e33d406f814f9ade09ec30c8d7681bf023c2198cf50132321c24e80ed1a42037c31786191af6318c6bb852f089e26e206cc09d085a162c5c8813701b2351411681e90aa205cc008847309ca3c5a06cc09d085a162c5c88021019307e46b640c585fa0082035c6b30181004e00983d90cce1152022c6811ca5004e00a80d9095601ac02280c9074e054c78c80c5029e08ec255806b0026219c42b885310d2217442d86f30d520d6c612415381b201141ee855b074211e40aa81e70c221874010854d05fa02341af8ef4819312ac0358045088a0324062414f8026013c17340c98192013c1be40c98026173443340c5802624e4197886480d71b5c0228fb5002a004c0a74017802e0ecc1db8e66802f38ec1d78e2e802701140d78017002612ac19985c51209005e0098017107e0c7c4824017802e004c1ed8045164201ac255847f0a520f64062860309d20c7c1cc88d711f20f242388ea706ea215a062c013002a20ba00bc0130956129c47a891510b60c7c0908832802712ac2538013122a048c42d40138956004c49e812310d1004e0e8839d07b60114590806b06ca004c00b84ab0949005e1ce81d107b60114590806b06ca004c36e84d908f217ec2558529082e11c40918fcd102e19bc30188508027148c1ed8045164201ac23c85fb095611fc29483d9002e1554009883f10ca180c274817d11ba03240bb8399126a248c06286d509120f84269880d1ba23a9c3c481530816261466b41d189560f7a0bec6a901b223b20b7c40f19b5046e1008d688207095c27e8def03f23952065c3b50369032646e866f127902c605889ef15e60d9c57740b181620d8c84a40b194160d94501406986b20d5c4fb4021816200840348ae518160322058c02101721d1c18d80b10fea032c03483f080430084034897b024207444f540c980d222a4455811b197a013c4f540698192261c03440c98192040c0b7801508360084092881d10360992064ced90191040e0b78103002a106c862802082df3b8c064c01502de03240b78015083609a41ad817d0206008426885190a5a046c425884913d219ac7fd84690df2306403685131fe20a7a134c015083600841e0810313be0054064417d820605bc6088c070162212c424871682df008400a841b024a040c40e881b02de250a081c0150836048c01040858206021458b40219ebe00820b7c16f02f9008601088a1114632f44f390bd04d1008645088a3023602e41368acf01da1c9c0e78ae10042279a136c11b06260c6c20d8ae11876269c4f34265816a30ba034c0691ebe2b72034c26504da)))) (q (q (ReplayFast.packedGroup 6 0xb2a00bc02104fa38ec08e8e930086333c04681a7037634346e580170639010e08e8e93025e3a0c14b80431b9504be08e827d05aa3c24789848509ca01741164043823a3a4c13e8e3b0086121c04882cb1a1a186c0824043803e04747498413008609f471d81790c7215c470080c31a1a06dc3d787c68187082c0614043823a09f471d825f0086372c0d280168087010c749817902a2164c14b812f039a3a0c3a08f130f6e101415585b70ad63a7208ec27d1c7605e42e981bf035206f47618ccf1b96399c741802d003e04fc1dc8e9f0c2e18b474d8e8d023a10442a2413f8352372c0df8ccf04fa38ec0bc828b1d36185c094cee5059504160268e9a818709ac82289d8817b00747468e930c7210542b781c10ae2372a019c183057e00ca01ac0bd006a17dc13840bd817a161415780350112157410d81090d7611fc7ee40bd855e1af405e8139007202ac15682bb002a3d7c16f81c6817b16141578035011202f414882c50b0a00d432e8164817b00d435e85850bce07ac16080c306320b9c00a8109171a05f44c18245013e02f431e4089891e07bc09c85e702c900d635d82af0b0a075c01a86130c4602241798a2a8113155c2a884bd092207bc1728aed058100d635e85390d7a06b41568663002a0abc01a863d0392055c3038129073d00d635e81ad055a198c35d8015055e170c01a839f040e2e8408280b9028204ca01ac6bd0d76170c2cc81ad055a198c67480150aae154415781b5025200d40f5813f017a073a01ac1d703de0aec0448189016a02e401a814e858b178c2f28a2a82d71f6c1a382c505ee05ac59a86db166d0bde3ed82c5178a0342162c13504ca1f6c1a380e7099d0a4e6ae81f10629073e36b86c10cba199407a85f700d604040888271039e1934139810100d61b5c13b81ad0c7a166c232820f80823f720e7c101041e260a0d1c52f0385057e112809e827f01e414982c480630edc0184127920e0992009c90712a62d6c36b87d50c921b5c3b586f9017202a400985f3027d021e04c81bf018a031c30b8021037e026406282d50136023404385510be217bc0d14087804206fc04c82d50c2e0534062830d013607a40f58101041a3b647ee80b5010d02f609c81cf0136026404680430b5600542be860f1e0e179c1608101038a18847af820d1db21b0409380af014e19244a9832d05ee02f450a815f163226844de83ef0d0d0bde0658b86817b02bc3108015039e06fc04d8099017a0adc17b8270817b14b42f9802105de11c40558f070c421bb476c8649092e02f418d42b7869e283205bc22d016e1a9a118c10103c9086e09a81d680eb01d434b86c680eb16fc2e385d104363c1415b86c70d1a18bc0a680c5061a030c0848a2b00ea17c4118816482bb12bc069812102ba4082199c4b71e390cc674782011b2d000e4f6800282df05bc66c8ea708263ab20b7c16f19ae1054754416f882205ba190c32103760b42190c3210a9207ac09c82711d950c8604c830d029a07ac08081e9011a0c840e2817d0c160b645244321864207a40f58099013604e408086e902160cb4348844a865b0c8c17582b2864317b42f885ef0aa2026404d808d0272068e0a681a3089604ac31c826d03c501d67768252800f01d40038076863f015412b425184a2027a16dc1e504c33b641578eca847703f411d40d581be0352022c0c51dea3c142c6804482ab07c46574045808a0c7c130815505b50c7e41581ff03e2388a18dd021050d0b9625d848f05c9094611286388407080c12883be85db00b42a28c9a85d30ba4501428785da284a099c953009e27546588148820b04141c6828702660d0a183c2450fb10bf64be899106e22692177c2ef141d0b5609a8139018909a618d80b9180e1fd4134406580ca0c1c0ff81fb1b290a4e1598292810f021c24c42a7863e09e40fc82011aa508363598b3e83eb0834190820103ea32ba13cc279063d083e153810a8303083c16a819903020cb216ac2fd05aa06341908c8885ab34cc0fc82d50332060464c42fd9a7e36640c68c90842b17b42f080c480470dbc1d682fc80170f5c011821500161dfa144c28909163c22144c135097612c41448091013601047d2842e851312ec258842b037e10a201ac0350031053e14481fb029d0cbe07f823a829f053c642403580ae13dc01a432d993e32640fc8c94864f33b466681f919590a6e6c982011d6d094e59f8516808312fc25d8491008108ae14d822a84130cc4104820104a5070e0e1832703f208046a643279c3607d46ca4321990607e4648425384a60cc218fce211d3607d46cf40cf9382033a107c153041d0c560fd8d4885370a6c0fc81f51b150a6e6a482011c19049e18a829b0b7e181c0d68126862b195c32f831504e6117a188c55106210a6e360829b0d8d0c462ac831485ff0b647bb80c485c30b8418842df876206d2118c5610461049e3398126826704e4099429f84360a7a0d7c21b035d0a5e00f82de846f11ac11b41b7826e0bfa0bec389166605f41a081b7052e0592057c053031602bc08543198276190c0b2431793c229043ab429b8d5e0a6a18ac29b03a21b0a189c03b013d0c461a4865285130a246424041808200620d6c59d0359097612e83111a8a08046fb431183ea07e46ba430f87121d6a186c30d176e2f2c0ff8bc0861b0c340fd82011841) (q (ReplayFast.packedGroup 6 0x21206ac0d501be036471a40ef802a025c1ca82d281db065c36040c38532127c09540c18942189c05640a1836a3a2202cc6f900b20d7a042c0a1010a030407680c28183021405080ed01822882076c0a112320992060c11f0181030e07780c2818328e44d8405980b2062a050c0a11ebe030a050c085024a0284042852d01da030461d885905ba287a060c0f30143048c042c0151ebe030c0508b43010a2834141804e8103005404080c102da0252050c01511e602841328a0c81433d7c08682690141021600a8fef11e60212076c0c3024603e40658c3b10b202bc7718a05078a203c3bd80b900422f14076835b05c2273207cc0c302460494079c94910620992077c12314410306040847f1862132413381dd0a220302064c47f0fc2118c2008c230215030e00a8b410192030c50e40c992260992061cb2f16d609a422c8b68817f188431180a8817b38dc65984111c6902de0128dad032634e205ac0ab202a10540a780ac81533a2466a84111d21028600a82b71681021603c82b28017377c6598e39000218e471e848501223c4c6838e350052007c20980a9010a0aac14e82a91c7e389c69280a1001502ce6598e39000203146ad8113003a094424280910c36341c71e8029008e2f6420980a99fd6059a023c04707d1029610481c3089e0a9a049c4e5016d01ce00a82090386031430e82a7089e1b5c13b80b9016a01fc027810f00e60c2c115407f802a01fc2418c63145225340928a1080ff216424c8a1a80e700544a9848300e62d92033c015013202744d480a9018e09740fa82550346042c16f80e501722682009c0150025001601e800500ce01fc6c4406780ce26da002c00500ce3952042c11900be0b3c0d0807680ff07f4000407780ee055465c407783f207fc65040719886312460b8b89173e013461f405f80be07e40f88e2e80cf07fc08d405f9bba07fc6fb40498dda0404024404b82760ad2021c353067a084a01fc107019100f601c8f070dda00d601a8ed88067392c0f88e16804b403c71c817b1b05006610883a50065002e24a800a802f1cfc3888006801b098c0104001804a38ec047804b002e00640128e3b04ee41b474d81730aa2003402f8001188210b46678e831d1a1044686832b089e2bfc11181e91c01009602f8ccf001a3a0c0008e8d0822006400f804b002e096c01e8d0d0086297c01f863b04820092021cccf0052096c7418e8d0822007c749842d0c72067c83689d9040a092c12087071cf2380453b870f00ce030c1b38070807f00a430b8a5f1d360814227808513b21c1c386870b0e1e1e8c3a9807708ea048c135403d84b600040258017049a18e45ef80259e0a0312000c00d1d06017c6678017090e121402182cb1d2618cc30d84130ada38ec74d819f14e641943eb870b0dd203bc0004019801a3a0c02f8ccf009600ec6868019090e010c1658e930c66186c0828e3a8033012c01d805f013e017c667800d1d063a34208804b0076343401f801704b609fc13b802102521b5c317861d1d2610b474d87e1089e29c457f8b3d033206841148202801b017c6678017004a3a4c0068ef3011e02746c28d0d1d1a00740cc856f0052105405f400d804a3a4c02f8ccf009604dc00b8e3b033e0064006803d0c7e18e4374824d20da42b41e38241058e39e40bb833d0652416201ec00d009604dc242822d07d1003602f8025009600fc01e800d090a0fa478980c5008f32342a58bbb03d500366678c470019006602f8ccf004a3a4c71d819f0096005c6238019007e00f4023800d801a361405e80c4801b3c4c78483330019011e733805f199e012c09b801708d2121c24283e905961ba40598bff1009006600c90ad02ea18e42a484851919006609b8ef30032028c24e828f0561009602f8ccf0096005c6228c470b3a010c76185810b9e108c20f8f17004a1b5c3178e3b0126297c85280471cce066c052824900fe1ba407c8148814b017c02185811e2e0094317809e8127010c2c08f17004a18bc02f8313009502160cd81911cce0be46c2405f8132026c02f80870c71017e71d804b006e04dc00b824d20da42b4686824b048239e4062809b010a0ea408781bf1d2618fc18786e914060294194819d053a399a025c0171b96012c66780931d064064749805f1c76026c31c808d1a1a0c7477983a9018a0c1c73c405f80be372a049cdcb0096333c04980991d26012c6678e3b01e6023468640f3830e15b42c9804b199e03a43a087b70b6e103c04d8e8c8127372c0258087199d017e0258099199d012e025818502fe063471d8d850d1e3a4a025c05f009610140498e831e2636147618e93082a15bc74684870596186c74d809103b63432049c29708223a4c0218e8c80bf007c00e801b1d0636141138d2e809700b4025870d0f6e017c749814503820bb46c2856b1d3a0aac1528b2680bf04a430b862f1d36024c71d40258a760b2a00bc27d002e017c74985d30b96323474180431d1a047466784111b0a00940628e3b02f23114623809f044a3a6c0498dcb047e03cc4e08a48823b017c0438e9280bf09f400b85ab023a026c02f863f0c72008410a80c50ae20c840e4411d8b560474686827d002e03146c28e3b05aa333c0e580bd0ae2121474d804d1d0632347fa854b045a058c0f4411d84fa005c062808d01220942021c4870c5a) (ReplayFast.packedGroup 6 0x104c6848e610052085c1db803104d6006c3a88d2d06a20abc0718e8680e308343624041814618cc30d8091090a001c04281cb1e26038407780db008202cc65982fb18d9010631980910c36121400381cb1e2601c4042847f0c4e0104005c001001607cc05b8ca480830b540e5804105b2022c1308252801b32cc0068e38816f37fc2098dfa816700b40598e39052e38d2059c211043203aa051c0a3000e072c0568f131e12139402e90050459007600e80851dca06d411a8cd5082a3a4200ec405015a09f47728ef3036a08d46c48cd51b9e15bc00e81c0814709f4003408799323344665813118d9018e03184371669018e36d86df166d016e02d89b4807f048c86a402f9bf609ec6804007805e001c04c86330c5e02b462c80b90fcd001e00382d5005e000415c80210ed602141f48063010e026c31c80c103e6081c01f8ca680c700bc00382d50ed60ae41f4808500c618b405180b90599028e0108001016607f4039c303022a104c6bf406380c602b2017c6e7005d018e0108007000218bc0438f05017a0c0c030c06503fa10446bf402f80c200e400386d70dc204cc031862f010e3c1401780c480c700e401080070dc2050436b813300c2018c04c82d50c7201cc0228ca70ae209840c7407384ae00dc168818e80c71b5c01c8021000e1b840998061015a3bcc0898143032a023c13b811f038e261c55b899307d207947cc840500e5018601c86d70c66026c31684870dc204cc08982cd05520462017c02f17be027a02dc0f1030d00f6296812503a100362098e34800f1b5c3108627000e023418b80bf01bd001e36b86110c42189c314800d000e027c01c803d1472018404289e1111e1b840a4821d0246273c4e984711ee900f601c80210fb600f40a881670292048477e819a801b016c04f8e390fb6003405b405b9c6e341c04f8e3d089e00e402d818d029205f477e8c63033611c4042405b80421f6c01e806318b20304042402582923bf40e440078c421f6c12d8113004a001c0c98dc9001b04dc01b8256800f096c31087db022600943088d871b0634e40ce80371ada023467b8217001a18443ed8d870c4e360467b844f0c42360c003805b1a8d001e67b8ec70fbe1f8c0ef871103c2001c192810d021e35f4164811a80b71f6c67b813705823c1c11e8f5503b235f4087817b0192016a031c4830072008403087db0266173c01e40178c221b5c01c8099011a3d7c37086bd0282013c00b85250146030a00bc09b0132018c04289e10182015404681b10276005c0749014827702ac074c13904ad005e2078dc51d0a3424074844f002d030671b8e39081e38d201ec09b013200f430886d7007202347af86e1028204cc027826305e238f471b8d071c7238a422785b1039e01fa01ec539019600f205fc0bf018103f655685d51e0902060808231194e07ac2a58ef505aa062c0b180ff0106096416181bb04660202045c10103d6152c77a823105aa062c0b180ff194e022c04181bb04b103be6688e8508263a52070cc991b8a104c6e4404d9c7e34447438e971d42013466940d7820203f416a818b01ae022c07740d785aa062c06280ff0352038411981690112035c263808181023ce206cce3501b23922070c10101fa03ba045c3011805022609a8089010601ec1974089811a00e4010808b00760224070810902da256c0f2813a82db3b6c09dc2d305460aa416b804281c33ec476c81e505a6069c3cd80e105561b12070c2d30d5603840eb40ad885a02b404240898072022204ac94b02460592044c26102890206152904c807301e411d80390dae1d6404081b501fa2ecc09c81350276008408581d5014e025416a85f3076a065c0c2816d033e14bc11b80ab090a021201cc139026a155c2a7813b01fa14ac01081d5012a0b5404480390102084a04ac08f04ee025210ac0211de6027404c87db085a0214056821b0446104475a81f9042a384a111c0211de6026404e842d010a02b43ed8eb703f2085470c421b804202643ed8327042b09dc4994213818a0bfc35c85168417025c08d900c840f37ec6fe8411081e32946ff81bf0c420264062415d80fa0cbc14a4015802a0572093c015024d05ae00a816a808700540214205802a0ba2099c0150265080e00a8a4483bb005419641db802a0a1a0ebc01505f9074600a82ee8047005401141cf802a0c22015c015005502c600a80b0829300540a441b3802a06ca04ac0150129037600a80dc812f005404b41c9802a41220e3c015217106ee00a8284835700540d54161802a0582069c01501a506de00a84ae81cf005407341a7802a084a027c015009d068e00a83908343005462d419f802a23ea0cdc01514d1066600a8854832f00544814191802a2d320c6c01514c5062600a8a0e830f00545a44185802a23da0c1c01516a505fe00a8af682fb0054532417b802a28420bbc015169d05d600a899e82db005447f4167802a272a0b2c0151335055600a89a082a300544ae414f802a242a0a2c015072d050600a8952827f005457a412f802a2852095c01513e104a600a8a18823f0054191411d802a0e6208dc0150729041e00a8b5a820b00545ae40f98c0a0a0203ac69500e903d613e82d50a0e143407a863903a23b542d086070b3e0f8c11981e90d6603ba07ac2d50b860742079c01501e902d605a80df885a))) (q (q (ReplayFast.packedGroup 6 0x3ec7a683110372041c00f816103d6009c12b4013804a004c00e802903661b5c7a683110372057419540298dae008401280e71e9a004c00e831103721b6413281290356095c23681eb004e05840a2800b03a601bc68180911c15009e001855304e62502009c013004b00840da834900c5007e08281770cd61aa4028401d829e1b640cb4013824e004a00dc07b2146027a00cc0190039003e5ec81ff001d00667af807900360c3406280f30896031c33180f70c92199c36b80191dc6014c3cd820a80330b54008808300f204cc00c8141009e076c00f808500ae3c7a00fc68b08320bd4117401b803a0c3406280f3089603dc13782ad0542006a00ec2d504ad006e158830100723b64105400d8036032c01082d504c2095c00f800d02060d240008055000d006e00c802105aa131412b8f09003e006c0df805500ae00dc16682030552005406a401b803e131478480190042000403b801b055e0aa4363805f0dae03940aa801d02e9007e16a82570022098403890d3055e0a64040810a803b0aa415780a701ba39b407e808480370b3406b810a8013002416082db00122704001801a801f003c5ec401b829a0c340a3400f83f63642004c00300121214313862d010a0314167809b1e2601dc20980d903e207fc70a40098012000c06286210c22006405586d70d721b844c38829028202d4027808d00360e8c00783b3023a357200dc199025e095c2368471002201fa004c00300121f6c16880450dc20502004c135063e000c04f8009037a0c0414e814b0086047400e4009826a095c001803b00fa073431080888007006c319862f0c3a18a413b802104fa023c003802700063bcc00f80090385007e09c801f14750026047801b0c3a008413b86290c5e18cc13e8099000e000c7798029010a318c19980a50012009478b84e50862132426083fd086a060443a822c804b006c314802104fa09dc30e862f0c66023c00380031de6029404c8029010a318c01386d7007215242a7858b0056060401289d1090601b401f402b82e20b241234029880a32342a581e903ea070c20a8152800702642168085000600ac49980290429000e04c842d010a000c499821513f207e40164003885a021414d802d0402000a016c3e71d6100ae0158415081e322c1008ce0805700ac1008d8f1b36323c13d8cf8805733b42088eb4805310542078ce103f232a2013c01b04fa001c0478021013218cc317861d0c5200e413b8029004e10b4042802f00560854018802d0452088410f84151c3900c6216808518ba10542078c70805f00a400d827d000e0084314861d0c5e18cc04c808f004e09dc49983a31382118c2168085007200bc018810f045206240bd846b06623ae2018c2770072006c317863304fa02640478007004e18744e08463005e0e8c216808518ba3194018817b06f6060a018c5ff08d60642017c3a3085a0214016813f02fe11ac62e402d8746043c0954027803609f4003808f0c6618bc30e8629007209dc0108ef3004e00ae10482a7021e08a41d1812a805309f40108099003618cc317862904ee0074779822b004f04e40f2801f83d2152c0808c8d1e2e024c085401d82de037a00dc2770072006c35981010346006c11c8a58803700e413b802104fa05140f6800b003604f4115401b807209dc00581450c4a18ac04c864b185a1d5c0b780848017002c01580b0801f03cc1a483af001a0a340808ba1156e1acc1a28111019e3b2c130830d10da003c1008c36801b08140688c568017056c03480b08003002c000800d0d1e0072000c00b0002186400f4001803e009c006800b013a023c13b801b0c5e09f40f4800100ce152c2a880750bae12040da80a119aa3a44689827b1d45009e00d8027001609e404e800103ee002c00681f51bfa023c0174027801a002c6448d7f1b0e006c013809d0385009e000827b011e33da00fc00d0016007604e80ac80370034005862b0c4a02b2006c00d001609dc13e8ef3003606d400382e318a603dc12a401b8016121c13e80070902009a006c00b001a18ac3128274801b278400583fd07f6107c20e82770c52007413e81728017002c18b800b001a121c77286210159003600581b5017e0214242800d015a1884002400b8036002c00f863b0c72174c003401f803e031400d815e803f002c00d82d5051200347848ef30b1e10f427285d301e618e402e82bd031617ac07a8516801b02b47ed8f048017006c042800d1e26002c0548ee503690036042830300ca003420a8ec30229006e2428487036a006c0628005008e002a00dc487036a1214789800b018e040a00cc05b007a0252006c3030002018405e400b810a001c000800b090e111405680bd0c2e07f4006801b1afe022404f400d82f2000464481a90112021a005c085000e05e4000800b0c5a185c05e81fd03e6081c006801b1cfe3a146bf85db05f206a47308dc50422033400c844d08d611bc7398d0904862c0a00dc1790822007c747806505f206a47318dc7005a0844018400d83fa32246648ccb05f210fc65f8bc500720edc0e8400b810a001c0bc86d700020b54056800d0082024430d81fd01de01cc00581a503ce020400d8ccd199231b465f85690b22085c1db826b0ea20d442da80e3009e013433381b6803702140bc801b1cca3a045d9835f01ca0edc00a81648037) (ReplayFast.packedGroup 4 0x2e00a85f900063d7c00980050d7a189c3088621003a006c00580af003e004412b400b811a188430886bd0072000c035804b0172002c08b8017000d006e0018f5f0026001400d8023011a2ba412b4023800607bc1488fcf016a084c0848a3c803b00540018f5f0026001431086110c4e00742fc803902723c1c16081011db2095c175807b013e0714057803703ba055c09940158bee04d43ed80f304ae015400a8f0705820834080807b02c62f541074015826a095c3ed8003002a265430982ea802b1f6c09a825700aa00047af801300220c5c7ed898700b200e4001801f009200cc0b58349002a074200fc0390012000414c8006803b198c37086c70042004c00181590009004e36b801d00261b5c37280130cc6007c00981af1e0e17e40108003036a0d1c1828ef50072009200fc013036a1b5c00f85f90bee000c01c80231e0e04b401086630d821abc0128305053d009608d80970525002e00581450525008e25984b100061acc376810100d603b47ee869301f211fc0d6401f80261b5c372401d9e22004e00986d70042296437680030069004e01086d7004a039c7a6864b0026065c18881b90006099409781a1003a18141ff847f164218f40f68161028a17040e983e901a6382200ec6d7004a039c32580230356004c0cb8265025e)) (q (ReplayFast.packedGroup 2 0x15406b400580060004002810b000e020400c4007800a3b640f585510a96042c07f8001041a1b14361800305aa026c127826d059a001c0f18085191a0194007840f02290016000820d0d8a000c15780188003005401c80031ebe17e400980050d7a189c3088621003a006c0058001016a00243ab80bb1479) (ReplayFast.packedGroup 1 0x108001000600140038f5f018a00e405c800c800f00040018005018a0b5408582cd0316))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25558 : (runProg 6 (evenMask 217) (s25558,get4 s25558 0) p25558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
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
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6303 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 30] [40] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h78 h90 h120 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u126 (R u90 (R u78 Z1564 78) 90) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s25558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1113,(R Z5257 u127 127),Z1113,Z1113⟩,⟨(R u107 Z1828 107),Z6430,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2810 u56 56),(R Z7601 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4310 u127 127),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1266,Z5403,Z1266,Z1266⟩,⟨(R u120 Z2092 120),Z6779,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3067,(R Z7777 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4568,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 Z1441 90),Z5554,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 Z2309 45),(R Z7098 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3326⟩,⟨⟨Z993,Z4974,Z993,Z993⟩,⟨Z1601,Z5978,Z1601,Z1601⟩,⟨(R u113 Z2551 113),(R Z7455 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4068,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1163,(R Z5284 u127 127),Z1163,Z1163⟩,⟨Z1873,Z6478,Z1873,Z1873⟩,⟨(R u120 Z2877 120),Z7627,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4350 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1337 90),(R Z5451 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2203 u110 110),Z6806,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3103,(R Z7794 u94 94),Z3103,Z3103⟩⟩,⟨⟨(R u16 Z784 16),(R Z4628 u102 102),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1459,Z5693,Z1459,Z1459⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7192,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3439⟩,⟨⟨Z1009,Z5016,Z1009,Z1009⟩,⟨Z1627,Z6140,Z1627,Z1627⟩,⟨(R u113 Z2613 113),Z7485,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3694⟩⟩,⟨⟨⟨Z139,Z4112,Z139,Z139⟩,⟨Z1187,(R (R Z5326 u86 86) u127 127),Z1187,Z1187⟩,⟨Z1964,(R Z6580 u94 94),Z1964,Z1964⟩,⟨(R u49 Z2902 49),(R Z7659 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z519 43),Z4394,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1371,(R Z5474 u86 86),Z1371,Z1371⟩,⟨(R u107 Z2235 107),Z6842,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨Z896,Z4921,Z896,Z896⟩,⟨(R Z1515 u94 94),Z5756,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2495 49),Z7410,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3506⟩,⟨⟨Z1032,(R Z5050 u127 127),Z1032,Z1032⟩,⟨Z1656,(R Z6314 u94 94),Z1656,Z1656⟩,⟨(R u120 Z2660 120),Z7527,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4232,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1206,Z5373,Z1206,Z1206⟩,⟨Z2044,Z6676,Z2044,Z2044⟩,⟨(R u126 Z2984 126),(R Z7734 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u16 Z577 16),Z4516,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1413,(R Z5500 u86 86),Z1413,Z1413⟩,⟨(R u43 Z2252 43),Z6865,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z967,(R Z4944 u102 102),Z967,Z967⟩,⟨Z1579,(R Z5791 u102 102),Z1579,Z1579⟩,⟨(R u113 Z2519 113),Z7428,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3575⟩,⟨⟨Z1068,(R Z5212 u86 86),Z1068,Z1068⟩,⟨Z1742,Z6388,Z1742,Z1742⟩,⟨(R u113 Z2708 113),Z7570,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3883,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1150,Z5263,Z1150,Z1150⟩,⟨Z1843,Z6438,Z1843,Z1843⟩,⟨(R u120 Z2823 120),Z7605,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z346,(R Z4326 u86 86),Z346,Z346⟩,⟨(R Z1278 u26 26),(R Z5419 u86 86),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3077,(R Z7781 u94 94),Z3077,Z3077⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4580,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1446,Z5578,Z1446,Z1446⟩,⟨(R u109 Z2321 109),(R Z7138 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3353⟩,⟨⟨Z997,Z4995,Z997,Z997⟩,⟨Z1609,(R Z5996 u94 94),Z1609,Z1609⟩,⟨(R u113 Z2555 113),(R Z7460 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4081,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1168,Z5293,Z1168,Z1168⟩,⟨Z1884,Z6490,Z1884,Z1884⟩,⟨(R u120 Z2881 120),(R Z7643 u94 94),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z463,(R (R Z4366 u86 86) u127 127),Z463,Z463⟩,⟨(R u90 Z1347 90),(R Z5457 u86 86),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2213 43),Z6811,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3121 45),Z7798,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R Z4648 u102 102) u127 127),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1468,Z5712,Z1468,Z1468⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7253,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3471⟩,⟨⟨Z1019,Z5022,Z1019,Z1019⟩,⟨(R u16 Z1633 16),Z6182,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2626,Z7496,Z2626,Z2626⟩,Z3712⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4194 u86 86),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1191,Z5331,Z1191,Z1191⟩,⟨(R Z1969 u6 6),(R Z6592 u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2946,Z7669,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z545 107),Z4402,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1391,(R (R Z5480 u86 86) u127 127),Z1391,Z1391⟩,⟨(R u107 Z2239 107),(R Z6849 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3216⟩,⟨⟨(R Z907 u26 26),Z4928,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1521,(R Z5763 u102 102),Z1521,Z1521⟩,⟨(R u113 Z2506 113),Z7415,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3531⟩,⟨⟨Z1037,Z5197,Z1037,Z1037⟩,⟨(R (R Z1672 u80 80) u94 94),Z6332,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u120 Z2666 120),(R Z7534 u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3764⟩⟩,⟨⟨⟨Z300,(R Z4252 u127 127),Z300,Z300⟩,⟨(R (R Z1224 u8 8) u56 56),Z5377,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2049,Z6700,Z2049,Z2049⟩,⟨Z2999,(R Z7740 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z589,Z4532,Z589,Z589⟩,⟨Z1421,Z5522,Z1421,Z1421⟩,⟨(R u107 Z2272 107),Z6872,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z979,(R Z4952 u86 86),Z979,Z979⟩,⟨Z1583,Z5808,Z1583,Z1583⟩,⟨(R u49 Z2523 49),Z7433,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3585⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R Z5219 u86 86),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R (R Z1779 u66 66) u102 102),Z6404,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u113 Z2718 113),Z7574,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3919,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1155,Z5270,Z1155,Z1155⟩,⟨Z1850,Z6448,Z1850,Z1850⟩,⟨(R u120 Z2868 120),Z7612,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(R Z4334 u86 86),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R u90 Z1284 90),(R Z5426 u86 86),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6789,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3091,(R Z7786 u94 94),Z3091,Z3091⟩⟩,⟨⟨Z750,Z4596,Z750,Z750⟩,⟨(R u90 Z1450 90),Z5658,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2325 109),(R Z7143 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3388⟩,⟨⟨Z1001,Z5002,Z1001,Z1001⟩,⟨Z1619,Z6016,Z1619,Z1619⟩,⟨(R u49 Z2576 49),Z7470,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4086,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1177,(R Z5306 u127 127),Z1177,Z1177⟩,⟨Z1888,Z6540,Z1888,Z1888⟩,⟨(R u120 Z2885 120),Z7651,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u90 Z488 90),Z4378,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5464 u86 86),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2226 107),Z6815,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7819,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4672 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1477,(R Z5727 u102 102),Z1477,Z1477⟩,⟨Z2456,(R Z7264 u94 94),Z2456,Z2456⟩,Z3491⟩,⟨⟨Z1023,(R Z5028 u127 127),Z1023,Z1023⟩,⟨Z1638,Z6298,Z1638,Z1638⟩,⟨Z2648,Z7507,Z2648,Z2648⟩,Z3719⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4208,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1195,Z5353,Z1195,Z1195⟩,⟨Z2015,(R Z6599 u94 94),Z2015,Z2015⟩,⟨(R Z2970 u26 26),Z7681,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4418 u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1397,(R (R Z5485 u86 86) u102 102),Z1397,Z1397⟩,⟨(R u43 Z2243 43),(R Z6853 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3235⟩,⟨⟨Z936,Z4932,Z936,Z936⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z5771,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u113 Z2511 113),Z7419,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3547⟩,⟨⟨Z1042,Z5201,Z1042,Z1042⟩,⟨(R Z1676 u80 80),Z6348,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u120 Z2672 120),Z7539,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3793⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4280,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u120 Z1234 120),Z5383,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2060,Z6741,Z2060,Z2060⟩,⟨(R u107 Z3028 107),Z7759,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4552 u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1431,Z5537,Z1431,Z1431⟩,⟨(R u107 Z2276 107),Z7069,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3309⟩,⟨⟨Z984,(R (R Z4958 u86 86) u102 102),Z984,Z984⟩,⟨Z1587,(R (R Z5827 u102 102) u127 127),Z1587,Z1587⟩,⟨(R u49 Z2527 49),Z7447,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3601⟩,⟨⟨Z1097,Z5225,Z1097,Z1097⟩,⟨Z1784,(R Z6414 u94 94),Z1784,Z1784⟩,⟨(R u113 Z2726 113),Z7584,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4060,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1159,(R Z5276 u127 127),Z1159,Z1159⟩,⟨Z1859,Z6464,Z1859,Z1859⟩,⟨(R u120 Z2873 120),Z7618,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(R Z4342 u86 86),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1299,(R Z5444 u86 86),Z1299,Z1299⟩,⟨Z2177,(R Z6797 u94 94),Z2177,Z2177⟩,⟨Z3099,(R Z7790 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R Z774 u80 80),(R Z4618 u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u90 Z1454 90),Z5667,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2330 45),Z7158,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3432⟩,⟨⟨Z1005,Z5012,Z1005,Z1005⟩,⟨(R Z1623 u127 127),Z6118,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u113 Z2603 113),Z7479,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4096,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,(R Z5320 u86 86),Z1181,Z1181⟩,⟨(R u45 Z1898 45),Z6556,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2889 120),(R Z7655 u94 94),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4386,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1360,(R Z5468 u86 86),Z1360,Z1360⟩,⟨(R u107 Z2230 107),Z6825,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3186 126),Z7837,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4700,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1506,(R Z5751 u127 127),Z1506,Z1506⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7402 u94 94),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3498⟩,⟨⟨Z1028,Z5037,Z1028,Z1028⟩,⟨Z1643,Z6303,Z1643,Z1643⟩,⟨Z2652,Z7517,Z2652,Z2652⟩,Z3737⟩⟩,⟨⟨⟨Z175,Z4218,Z175,Z175⟩,⟨Z1199,(R Z5362 u127 127),Z1199,Z1199⟩,⟨Z2021,Z6628,Z2021,Z2021⟩,⟨(R u90 Z2976 90),(R Z7701 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z559,Z4488,Z559,Z559⟩,⟨Z1408,(R Z5491 u86 86),Z1408,Z1408⟩,⟨(R u43 Z2247 43),Z6857,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3270⟩,⟨⟨Z957,Z4940,Z957,Z957⟩,⟨Z1575,(R Z5778 u127 127),Z1575,Z1575⟩,⟨(R u113 Z2515 113),Z7424,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3555⟩,⟨⟨Z1063,(R Z5207 u127 127),Z1063,Z1063⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6364,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2681,Z7557,Z2681,Z2681⟩,Z3800⟩⟩,⟨⟨⟨(R u72 Z331 72),Z4294,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u72 Z1244 72),(R Z5390 u102 102),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u72 Z2082 72),(R Z6755 u94 94),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R Z3047 u127 127),(R Z7772 u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z618,(R Z4560 u102 102),Z618,Z618⟩,⟨(R Z1435 u26 26),Z5546,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2299 45),Z7077,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3320⟩,⟨⟨Z989,(R Z4963 u86 86),Z989,Z989⟩,⟨Z1591,(R Z5856 u127 127),Z1591,Z1591⟩,⟨(R u49 Z2531 49),Z7451,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩,⟨⟨Z1104,Z5247,Z1104,Z1104⟩,⟨(R u107 Z1815 107),Z6420,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z7597 u94 94),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1121 u6 6),Z5258,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1833,Z6432,Z1833,Z1833⟩,⟨(R u120 Z2817 120),(R Z7602 u94 94),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u72 Z336 72),(R Z4314 u86 86),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1267,Z5409,Z1267,Z1267⟩,⟨(R u72 Z2093 72),Z6780,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z3070,(R Z7778 u94 94),Z3070,Z3070⟩⟩,⟨⟨(R u109 Z657 109),Z4570,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u90 Z1442 90),(R Z5561 u102 102),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2312 45),Z7099,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3327⟩,⟨⟨Z994,Z4991,Z994,Z994⟩,⟨Z1603,Z5980,Z1603,Z1603⟩,⟨(R u113 Z2552 113),(R Z7456 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1164,(R Z5286 u102 102),Z1164,Z1164⟩,⟨Z1877,Z6480,Z1877,Z1877⟩,⟨(R u120 Z2878 120),Z7628,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4352 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1341 90),(R (R Z5453 u86 86) u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2204 u110 110),Z6808,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3104,(R Z7795 u94 94),Z3104,Z3104⟩⟩,⟨⟨(R u16 Z787 16),(R Z4632 u102 102),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1464,(R Z5701 u127 127),Z1464,Z1464⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7217,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3460⟩,⟨⟨Z1016,Z5018,Z1016,Z1016⟩,⟨(R u16 Z1628 16),Z6152,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2614 113),Z7489,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3696⟩⟩,⟨⟨⟨Z141,(R Z4118 u127 127),Z141,Z141⟩,⟨Z1188,Z5328,Z1188,Z1188⟩,⟨(R Z1965 u6 6),(R Z6584 u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2928 113),Z7663,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4396,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1383,(R Z5475 u86 86),Z1383,Z1383⟩,⟨(R u107 Z2236 107),Z6844,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R Z904 u26 26),(R Z4922 u86 86),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1516 u94 94),Z5758,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2496 49),Z7411,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3517⟩,⟨⟨Z1033,(R Z5193 u86 86),Z1033,Z1033⟩,⟨Z1658,(R Z6316 u94 94),Z1658,Z1658⟩,⟨(R u120 Z2661 120),Z7530,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3761⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4234,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1212,(R Z5374 u102 102),Z1212,Z1212⟩,⟨Z2046,Z6680,Z2046,Z2046⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7735 u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z579,Z4520,Z579,Z579⟩,⟨Z1418,(R (R Z5502 u86 86) u127 127),Z1418,Z1418⟩,⟨(R u107 Z2269 107),Z6869,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u126 Z3302 126)⟩,⟨⟨Z968,Z4946,Z968,Z968⟩,⟨Z1580,Z5797,Z1580,Z1580⟩,⟨(R u113 Z2520 113),Z7429,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3578⟩,⟨⟨Z1083,(R Z5213 u86 86),Z1083,Z1083⟩,⟨Z1748,Z6392,Z1748,Z1748⟩,⟨(R u113 Z2712 113),Z7571,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3884,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1151,(R Z5267 u127 127),Z1151,Z1151⟩,⟨Z1844,Z6440,Z1844,Z1844⟩,⟨Z2832,Z7606,Z2832,Z2832⟩⟩,⟨⟨(R Z352 u69 69),(R Z4328 u86 86),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1279 u26 26),(R Z5420 u86 86),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6786,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3078,(R Z7782 u94 94),Z3078,Z3078⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4586 u127 127),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1447,(R Z5580 u127 127),Z1447,Z1447⟩,⟨(R u109 Z2322 109),(R Z7140 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3357⟩,⟨⟨Z998,Z4997,Z998,Z998⟩,⟨Z1610,Z6006,Z1610,Z1610⟩,⟨(R u113 Z2556 113),Z7464,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4082,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1172,(R Z5297 u127 127),Z1172,Z1172⟩,⟨Z1885,Z6492,Z1885,Z1885⟩,⟨(R u120 Z2882 120),Z7644,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z474,(R (R Z4368 u86 86) u127 127),Z474,Z474⟩,⟨(R u90 Z1348 90),(R Z5459 u86 86),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2222 43),Z6812,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3124 45),Z7802,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z830,Z4652,Z830,Z830⟩,⟨Z1471,Z5714,Z1471,Z1471⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7257 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3473⟩,⟨⟨Z1020,Z5023,Z1020,Z1020⟩,⟨Z1634,Z6188,Z1634,Z1634⟩,⟨Z2628,Z7502,Z2628,Z2628⟩,Z3715⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4196 u86 86),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1192,Z5335,Z1192,Z1192⟩,⟨Z2002,(R Z6596 u94 94),Z2002,Z2002⟩,⟨Z2949,Z7672,Z2949,Z2949⟩⟩,⟨⟨(R u107 Z547 107),Z4404,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1393,(R (R Z5481 u86 86) u102 102),Z1393,Z1393⟩,⟨(R u107 Z2240 107),(R Z6850 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3220⟩,⟨⟨(R Z908 u26 26),(R Z4929 u102 102),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z5765 u102 102),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u113 Z2507 113),Z7416,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3543⟩,⟨⟨Z1038,Z5198,Z1038,Z1038⟩,⟨(R Z1673 u94 94),Z6334,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u120 Z2667 120),(R Z7535 u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3765⟩⟩,⟨⟨⟨Z315,(R Z4254 u86 86),Z315,Z315⟩,⟨(R (R Z1226 u8 8) u56 56),Z5379,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2050,Z6735,Z2050,Z2050⟩,⟨(R u43 Z3005 43),Z7744,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z605,Z4534,Z605,Z605⟩,⟨Z1422,Z5527,Z1422,Z1422⟩,⟨(R u107 Z2273 107),Z6873,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u126 Z3306 126)⟩,⟨⟨Z980,(R Z4954 u86 86),Z980,Z980⟩,⟨Z1584,(R Z5810 u127 127),Z1584,Z1584⟩,⟨(R u49 Z2524 49),Z7443,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (R Z5221 u86 86) u127 127),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R (R Z1780 u66 66) u102 102),Z6406,(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R u113 Z2719 113),Z7575,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3954,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1156,Z5271,Z1156,Z1156⟩,⟨Z1853,Z6456,Z1853,Z1853⟩,⟨(R u120 Z2869 120),Z7613,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u72 Z385 72),(R Z4336 u86 86),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u90 Z1286 90),(R Z5428 u86 86),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2155,Z6792,Z2155,Z2155⟩,⟨Z3092,(R Z7787 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z767,Z4602,Z767,Z767⟩,⟨(R u90 Z1451 90),(R Z5662 u127 127),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2326 109),(R Z7144 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3390⟩,⟨⟨Z1002,Z5005,Z1002,Z1002⟩,⟨(R Z1620 u127 127),Z6028,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u49 Z2579 49),Z7474,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4088,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1178,(R Z5317 u86 86),Z1178,Z1178⟩,⟨Z1889,Z6545,Z1889,Z1889⟩,⟨(R u120 Z2886 120),(R Z7652 u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z489,Z4380,Z489,Z489⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5465 u86 86) u102 102),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2227 107),(R Z6820 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7822,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4674,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1483,Z5738,Z1483,Z1483⟩,⟨(R Z2482 u110 110),Z7398,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3493⟩,⟨⟨Z1024,(R Z5030 u102 102),Z1024,Z1024⟩,⟨(R u16 Z1639 16),Z6300,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2649 u56 56),Z7508,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3722⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4212,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1196,Z5354,Z1196,Z1196⟩,⟨Z2017,(R Z6600 u94 94),Z2017,Z2017⟩,⟨(R (R Z2971 u26 26) u62 62),Z7683,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4420 u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1403,(R (R (R Z5487 u86 86) u102 102) u127 127),Z1403,Z1403⟩,⟨(R u43 Z2244 43),(R Z6854 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3236⟩,⟨⟨Z941,Z4934,Z941,Z941⟩,⟨Z1572,(R Z5773 u127 127),Z1572,Z1572⟩,⟨(R u113 Z2512 113),Z7420,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3550⟩,⟨⟨Z1044,Z5202,Z1044,Z1044⟩,⟨(R (R Z1677 u80 80) u94 94),Z6350,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u120 Z2673 120),Z7540,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3794⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4284 u102 102),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u72 Z1235 72),Z5385,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z2072 u8 8) u56 56),Z6742,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R u107 Z3033 107),(R Z7769 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z615,Z4554,Z615,Z615⟩,⟨Z1432,(R Z5541 u127 127),Z1432,Z1432⟩,⟨(R u107 Z2277 107),Z7070,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u120 Z3310 120)⟩,⟨⟨Z985,(R Z4959 u86 86),Z985,Z985⟩,⟨Z1588,(R Z5829 u102 102),Z1588,Z1588⟩,⟨(R u49 Z2528 49),Z7448,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3602⟩,⟨⟨Z1099,Z5228,Z1099,Z1099⟩,⟨(R u43 Z1789 43),(R Z6416 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2734,(R Z7588 u94 94),Z2734,Z2734⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4062 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1160,Z5278,Z1160,Z1160⟩,⟨Z1863,Z6468,Z1863,Z1863⟩,⟨(R u120 Z2874 120),Z7619,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(R Z4344 u86 86),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1306,(R (R Z5446 u86 86) u102 102),Z1306,Z1306⟩,⟨Z2178,Z6800,Z2178,Z2178⟩,⟨Z3100,(R Z7791 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R Z775 u80 80),(R Z4620 u127 127),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u90 Z1455 90),(R Z5671 u127 127),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2331 45),Z7164,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3433⟩,⟨⟨Z1006,(R Z5013 u102 102),Z1006,Z1006⟩,⟨(R Z1624 u127 127),Z6120,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u113 Z2604 113),Z7480,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1182,(R Z5321 u86 86),Z1182,Z1182⟩,⟨(R (R Z1939 u69 69) u102 102),Z6568,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨(R u120 Z2890 120),(R Z7656 u94 94),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u78 Z498 78),Z4388,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1361,(R Z5470 u86 86),Z1361,Z1361⟩,⟨(R u107 Z2232 107),Z6828,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4706 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1507,(R Z5753 u102 102),Z1507,Z1507⟩,⟨(R Z2486 u80 80),Z7405,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3500⟩,⟨⟨Z1029,Z5042,Z1029,Z1029⟩,⟨(R u16 Z1644 16),Z6304,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2653 u56 56),(R Z7522 u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3756⟩⟩,⟨⟨⟨Z176,Z4220,Z176,Z176⟩,⟨Z1201,Z5363,Z1201,Z1201⟩,⟨Z2022,Z6648,Z2022,Z2022⟩,⟨(R u126 Z2978 126),(R Z7704 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z565,Z4494,Z565,Z565⟩,⟨Z1409,(R (R Z5493 u86 86) u127 127),Z1409,Z1409⟩,⟨(R u43 Z2248 43),Z6858,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3271⟩,⟨⟨Z958,Z4941,Z958,Z958⟩,⟨Z1576,Z5780,Z1576,Z1576⟩,⟨(R u113 Z2516 113),(R Z7425 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3557⟩,⟨⟨Z1064,(R Z5208 u86 86),Z1064,Z1064⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6368 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2682 49),Z7560,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4296,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u120 Z1245 120),(R Z5392 u102 102),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u120 Z2083 120),Z6756,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z3052,(R Z7774 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u45 Z634 45),Z4562,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1436 u26 26),Z5548,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u45 Z2300 45),Z7078,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3322⟩,⟨⟨Z990,(R (R Z4965 u86 86) u127 127),Z990,Z990⟩,⟨Z1592,(R Z5861 u127 127),Z1592,Z1592⟩,⟨(R u49 Z2532 49),Z7452,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3619⟩,⟨⟨Z1106,Z5248,Z1106,Z1106⟩,⟨(R u107 Z1818 107),Z6422,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2787,(R Z7598 u94 94),Z2787,Z2787⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1148,Z5259,Z1148,Z1148⟩,⟨Z1837,Z6434,Z1837,Z1837⟩,⟨(R u120 Z2819 120),(R Z7603 u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z343,(R Z4322 u86 86),Z343,Z343⟩,⟨(R Z1275 u26 26),(R Z5411 u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u120 (R u72 Z2094 72) 120),Z6781,(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨Z3075,(R Z7779 u94 94),Z3075,Z3075⟩⟩,⟨⟨(R u109 Z660 109),Z4572,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u90 Z1443 90),Z5567,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2319 109),Z7103,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3339⟩,⟨⟨Z995,Z4992,Z995,Z995⟩,⟨Z1604,Z5984,Z1604,Z1604⟩,⟨(R u113 Z2553 113),(R Z7457 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4076,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1166,(R Z5287 u102 102),Z1166,Z1166⟩,⟨Z1879,Z6484,Z1879,Z1879⟩,⟨(R u120 Z2879 120),Z7629,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z455,(R Z4358 u86 86),Z455,Z455⟩,⟨(R u90 Z1342 90),(R Z5454 u86 86),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2206 u110 110),(R Z6809 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3105,(R Z7796 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z796 16),(R Z4640 u102 102),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1466,Z5708,Z1466,Z1466⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7229 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3463⟩,⟨⟨Z1017,(R Z5020 u127 127),Z1017,Z1017⟩,⟨Z1630,Z6156,Z1630,Z1630⟩,⟨(R u113 Z2616 113),(R Z7492 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3707⟩⟩,⟨⟨⟨Z161,(R Z4120 u127 127),Z161,Z161⟩,⟨Z1189,Z5329,Z1189,Z1189⟩,⟨(R Z1966 u6 6),(R Z6586 u94 94),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2934 113),Z7667,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4398,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1385,(R Z5476 u86 86),Z1385,Z1385⟩,⟨(R u107 Z2237 107),Z6847,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R Z905 u26 26),Z4926,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1517 u94 94),(R Z5760 u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2499 49),Z7413,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3519⟩,⟨⟨Z1035,Z5194,Z1035,Z1035⟩,⟨Z1660,Z6320,Z1660,Z1660⟩,⟨Z2663,(R Z7532 u94 94),Z2663,Z2663⟩,Z3762⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4236,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1222 u8 8),Z5375,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2047,Z6688,Z2047,Z2047⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z7736 u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4524 u102 102),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1419,(R (R Z5507 u86 86) u127 127),Z1419,Z1419⟩,⟨(R u107 Z2270 107),Z6870,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 Z3303 126)⟩,⟨⟨Z969,Z4947,Z969,Z969⟩,⟨Z1581,Z5799,Z1581,Z1581⟩,⟨(R u113 Z2521 113),Z7430,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3581⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R Z5216 u86 86),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1754,Z6400,Z1754,Z1754⟩,⟨(R u113 Z2713 113),Z7572,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1152,Z5268,Z1152,Z1152⟩,⟨Z1847,Z6442,Z1847,Z1847⟩,⟨(R Z2839 u127 127),Z7608,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(R Z4330 u86 86),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u90 Z1281 90),(R Z5421 u86 86),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6787,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3083,(R Z7783 u94 94),Z3083,Z3083⟩⟩,⟨⟨Z724,(R Z4588 u127 127),Z724,Z724⟩,⟨Z1448,(R Z5585 u127 127),Z1448,Z1448⟩,⟨(R u109 Z2323 109),(R Z7141 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3359⟩,⟨⟨Z999,Z4999,Z999,Z999⟩,⟨Z1612,Z6008,Z1612,Z1612⟩,⟨(R u113 Z2557 113),Z7468,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4083,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1175,Z5298,Z1175,Z1175⟩,⟨Z1886,(R Z6500 u94 94),Z1886,Z1886⟩,⟨(R u120 Z2883 120),Z7647,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4374,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1349 90),(R Z5461 u86 86),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2223 43),Z6813,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3125 45),Z7803,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4656,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1472,(R Z5716 u127 127),Z1472,Z1472⟩,⟨Z2435,(R Z7258 u94 94),Z2435,Z2435⟩,Z3488⟩,⟨⟨Z1021,Z5024,Z1021,Z1021⟩,⟨Z1636,(R Z6200 u94 94),Z1636,Z1636⟩,⟨Z2637,(R Z7503 u94 94),Z2637,Z2637⟩,Z3716⟩⟩,⟨⟨⟨Z165,Z4200,Z165,Z165⟩,⟨Z1193,(R Z5339 u127 127),Z1193,Z1193⟩,⟨Z2003,(R Z6597 u94 94),Z2003,Z2003⟩,⟨Z2960,Z7674,Z2960,Z2960⟩⟩,⟨⟨(R u107 Z548 107),Z4410,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1394,(R (R Z5482 u86 86) u102 102),Z1394,Z1394⟩,⟨(R u107 Z2241 107),(R Z6851 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3232⟩,⟨⟨(R u90 Z924 90),Z4930,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R Z5767 u102 102) u127 127),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u113 Z2509 113),Z7417,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3545⟩,⟨⟨Z1040,Z5199,Z1040,Z1040⟩,⟨(R (R Z1674 u80 80) u94 94),Z6336,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2669,(R Z7536 u94 94),Z2669,Z2669⟩,Z3771⟩⟩,⟨⟨⟨Z318,(R Z4256 u86 86),Z318,Z318⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5381 u127 127),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2051,(R Z6739 u94 94),Z2051,Z2051⟩,⟨(R u43 Z3009 43),Z7748,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z612 u80 80),Z4536,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1423,(R Z5531 u127 127),Z1423,Z1423⟩,⟨(R u107 Z2274 107),Z6874,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u120 Z3307 120)⟩,⟨⟨Z981,(R Z4955 u86 86),Z981,Z981⟩,⟨Z1585,(R Z5823 u102 102),Z1585,Z1585⟩,⟨(R u49 Z2525 49),(R Z7444 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3598⟩,⟨⟨(R Z1094 u69 69),Z5223,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R Z1781 u66 66),Z6410,(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u113 Z2720 113),Z7576,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1157,Z5272,Z1157,Z1157⟩,⟨Z1856,(R Z6458 u94 94),Z1856,Z1856⟩,⟨(R u120 Z2870 120),Z7614,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4338 u86 86) u102 102),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u90 Z1287 90),(R (R Z5430 u86 86) u127 127),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2175,Z6793,Z2175,Z2175⟩,⟨Z3093,(R Z7788 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R Z772 u80 80),Z4604,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u90 Z1452 90),(R Z5664 u102 102),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2327 109),Z7152,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3412⟩,⟨⟨Z1003,Z5006,Z1003,Z1003⟩,⟨(R Z1621 u127 127),Z6112,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2588 49),Z7475,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4092 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1179,(R Z5318 u86 86),Z1179,Z1179⟩,⟨Z1890,Z6552,Z1890,Z1890⟩,⟨(R u120 Z2887 120),(R Z7653 u94 94),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4382,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5466 u86 86),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2228 107),Z6823,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3150 109),Z7823,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4676,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1490,Z5744,Z1490,Z1490⟩,⟨(R (R Z2483 u80 80) u110 110),Z7399,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3495⟩,⟨⟨Z1025,(R Z5031 u102 102),Z1025,Z1025⟩,⟨(R u16 Z1641 16),Z6301,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2650 u56 56),Z7511,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4214,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1197,Z5358,Z1197,Z1197⟩,⟨Z2018,Z6616,Z2018,Z2018⟩,⟨(R (R Z2972 u26 26) u62 62),Z7684,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4472,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1404,(R Z5488 u86 86),Z1404,Z1404⟩,⟨(R u43 Z2245 43),(R Z6855 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3237⟩,⟨⟨Z944,(R Z4936 u127 127),Z944,Z944⟩,⟨Z1573,Z5774,Z1573,Z1573⟩,⟨(R u113 Z2513 113),Z7422,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3551⟩,⟨⟨Z1050,Z5203,Z1050,Z1050⟩,⟨Z1678,Z6352,Z1678,Z1678⟩,⟨Z2674,Z7552,Z2674,Z2674⟩,Z3795⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4286,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u120 Z1236 120),Z5387,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z2074 u8 8) u56 56),Z6745,(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨(R u107 Z3035 107),(R Z7770 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z616 u80 80),Z4556,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1433,(R Z5543 u102 102),Z1433,Z1433⟩,⟨(R u107 Z2278 107),Z7072,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3317⟩,⟨⟨Z986,(R Z4960 u86 86),Z986,Z986⟩,⟨Z1589,(R (R Z5831 u102 102) u127 127),Z1589,Z1589⟩,⟨(R u49 Z2529 49),Z7449,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩,⟨⟨Z1100,Z5230,Z1100,Z1100⟩,⟨(R u43 Z1792 43),Z6417,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2756 u56 56) u62 62),Z7589,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4064 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1161,Z5280,Z1161,Z1161⟩,⟨Z1864,Z6472,Z1864,Z1864⟩,⟨(R u120 Z2875 120),Z7620,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(R Z4346 u86 86),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R u90 Z1335 90),(R Z5447 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2201,Z6801,Z2201,Z2201⟩,⟨Z3101,(R Z7792 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z776,(R Z4624 u102 102),Z776,Z776⟩,⟨Z1457,Z5675,Z1457,Z1457⟩,⟨(R u45 Z2334 45),Z7189,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3434⟩,⟨⟨Z1007,Z5014,Z1007,Z1007⟩,⟨Z1625,Z6124,Z1625,Z1625⟩,⟨(R u113 Z2605 113),Z7482,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4102,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1185,(R Z5322 u86 86),Z1185,Z1185⟩,⟨Z1944,(R Z6572 u94 94),Z1944,Z1944⟩,⟨(R u120 Z2891 120),(R Z7657 u94 94),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4390 u102 102),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1362,(R (R Z5472 u86 86) u127 127),Z1362,Z1362⟩,⟨(R u107 Z2233 107),Z6833,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3195 126)⟩,⟨⟨Z883,(R Z4708 u127 127),Z883,Z883⟩,⟨(R Z1513 u94 94),Z5754,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2490 49),Z7406,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3501⟩,⟨⟨Z1030,(R Z5046 u127 127),Z1030,Z1030⟩,⟨(R u16 Z1645 16),Z6310,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R Z2654 u56 56),Z7525,(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3758⟩⟩,⟨⟨⟨Z177,(R Z4224 u102 102),Z177,Z177⟩,⟨Z1202,Z5368,Z1202,Z1202⟩,⟨Z2038,Z6660,Z2038,Z2038⟩,⟨(R u126 (R u90 Z2979 90) 126),Z7708,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u16 Z570 16),Z4496,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1410,(R Z5494 u86 86),Z1410,Z1410⟩,⟨(R u43 Z2249 43),Z6860,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3274⟩,⟨⟨Z959,Z4942,Z959,Z959⟩,⟨Z1577,(R Z5782 u127 127),Z1577,Z1577⟩,⟨(R u113 Z2517 113),Z7426,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3559⟩,⟨⟨Z1065,(R Z5210 u86 86),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6372,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2688 49),Z7568,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u72 Z333 72),Z4302,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u120 (R u72 Z1246 72) 120),Z5398,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R u72 Z2084 72),Z6758,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z3057,(R Z7775 u94 94),Z3057,Z3057⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4564,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1439 u26 26),(R Z5550 u127 127),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2303 45),(R Z7086 u94 94),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3324⟩,⟨⟨Z991,Z4969,Z991,Z991⟩,⟨Z1599,Z5972,Z1599,Z1599⟩,⟨(R u113 Z2549 113),(R Z7453 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3620⟩,⟨⟨Z1108,Z5249,Z1108,Z1108⟩,⟨(R u107 Z1819 107),Z6426,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2806,(R Z7599 u94 94),Z2806,Z2806⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3882,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1149,Z5261,Z1149,Z1149⟩,⟨Z1841,Z6436,Z1841,Z1841⟩,⟨(R u120 Z2820 120),(R Z7604 u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z345,(R Z4324 u86 86),Z345,Z345⟩,⟨(R Z1276 u26 26),(R Z5416 u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u120 (R u72 Z2095 72) 120),Z6783,(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨Z3076,(R Z7780 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u109 Z663 109),Z4578,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1444,Z5572,Z1444,Z1444⟩,⟨(R u109 Z2320 109),(R Z7109 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3351⟩,⟨⟨Z996,Z4993,Z996,Z996⟩,⟨Z1606,Z5992,Z1606,Z1606⟩,⟨(R u113 Z2554 113),(R Z7458 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3641⟩⟩,⟨⟨⟨Z88,Z4080,Z88,Z88⟩,⟨Z1167,(R (R Z5291 u102 102) u127 127),Z1167,Z1167⟩,⟨Z1883,Z6488,Z1883,Z1883⟩,⟨(R u120 Z2880 120),(R Z7634 u94 94),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z459,(R Z4360 u86 86),Z459,Z459⟩,⟨(R u90 Z1343 90),(R (R Z5456 u86 86) u102 102),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2212 43),Z6810,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3119 45),Z7797,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (R Z4646 u102 102) u127 127),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1467,(R Z5709 u102 102),Z1467,Z1467⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7248 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3465⟩,⟨⟨Z1018,(R Z5021 u102 102),Z1018,Z1018⟩,⟨(R u16 Z1631 16),Z6160,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2617 113),Z7495,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4190,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1190,Z5330,Z1190,Z1190⟩,⟨(R Z1967 u6 6),(R Z6588 u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2942,Z7668,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z542 107),Z4400,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1388,(R Z5478 u86 86),Z1388,Z1388⟩,⟨(R u107 Z2238 107),(R Z6848 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z906,Z4927,Z906,Z906⟩,⟨Z1518,(R Z5762 u102 102),Z1518,Z1518⟩,⟨(R u49 Z2505 49),(R Z7414 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3521⟩,⟨⟨Z1036,Z5196,Z1036,Z1036⟩,⟨Z1669,Z6328,Z1669,Z1669⟩,⟨(R u120 Z2665 120),(R Z7533 u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4244,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1223 u56 56),Z5376,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2048,Z6692,Z2048,Z2048⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7737 u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u16 Z583 16),Z4528,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1420,Z5521,Z1420,Z1420⟩,⟨(R u107 Z2271 107),Z6871,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z970,Z4949,Z970,Z970⟩,⟨Z1582,Z5802,Z1582,Z1582⟩,⟨Z2522,Z7431,Z2522,Z2522⟩,Z3582⟩,⟨⟨(R Z1090 u86 86),(R Z5217 u86 86),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1755,Z6402,Z1755,Z1755⟩,⟨(R u113 Z2714 113),Z7573,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1154,(R Z5269 u102 102),Z1154,Z1154⟩,⟨Z1849,Z6446,Z1849,Z1849⟩,⟨(R u120 Z2867 120),Z7611,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),(R Z4332 u86 86),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨(R u90 Z1283 90),(R (R Z5423 u86 86) u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6788,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3089,(R Z7784 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u16 Z732 16),(R Z4592 u102 102),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1449,Z5653,Z1449,Z1449⟩,⟨(R u109 Z2324 109),(R Z7142 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3382⟩,⟨⟨Z1000,(R Z5001 u127 127),Z1000,Z1000⟩,⟨Z1615,Z6012,Z1615,Z1615⟩,⟨(R u113 Z2558 113),Z7469,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4084,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1176,Z5304,Z1176,Z1176⟩,⟨Z1887,(R Z6536 u94 94),Z1887,Z1887⟩,⟨(R u120 Z2884 120),Z7648,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u78 Z486 78),Z4376,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1353 90),(R (R Z5463 u86 86) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2225 43),Z6814,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7811,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4664,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1473,Z5720,Z1473,Z1473⟩,⟨(R u16 Z2455 16),(R Z7261 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3489⟩,⟨⟨Z1022,Z5026,Z1022,Z1022⟩,⟨(R u16 Z1637 16),Z6296,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2643,Z7506,Z2643,Z2643⟩,Z3718⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4206,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1194,Z5352,Z1194,Z1194⟩,⟨Z2006,(R Z6598 u94 94),Z2006,Z2006⟩,⟨(R (R Z2968 u26 26) u62 62),Z7678,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u107 Z551 107),Z4412,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1395,(R (R Z5483 u86 86) u102 102),Z1395,Z1395⟩,⟨Z2242,(R Z6852 u94 94),Z2242,Z2242⟩,Z3234⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z4931,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z5769,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u113 Z2510 113),Z7418,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3546⟩,⟨⟨Z1041,(R Z5200 u102 102),Z1041,Z1041⟩,⟨(R (R Z1675 u80 80) u94 94),Z6340,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u120 Z2671 120),(R Z7538 u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3773⟩⟩,⟨⟨⟨Z320,Z4258,Z320,Z320⟩,⟨(R u72 Z1233 72),(R Z5382 u102 102),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2054,Z6740,Z2054,Z2054⟩,⟨(R u43 Z3018 43),Z7753,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z613 u80 80),Z4544,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1430,Z5532,Z1430,Z1430⟩,⟨(R u107 Z2275 107),Z6877,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u120 Z3308 120)⟩,⟨⟨Z983,(R Z4956 u86 86),Z983,Z983⟩,⟨Z1586,(R Z5825 u102 102),Z1586,Z1586⟩,⟨(R u49 Z2526 49),Z7446,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3599⟩,⟨⟨Z1096,Z5224,Z1096,Z1096⟩,⟨(R (R Z1782 u66 66) u102 102),Z6412,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u113 Z2725 113),Z7577,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1158,Z5274,Z1158,Z1158⟩,⟨Z1858,(R Z6460 u94 94),Z1858,Z1858⟩,⟨(R u120 Z2871 120),Z7617,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4340 u86 86) u102 102),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1293,(R Z5443 u86 86),Z1293,Z1293⟩,⟨Z2176,Z6794,Z2176,Z2176⟩,⟨Z3096,(R Z7789 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R Z773 u80 80),Z4612,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u90 Z1453 90),Z5666,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R (R u109 Z2328 109) u110 110),Z7155,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3418⟩,⟨⟨Z1004,Z5007,Z1004,Z1004⟩,⟨(R Z1622 u127 127),Z6116,(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u113 Z2602 113),Z7476,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4094,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1180,(R (R Z5319 u86 86) u102 102),Z1180,Z1180⟩,⟨(R u45 Z1892 45),Z6554,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2888 120),(R Z7654 u94 94),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u78 Z492 78),Z4384,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5467 u86 86),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2229 107),Z6824,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3151 109),Z7833,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4698,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1503,(R Z5746 u127 127),Z1503,Z1503⟩,⟨(R (R Z2484 u80 80) u110 110),Z7401,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3496⟩,⟨⟨Z1026,Z5036,Z1026,Z1026⟩,⟨(R u16 Z1642 16),Z6302,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2651 u56 56),Z7516,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4216,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1198,Z5360,Z1198,Z1198⟩,⟨Z2020,Z6620,Z2020,Z2020⟩,⟨(R u126 Z2973 126),Z7691,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4476,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1407,(R Z5489 u86 86),Z1407,Z1407⟩,⟨(R u43 Z2246 43),Z6856,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3264⟩,⟨⟨Z945,(R Z4937 u86 86),Z945,Z945⟩,⟨Z1574,Z5776,Z1574,Z1574⟩,⟨(R u113 Z2514 113),Z7423,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3553⟩,⟨⟨Z1057,Z5205,Z1057,Z1057⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6356,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2678,Z7555,Z2678,Z2678⟩,Z3799⟩⟩,⟨⟨⟨(R Z325 u8 8),Z4292,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u120 (R u72 Z1237 72) 120),(R Z5389 u127 127),(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R u120 Z2081 120),Z6751,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u107 Z3041 107),(R Z7771 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4558 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1434 u26 26),Z5544,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2294,(R Z7073 u94 94),Z2294,Z2294⟩,Z3318⟩,⟨⟨Z988,(R Z4961 u86 86),Z988,Z988⟩,⟨Z1590,Z5854,Z1590,Z1590⟩,⟨(R u49 Z2530 49),Z7450,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩,⟨⟨Z1102,(R Z5234 u127 127),Z1102,Z1102⟩,⟨Z1807,Z6418,Z1807,Z1807⟩,⟨(R u126 (R u120 Z2762 120) 126),Z7593,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4066,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1162,Z5282,Z1162,Z1162⟩,⟨Z1866,Z6476,Z1866,Z1866⟩,⟨(R u120 Z2876 120),Z7623,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R Z4348 u86 86),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u90 Z1336 90),(R Z5449 u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2202 u110 110),Z6802,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3102,(R Z7793 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u16 Z783 16),(R Z4626 u102 102),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1458,(R Z5682 u102 102),Z1458,Z1458⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7190,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3437⟩,⟨⟨Z1008,Z5015,Z1008,Z1008⟩,⟨Z1626,(R Z6136 u94 94),Z1626,Z1626⟩,⟨(R u113 Z2612 113),Z7483,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1186,(R Z5324 u86 86),Z1186,Z1186⟩,⟨Z1955,(R Z6576 u94 94),Z1955,Z1955⟩,⟨(R u120 Z2892 120),(R Z7658 u94 94),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z512,(R Z4392 u102 102),Z512,Z512⟩,⟨Z1365,(R (R Z5473 u86 86) u102 102),Z1365,Z1365⟩,⟨(R u107 Z2234 107),(R Z6839 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨Z895,(R Z4728 u127 127),Z895,Z895⟩,⟨(R Z1514 u94 94),Z5755,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2491 49),Z7407,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3505⟩,⟨⟨Z1031,Z5048,Z1031,Z1031⟩,⟨Z1647,Z6312,Z1647,Z1647⟩,⟨(R u120 Z2659 120),Z7526,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4228,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1203,(R Z5372 u127 127),Z1203,Z1203⟩,⟨Z2043,Z6670,Z2043,Z2043⟩,⟨(R u126 Z2983 126),(R Z7733 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u16 Z576 16),Z4504,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1411,(R (R Z5498 u86 86) u127 127),Z1411,Z1411⟩,⟨(R u43 Z2250 43),Z6863,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3283⟩,⟨⟨Z960,Z4943,Z960,Z960⟩,⟨Z1578,(R Z5787 u127 127),Z1578,Z1578⟩,⟨(R u113 Z2518 113),Z7427,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3572⟩,⟨⟨Z1067,(R Z5211 u86 86),Z1067,Z1067⟩,⟨Z1731,Z6384,Z1731,Z1731⟩,⟨(R u49 Z2694 49),(R Z7569 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3820⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4304,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u120 (R u72 Z1247 72) 120),(R Z5402 u127 127),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R u120 (R u72 Z2085 72) 120),Z6760,(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨Z3063,(R Z7776 u94 94),Z3063,Z3063⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4566,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1440 90),Z5552,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2306 45),Z7095,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3325⟩,⟨⟨Z992,Z4972,Z992,Z992⟩,⟨Z1600,Z5976,Z1600,Z1600⟩,⟨(R u113 Z2550 113),(R Z7454 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3632⟩,⟨⟨Z1110,Z5251,Z1110,Z1110⟩,⟨(R u107 Z1827 107),Z6428,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2807,(R Z7600 u94 94),Z2807,Z2807⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25558 ok25558)
