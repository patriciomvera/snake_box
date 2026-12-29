import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s31687 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 220481) (lf 3589) (lf 3589)) (node (lf 15414813339792) (lf 24469072926) (lf 15414813339792) (lf 15414813339792)) (node (lf 50690208) (lf 12940772145160) (lf 50690208) (lf 50690208)) (node (lf 30722597) (lf 8597929972496434) (lf 30722597) (lf 30722597))) (node (node (lf 22720877189) (lf 13426105548816) (lf 22720877189) (lf 22720877189)) (node (lf 87595) (lf 34138553396) (lf 87595) (lf 87595)) (node (lf 62232205) (lf 14312462639116) (lf 62232205) (lf 62232205)) (lf 48883877932)) (node (node (lf 10876100105) (lf 17484863044704) (lf 10876100105) (lf 10876100105)) (node (lf 20899323729936) (lf 15343269451784) (lf 20899323729936) (lf 20899323729936)) (node (lf 6128983214411523092) (lf 12939142133780) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33354359)) (node (node (lf 48049811) (lf 24199063576) (lf 48049811) (lf 48049811)) (node (lf 33065618582) (lf 29975142442) (lf 33065618582) (lf 33065618582)) (node (lf 114397) (lf 6909078220601380) (lf 114397) (lf 114397)) (lf 220433))) (node (node (node (lf 99979) (lf 214357) (lf 99979) (lf 99979)) (node (lf 5263726381306497570) (lf 33327476766) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 60131973) (lf 35683336) (lf 60131973) (lf 60131973)) (node (lf 29150759) (lf 8317830725410876) (lf 29150759) (lf 29150759))) (node (node (lf 19667467) (lf 13424498599966) (lf 19667467) (lf 19667467)) (node (lf 14642600491) (lf 33333768246) (lf 14642600491) (lf 14642600491)) (node (lf 10892383815) (lf 8601223407130636) (lf 10892383815) (lf 10892383815)) (lf 122603)) (node (node (lf 28093784717) (lf 17061789054992) (lf 28093784717) (lf 28093784717)) (node (lf 32664022707) (lf 29967278092) (lf 32664022707) (lf 32664022707)) (node (lf 60951) (lf 12941583743014) (lf 60951) (lf 60951)) (lf 31779417)) (node (node (lf 29167530633) (lf 33325903896) (lf 29167530633) (lf 29167530633)) (node (lf 17205151229082) (lf 58549298) (lf 17205151229082) (lf 17205151229082)) (node (lf 25475669) (lf 31182082086) (lf 25475669) (lf 25475669)) (lf 218399))) (node (node (node (lf 39131781) (lf 220075) (lf 39131781) (lf 39131781)) (node (lf 85543) (lf 7472853348814888) (lf 85543) (lf 85543)) (node (lf 9816541705) (lf 10189285632012) (lf 9816541705) (lf 9816541705)) (lf 61197993)) (node (node (lf 6047408653) (lf 47269428) (lf 6047408653) (lf 6047408653)) (node (lf 14645746189) (lf 7895069038252096) (lf 14645746189) (lf 14645746189)) (node (lf 8389164252630158) (lf 42018836) (lf 8389164252630158) (lf 8389164252630158)) (lf 32005804240)) (node (node (lf 11416119827) (lf 7894100523119632) (lf 11416119827) (lf 11416119827)) (node (lf 15719492133) (lf 14522128550932) (lf 15719492133) (lf 15719492133)) (node (lf 8670640303869078) (lf 14318926078012) (lf 8670640303869078) (lf 8670640303869078)) (lf 66975419)) (node (node (lf 49100427) (lf 47212572) (lf 49100427) (lf 49100427)) (node (lf 11122461266434076) (lf 28369255484) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 30255981217) (lf 32793749546) (lf 30255981217) (lf 30255981217)) (lf 207147))) (node (node (node (lf 43855495) (lf 203659) (lf 43855495) (lf 43855495)) (node (lf 6587436553) (lf 28499290156) (lf 6587436553) (lf 6587436553)) (node (lf 8177095005538440) (lf 8174063136557068) (lf 8177095005538440) (lf 8177095005538440)) (lf 28628523)) (node (node (lf 21378702987) (lf 50415168) (lf 21378702987) (lf 21378702987)) (node (lf 44912271) (lf 33338486856) (lf 44912271) (lf 44912271)) (node (lf 54891153) (lf 6626364143719444) (lf 54891153) (lf 54891153)) (lf 13096848487663668)) (node (node (lf 14592728181394) (lf 34129116176) (lf 14592728181394) (lf 14592728181394)) (node (lf 16792832795812) (lf 29982015556) (lf 16792832795812) (lf 16792832795812)) (node (lf 59093705) (lf 13491046998052) (lf 59093705) (lf 59093705)) (lf 31769153)) (node (node (lf 7821947101064334) (lf 52465692) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 17062196791) (lf 16799286225004) (lf 17062196791) (lf 17062196791)) (node (lf 120551) (lf 13494268229680) (lf 120551) (lf 120551)) (lf 214327)))) (node (node (node (node (lf 4650039322884967428) (lf 206149) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 15418974875792) (lf 25005945886) (lf 15418974875792) (lf 15418974875792)) (node (lf 104131) (lf 22047377416) (lf 104131) (lf 104131)) (node (lf 61196997) (lf 31187849276) (lf 61196997) (lf 61196997))) (node (node (lf 22722978441) (lf 51191824) (lf 22722978441) (lf 22722978441)) (node (lf 49109675) (lf 25012237366) (lf 49109675) (lf 49109675)) (node (lf 58040973) (lf 23927481356) (lf 58040973) (lf 58040973)) (lf 121573)) (node (node (lf 10884489741) (lf 65111672) (lf 10884489741) (lf 10884489741)) (node (lf 7933291059) (lf 58527752) (lf 7933291059) (lf 7933291059)) (node (lf 32939281045) (lf 8316450967156756) (lf 32939281045) (lf 32939281045)) (lf 65400563)) (node (node (lf 6414433838244998) (lf 7894101596861464) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8471209515) (lf 15350794586154) (lf 8471209515) (lf 8471209515)) (node (lf 113307) (lf 8386821859342372) (lf 113307) (lf 113307)) (lf 217369))) (node (node (node (lf 9703941) (lf 214359) (lf 9703941) (lf 9703941)) (node (lf 23264053893) (lf 7893828866436136) (lf 23264053893) (lf 23264053893)) (node (lf 19172871) (lf 12937531521032) (lf 19172871) (lf 19172871)) (lf 61198023)) (node (node (lf 37558923) (lf 13770109259806) (lf 37558923) (lf 37558923)) (node (lf 8199099917) (lf 25818595386) (lf 8199099917) (lf 8199099917)) (node (lf 14918915655) (lf 6626363338413070) (lf 14918915655) (lf 14918915655)) (lf 66969295)) (node (node (lf 14315164081292) (lf 7892176377756688) (lf 14315164081292) (lf 14315164081292)) (node (lf 8527424343074466) (lf 15349712975884) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 111303) (lf 25274906672) (lf 111303) (lf 111303)) (lf 17144231350488)) (node (node (lf 14863981684872) (lf 12804386476060) (lf 14863981684872) (lf 14863981684872)) (node (lf 96829) (lf 42558) (lf 96829) (lf 96829)) (node (lf 115421) (lf 8316453383075878) (lf 115421) (lf 115421)) (lf 202021))) (node (node (node (lf 51718789) (lf 207203) (lf 51718789) (lf 51718789)) (node (lf 44387975) (lf 30108860456) (lf 44387975) (lf 44387975)) (node (lf 14112033289) (lf 8595176093132812) (lf 14112033289) (lf 14112033289)) (lf 65393381)) (node (node (lf 23257750155) (lf 15417633194038) (lf 23257750155) (lf 23257750155)) (node (lf 25412589197) (lf 28504533056) (lf 25412589197) (lf 25412589197)) (node (lf 10892382737) (lf 6274108103346196) (lf 10892382737) (lf 10892382737)) (lf 30729779)) (node (node (lf 11422413333) (lf 7894512839983120) (lf 11422413333) (lf 11422413333)) (node (lf 10844766129637396) (lf 16246155302932) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 31765077) (lf 22323153956) (lf 31765077) (lf 31765077)) (lf 130687)) (node (node (lf 9998687764228108) (lf 47737884) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25953659565) (lf 15971287879740) (lf 25953659565) (lf 25953659565)) (node (lf 15491735330976) (lf 8316453919946794) (lf 15491735330976) (lf 15491735330976)) (lf 203057))) (node (node (node (lf 5509485063) (lf 201607) (lf 5509485063) (lf 5509485063)) (node (lf 14105727525) (lf 34136456236) (lf 14105727525) (lf 14105727525)) (node (lf 104011) (lf 6626088192068620) (lf 104011) (lf 104011)) (lf 62773995)) (node (node (lf 41755279) (lf 14595423774792) (lf 41755279) (lf 41755279)) (node (lf 44649614) (lf 8952251355283534) (lf 44649614) (lf 44649614)) (node (lf 59089609) (lf 12939141603348) (lf 59089609) (lf 59089609)) (lf 32947153589)) (node (node (lf 77335) (lf 39860248) (lf 77335) (lf 77335)) (node (lf 16792832788628) (lf 28362956836) (lf 16792832788628) (lf 16792832788628)) (node (lf 56988313) (lf 16377276031012) (lf 56988313) (lf 56988313)) (lf 203659)) (node (node (lf 15277104901262) (lf 65073180) (lf 15277104901262) (lf 15277104901262)) (node (lf 11197297584796702) (lf 18826139656) (lf 11197297584796702) (lf 11197297584796702)) (node (lf 120483) (lf 16380497262640) (lf 120483) (lf 120483)) (lf 215355)))) (node (node (node (node (lf 83589) (lf 216393) (lf 83589) (lf 83589)) (node (lf 26147) (lf 8950045889560606) (lf 26147) (lf 26147)) (node (lf 11406619796866052) (lf 22315813896) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 62245541) (lf 51415102) (lf 62245541) (lf 62245541))) (node (node (lf 5921439234722948) (lf 26220194844) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 49108619) (lf 25817546806) (lf 49108619) (lf 49108619)) (node (lf 62229133) (lf 32785885196) (lf 62229133) (lf 62229133)) (lf 122479)) (node (node (lf 9575653213215752) (lf 66684542) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 5516420955041973266) (lf 16795907975176) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8599858840176788) (lf 22053675044) (lf 8599858840176788) (lf 8599858840176788)) (lf 66973427)) (node (node (lf 19253271211028) (lf 25809682456) (lf 19253271211028) (lf 19253271211028)) (node (lf 25416263339) (lf 29979867184) (lf 25416263339) (lf 25416263339)) (node (lf 108235) (lf 8317827504185380) (lf 108235) (lf 108235)) (lf 215325))) (node (node (node (lf 18094597) (lf 215387) (lf 18094597) (lf 18094597)) (node (lf 24338844293) (lf 25008567336) (lf 24338844293) (lf 24338844293)) (node (lf 54366919) (lf 8316449356544008) (lf 54366919) (lf 54366919)) (lf 64868007)) (node (node (lf 40705675) (lf 51199006) (lf 40705675) (lf 40705675)) (node (lf 6588484109) (lf 8739905486232634) (lf 6588484109) (lf 6588484109)) (node (lf 6020685853485732878) (lf 37256206) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 34288291535)) (node (node (lf 13383187) (lf 7470651104317456) (lf 13383187) (lf 13383187)) (node (lf 92725) (lf 16797519636492) (lf 92725) (lf 92725)) (node (lf 126675) (lf 32791128112) (lf 126675) (lf 126675)) (lf 33484820696)) (node (node (lf 8141339) (lf 44060700) (lf 8141339) (lf 8141339)) (node (lf 8202775069) (lf 55418960) (lf 8202775069) (lf 8202775069)) (node (lf 65119) (lf 22833291306) (lf 65119) (lf 65119)) (lf 200999))) (node (node (node (lf 10231303) (lf 203117) (lf 10231303) (lf 10231303)) (node (lf 48057991) (lf 24204306476) (lf 48057991) (lf 48057991)) (node (lf 31325523593) (lf 42014732) (lf 31325523593) (lf 31325523593)) (lf 33481411241)) (node (node (lf 38083205) (lf 17479217511478) (lf 38083205) (lf 38083205)) (node (lf 31859235493) (lf 33336389696) (lf 31859235493) (lf 31859235493)) (node (lf 59089615) (lf 7329639273875476) (lf 59089615) (lf 59089615)) (lf 65924851)) (node (node (lf 28628560531) (lf 26881331216) (lf 28628560531) (lf 28628560531)) (node (lf 24340417173) (lf 29975199786) (lf 24340417173) (lf 24340417173)) (node (lf 25473561) (lf 6626366291203108) (lf 25473561) (lf 25473561)) (lf 34291445487)) (node (node (lf 81439) (lf 48788508) (lf 81439) (lf 81439)) (node (lf 25819441324) (lf 16243057802812) (lf 25819441324) (lf 25819441324)) (node (lf 54887) (lf 23907034160) (lf 54887) (lf 54887)) (lf 199987))) (node (node (node (lf 9808654857) (lf 213375) (lf 9808654857) (lf 9808654857)) (node (lf 31317118629) (lf 25817022516) (lf 31317118629) (lf 31317118629)) (node (lf 120523) (lf 11701117801484) (lf 120523) (lf 120523)) (lf 62772907)) (node (node (lf 41754247) (lf 14596220692558) (lf 41754247) (lf 41754247)) (node (lf 62475406) (lf 8952252160589908) (lf 62475406) (lf 62475406)) (node (lf 109267) (lf 6626913899537428) (lf 109267) (lf 109267)) (lf 32943483573)) (node (node (lf 8138247) (lf 7470652178059288) (lf 8138247) (lf 8138247)) (node (lf 15988452903) (lf 14525085546532) (lf 15988452903) (lf 15988452903)) (node (lf 63069) (lf 8597240898675748) (lf 63069) (lf 63069)) (lf 209815)) (node (node (lf 25946308241) (lf 22590017566) (lf 25946308241) (lf 25946308241)) (node (lf 17071665) (lf 19094576136) (lf 17071665) (lf 17071665)) (node (lf 8530729332999330) (lf 16245742149680) (lf 8530729332999330) (lf 8530729332999330)) (lf 197951)))) (node (node (node (node (lf 83591) (lf 215375) (lf 83591) (lf 83591)) (node (lf 91811) (lf 27690310686) (lf 91811) (lf 91811)) (node (lf 30791799493) (lf 12937530990600) (lf 30791799493) (lf 30791799493)) (node (lf 8601235784829092) (lf 32811051116) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 7048439728771718) (lf 28505319452) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 88621) (lf 27696602166) (lf 88621) (lf 88621)) (node (lf 16245766850700) (lf 8316449893414924) (lf 16245766850700) (lf 16245766850700)) (lf 25168269071438)) (node (node (lf 28089589389) (lf 11564209944592) (lf 28089589389) (lf 28089589389)) (node (lf 25146254995) (lf 14521858017292) (lf 25146254995) (lf 25146254995)) (node (lf 45591) (lf 22053682212) (lf 45591) (lf 45591)) (lf 64868023)) (node (node (lf 20574972553) (lf 26883428376) (lf 20574972553) (lf 20574972553)) (node (lf 33738290859) (lf 29985120304) (lf 33738290859) (lf 33738290859)) (node (lf 104091) (lf 23934297126) (lf 104091) (lf 104091)) (lf 210207))) (node (node (node (lf 37032581) (lf 213345) (lf 37032581) (lf 37032581)) (node (lf 8034429471640226) (lf 7894516061208616) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 60657287) (lf 19095624716) (lf 60657287) (lf 60657287)) (lf 16267907625)) (node (node (lf 7118946179815563) (lf 17480963652648) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14642600461) (lf 30113579066) (lf 14642600461) (lf 14642600461)) (node (lf 32132402831) (lf 8316450161850382) (lf 32132402831) (lf 32132402831)) (lf 62771921)) (node (node (lf 47003283) (lf 7893688206256144) (lf 47003283) (lf 47003283)) (node (lf 7126927893) (lf 58530830) (lf 7126927893) (lf 7126927893)) (node (lf 114327) (lf 81982) (lf 114327) (lf 114327)) (lf 33355323)) (node (node (lf 41760403) (lf 45111324) (lf 41760403) (lf 41760403)) (node (lf 8740166173) (lf 61980268) (lf 8740166173) (lf 8740166173)) (node (lf 130783) (lf 16790399770666) (lf 130783) (lf 130783)) (lf 197931))) (node (node (node (lf 52236935) (lf 205711) (lf 52236935) (lf 52236935)) (node (lf 86569) (lf 25814925356) (lf 86569) (lf 86569)) (node (lf 31327621769) (lf 11288797267980) (lf 31327621769) (lf 31327621769)) (lf 33481396905)) (node (node (lf 73231) (lf 51213370) (lf 73231) (lf 73231)) (node (lf 16243074880676) (lf 28506630216) (lf 16243074880676) (lf 16243074880676)) (node (lf 59089615) (lf 22318959636) (lf 59089615) (lf 59089615)) (lf 125557)) (node (node (lf 28635902613) (lf 30102568976) (lf 28635902613) (lf 28635902613)) (node (lf 32932981413) (lf 25274918460) (lf 32932981413) (lf 32932981413)) (node (lf 59093717) (lf 8596691142857764) (lf 59093717) (lf 59093717)) (lf 34290130142)) (node (node (lf 10069198377856014) (lf 15418957791260) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8740695583) (lf 16246167885892) (lf 8740695583) (lf 8740695583)) (node (lf 120549) (lf 60870704) (lf 120549) (lf 120549)) (lf 219445))) (node (node (node (lf 22722974343) (lf 199041) (lf 22722974343) (lf 22722974343)) (node (lf 31182900388) (lf 8951010915032116) (lf 31182900388) (lf 31182900388)) (node (lf 62235339) (lf 36724748) (lf 62235339) (lf 62235339)) (lf 121453)) (node (node (lf 2285640201) (lf 55674452) (lf 2285640201) (lf 2285640201)) (node (lf 8737018385) (lf 33344778336) (lf 8737018385) (lf 8737018385)) (node (lf 109141) (lf 27956125716) (lf 109141) (lf 109141)) (lf 8742593090398388)) (node (node (lf 41759383) (lf 7893139524179992) (lf 41759383) (lf 41759383)) (node (lf 24608590998) (lf 16246159497252) (lf 24608590998) (lf 24608590998)) (node (lf 63051) (lf 31181557796) (lf 63051) (lf 63051)) (lf 203021)) (node (node (lf 30241272465) (lf 24200636446) (lf 30241272465) (lf 30241272465)) (node (lf 99004) (lf 19899885576) (lf 99004) (lf 99004)) (node (lf 27576869) (lf 46693426) (lf 27576869) (lf 27576869)) (lf 213313))))) (node (node (node (node (node (lf 5637) (lf 222127) (lf 5637) (lf 5637)) (node (lf 15418974878872) (lf 8949358694788126) (lf 15418974878872) (lf 15418974878872)) (node (lf 35395) (lf 15964429144072) (lf 35395) (lf 35395)) (node (lf 26511909) (lf 49314876) (lf 26511909) (lf 26511909))) (node (node (lf 27015844485) (lf 13770105589776) (lf 27015844485) (lf 27015844485)) (node (lf 10488934528992266) (lf 6768205708162102) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 62235333) (lf 15961736372236) (lf 62235333) (lf 62235333)) (lf 121579)) (node (node (lf 10884489743) (lf 65073187) (lf 10884489743) (lf 10884489743)) (node (lf 20899323727888) (lf 29972566024) (lf 20899323727888) (lf 20899323727888)) (node (lf 32940337861) (lf 6909076073117716) (lf 32940337861) (lf 32940337861)) (lf 31780407)) (node (node (lf 41758343) (lf 8949220450527256) (lf 41758343) (lf 41758343)) (node (lf 95803) (lf 55399466) (lf 95803) (lf 95803)) (node (lf 113363) (lf 7331290688813092) (lf 113363) (lf 113363)) (lf 211225))) (node (node (node (lf 83603) (lf 218453) (lf 83603) (lf 83603)) (node (lf 5263725831013024772) (lf 34132786206) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8036632260609156) (lf 27952979976) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27037223) (lf 8319479992864828) (lf 27037223) (lf 27037223))) (node (node (lf 11279883) (lf 12528863702046) (lf 11279883) (lf 11279883)) (node (lf 8199099941) (lf 34139077686) (lf 8199099941) (lf 8199099941)) (node (lf 10892383759) (lf 21512085518) (lf 10892383759) (lf 10892383759)) (lf 66969319)) (node (node (lf 28093784713) (lf 37763088) (lf 28093784713) (lf 28093784713)) (node (lf 32662972051) (lf 55384076) (lf 32662972051) (lf 32662972051)) (node (lf 6165082517612825622) (lf 22858981418) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 13237654830239832)) (node (node (lf 11015690987656) (lf 34131213336) (lf 11015690987656) (lf 11015690987656)) (node (lf 17205151224986) (lf 49325628) (lf 17205151224986) (lf 17205151224986)) (node (lf 25475613) (lf 12941558052902) (lf 25475613) (lf 25475613)) (lf 220447))) (node (node (node (lf 43326085) (lf 221537) (lf 43326085) (lf 43326085)) (node (lf 10351222039006754) (lf 26887622696) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 10890808841) (lf 19900934156) (lf 10890808841) (lf 10890808841)) (lf 33481412297)) (node (node (lf 4829408839209325572) (lf 51210292) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 25412589221) (lf 26893914176) (lf 25412589221) (lf 25412589221)) (node (lf 8389164117101710) (lf 12940775290900) (lf 8389164117101710) (lf 8389164117101710)) (lf 62511312)) (node (node (lf 3898878469) (lf 8738525459543056) (lf 3898878469) (lf 3898878469)) (node (lf 15719492117) (lf 55388180) (lf 15719492117) (lf 15719492117)) (node (lf 111193) (lf 16243071440956) (lf 111193) (lf 111193)) (lf 65922747)) (node (node (lf 12803069781130) (lf 17478939338780) (lf 12803069781130) (lf 12803069781130)) (node (lf 25953662645) (lf 29979868220) (lf 25953662645) (lf 25953662645)) (node (lf 15491736383696) (lf 6909079025907754) (lf 15491736383696) (lf 15491736383696)) (lf 208171))) (node (node (node (lf 52252295) (lf 214393) (lf 52252295) (lf 52252295)) (node (lf 14105727527) (lf 30109909036) (lf 14105727527) (lf 14105727527)) (node (lf 8177644761352328) (lf 8314800625960972) (lf 8177644761352328) (lf 8177644761352328)) (lf 29152843)) (node (node (lf 38084235) (lf 50366016) (lf 38084235) (lf 38084235)) (node (lf 62740135) (lf 34143796296) (lf 62740135) (lf 62740135)) (node (lf 115409) (lf 8315214016566292) (lf 115409) (lf 115409)) (lf 13096848487655476)) (node (node (lf 7471476828873860) (lf 11565283686424) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 16792832795796) (lf 31733923948) (lf 16792832795796) (lf 16792832795796)) (node (lf 65389273) (lf 14315683864612) (lf 65389273) (lf 65389273)) (lf 51572699200)) (node (node (lf 15277240431766) (lf 54041628) (lf 15277240431766) (lf 15277240431766)) (node (lf 17062196767) (lf 5005819820644360) (lf 17062196767) (lf 17062196767)) (node (lf 124647) (lf 14318905096240) (lf 124647) (lf 124647)) (lf 219447)))) (node (node (node (node (lf 69253) (lf 211273) (lf 69253) (lf 69253)) (node (lf 18979) (lf 8949633572697118) (lf 18979) (lf 18979)) (node (lf 100933) (lf 6625950216243208) (lf 100933) (lf 100933)) (node (lf 61196965) (lf 31724722236) (lf 61196965) (lf 61196965))) (node (node (lf 27017945737) (lf 42807320) (lf 27017945737) (lf 27017945737)) (node (lf 45438603) (lf 8949636793922614) (lf 45438603) (lf 45438603)) (node (lf 62235277) (lf 25269663756) (lf 62235277) (lf 62235277)) (lf 62245549)) (node (node (lf 10884489737) (lf 66649123) (lf 10884489737) (lf 10884489737)) (node (lf 7932765715) (lf 15349711927304) (lf 7932765715) (lf 7932765715)) (node (lf 8600134121530564) (lf 8597925945964564) (lf 8600134121530564) (lf 8600134121530564)) (lf 66974455)) (node (node (lf 78361) (lf 25004373016) (lf 78361) (lf 78361)) (node (lf 5660817894048293914) (lf 108080) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114379) (lf 8597928093448228) (lf 114379) (lf 114379)) (lf 220441))) (node (node (node (lf 18092549) (lf 221527) (lf 18092549) (lf 18092549)) (node (lf 30781297317) (lf 24471694376) (lf 30781297317) (lf 30781297317)) (node (lf 27041351) (lf 6909074462504968) (lf 27041351) (lf 27041351)) (lf 61197991)) (node (node (lf 40704651) (lf 14594742986782) (lf 40704651) (lf 40704651)) (node (lf 14645746219) (lf 8950049647657018) (lf 14645746219) (lf 14645746219)) (node (lf 14918915599) (lf 12938336296974) (lf 14918915599) (lf 14918915599)) (lf 130799)) (node (node (lf 14315164081288) (lf 8736601314180112) (lf 14315164081288) (lf 14315164081288)) (node (lf 8527149196461202) (lf 15350786721804) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 126681) (lf 41974832) (lf 126681) (lf 126681)) (lf 33484826856)) (node (node (lf 14864921996424) (lf 13216704909340) (lf 14864921996424) (lf 14864921996424)) (node (lf 8740173365) (lf 108094) (lf 8740173365) (lf 8740173365)) (node (lf 113365) (lf 8386822127777830) (lf 113365) (lf 113365)) (lf 207141))) (node (node (node (lf 51726981) (lf 199017) (lf 51726981) (lf 51726981)) (node (lf 60641959) (lf 8952246255009832) (lf 60641959) (lf 60641959)) (node (lf 5911824443228325896) (lf 11291505739788) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 61197001)) (node (node (lf 38083211) (lf 15419383005238) (lf 38083211) (lf 38083211)) (node (lf 31859235499) (lf 8951424842508352) (lf 31859235499) (lf 31859235499)) (node (lf 13040393745) (lf 22050523156) (lf 13040393745) (lf 13040393745)) (lf 64875251)) (node (node (lf 11416119813) (lf 25807585296) (lf 11416119813) (lf 11416119813)) (node (lf 25414690469) (lf 16247765915668) (lf 25414690469) (lf 25414690469)) (node (lf 23374361) (lf 6626091413294116) (lf 23374361) (lf 23374361)) (lf 33353279)) (node (node (lf 9998691925767188) (lf 17479207775260) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 25819444404) (lf 15972898492476) (lf 25819444404) (lf 25819444404)) (node (lf 52837) (lf 8597928898754602) (lf 52837) (lf 52837)) (lf 207153))) (node (node (node (lf 5509489161) (lf 213919) (lf 5509489161) (lf 5509489161)) (node (lf 14103628297) (lf 24474840116) (lf 14103628297) (lf 14103628297)) (node (lf 28089931) (lf 11701114131468) (lf 28089931) (lf 28089931)) (lf 62248619)) (node (node (lf 27824824975) (lf 52512328) (lf 27824824975) (lf 27824824975)) (node (lf 62477478) (lf 33340059726) (lf 62477478) (lf 62477478)) (node (lf 54891153) (lf 16237689069588) (lf 54891153) (lf 54891153)) (lf 33484557013)) (node (node (lf 6565395) (lf 6766277536267288) (lf 6565395) (lf 6565395)) (node (lf 93751) (lf 29973569572) (lf 93751) (lf 93751)) (node (lf 65385113) (lf 16789594464292) (lf 65385113) (lf 65385113)) (lf 205711)) (node (node (lf 21650813585) (lf 66649116) (lf 21650813585) (lf 21650813585)) (node (lf 98881) (lf 6624300948789256) (lf 98881) (lf 98881)) (node (lf 124611) (lf 16792815695920) (lf 124611) (lf 124611)) (lf 219451)))) (node (node (node (node (lf 99973) (lf 221513) (lf 99973) (lf 99973)) (node (lf 84643) (lf 8739489411272734) (lf 84643) (lf 84643)) (node (lf 55939781) (lf 6626087655197704) (lf 55939781) (lf 55939781)) (node (lf 64342725) (lf 60870718) (lf 64342725) (lf 64342725))) (node (node (lf 7047339141565572) (lf 26221245468) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 61699755) (lf 8950049110786102) (lf 61699755) (lf 61699755)) (node (lf 62241421) (lf 6909074999375884) (lf 62241421) (lf 62241421)) (lf 17074804303)) (node (node (lf 9575653213214728) (lf 6765864145661968) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 25146780339) (lf 15343538936844) (lf 25146780339) (lf 25146780339)) (node (lf 8600133718083732) (lf 12254120535076) (lf 8600133718083732) (lf 8600133718083732)) (lf 64874167)) (node (node (lf 19253271211016) (lf 8950045084254232) (lf 19253271211016) (lf 19253271211016)) (node (lf 25416263323) (lf 21789744) (lf 25416263323) (lf 25416263323)) (node (lf 128723) (lf 8319476771639332) (lf 128723) (lf 128723)) (lf 217373))) (node (node (node (lf 9710085) (lf 221531) (lf 9710085) (lf 9710085)) (node (lf 30783396517) (lf 8949634914874408) (lf 30783396517) (lf 30783396517)) (node (lf 60658375) (lf 8386818101245960) (lf 60658375) (lf 60658375)) (lf 60657319)) (node (node (lf 44899979) (lf 13426111840296) (lf 44899979) (lf 44899979)) (node (lf 14642600485) (lf 27697650746) (lf 14642600485) (lf 14642600485)) (node (lf 6020685853485730830) (lf 6909075267811342) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 66969295)) (node (node (lf 39660179) (lf 22586347536) (lf 39660179) (lf 39660179)) (node (lf 8201201189) (lf 29972569102) (lf 8201201189) (lf 8201201189)) (node (lf 108183) (lf 46743602) (lf 108183) (lf 108183)) (lf 33484296408)) (node (node (lf 7616019) (lf 17477328719900) (lf 7616019) (lf 7616019)) (node (lf 8202770973) (lf 60925544) (lf 8202770973) (lf 8202770973)) (node (lf 48671) (lf 13491852304426) (lf 48671) (lf 48671)) (lf 202023))) (node (node (node (lf 37556871) (lf 207213) (lf 37556871) (lf 37556871)) (node (lf 60649127) (lf 24472742956) (lf 60649127) (lf 60649127)) (node (lf 31327621829) (lf 12940773193740) (lf 31327621829) (lf 31327621829)) (lf 65393353)) (node (node (lf 45425293) (lf 17480967322678) (lf 45425293) (lf 45425293)) (node (lf 31855037069) (lf 34141699136) (lf 31855037069) (lf 31855037069)) (node (lf 107215) (lf 8314801699702804) (lf 107215) (lf 107215)) (lf 64874163)) (node (node (lf 28635900563) (lf 8739899849088016) (lf 28635900563) (lf 28635900563)) (node (lf 32930883237) (lf 41985584) (lf 32930883237) (lf 32930883237)) (node (lf 31765065) (lf 11704339026980) (lf 31765065) (lf 31765065)) (lf 17557085609182)) (node (node (lf 10069194215795726) (lf 17479744648220) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8740697655) (lf 16247776401468) (lf 8740697655) (lf 8740697655)) (node (lf 58987) (lf 49313840) (lf 58987) (lf 58987)) (lf 202035))) (node (node (node (lf 20573393543) (lf 215423) (lf 20573393543) (lf 20573393543)) (node (lf 31317118601) (lf 26890768436) (lf 31317118601) (lf 31317118601)) (node (lf 104075) (lf 6907838048785420) (lf 104075) (lf 104075)) (lf 65918635)) (node (node (lf 54345359) (lf 54085198) (lf 54345359) (lf 54345359)) (node (lf 8737020457) (lf 33341632596) (lf 8737020457) (lf 8737020457)) (node (lf 108227) (lf 8597238751192084) (lf 108227) (lf 108227)) (lf 17075377129684)) (node (node (lf 14433815) (lf 22588444696) (lf 14433815) (lf 14433815)) (node (lf 10915272581735446) (lf 15349719267364) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 47643) (lf 25275955236) (lf 47643) (lf 47643)) (lf 222127)) (node (node (lf 30241275537) (lf 8737565265909790) (lf 30241275537) (lf 30241275537)) (node (lf 17070641) (lf 6624438387743752) (lf 17070641) (lf 17070641)) (node (lf 28627557) (lf 16248963387440) (lf 28627557) (lf 28627557)) (lf 205119)))) (node (node (node (node (lf 99975) (lf 216399) (lf 99975) (lf 99975)) (node (lf 84517) (lf 28495620126) (lf 84517) (lf 84517)) (node (lf 28641168005) (lf 16236078456840) (lf 28641168005) (lf 28641168005)) (node (lf 118375) (lf 16243057785916) (lf 118375) (lf 118375))) (node (node (lf 7048439728771716) (lf 83484) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 6588487205) (lf 28501911606) (lf 6588487205) (lf 6588487205)) (node (lf 16247379039372) (lf 8386818638116876) (lf 16247379039372) (lf 16247379039372)) (lf 25168269069390)) (node (node (lf 21647138441) (lf 11839088900112) (lf 21647138441) (lf 21647138441)) (node (lf 32664021683) (lf 15346491738124) (lf 32664021683) (lf 32664021683)) (node (lf 42567) (lf 15964972306468) (lf 42567) (lf 42567)) (lf 8953906156129462)) (node (node (lf 21649239689) (lf 27688737816) (lf 21649239689) (lf 21649239689)) (node (lf 25145726619) (lf 31730751536) (lf 25145726619) (lf 25145726619)) (node (lf 128667) (lf 25276479526) (lf 128667) (lf 128667)) (lf 213279))) (node (node (node (lf 39129733) (lf 215393) (lf 39129733) (lf 39129733)) (node (lf 8033879178167428) (lf 8738940997632040) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8106588688450694) (lf 6624438924614668) (lf 8106588688450694) (lf 8106588688450694)) (lf 12674634408839208)) (node (node (lf 72205) (lf 45172268) (lf 72205) (lf 72205)) (node (lf 8199096845) (lf 33334816826) (lf 8199096845) (lf 8199096845)) (node (lf 8389164252632262) (lf 8386818906552334) (lf 8389164252632262) (lf 8389164252632262)) (lf 62247633)) (node (node (lf 7400970914441363) (lf 24196966416) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15717393957) (lf 16383592684558) (lf 15717393957) (lf 15717393957)) (node (lf 126663) (lf 60899432) (lf 126663) (lf 126663)) (lf 32298555)) (node (node (lf 41760395) (lf 17477865592860) (lf 41760395) (lf 41760395)) (node (lf 8201198109) (lf 62498414) (lf 8201198109) (lf 8201198109)) (node (lf 114335) (lf 23935345706) (lf 114335) (lf 114335)) (lf 199979))) (node (node (node (lf 39657095) (lf 209263) (lf 39657095) (lf 39657095)) (node (lf 6587436581) (lf 26888671276) (lf 6587436581) (lf 6587436581)) (node (lf 31329718921) (lf 22048425996) (lf 31329718921) (lf 31329718921)) (lf 8741766846058664)) (node (node (lf 10611335695) (lf 15419385626688) (lf 10611335695) (lf 10611335695)) (node (lf 16241060825228) (lf 8741144315871304) (lf 16241060825228) (lf 16241060825228)) (node (lf 54894225) (lf 6626089265810452) (lf 54894225) (lf 54894225)) (lf 16271074901)) (node (node (lf 28635900549) (lf 8952243033784336) (lf 28635900549) (lf 28635900549)) (node (lf 32932981397) (lf 29979918396) (lf 32932981397) (lf 32932981397)) (node (lf 56994505) (lf 43016228) (lf 56994505) (lf 56994505)) (lf 33354337)) (node (node (lf 5155429569463331854) (lf 17068231524380) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062723127) (lf 16247778498628) (lf 17062723127) (lf 17062723127)) (node (lf 124645) (lf 61921328) (lf 124645) (lf 124645)) (lf 220469))) (node (node (node (lf 27017941639) (lf 26210220048) (lf 27017941639) (lf 27017941639)) (node (lf 15965644998792) (lf 28501387316) (lf 15965644998792) (lf 15965644998792)) (node (lf 54892173) (lf 12938067861516) (lf 54892173) (lf 54892173)) (lf 25028547102764)) (node (node (lf 6581132813) (lf 58803808) (lf 6581132813) (lf 6581132813)) (node (lf 10700453749739536) (lf 8953903038656608) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 15725791765) (lf 31714236436) (lf 15725791765) (lf 15725791765)) (lf 16868812368052)) (node (node (lf 40185479) (lf 23125317656) (lf 40185479) (lf 40185479)) (node (lf 33065624742) (lf 16247770109988) (lf 33065624742) (lf 33065624742)) (node (lf 38427) (lf 31718430756) (lf 38427) (lf 38427)) (lf 206093)) (node (node (lf 30249665177) (lf 6556821374921758) (lf 30249665177) (lf 30249665177)) (node (lf 50690208) (lf 6624850704607240) (lf 50690208) (lf 50690208)) (node (lf 28625477) (lf 27963990066) (lf 28625477) (lf 28625477)) (lf 215361))))) (node (node (node (node (node (lf 5639) (lf 200005) (lf 5639) (lf 5639)) (node (lf 15418974878864) (lf 6768202486936606) (lf 15418974878864) (lf 15418974878864)) (node (lf 101059) (lf 5851894024521736) (lf 101059) (lf 101059)) (node (lf 62247653) (lf 26355992636) (lf 62247653) (lf 62247653))) (node (node (lf 22722974341) (lf 15419373043728) (lf 22722974341) (lf 22722974341)) (node (lf 10492233063875594) (lf 7894105623393334) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 54889101) (lf 16236615327756) (lf 54889101) (lf 54889101)) (lf 62248621)) (node (node (lf 6581131785) (lf 65095288) (lf 6581131785) (lf 6581131785)) (node (lf 10700453749739536) (lf 29966229512) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 32940337813) (lf 7331288541329428) (lf 32940337813) (lf 32940337813)) (lf 33353319)) (node (node (lf 48053911) (lf 24467500056) (lf 48053911) (lf 48053911)) (node (lf 8471737899) (lf 15349720840234) (lf 8471737899) (lf 8471737899)) (node (lf 113355) (lf 8175715625236516) (lf 113355) (lf 113355)) (lf 213273))) (node (node (node (lf 99987) (lf 221525) (lf 99987) (lf 99987)) (node (lf 5263726381305709572) (lf 23129511976) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 101959) (lf 31174217736) (lf 101959) (lf 101959)) (node (lf 62771943) (lf 8390123615475772) (lf 62771943) (lf 62771943))) (node (node (lf 19668491) (lf 13424767036446) (lf 19668491) (lf 19668491)) (node (lf 6051088909) (lf 7472306008916026) (lf 6051088909) (lf 6051088909)) (node (lf 14919441991) (lf 12940773718030) (lf 14919441991) (lf 14919441991)) (lf 62770895)) (node (node (lf 11014615144584) (lf 17474107488272) (lf 11014615144584) (lf 11014615144584)) (node (lf 32664020627) (lf 58529804) (lf 32664020627) (lf 32664020627)) (node (lf 111315) (lf 12942120613930) (lf 111315) (lf 111315)) (lf 33485089513)) (node (node (lf 7610840062175368) (lf 13215362726940) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8809037429298330) (lf 55408700) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 24422941) (lf 6909078489036838) (lf 24422941) (lf 24422941)) (lf 198949))) (node (node (node (lf 51714693) (lf 197987) (lf 51714693) (lf 51714693)) (node (lf 10351220159693830) (lf 8950596987555880) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 10890807817) (lf 6624851241478156) (lf 10890807817) (lf 10890807817)) (lf 33481412265)) (node (node (lf 9432437527680004) (lf 13426115510326) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 23264578189) (lf 7895481355115584) (lf 23264578189) (lf 23264578189)) (node (lf 107089) (lf 5992633124538388) (lf 107089) (lf 107089)) (lf 62509264)) (node (node (lf 7121154581) (lf 25002275856) (lf 7121154581) (lf 7121154581)) (node (lf 15717386773) (lf 14527765717012) (lf 15717386773) (lf 15717386773)) (node (lf 25473621) (lf 16380510395452) (lf 25473621) (lf 25473621)) (lf 65918651)) (node (node (lf 8194894349) (lf 12806265531420) (lf 8194894349) (lf 8194894349)) (node (lf 25953662637) (lf 14526165583932) (lf 25953662637) (lf 25953662637)) (node (lf 15491736383648) (lf 7331291494119466) (lf 15491736383648) (lf 15491736383648)) (lf 198961))) (node (node (node (lf 6977933276680327) (lf 215971) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14103629321) (lf 8952246791880748) (lf 14103629321) (lf 14103629321)) (node (lf 8177645701663880) (lf 8596275604768780) (lf 8177645701663880) (lf 8177645701663880)) (lf 29152811)) (node (node (lf 21378702983) (lf 51216448) (lf 21378702983) (lf 21378702983)) (node (lf 62740111) (lf 28508203086) (lf 62740111) (lf 62740111)) (node (lf 59089553) (lf 8596688995374100) (lf 59089553) (lf 59089553)) (lf 33484564181)) (node (node (lf 14592727393412) (lf 13214557419544) (lf 14592727393412) (lf 14592727393412)) (node (lf 16791892478100) (lf 32807665780) (lf 16791892478100) (lf 16791892478100)) (node (lf 59093657) (lf 15964957597732) (lf 59093657) (lf 59093657)) (lf 199555)) (node (node (lf 15277240431758) (lf 55617564) (lf 15277240431758) (lf 15277240431758)) (node (lf 17062194719) (lf 11013942417416) (lf 17062194719) (lf 17062194719)) (node (lf 118467) (lf 15968178829360) (lf 118467) (lf 118467)) (lf 210235)))) (node (node (node (node (lf 71301) (lf 213321) (lf 71301) (lf 71301)) (node (lf 20003) (lf 7472302250819614) (lf 20003) (lf 20003)) (node (lf 11427678725) (lf 8314800089090056) (lf 11427678725) (lf 11427678725)) (node (lf 64346853) (lf 31993158716) (lf 64346853) (lf 64346853))) (node (node (lf 27022140041) (lf 51195928) (lf 27022140041) (lf 27022140041)) (node (lf 61692587) (lf 7472305472045110) (lf 61692587) (lf 61692587)) (node (lf 62241477) (lf 36731916) (lf 62241477) (lf 62241477)) (lf 121517)) (node (node (lf 9573450028423176) (lf 66668158) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 5514450355327091730) (lf 14526151952392) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 7755433910044820) (lf 8599300335509524) (lf 7755433910044820) (lf 7755433910044820)) (lf 65400551)) (node (node (lf 19244814706696) (lf 7050088977301528) (lf 19244814706696) (lf 19244814706696)) (node (lf 5660817894048289818) (lf 114224) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128735) (lf 16239836560420) (lf 128735) (lf 128735)) (lf 211229))) (node (node (node (lf 5511685) (lf 210267) (lf 5511685) (lf 5511685)) (node (lf 24337795717) (lf 8949360036965416) (lf 24337795717) (lf 24337795717)) (node (lf 20745735) (lf 7331286930716680) (lf 20745735) (lf 20745735)) (lf 62770887)) (node (node (lf 44898955) (lf 15419376713758) (lf 44898955) (lf 44898955)) (node (lf 14641550861) (lf 8739493169369146) (lf 14641550861) (lf 14641550861)) (node (lf 6020685853485732934) (lf 14312731074574) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 122575)) (node (node (lf 14315164080264) (lf 21244165136) (lf 14315164080264) (lf 14315164080264)) (node (lf 8527424074368146) (lf 15972885909516) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 111255) (lf 31180509232) (lf 111255) (lf 111255)) (lf 33484826840)) (node (node (lf 14864921995400) (lf 13766462820380) (lf 14864921995400) (lf 14864921995400)) (node (lf 8740173357) (lf 114238) (lf 8740173357) (lf 8740173357)) (node (lf 49759) (lf 44589098) (lf 49759) (lf 49759)) (lf 208165))) (node (node (node (lf 6907426824589445) (lf 199021) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 24606232199) (lf 33330098216) (lf 24606232199) (lf 24606232199)) (node (lf 5912387943877872648) (lf 11703822603276) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 61196969)) (node (node (lf 45423243) (lf 47793718) (lf 45423243) (lf 45423243)) (node (lf 31855040141) (lf 30115151936) (lf 31855040141) (lf 31855040141)) (node (lf 13040390673) (lf 6625951826855956) (lf 13040390673) (lf 13040390673)) (lf 65923827)) (node (node (lf 11422415381) (lf 8950044010512400) (lf 11422415381) (lf 11422415381)) (node (lf 25414690453) (lf 16797521733652) (lf 25414690453) (lf 25414690453)) (node (lf 25473609) (lf 11704335356964) (lf 25473609) (lf 25473609)) (lf 33349183)) (node (node (lf 9998691925767180) (lf 13219120837660) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 25819444396) (lf 16243057796668) (lf 25819444396) (lf 25819444396)) (node (lf 54885) (lf 16240641866794) (lf 54885) (lf 54885)) (lf 208177))) (node (node (node (lf 9804456457) (lf 210303) (lf 9804456457) (lf 9804456457)) (node (lf 14105727497) (lf 6768205439726644) (lf 14105727497) (lf 14105727497)) (node (lf 11618137542525962) (lf 22853735436) (lf 11618137542525962) (lf 11618137542525962)) (lf 65920747)) (node (node (lf 54338191) (lf 52528712) (lf 54338191) (lf 54338191)) (node (lf 31988468878) (lf 34145369166) (lf 31988468878) (lf 31988468878)) (node (lf 59089553) (lf 16787446980628) (lf 59089553) (lf 59089553)) (lf 33484556981)) (node (node (lf 8139287) (lf 21246262296) (lf 8139287) (lf 8139287)) (node (lf 8470160935) (lf 55396388) (lf 8470160935) (lf 8470160935)) (node (lf 47699) (lf 23933772836) (lf 47699) (lf 47699)) (lf 206083)) (node (node (lf 25946308249) (lf 7892865451577374) (lf 25946308249) (lf 25946308249)) (node (lf 8740698673) (lf 11014210853896) (lf 8740698673) (lf 8740698673)) (node (lf 124579) (lf 31703727152) (lf 124579) (lf 124579)) (lf 198973)))) (node (node (node (node (lf 71303) (lf 209227) (lf 71303) (lf 71303)) (node (lf 85667) (lf 26885001246) (lf 85667) (lf 85667)) (node (lf 60134085) (lf 6626362533106696) (lf 60134085) (lf 60134085)) (node (lf 64342693) (lf 64022590) (lf 64342693) (lf 64342693))) (node (node (lf 7048438653193348) (lf 26894700572) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31590274699) (lf 26891292726) (lf 31590274699) (lf 31590274699)) (node (lf 16247379039428) (lf 7331287467587596) (lf 16247379039428) (lf 16247379039428)) (lf 25168269071462)) (node (node (lf 19499129481) (lf 7469551592681488) (lf 19499129481) (lf 19499129481)) (node (lf 24609384083) (lf 15344344246284) (lf 24609384083) (lf 24609384083)) (node (lf 45639) (lf 43073572) (lf 45639) (lf 45639)) (lf 66973415)) (node (node (lf 19253271209992) (lf 7472851201331224) (lf 19253271209992) (lf 19253271209992)) (node (lf 33738290867) (lf 55344176) (lf 33738290867) (lf 33738290867)) (node (lf 108187) (lf 43540518) (lf 108187) (lf 108187)) (lf 218397))) (node (node (node (lf 18098693) (lf 207763) (lf 18098693) (lf 18098693)) (node (lf 30783392389) (lf 7050091124785192) (lf 30783392389) (lf 30783392389)) (node (lf 52792967) (lf 11014211902476) (lf 52792967) (lf 52792967)) (lf 8671741968485542)) (node (node (lf 44906123) (lf 13770111881256) (lf 44906123) (lf 44906123)) (node (lf 8200149517) (lf 28502960186) (lf 8200149517) (lf 8200149517)) (node (lf 28105873039) (lf 7331287736023054) (lf 28105873039) (lf 28105873039)) (lf 62773993)) (node (node (lf 40708755) (lf 8948394743058448) (lf 40708755) (lf 40708755)) (node (lf 8201201173) (lf 29967802382) (lf 8201201173) (lf 8201201173)) (node (lf 114375) (lf 12943194355762) (lf 114375) (lf 114375)) (lf 128635)) (node (node (lf 15481371) (lf 12804923349020) (lf 15481371) (lf 15481371)) (node (lf 8740170285) (lf 60931688) (lf 8740170285) (lf 8740170285)) (node (lf 115423) (lf 14316489170986) (lf 115423) (lf 115423)) (lf 204071))) (node (node (node (lf 39654023) (lf 209261) (lf 39654023) (lf 39654023)) (node (lf 60640903) (lf 8949360573836332) (lf 60640903) (lf 60640903)) (node (lf 28104297097) (lf 16239308101644) (lf 28104297097) (lf 28104297097)) (lf 65393321)) (node (node (lf 45423237) (lf 14181219474490) (lf 45423237) (lf 45423237)) (node (lf 31859235469) (lf 8739907365280840) (lf 31859235469) (lf 31859235469)) (node (lf 54894225) (lf 8385170444404756) (lf 54894225) (lf 54894225)) (lf 65922739)) (node (node (lf 24333593221) (lf 27686640656) (lf 24333593221) (lf 24333593221)) (node (lf 32930883221) (lf 58540080) (lf 32930883221) (lf 32930883221)) (node (lf 23368217) (lf 7330053738222628) (lf 23368217) (lf 23368217)) (lf 34291182814)) (node (node (lf 10069198377858070) (lf 13769684058140) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8740697631) (lf 31733897278) (lf 8740697631) (lf 8740697631)) (node (lf 6381115388755739682) (lf 31792) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 205107))) (node (node (node (lf 22720877191) (lf 219519) (lf 22720877191) (lf 22720877191)) (node (lf 31317117577) (lf 8950598598168628) (lf 31317117577) (lf 31317117577)) (node (lf 61710027) (lf 8315212942824460) (lf 61710027) (lf 61710027)) (lf 61707947)) (node (node (lf 7258857692533894) (lf 54101582) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 6588486161) (lf 8953901428043860) (lf 6588486161) (lf 6588486161)) (node (lf 124627) (lf 25271760916) (lf 124627) (lf 124627)) (lf 17075377129652)) (node (node (lf 14429703) (lf 8948395816800280) (lf 14429703) (lf 14429703)) (node (lf 10915271640894486) (lf 29973576740) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 42571) (lf 43023396) (lf 42571) (lf 42571)) (lf 198925)) (node (node (lf 30249665183) (lf 23126890526) (lf 30249665183) (lf 30249665183)) (node (lf 21998972991536) (lf 11015016163336) (lf 21998972991536) (lf 21998972991536)) (node (lf 30724709) (lf 16799258171440) (lf 30724709) (lf 30724709)) (lf 209815)))) (node (node (node (node (lf 75403) (lf 211285) (lf 75403) (lf 75403)) (node (lf 7125357093) (lf 30106239006) (lf 7125357093) (lf 7125357093)) (node (lf 60140229) (lf 6626912288924680) (lf 60140229) (lf 60140229)) (node (lf 27577895) (lf 8317006091683900) (lf 27577895) (lf 27577895))) (node (node (lf 3938827) (lf 99868) (lf 3938827) (lf 3938827)) (node (lf 8200149547) (lf 30112530486) (lf 8200149547) (lf 8200149547)) (node (lf 16247377463436) (lf 8597924872222732) (lf 16247377463436) (lf 16247377463436)) (lf 66969323)) (node (node (lf 21647137417) (lf 13213483677712) (lf 21647137417) (lf 21647137417)) (node (lf 32662447763) (lf 15347297047564) (lf 32662447763) (lf 32662447763)) (node (lf 48711) (lf 16239850215460) (lf 48711) (lf 48711)) (lf 127609)) (node (node (lf 21649238665) (lf 28494047256) (lf 21649238665) (lf 21649238665)) (node (lf 12944407090330) (lf 31733897264) (lf 12944407090330) (lf 12944407090330)) (node (lf 8811378329097370) (lf 43547686) (lf 8811378329097370) (lf 8811378329097370)) (lf 215327))) (node (node (node (lf 43324037) (lf 217441) (lf 43324037) (lf 43324037)) (node (lf 8034428933981316) (lf 25813876776) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 102985) (lf 7328126371634188) (lf 102985) (lf 102985)) (lf 65393383)) (node (node (lf 3896777227) (lf 51206188) (lf 3896777227) (lf 3896777227)) (node (lf 14645746213) (lf 34140126266) (lf 14645746213) (lf 14645746213)) (node (lf 7825252091006094) (lf 11291507836948) (lf 7825252091006094) (lf 7825252091006094)) (lf 32005804240)) (node (node (lf 76309) (lf 7893825645210640) (lf 76309) (lf 76309)) (node (lf 15717393941) (lf 29972572180) (lf 15717393941) (lf 15717393941)) (node (lf 102039) (lf 64045172) (lf 102039) (lf 102039)) (lf 66975475)) (node (node (lf 49102491) (lf 12805997094940) (lf 49102491) (lf 49102491)) (node (lf 5694805928496355356) (lf 64071284) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 115297) (lf 25277528106) (lf 115297) (lf 115297)) (lf 203051))) (node (node (node (lf 43851399) (lf 218023) (lf 43851399) (lf 43851399)) (node (lf 5513169417) (lf 27693980716) (lf 5513169417) (lf 5513169417)) (node (lf 8177645701663940) (lf 6625950753114124) (lf 8177645701663940) (lf 8177645701663940)) (lf 120427)) (node (node (lf 10611334667) (lf 17068653080640) (lf 10611334667) (lf 10611334667)) (node (lf 16243074880652) (lf 30117249096) (lf 16243074880652) (lf 16243074880652)) (node (lf 59089609) (lf 11702187873300) (lf 59089609) (lf 59089609)) (lf 16271067733)) (node (node (lf 12389946041476) (lf 33323806736) (lf 12389946041476) (lf 12389946041476)) (node (lf 32930876053) (lf 41985598) (lf 32930876053) (lf 32930876053)) (node (lf 65385173) (lf 12941289087012) (lf 65385173) (lf 65385173)) (lf 33354305)) (node (node (lf 21650814607) (lf 50364444) (lf 21650814607) (lf 21650814607)) (node (lf 17062723103) (lf 16248993536104) (lf 17062723103) (lf 17062723103)) (node (lf 117443) (lf 64022576) (lf 117443) (lf 117443)) (lf 210231))) (node (node (node (lf 27022135943) (lf 13421542128656) (lf 27022135943) (lf 27022135943)) (node (lf 31182900360) (lf 30112006196) (lf 31182900360) (lf 31182900360)) (node (lf 62232261) (lf 18806759436) (lf 62232261) (lf 62232261)) (lf 25028547102764)) (node (node (lf 10876100109) (lf 58820192) (lf 10876100109) (lf 10876100109)) (node (lf 20899323729960) (lf 34150087776) (lf 20899323729960) (lf 20899323729960)) (node (lf 6128983214411523140) (lf 31982672916) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 17075373451444)) (node (node (lf 48050839) (lf 8948670694709272) (lf 48050839) (lf 48050839)) (node (lf 33065624726) (lf 55397414) (lf 33065624726) (lf 33065624726)) (node (lf 63003) (lf 32792176676) (lf 63003) (lf 63003)) (lf 215313)) (node (node (lf 30249665169) (lf 6767927609027614) (lf 30249665169) (lf 30249665169)) (node (lf 50690208) (lf 11291504691208) (lf 50690208) (lf 50690208)) (node (lf 28625445) (lf 31722100786) (lf 28625445) (lf 28625445)) (lf 217409))))) (node (node (node (node (node (lf 9739) (lf 202053) (lf 9739) (lf 9739)) (node (lf 7894515137982608) (lf 8738527338591262) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 102083) (lf 11288260397064) (lf 102083) (lf 102083)) (node (lf 64344805) (lf 27966611516) (lf 64344805) (lf 64344805))) (node (node (lf 27017941637) (lf 42803216) (lf 27017941637) (lf 27017941637)) (node (lf 5372024290913567754) (lf 8738530559816758) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 62241489) (lf 16786373238796) (lf 62241489) (lf 62241489)) (lf 62248621)) (node (node (lf 10876099081) (lf 65073219) (lf 10876099081) (lf 10876099081)) (node (lf 91699) (lf 55382024) (lf 91699) (lf 91699)) (node (lf 32941386389) (lf 8175713477752852) (lf 32941386389) (lf 32941386389)) (lf 33353271)) (node (node (lf 48049799) (lf 6768201681630232) (lf 48049799) (lf 48049799)) (node (lf 8202774059) (lf 29975149610) (lf 8202774059) (lf 8202774059)) (node (lf 128733) (lf 8316453114640420) (lf 128733) (lf 128733)) (lf 214297))) (node (node (node (lf 6836920372497540) (lf 210263) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 24338846373) (lf 24203257896) (lf 24338846373) (lf 24338846373)) (node (lf 20746823) (lf 32784836616) (lf 20746823) (lf 20746823)) (node (lf 64869095) (lf 8601229849581628) (lf 64869095) (lf 64869095))) (node (node (lf 19682827) (lf 13426109218846) (lf 19682827) (lf 19682827)) (node (lf 14641550885) (lf 7894518477127738) (lf 14641550885) (lf 14641550885)) (node (lf 10892381711) (lf 6625951021549582) (lf 10892381711) (lf 10892381711)) (lf 122599)) (node (node (lf 14313150027912) (lf 6344063994313744) (lf 14313150027912) (lf 14313150027912)) (node (lf 6556824359486610) (lf 14525079255052) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 114393) (lf 81968) (lf 114393) (lf 114393)) (lf 33484559065)) (node (node (lf 14864921996436) (lf 41434140) (lf 14864921996436) (lf 14864921996436)) (node (lf 17205014647962) (lf 58554428) (lf 17205014647962) (lf 17205014647962)) (node (lf 59095765) (lf 8175715893671974) (lf 59095765) (lf 59095765)) (lf 199973))) (node (node (node (lf 43330181) (lf 202083) (lf 43330181) (lf 43330181)) (node (lf 48059047) (lf 27692932136) (lf 48059047) (lf 48059047)) (node (lf 11964549641) (lf 8313701114325004) (lf 11964549641) (lf 11964549641)) (lf 31333388969)) (node (node (lf 9432439138292740) (lf 13770115551286) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 31855040165) (lf 27699223616) (lf 31855040165) (lf 31855040165)) (node (lf 13040393801) (lf 11289871009812) (lf 13040393801) (lf 13040393801)) (lf 61984976)) (node (node (lf 11416121877) (lf 7050087903559696) (lf 11416121877) (lf 11416121877)) (node (lf 10844766129644564) (lf 15971277393940) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 23374409) (lf 11429457447972) (lf 23374409) (lf 23374409)) (lf 17488499299514)) (node (node (lf 9996488740972556) (lf 13218583964700) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 25416264365) (lf 15352409923644) (lf 25416264365) (lf 25416264365)) (node (lf 15491736379552) (lf 8175716430542890) (lf 15491736379552) (lf 15491736379552)) (lf 201009))) (node (node (node (lf 70153) (lf 199555) (lf 70153) (lf 70153)) (node (lf 6587435529) (lf 33331146796) (lf 6587435529) (lf 6587435529)) (node (lf 8177645701662856) (lf 22316862476) (lf 8177645701662856) (lf 8177645701662856)) (lf 28087851)) (node (node (lf 38084231) (lf 17480969944128) (lf 38084231) (lf 38084231)) (node (lf 62738063) (lf 30118821966) (lf 62738063) (lf 62738063)) (node (lf 107153) (lf 38821908) (lf 107153) (lf 107153)) (lf 33484564149)) (node (node (lf 14592728181380) (lf 13764315330584) (lf 14592728181380) (lf 14592728181380)) (node (lf 8597930391455892) (lf 15347303339044) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 65385161) (lf 16239836553252) (lf 65385161) (lf 65385161)) (lf 201987)) (node (node (lf 15277240429710) (lf 58769436) (lf 15277240429710) (lf 15277240429710)) (node (lf 11197297584796726) (lf 9638992943112) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 124651) (lf 16243057784880) (lf 124651) (lf 124651)) (lf 212283)))) (node (node (node (node (lf 75397) (lf 214345) (lf 75397) (lf 75397)) (node (lf 22051) (lf 25811255326) (lf 22051) (lf 22051)) (node (lf 11406618186253316) (lf 11425699351560) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 62245573) (lf 32798468156) (lf 62245573) (lf 62245573))) (node (node (lf 27022144137) (lf 26213891100) (lf 27022144137) (lf 27022144137)) (node (lf 31590275755) (lf 7894517940256822) (lf 31590275755) (lf 31590275755)) (node (lf 58034829) (lf 31712139276) (lf 58034829) (lf 58034829)) (lf 62245549)) (node (node (lf 9575649051678728) (lf 66649155) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 5516420680164066322) (lf 16247762769928) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8600134121530516) (lf 11704364717092) (lf 8600134121530516) (lf 8600134121530516)) (lf 65400503)) (node (node (lf 9857674860046344) (lf 7472301445513240) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5660817756472759322) (lf 28369254448) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 114331) (lf 8317002870458404) (lf 114331) (lf 114331)) (lf 212253))) (node (node (node (lf 9705989) (lf 212315) (lf 9705989) (lf 9705989)) (node (lf 30783394469) (lf 7894103744345128) (lf 30783394469) (lf 30783394469)) (node (lf 27037191) (lf 8175711867140104) (lf 27037191) (lf 27037191)) (lf 62770855)) (node (node (lf 53287563) (lf 42810398) (lf 53287563) (lf 53287563)) (node (lf 8200149541) (lf 26892341306) (lf 8200149541) (lf 8200149541)) (node (lf 6020121941324106766) (lf 25270188046) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 66969323)) (node (node (lf 13380115) (lf 6766963657297936) (lf 13380115) (lf 13380115)) (node (lf 8527424342803602) (lf 16246153205772) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 108231) (lf 31717382192) (lf 108231) (lf 108231)) (lf 17144231350488)) (node (node (lf 79387) (lf 15415736553500) (lf 79387) (lf 79387)) (node (lf 8740173341) (lf 55412804) (lf 8740173341) (lf 8740173341)) (node (lf 48719) (lf 12942094393386) (lf 48719) (lf 48719)) (lf 197927))) (node (node (node (lf 10228231) (lf 200045) (lf 10228231) (lf 10228231)) (node (lf 31052354215) (lf 34135407656) (lf 31052354215) (lf 31052354215)) (node (lf 5912387943877871624) (lf 21511561228) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 33481411273)) (node (node (lf 23257750149) (lf 51211318) (lf 23257750149) (lf 23257750149)) (node (lf 25412586125) (lf 8952249476235328) (lf 25412586125) (lf 25412586125)) (node (lf 54894281) (lf 11289874679828) (lf 54894281) (lf 54894281)) (lf 64349875)) (node (node (lf 24333593235) (lf 7472850127589392) (lf 24333593235) (lf 24333593235)) (node (lf 32932981427) (lf 29973626916) (lf 32932981427) (lf 32932981427)) (node (lf 31769177) (lf 22860026916) (lf 31769177) (lf 31769177)) (lf 6885977045520137278)) (node (node (lf 9998691925764108) (lf 15418152481820) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 25416001708) (lf 16246165788732) (lf 25416001708) (lf 25416001708)) (node (lf 58981) (lf 46687280) (lf 58981) (lf 58981)) (lf 197939))) (node (node (node (lf 9808650761) (lf 211867) (lf 9808650761) (lf 9808650761)) (node (lf 22726658697) (lf 25011713076) (lf 22726658697) (lf 22726658697)) (node (lf 106187) (lf 6626363069977612) (lf 106187) (lf 106187)) (lf 62772939)) (node (node (lf 41754251) (lf 17481641819208) (lf 41754251) (lf 41754251)) (node (lf 62477454) (lf 30120394836) (lf 62477454) (lf 62477454)) (node (lf 43603) (lf 23929578516) (lf 43603) (lf 43603)) (lf 33484548789)) (node (node (lf 14430743) (lf 6766964731039768) (lf 14430743) (lf 14430743)) (node (lf 8470160919) (lf 58542116) (lf 8470160919) (lf 8470160919)) (node (lf 47691) (lf 6626916047021092) (lf 47691) (lf 47691)) (lf 208131)) (node (node (lf 30241275545) (lf 8737290388000798) (lf 30241275545) (lf 30241275545)) (node (lf 17071677) (lf 9776431897608) (lf 17071677) (lf 17071677)) (node (lf 100003) (lf 16244131530800) (lf 100003) (lf 100003)) (lf 208189)))) (node (node (node (node (lf 75399) (lf 210255) (lf 75399) (lf 75399)) (node (lf 87715) (lf 8739901728136222) (lf 87715) (lf 87715)) (node (lf 52791941) (lf 35676168) (lf 52791941) (lf 52791941)) (node (lf 60132005) (lf 31998401616) (lf 60132005) (lf 60132005))) (node (node (lf 7048439726935172) (lf 28496930844) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8245948021818506) (lf 8950598866604086) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 15146255222924) (lf 8175712404011020) (lf 15146255222924) (lf 15146255222924)) (lf 25166254492750)) (node (node (lf 21647138445) (lf 20438855696) (lf 21647138445) (lf 21647138445)) (node (lf 32662973107) (lf 29972568076) (lf 32662973107) (lf 32662973107)) (node (lf 61017) (lf 12941315307556) (lf 61017) (lf 61017)) (lf 66973367)) (node (node (lf 21649239701) (lf 7895063669542936) (lf 21649239701) (lf 21649239701)) (node (lf 25416259227) (lf 58489904) (lf 25416259227) (lf 25416259227)) (node (lf 128715) (lf 12941557522470) (lf 128715) (lf 128715)) (lf 220445))) (node (node (node (lf 18106885) (lf 211297) (lf 18106885) (lf 18106885)) (node (lf 6345029317903492) (lf 7261197358891048) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 60661447) (lf 9776968768524) (lf 60661447) (lf 60661447)) (lf 119401)) (node (node (lf 53302923) (lf 44123688) (lf 53302923) (lf 53302923)) (node (lf 14645748269) (lf 8741142436823098) (lf 14645748269) (lf 14645748269)) (node (lf 32132931215) (lf 8175712672446478) (lf 32132931215) (lf 32132931215)) (lf 62773969)) (node (node (lf 47000211) (lf 23123220496) (lf 47000211) (lf 47000211)) (node (lf 15719492147) (lf 55385102) (lf 15719492147) (lf 15719492147)) (node (lf 126687) (lf 49365052) (lf 126687) (lf 126687)) (lf 33355371)) (node (node (lf 15482395) (lf 14591636559900) (lf 15482395) (lf 15482395)) (node (lf 8740170269) (lf 61974124) (lf 8740170269) (lf 8740170269)) (node (lf 114383) (lf 16240641859626) (lf 114383) (lf 114383)) (lf 208167))) (node (node (node (lf 43848327) (lf 203119) (lf 43848327) (lf 43848327)) (node (lf 8104935117636742) (lf 25009615916) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 31325522569) (lf 5992632050796556) (lf 31325522569) (lf 31325522569)) (lf 61182633)) (node (node (lf 11839114384516) (lf 48842298) (lf 11839114384516) (lf 11839114384516)) (node (lf 12942525941900) (lf 27701320776) (lf 12942525941900) (lf 12942525941900)) (node (lf 54894281) (lf 8596276678510612) (lf 54894281) (lf 54894281)) (lf 8813030826419378)) (node (node (lf 28628560517) (lf 28491950096) (lf 28628560517) (lf 28628560517)) (node (lf 25414683285) (lf 114336) (lf 25414683285) (lf 25414683285)) (node (lf 31765017) (lf 8315216164049956) (lf 31765017) (lf 31765017)) (lf 34291178718)) (node (node (lf 10069198377858062) (lf 14594320924700) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17062723131) (lf 31999188030) (lf 17062723131) (lf 17062723131)) (node (lf 118501) (lf 54566960) (lf 118501) (lf 118501)) (lf 212277))) (node (node (node (lf 27015844487) (lf 221567) (lf 27015844487) (lf 27015844487)) (node (lf 22726396040) (lf 27696077876) (lf 22726396040) (lf 22726396040)) (node (lf 61707915) (lf 8596687921632268) (lf 61707915) (lf 61707915)) (lf 8812479994762410)) (node (node (lf 74257) (lf 55658068) (lf 74257) (lf 74257)) (node (lf 8737020433) (lf 34146942036) (lf 8737020433) (lf 8737020433)) (node (lf 108179) (lf 38829076) (lf 108179) (lf 108179)) (lf 17075377121460)) (node (node (lf 40185491) (lf 7470927055968280) (lf 40185491) (lf 40185491)) (node (lf 10915272581729302) (lf 15352403632164) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 63059) (lf 27960320036) (lf 63059) (lf 63059)) (lf 199949)) (node (node (lf 25946305169) (lf 6556683935967262) (lf 25946305169) (lf 25946305169)) (node (lf 50690208) (lf 5780425768183816) (lf 50690208) (lf 50690208)) (node (lf 27576901) (lf 25279625266) (lf 27576901) (lf 27576901)) (lf 211265)))) (node (node (node (node (lf 83595) (lf 212309) (lf 83595) (lf 83595)) (node (lf 5262036981152760836) (lf 8952244912832542) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 55937669) (lf 25268615176) (lf 55937669) (lf 55937669)) (node (lf 29150791) (lf 8387374836385852) (lf 29150791) (lf 29150791))) (node (node (lf 11278859) (lf 34142485532) (lf 11278859) (lf 11278859)) (node (lf 6588487181) (lf 8952248134058038) (lf 6588487181) (lf 6588487181)) (node (lf 16247379036300) (lf 8316999649232908) (lf 16247379036300) (lf 16247379036300)) (lf 62772943)) (node (node (lf 28089588361) (lf 15412515321872) (lf 28089588361) (lf 28089588361)) (node (lf 25146779283) (lf 28356665356) (lf 25146779283) (lf 25146779283)) (node (lf 36375) (lf 43597862) (lf 36375) (lf 36375)) (lf 31779433)) (node (node (lf 29167530645) (lf 30104666136) (lf 29167530645) (lf 29167530645)) (node (lf 17205151229098) (lf 55403570) (lf 17205151229098) (lf 17205151229098)) (node (lf 113245) (lf 27960844326) (lf 113245) (lf 113245)) (lf 217375))) (node (node (node (lf 51712645) (lf 218465) (lf 51712645) (lf 51712645)) (node (lf 8034429470852228) (lf 8950047231737896) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 10890808901) (lf 5991532539160588) (lf 10890808901) (lf 10890808901)) (lf 61198025)) (node (node (lf 3896777221) (lf 47212579) (lf 3896777221) (lf 3896777221)) (node (lf 14641547789) (lf 7261750335934528) (lf 14641547789) (lf 14641547789)) (node (lf 8389164252632206) (lf 12253580518420) (lf 8389164252632206) (lf 8389164252632206)) (lf 62511336)) (node (node (lf 3898878483) (lf 24465402896) (lf 3898878483) (lf 3898878483)) (node (lf 8201194005) (lf 14521860114452) (lf 8201194005) (lf 8201194005)) (node (lf 126615) (lf 25274907708) (lf 126615) (lf 126615)) (lf 66975467)) (node (node (lf 49100435) (lf 13218315528220) (lf 49100435) (lf 49100435)) (node (lf 11122667829094444) (lf 64077428) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 12391577405141072) (lf 31720003626) (lf 12391577405141072) (lf 12391577405141072)) (lf 204075))) (node (node (node (lf 52240007) (lf 199029) (lf 52240007) (lf 52240007)) (node (lf 14103629349) (lf 7895890987624492) (lf 14103629349) (lf 14103629349)) (node (lf 7614145052117128) (lf 11288800937996) (lf 7614145052117128) (lf 7614145052117128)) (lf 29153899)) (node (node (lf 10611334663) (lf 50364451) (lf 10611334663) (lf 10611334663)) (node (lf 16243074877580) (lf 8952250549977160) (lf 16243074877580) (lf 16243074877580)) (node (lf 107209) (lf 22855832596) (lf 107209) (lf 107209)) (lf 16271059509)) (node (node (lf 14588969297028) (lf 8953892301238288) (lf 14588969297028) (lf 14588969297028)) (node (lf 12943601780884) (lf 58540094) (lf 12943601780884) (lf 12943601780884)) (node (lf 56994457) (lf 22027984932) (lf 56994457) (lf 56994457)) (lf 33342017)) (node (node (lf 21650812559) (lf 17480549957660) (lf 21650812559) (lf 21650812559)) (node (lf 8471211551) (lf 16799283079276) (lf 8471211551) (lf 8471211551)) (node (lf 117411) (lf 25249216560) (lf 117411) (lf 117411)) (lf 213303))) (node (node (node (lf 20573393541) (lf 13424763366416) (lf 20573393541) (lf 20573393541)) (node (lf 31182899336) (lf 33333243956) (lf 31182899336) (lf 31182899336)) (node (lf 53316237) (lf 13487825772556) (lf 53316237) (lf 53316237)) (lf 48883881004)) (node (node (lf 6581132809) (lf 17484854656096) (lf 6581132809) (lf 6581132809)) (node (lf 20897309151248) (lf 34156379256) (lf 20897309151248) (lf 20897309151248)) (node (lf 6128138514200037396) (lf 32787982356) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 126583)) (node (node (lf 41758355) (lf 6767789364766744) (lf 41758355) (lf 41758355)) (node (lf 16929599868054) (lf 15349719791654) (lf 16929599868054) (lf 16929599868054)) (node (lf 6237280849675981850) (lf 12941289617444) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 216337)) (node (node (lf 13215790084240) (lf 8738252460682270) (lf 13215790084240) (lf 13215790084240)) (node (lf 98976) (lf 21510512648) (lf 98976) (lf 98976)) (node (lf 30722629) (lf 32795846706) (lf 30722629) (lf 30722629)) (lf 219457))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c81ad0c6c32a28c83197b2cb6a0f79ec97cacb727ca5f3b2be8ae20e54ff73c38ff57cdc9de2a4829a36f8b4a2804a172788a15763c9e27635f3331c8aa6037884e26488997cbc82a24c5f2b3558ead7c9ca5a29f8e597c8ce1a31e8e517c7ca823948ca621d5f1b1899dad7c5c1d21045eb72a59eb57c4c2f22dd83d60f083560d381c20a79edd7c3c28e0e54a1f2788a1d7c2de420c85f070ad82a60135f032dd830a0de83d17bfc36a1d8828a0e55efb29e8a761be5ef72378b397bccf1a0e646f70a68b4a36f9dcd1bcc6f229f86f57bbc2fa2af834d7bacb0e2c4874177bcb7677b5ee72da9ec9785cb122c09e1572cc11672c5ee32da9ead7b7c0fe039804d7b6c36e7b5c6e67b4c7163efcfbe7b3d0d63f34fbb4378fb97b2caca2e24d5f3579ec17b1c84e413d0de4138a457b0ce2238a8be17afcb6a2748ac22e15003401900140dd0ba40d5ebb03683257adc28e0c85eb33819c697abc9da2e35eab1849c79287c2b22875ea727a8b397a8c15e0135e9f26d89817a6ce1e3965e972d489c62e15e9328f831d7a3c0da0c75e8b305847171ccb7671c5e872a6899a2df5e8329b8a7e71c5e7f34885dd3d1d0063d15e7b3ce86e63f0d0ca3f05e7741d8f0f4328f0d79cce5279bce1a3848be179aca463c190de4135e6735489753aacb720f18b363aa5e630b787be7985e1b7868f31798caa22d6836e78e83a9797ce7e39e8be1796c9ea39e8dad3dcc9e23dc5e572788b562875e532788a1d285c8262855e4f2788a1541fd08241f5e4b0da875e0e55e470e59e433c78f0978fc3620b69da60ea5e3b720832104dcb723558eb104cc1320058135771cc927715e373738dda2f85e330a39dcf2779dcd78bc6261ce5e2b1898741789cd3a788cd462f85e1f2b5834d786d0de41b5e170c283c5784cad67705e0f0dd81c20f05de32a589de7785e0b41f8fff4208ffd781ce1e780cace3298e61436d0de4365dff3298d8d77ece1e0c29df718986f977cc5262f85def0c29c7177acca6362503f2d987aa0db83a9406d03e4359019410d0ca4105de71a786f9438d0d64385de32808322777d03e4358f09776ce823859dd72dc8ea9774d03e4358f35773ca0241090ca3c88395772cc4a3a95dc73858b7231e8be239f8d3a3a95dc30be834d76fc9e23758cde2f85dbb4208f4176ddc9e0e54f1f4358f1d76ccf324378fed76bc2fa38b86f976ac3627179da70e59da33cc90de3c65d9f3859d9b3779d972ae8e59764caa22df44470dd83c501bc06e1115d8f2d588262865d8b2ab8325319cc663188a81761ce82760ce2e3aa40c710a8c660315d7f2fe8cf975ec51a2f85d7705681ad75cc7e217e4f773c58f49180cf764348f8e1805d6f3098a1237e50af3d390d23e385fd3d9cf663a690c242b8d2975acace3965d67335815a166852d758c16a2ce5d5f2b58351755c4327555d5b3098de92e0ca522958b81755c26e1aa9ce9754c1461425d4f3b28f49404d06a4045d4b3d78f49745c9027455d4721988c9750c26e74fc0820ae5d3b3138be174dc86a0135cdb3d39cda17e5d3332f8cf574bc13a07d818574acab62a05d270248a120b24e673428be1031c0c612b4e573958a563995d230e0837e013470b107870a1f68779747c5c63625d1b0df8741745c9262ce4f9f43090a1208c8062ff89f6208491b109808e1ab847d23ec91a23e8b393c5d0ce3e74ee73b98f15744cb2e24d40bf02f8a81743c0c62a05d0b33d85fa736909d741c426021859e11b4eef3bb9cdb4348f8d42ac4267364ee33b890a93d7d0ce3d75d03109809630b84793b4ced23d95cff20380be25c8c5a21d5cfb17e8f5e4338f8973dc42630a8d9e11f801e19550973678de93f6c7e617e4fab3d890d23dd4ed73b58fa91dec38a04f85521de85063b28fd93baceca3ba4fa3202809630b88453dccaba2884ecb4338f7131dcf624348fa124fcf5e3b2909631d493324f8b0a24c5cf323989353bdd06a3bd5cef430900d73acd9e1965ce7109809630b8475738d0a23d4d0c23d44ceb2fe8066112416f33a816e14b5cdf09b8d9e1c88659423ced24238ba9736c64e194801e2ed847d735c41e0288489734d0de3cc5ccf2918f3a4329051732c09e30e8489731cd9e3038de52e0cb6a2e08ea62cb8975408d0ba4085cc32da8ac62e25cbf2da89a2237897972ece8a3a18be172ddc760f488cf0dd804d230c8ce29488c1337ccde3368b3972ccad20d55caf435903d72acb4a27f8392729d0424328f21728cb460e48b7e727cf1e4359071726cb6e21888de2678979725c5121775c932188981723ce823ab49bb2da89ba2d48b85722c8de24a5c870c99c833cc90de3c15c7f2b5835543acf4242090e971ec36a1d887150d6ccea2ce43470d68a5a0d1473f1cb816a14b473b1cf8b361ce5c770bf83720f45c5f2d983627175c730de83c571bc7a671ac6121b95c6729d8a56718c11e2315c5f1ec9c5b0b983a9057c1560578b39715c26e1955c531058445) (ReplayFast.packedGroup 6 0x842a11b29f834d845cb3224d61130228c26211610f06d83ad842cad6841ccaa39861032118c1e24d60ff0f4a0fb07781e20135c8b2699c8983dde1a2df60f3044834583bce163a960eb0448355839ca763a960e31908dad236ca5229e8351004c8da0045cc71af9cc61b460df29f8355836c2f20d560d38348a01835df7e834dcae833d0722df60cb1ef836e80660c72bd83a578ccab278c60c302b84f12b0cac22748b91730cb527305e7779da00582fca7626160bb0b79eb582dc7c67eb60b30b681b60c7a0733c3a07182bca7e0f160ab32a8e5580be02e28060a740788957a4c89e22689f67a460a32cb8939827c1b20f4609b0298125825c126824c02e0ae608f3a09dd5822dc76013608701f807224c608302081ad81fc8ea34f897581ec37a0f460772f18de581ccf3a40c90d581bdec23a9606b2058931819c8e624b60630b78325817c84e257605b3068e5d728c8e22ce430f0c39ca1815c2da0d883a5814c6b213f604f0bf804d812cb322615f6772b901e3c38a020c78db228f9f6537ec8de25d4def37e8bb637b60472b18b91810caf6257603f0bf8275406d01a225603b3b6905980dce2e775603332b88c180bddde0c7602b12385e1809c48e1c060232d38ab22e1601f0258c2e11f60072d1a0157ffc6261bc5fdf29d8e617f1c48e1bc5f6780188997d4ca763975e8723c8b39799cb522e15e3f21888b978ccb4e2e25dbf01d807e2865d530c39cdf02c8a81732c83a7935cb73068c1e3948a7622e5cab0238a21728c30201350df3729dbd435cb5e7ff50d32af9fc5072cad607250cf2649f65432cb4a7d450c72d99e3d430cb4a78c477b107877942ecb7672d50b72779ca942ccb5a728509f1a19fdd424c9ae799508b2d69e8501bcc0601b50831069d51419c69a73750071329cc933ac41633a43af2d983ad187c42218746231088621186c422186448b1068489121c41a121450b1078509141c41e141450f107850d207c80620744431058441112c416112495f2d7895d280c9de28049fb27789f90edcb660ed43a72d983a50eccb660ec4e9f2d88e9d259cb5e259495b2d78959258cb5e258443f105843d3edd0063ed4f2b4208f293b3d0c23b3500b43490093d3d0d23d35063434909d3bfd0ba3bf4edf4328edd414d0ca431502b43590293ebd0d63eb4feb43790513f2d0de3f248db3fa88d9417cfea42d4fe742c8fe52ead0ce2ea4fe34338fe12ead08a2ea505b4248ba92bfd0662bf50574188afd414d05a2bf502b4178afd291d0562914edf4148a45236d02a23640133b780113b3cece004601b0b983ab2d983a9805caa22dfcb5a2df601300e8659285cab62d58a15772cb727725f8f2b59f8d724c9ae72444472dd8445803c3fa7b8482301a882173ac43273a5cf71a99cf5723cb72723447f109847d11ec42611e4847202884536bc9ea36b473f10b873d09dc9ee09d4473109847111dc42611d446f109846d12bc42a12b4b8f2da8b8d2e2cb6a2e24b872da8b85289c9e22894a1b2788a19288c9e2288497b2db89792e4cb6a2e44877203887514bc42e14b497f2db897d25dcb6e25d49832db8981261cb6e2614ea72dc8ea53abcb723ab465b10c8659197c432197465710c8655193c432193465310c8651715c432715600b0be9c7d0f3cb760f343c32dd83c10f1cb760f143cb2dd83c93accb723ac5e5b3889e59759c42e759416f10b816d26ecac226e5c772dd9c75801cc6e39543d32dd83d1800c8662a05fff0e98af62575ffb0b79d932a88b5a0c99e767645ff723789357fccca63945fef01c81217fac9c222f5dcb38a9dc97f9cc4e32d5fe32db88622a05fdf1a29ae57f6ce167f5ce5a3989fd33729dc57f3dece3cd5fcb38581357f1c34e0d582a27b75e0f2dd9e0d7f0c8a22a0500f0c286f93e7ccfa3e7900d7efcdb23955e972da9e957eec2fa0d441cb3858e5a3988dce77141c307081ca0135fb70bc9c717ecde460c65eef0ac9eed7ebcb660b683a97eacb4a0a39e497e9c98e7d85e8b1099e897e8cf0e0c9501f432901d27fc9de0a39e4a72989fd3ffc0e27e64ff71fa8ff60c94f433d08ffe1fa5f9f1208d221754f2f4018f2d7e6cb4a0a3831a7909e493cccf3243785f23fb87e9724cd5a7245f9731b8d893e9d0c23e95f933c890e33c383193f3d0e23f35f8f3878e617e2ce721f09ea97e1c3d60bc8b7607482560f080e603f83722335eaf2da83e67ab5f670379f657a7cb723548ea629d81da7a75d832dd9d81724cb767245f83068804d724c1e67245f7f27789fd7dec28a2d28dbe7785f7727683fd7dccb4a7dbc28e778422703782257dacf1e3fc5f677cc822240790ca3be5f632138899773cb4a7735f5f2b58e597d6c4261b05f573988c522a05f530a69dcd7d3ce163965f430a6839541ac6c27d086c53b6c01241a8ed97d2cc0a2f85f470b68321716cb661f29c59761cb727615f430238475799c862799504742090453c0d0063c0502f437902d7cfc0e2610432b)) (q (ReplayFast.packedGroup 6 0x36f8fb5626d89a15198958d4c08611b61f387c8f358d3e0f60e9415f057a0818d2dc9e0e660cf3c7a0cd3eddf360a6904a3ed86916a3c4ca6a363470b79f0b2a89f098d0c03a0b2633f2d1828a7ec633b05788ce06b63376ff99de1a29ad98ccca921bd632f30884710e7c0820b2438f0e38ae60e7632b2588adf2b78b7d8c9ceae3ac8e2a797622732ba2258c8cd8e25b8d7d8c7c08e289631b0238096286631735489b6362597f209997d863c9a68636313263a005108c41a10886e98c3cc823538d898c2cf3e40d8f3a2d981b62138ede8c1caea25763032138edd8bfcc1a37a62fb2ac8b4e8bbde4e8bb9e518bdc37a10062f37949e4e09ba2ef02482b98bac9d632b88c98b9cc828b8c49631a62df3558eb23ab8a5638a8b0e2869e523099e5d8b6c98225f8a7a2cc83d1763cab676348cf020808a28641c38b081c28b083ce0f2830623362d77b08eb1073c1c6073804d8b4c10203a804d890c0868905e7779d9eb5863cd522378d8a25d8c823268a768634d5f7758d5e3ab624b266a2498b3c9ae3548d898b2ccae362627b0de83c9689c5666a9597f046a27965ed97e65e867219a9a2d65fd97e69a867e68962c77f387158b0c3720bf83c58afc66e1b9603f0dca03d778c28a77862bb3468d8d3ecdf360a687621848fb17c2c28a2d199877c29efd3f1d9863f1a0c98adc5121ce62b32cb8ead8abc37e1955de32d29de188cc2de88c604f0c1a04d8aac1d20f25ee32d49ee18a9c28e2a5836278e5ed318487be7b499858a8ca922a993298a7c1d20f3629b8a48b8a8a5ca562968ea98a4cb122c3a0ae7755ec72d79ec58a3cd5635f622b2d4a2297dbcb4a0b79f6d8a2c3627eb62872ab80da818628307983c9661c2e68a04fc776e8fc565ed98619999798a0c7be7ac5e3b0b99e3a80660b3213a0b189fca023eccfb21a35b73643854a6dc627b32b89d623062773818e02551627355e8eb655c6267899a27689c9b5e15d98d589dc536158855e6376273151854a63d62678999aba62c85526a6626789998ae15a9aa189bc536159855e6e4626b151854e6f3626714f853a62e626314d856263b625f0998311896dbd664385526dc6257023a25330a847d893c2da78e9fad892c0da76460b3036a0b1313cc523138a81891cb42280532f2a28a962a3932d890cc22169847d075c1d60f043230b7832188fd5fe1f2944188ecdbe49d62374b08eb64ac62330b693fd88bc9b22e350471448745147c51e2f84fb34118fb188ac9c62e3594736f933961ac2de3efc6121f08e0e7e28fbe1b957db61a97da0829945889c86226b88c94bcd2f253062230a283214bcd2f24bd621f1e186267ba61f33c783994bcd4b24bc83ea0fea1f24dc621b3a78d2235f620b0b694be3ce8f0e7ad6207791831d87ce20a88593ea52c8a9688182da0d894b22a5828e49b94ce36f94a28869fae3ce8f0e0c780da87c621b1f1a1da52b62172b19e95882e20a534a21338b8135882d3ea88294a682e8f06734a0ca52b620b86c94d186dde1a86842cf03583190b0c2ce00782c17d9c0e20da9fb1798dcd285552f34dc94b279892f64bc94c688294a686d94c60a38b4a3879e0252d9f6649b83e28845f67036908a2669f65884c28e2d293ea0d882da88187f236c8752395839632a8f225128f0e038831d882d4c62d88e0e86d82de0a38b4a7ad89de3c18f0a3c3904e72b90762129f7e2df8816262887e52da1af2b38ca622e5e634bd92f24dc8b4a0a39e62531917645e94d238b9d867758eb252b8b0e2cb8e7a3549e260da94ba8828b7e262898e52d882a86b620b2d290723c79cae0e49f7e05d8816344893986bcd1224a5e634dc828e4bc8b4a27794b288294c653394d25298b5a381a0ba2dc82de3c18f0a3c3904e72b90767df8b7e21f94b679893ea0f8a1ae49b5e63798a20f86c94ad882dfca53462070d8a1de4306203273824d87fc6421898df587ecac67a661f73fa8f19774c3aa7748a0187cc9ba52d61ef02181ad87ac16601361e70798985878c7867c086261bc85c21ce61df1d487f1876c7861fc61d72698d857d9d0727d99075874cfba3c161cf356a1cb269897d871de263a961c32048b3986fc0ce23061bb53194d286dceb653361b33559c8d86bc99652e88de42461ab0378221869c176205892d868cb422df619f3548975328cca2395619b3598eb1865ddd63ac9f4e3988e7e39ea1933128c0e2f8618f7978ea5862ca5a2959df5861c08611f618312384f185fc49213b617b306a1773348be185cc48e13e616f0359d91416d05a404881d358ce2e358a0b5831c1b6831896132cccb2398616b1498745859c1b60e960b77979dd552fc36e82d52f34bc92ee2a894bd4bcca962a292f1858c0d67fe615f3818e45856caca7a561570d89c59854c3620ea614f21d8a81852cbc637a61472398939850cd9a37a613f0bd812984ec15206b61373a08ea584cc2fa0d5612f218897584ac3620e5612703c82f675761233548ea5847cad6) (ReplayFast.packedGroup 6 0x4edd2223ad91f94eccb1a2c5a3cd4d2d3b24ed8eb64ef459316497592f2cbca12a804d4c9cc5612b530f02b80a617645930018b1e2c6904600185922dd941e4c387c6554530f2dc95a5001c00629b8b7229c8b0229387921e3975a55596665da86fa1a7869a794834e4b5930e4ef95965ee93254b5cb764d2941a5ee92d54c3c7c64e6954a4c397bb0a396795dad5562c58a6e2da8a722dd8b022939769599d5562c58a6e2da8a722dd8b0229396665dac4061be86961a7869a5da9e520d4a38e6a38409599c7e25aa560b06d9665555cb722dd960a5ee92ea508d55650857bb5828b722dd93fa54995071f19505587ce5a587571331596ff02b84ad59cccc2142566b4079f61598d3d24f58eb64f3564b88d92b9186c61a3e990a1587cb722da961e5ee95fe3af95f1587cb722da95a65668eb65685607550953a3ad9545519cb1e2c69e29502d6e65c884b65bf517301d812943ac05a0e296053f6d49a3ad949116ac16616a45f743a8e9d019c38a4d8400700180661fc45ab2db8b7617084ee08da3c9001c06600185925198005164d6625c6400751e8fda45c8066001817614c86622da8b7616b851214585924d7840610c8a7229381120d484ee09b82aa12384921978bd601345932db8b765a796aa8f18f4e3e385f607b820a164a3ca16a4fdb3f6947a3f68b6a5668fda2dc95a63f68eb65688a6e293a1053f6c0662c78b1a50287423f6960b2dd960a4fdc7ba1ed87ae4fd560b2dc8b7658295161ea9405582cb722dd87a61ec9415519c0663f6cfda5cb540b29b8a721be535f2da8b761025173502935e1138426019800605d8b1e2c6960a1d286a218c96ae2c78b162da8a722dd8a4e101840a0c5835207b823605c946645c560b144935d581cef6061540b4d780662c78b1a50286a61448749502c44e2da94722938b7251f8a6e502535f113935e51e540b3ad8e5a51d535f019844e502935e1d7974d519cb6a4d9cebe524535f2dc8b6a4d78ebe4d9540b1138b722da945e3af94654bac7ca1f09409019c0661e4844e1aca3de51e8a4e29b8ec2396949945ccb7229c8a4e49a92ea45c9ede0d440675b780665c656030279d09555c7be55545ab2da8b7607b840a58145932da8b7607b81f61029665110c17614085b5019c66214c80068f18f4e3e3879275c85328f18f4e3e39d7d001c532198964a00187925c4960216a859219880663d38f8e2da8b76582844217f81ee10296a1110c6620198f4a3b284421669611110d66a59c4067105806e10f84420198bf2300961d59ae3d23309771582d60a5ce97021668bfa330966a1109d4e8f4560314c96425808f4e3e397c18f4c14614257135c496425c4964a14c800616a85925ce97023308bfa19880528eb843d5c4c6625928532014843e3d38f8e00187925c49d7f2da8b7617f81ee10296bd5c4c662014843e3d38f8e75f8b6a2dd81ee5c45d7f1f885f55f0c53217f8b6a2dd81ee102962d5eecb722da8eba58acec257e4fdb1f99785166cb6e2dd815258a400714c964a5c68fda198800616697b9587cbfa58757bb14c964a5c68fda198800617e8b6a2dd87d65c4c40a5ab56631f6974d596ccbe75f5657332850958ac22a8f2459b07b85fd001c41614c8f923e28f523b2806e10f844200180520198b9a2fc8c022fe961e166850a2489711587d61e5ee4fdb5c6964a14c8fd9580c43e58084413f6d65219897c25808fda10f560330096622fc965a30196560148066580a3d258a57c359486621108fdb3d38f8e3f657b70289d095a5c0ae0134cf732e8cf5587d61e5a597c25eda3d3284a38d73eced2122448773e8485742cc42122564b59296dd2e5cb962e89d09592e3d259263e30d484058f5d06e86863d3167844e8f4a3d68f763db8f68e618f7cb6a52463db3968c7a78d63d73af87f251e638b377a3898f4cb7252761a32a2a1a18f3cd4233b63cb02981e98f1c05e10f576b5da971a13496dd8f0cad639863bf13484d660b63bb2b38ad604b63b70cca25d8ecc05271463af7388cf93bbc5fe3bb81898eacb962e88cf98e9e3a6677867e6b663a719a866666563a3213898e25762ab0f8a2a98e7c1e67c0639b29f9dd58e5cd9e1955bf767c9aee19c9bf5352daf619c9bf921bcd4a21b89758e4cb5623789a6344883a24a638f22b8c1201f88458e2cad60ac9e55816cc0a816416309a8162013638726d8d81786ca2a28f8b7e78683a98e0ce0631c8e450d2cabe03f82ae0d2637f63d9aba15f9bcd6a3c23a091892d64bc58e8cb59076bc984a12e9b41607c02200f81ad602d81e13484c61369809607d90613584be60759076a3980d630d8c26c2992e1589bc9630e37e641855e630637f15d856a6b2637b01d812d8ddc6d209b865d8dcc01600b82bd70dc4be1319ab96efdbbe70d9b1a15b9afd70dc55e1599c356efdabe6f6857a6ef636f01ea36b3088475834ca8a83463673c090858d8c3da0f161b72a2a1b58d7c762432635b2688b858d5cc2a11c4fb7))) (q (q (ReplayFast.packedGroup 6 0x35585d954fc7ba1ec953d91fc6d23069c9d91ec49213d5e3b0b69e3a806866a79e647704688c991ccbbe2f68de991bc0e20c9646b021a411852cbae8526467707867e6be63a78e99ae66fb867267a646331984ad4b8c7021bc8e26196522b4b880de48a645f0238479916c08e90563778dd86c1915cc0a13f645309b865938dcd9637a8bae38d644f335852d912c42610b85ad911ca4e286644311385bd90fcc2211e643b2958a5a1be64373668e8d90ccbb22f38de990bc0a604843031bc87020c0865990ac2da8594d4b35299f5909ce2e3ac64232938b39907c48e174641b3068c1e289486b21a88c9889cab68896417308847d904cc2a11e606f354a06d517c0d6517640f35681da25f62cf14485d581bc4168b38b2e23a8c9681b60c383084fd902d5c652f955d901d9464c0617332ba171900c46216f60c383081258ffc44e86063df26ba3dd545c0ae04a541710986bd501c7b21ea95154fdd3f65019415762c7aa0b69d4e7209d898fecc823269e5d8fddace89a9b6d8fcd4e236f95918fbc44e13b590f14b8bb211f419f20389e62a04193064819e013427718c8275620d90e27d98818facbb22f08cb509dc2ee09d5ac36f09ac215e9bdd846ca5684663e70bd80c96f5c43210a86fd674dbc26f589f667463e321a80c9501c7aa5015133029807204a512f44b913201363df356a12d452c6d21af8d9e1975147451914a01363d3457916201353971eb87a64e563cf0c283cd260c1da3598981501c7a61eb94057b4c36e7b462230b7a22172dcc0a72d4bcb10a8bc94bac7b64ba63cb1e487f1834cb42834626b14da2698edcaae818612b2d1a129677cb72677635b2d4a3598d8c2f28d862a302aa3b58a6caae8a862570f8a29d424c30a0f144172dc909101bc41601b506710c906540ec2922a88b42280903a7349fad835ca8a2d0a0d5774c2f277451cf2ac91cd86dc3ea8a661af1aea255843c60e1c7850216e869616d535f189845e116935d78fc3f678c5dd30f69c7174ace2a3889e5e7898ead742c9e274a495b263884e2565c9f1b486be3678de5718c3d60bc83567839edd6a3d1ca3b09211677c9e62038ad63858a81641da721f69a4d602c9ce24b57a72ac8b4e79357871e488015cece168f057332028bd62ee8abe2869e4e0ac8de95cbd80a641570f32a84f95c2d6f66df85666d656f714d854e6ed56ef2b4880a2038cae71855572d2955558bce2e58b56eb1f1a10d5b2c9b65b056c763c991e15098d95b0c812203a19d5afc80a203a1ad5adcb428d2a1a15aac36a43056a32ae8a1959ecad6279880e387962f0be8a81587c7620da8395585e0067279efd565e1b60ea55570a68362774551b41c908951bc76e51b547f0a499dd51dc30a1c0546f0a68b4a76a54672b59f4d4d7c6f2126849e7489cba1d052d726b9e3d473cb4e28650c32a590c1336cc4a3368be146dcc1a1b45007585972129ac7f2040440f5e9840e157857a5ce440f5b5856e5bd41035da800652c92d65948102587900608e9611040c0065da94b24b58b6a2dd81021029005040c0065da94b24b5965210381022da94722db946e2dc947e29a8a4e46d91ce263946a5a881162328eb6329947546dc0065da94b24b596520909005103c0065da94b24b5965246d97225b5854615e9702103973946dc0065da94b24b5965246d96e614e856e5b3840e5bd51b7001976a52c92d6594855e14d97a65c2840f5199d65040c0065da94b24b59006001976a52c92d646d81021039d0a29c8a4e4d78355103cb6a2dd840e40151b75559519040d76a00194b24b5810259e959610c8632065804e58b84fe32a91b55a8cb6a2dd96a1040cb6a29c8b76293808204083525a8c406401567b4b580ea85f562f08e9005587d2d6001976a52c935e401551b5ba9786157972d473d7325bb51b72dc8b6a46d51bb3538d422f851b747391b63ad91b94b5e3ca4b5951a7429a8d565c0065da970e52c551b1ae8a6e293961d4b5c0065da94b258b92d61a8970d4b5d6aa001976a52c96b615b96c658b89225b08b022938a1a4b586a65c352d75da8a4e29c834e4b5967a00194b25aa96b614e96a258b856e5b19d662dc86c65b2862627d96be56587ca546570f2c78b1a1d08a6e29c86fa555972e5c397858f2c0065da94b28f28476021808e01e9a8e58bd6aa5ad856a58b63cb29b8a4e30a961d3f6cfda527569f33b8be1401d6aa5ad855e5a7441b10690053ddcf76188578f02b81215ccd732157978d5e9d7a65c885665b9636b021a3695c3c56e14e970d8f1cc165eac08611d570f5ea9d665c362375c685725dc5e2b3648621594de2a5909652157963578ade2a5b5856a5b95e2b15885765c85d7f5318ebe5345d4f0db9fad742cb6a2dd840a04484055f0cc165f05a8f2da8a722dd8a4e8f857c313a97bb01e84755c4c4e65c4576b5d687e25c6561758584ce5b9566731784ad584d71a5b784ce584554b22c8129506e27255d45933ad9441001c0061fc8591) (ReplayFast.packedGroup 6 0x74d804e03d88bd9a6c27a89166970dc83c1819c3f67b948370458ad22d5882676389c220d88be0a89d36065a06584fc34e84f83459a4c6aa715668f3038e4a37a668b0fb87fd92cc3ee045a4b1449c42610a84ed448d12644887be44766870d890b18d3c3622a78b468d360cf2a78b46833a1299a0c78a200663b98e9a2999fc37a8239c8e29f85ca0f4652f215a52d058ceaa29583560d380a601d816199ec07a11ecc1611e66770f687fd99ce0f2044891a13b666f27b89e20b2666b3ad9501999cd9e194666335685dd917c6ba91765c72fb841a207900a3d8637f08298014d7df360a6904a3cb838d287e37e971452b2af8a1d126d35e189873a1bc86be1b0849e1269f063788dd214a8be1997cce614b5bff6ff9c1e1999af9996c98a56566572af8b5675666533ad94f9993cdf65a88de9992c6961618722987865a00e990d991c05a0e28185028c0a212266436ad9af21319a9198fd99619e9af98dfe63e8df855e15899318dfe63e64285768df663f15e857e15998f5971e63e97198b2160a37d971c56e971663f6b398c615a9b0d98eda4e1349a7598dcc66853663338386ed98bd1ba35f662b0a290c5989c26a0ae4a3727889ea37d495328d895240a662335688dd0ecd06e0ec661f007801a1c8858614b8bce196661b224881d985c58e905661367a99fe1a099958d7c36a8d76383276a0457c4df120dc9c618cace1684261ab0a3a24d84bc28e4314c9f0be8e1e6f54c873278c867974ae75648ebe57b43b30ec83ae28c8ae5831d02e734a12d40dc69e37d4f3f17ca1a928acf3e8ca903628a8965732c1b6734902e3ac8d2283154073758aba73253f750193f58cecaa68e05cb72b39cb5891ca8a89160e3389a0e144cc22a44c5f1f7c89f1d7a4caaa7a4535f109935d8c2c9e28ce60bf264a30980bca9680b5e1b7ca8d5604d8e7e3618d127b056eb82f8eb12b7c7c60db81b626596ea7868add983cd8a2418d7d97eca9a26681b697e660b3509e35981c8e233b46a71a9a6033678df57f7ca527f763d7265a5ee8f565ff3a0a0ed97ec84e2b765f73248e5d97ce38e01f88463098e5d97bc99628f65eb346a5e726f8935219cc8621988b9978c98e57265df0a4a0d1976d5863af95c5975d5a2974cebe57f65cf3448d8d435c99606d8a9a422884e41b8ade40b90d5972cc2a37d65c715c98b9520ce1a398526349880da52065c3305a5bf023847d96ec49613e65b73068df596cc51216e595b32a84fd61ed87a082995996bc9ee27a865596acd662375f2f2709f2d2eacbaa37065a731e8be105cc52205c65a33c18325967c0d60c9659b2ae9e55965cca62306043073824d7fec0e27fe4a3f40b9cd206d83b20eb8a3e81065933048d81962cc96962658f2a79f45962cc7e2f861c3279a1c1961cd1a24d65830ce84f955fc99655f4df327a8df131ccc720379f32226958e505c84a86749ab10c941525fc4ea36348df07689aa237897d95fc8de269893595ec5ee17c944995dc896033835137ecd5a37e61cb237a1c9924c9e22db88de269886e9245ef72db9ef595cc83e28663df237a3dd722cb6e23789a621b9c8a3448d067a961cf237a1cd95be3fa3448d7d95aceb64d1656712584f1958c916240897584bc1b6831e0c628f8965267c8de267a12d957c0ce7ee4adf3cf9cd240d906e2b7895d924e392924486326988de21b8b6e218a07e7a98d1220a9c897a9cbe272e9ea52b9cae62df655b90995118cacf3e734903641ba329250c94240a619f23789a686765574a2899655965532378415953c9b6867654b0908d8d951d07a7d863e7128a3e57a8ca660bd9ea1950cd22176653f7969e25837ca56837653b1d994b194dc28e2805f7b0b69f7994cc02201182b98a9c7ca8a9652f216a03994ac4fa13b8c9a11f65274178f6d948c08e11b42770a78275947c60e79e48372b482ae20d54071ee9405946c9ce36165171898b81944c3620a2a24d943c4c2580503f734903d942c43210b873992cc9c292c507b4089079941cd1a16f6503177a4ff02e84ad93ecc1e3069e4d93dc0820af64f37909f4593bc176033825993ac112096487f21f904d1cfccd61cf64e733c96c615685726d65c870b69c860e964e3270882624b5fcf7f38719937c0a601364db2738259935df6a0e664d30b682e64c242770df8275840e10224b4bab2ea90bd933c9ce24c64cb378883a28964c72738251930c60e1b264bf2fc84492e7c6222e784498adcf1e839c1820e64b831e3a2b520dc83676f88ce8c6809926ccb8235489b22c28b0e839897592ec8262ad9d3603b88bd92dc82623064b3069825992bc83a5e960a7829907592acbe234188e21498ced850cdee2cb8b0e850883a3068929929c76e4e850cf17c90cd756ca1a7569e51928c9d6363649f14485b5541c7ca541649b53e8dbe577649726ca021924dcba2ce648f2988ea588bc46616c5d372039d357ffc48e7ff4b8335489b288b8b822e1648b38b8ea5921ccae3606483)) (q (ReplayFast.packedGroup 6 0x49b541788382e62a289de2d687be0dba0ca5658f3a2658ede50594b9715c7d61ffa68a4bc5c2727c9c2687694a636c917645e94ae7158c1a3039e824fa81624bd9f6e4dc5e830b987be0db8d569968d79715c9f27f28de63669f29709dfca37b57534bc87fd221e21270994b253193722d194c245d917a52988864fa81625d492f676782de53381362959d2a3789c5669d83e249ba24a52d88327938b0e7ca5c573048c9a793944a8a4a79e0f8926d709d4c245d917a9e18e162ae9fd55d4d4a252993722d1917645e81624bda7b63c3a34641d94ae3a0a08e7a0a67e0de8e220f8874e49b9c56709488752994c245d917a22197520aca2dd709d08a76394b55d4d4c252988862af917645e94a27f694ce3f1a20d221e20e53192f62a893720b98b46530917645e8b5a1efa0ca3cd8f3a7348f1e4148f0e3f0906e7bfa006528898a76794ce381a3b61bb9f965d49baa70a8ede1308e3e221944a7098cae52d5f9736c8de23748e467899f959fbc2de9fadfaa9f9de427ad67e3388865183ac3ee83a67df34e8ced973cc9697367db286a7d737782b99f4c036012831206767cf2ae8e619f2ce162b38c8639867c72738d899f0db421349b299efc3a641b8a322df67bb385a01a8f06197385a19576cc7ea76c9c5d2d3cac27af8b4e4bc61ab0d88a9686a5e3b1f28e0e0b78e721849e399edcaa288867b32a882de96764932d5a49182bdf2a04d8b3682b67af76ea0c90f2c3ce0f28a7e2cd9dd5870c042012838687067ab1d886f59e9df8a0da87623f58f2a7d067a32f18cb59e7cb460b78aa29678f0e41da006422899652da55252e679b0359fb19e5cb460a2836a1d89fb1721c36e7216793271a0219e3d4d23ae94cd84bcb4a84b624f38382e61ec875639c9edb1849ed978ec36e78e5f770d8a24d78cde327dda0219e2cb5e9aa5e0b1fa9e0a86867875318ec25334a2f28b9ed59e0cdca78966b30a2a6b178ede3a7b5677f801898a361677b021a7661ab81ae244803a0b282ba9ddcabe793677326f88b98c7cb568c74bef0158bed9dbc1269dac02a06b5e2b0979e2924fcc3a24f5a1f9da9a1e15d9a499dac5521529a2d69ecbce37d5a7769e8e3e69d4a0724686b29d98df69938a068c667671aca25171fc11271f676383e90b99d7dce6288675b0f99ded32ccace3878cb19d5de0245c631f025a31d424d0922cd9d819d4c1d28f3674f104840a9d2c2f281e67472d2828e1ea875e431674303689920874f431ea8f42832673f2138992259673b8d98f3d9cdcca67ef67330a39f7d9cbc1d207088ce76f82499cac37a2ce672709ea71d9c8cb4a94d62b30a29f920e356eb8ac96e99c7cdde966671b2d2828e0e461f72d88b4a277836a7ea8e7287d5f077c19e519c5dcd28544b932b59f110fcc3f22e4422717a8225042c10a0d4671337785299c3c0ce757670b1e187f5865cad686564e3044835192ec1d289e48370bb9e1d09ae70a2cc8b122709d8e938883609aa626065a4ba7c1670b2cc8b12270882e068892d9c1cace2325b3b6ba9b3a12d9ba9917cc2a917661b10c842a1bc4bef2fba619735c37a3a08745420cf5e3b29cd62e8908124fc93e12267032d5882624a66ff8068d799bec1e63a98b2e2cd898629e83d19bdce1e2b59f8e3968c0e9805d6305b8cd6758852d9bcc1f20c7550f1ec87aa54366ef9b893f19bac43210b874d9b9c2f20f043b738182e61ef8aa606d836e82f83b59b8d44236f94359b7d89e07c97fd58bcb7258b5cdf0bd9cdd9b6c55a6a6623b4aea23a4ab63f38fc95a19b5c42a10b85d97a8c2ee7a866d3354a0ed9b3ce1e84266cb3879d9989ac9de7ea8f2e2915aa36a8a26e89a9b5d6a8daba6c385426a866c72a583620a6a24d87ce156060a1f1984e1567689f41919c01e197509f984909e91946831a09ad99b0c66e6ff66bf6b986766fb66bb8f08c0e51966b70be83521c080e6045a63540fca3240f8f197d0cb4a7d066b31db8b4676a66af35ca0199aac84e2ab8a463b99d359a9ce1e1be653b784a00a01d82c9874ce1e0be86fa2b59e9a7e38c0e87f41630f682f28d881620f35c6f3f09c6d7acdeb2874a221829dca22f85df73879df5806ddc639ea0ed661c28a6614edb3b68f817c5cf428065c033448be16c5ca9a213898e8298b7d6b8cc0a3955adf1198d1e16d9a8f06681aa0135a430c299e70f19f160f4505b20190595a7d90669b532b1d7a5393ddce163ac4ba72e68ba63dd84494a7c922289526327989ea2c88b265a7522b48a926203880d64a7522b48a93293e9cc122114b932b28b912e7cf7a3d48fa62e759e33468931664c0c612b80c22a0558b6a391f922bc8ae7ae55835608992562467f00a801a04a466b69484b6690466719a867e678868219999e519ad99219a9b1619e9add19ac66a1a19ae1664d992666866e66b59e319f99e219d9a1519fc68a19f8672700656b95a9341187cd9218766a3006851611d669f2cd83d17aecc1232d5d372aa9eb903dcad2) (ReplayFast.packedGroup 6 0x88591f983acad68428a7e83a653747e8b4644e651f0db836a44759870fa87fd067e21606791f949bc3de49b419f661916206787aa0db8ebe8e0a536947922194dd5960b499de488651f67782d238587aa2029dd647c8b0e5a8913a09e875e45d419f0679119661cebe488819e44697a70bc99dd067e21647e97a6661913a0b48ebe0679faa3c79072868a38347a898e26296be476419f2dd9222385819e2ae91f1661d13a8e0a21647e8aa23af8b46488998647c8e167669185930c80a009804a2ae8b569f69e4d5e9c316458a4c25e9913a9d191f1930c7aa0b691fa44e875e9d18b4645d91f298a827a9c79185925c9d65af63839fa91395e9c80a009804a473a7d65e9631b0d89e467d1620f1799ba586ecaba387819d2d3cdde2d3617b2af8a192d3cabe2d35afb8cd99fe19c9af9839c4ea99e5fa73878b760c2819d63eca9a7e958e363885621529b61638d8fa14d98e134dc7668394d330e6821e0d7a09d2e8cd322e88d35825cb46585562b58aa5d657d607393c838d58ad62a56960638c68479399cd163995f5b02386ae11b46a730a86a5643c5861a587226435ee70ac9d8d5f2c1f65f25d0f63c98b614d98d941adf5a41a5c6b3468d85531d8161309a95530ccaa36354bb079a1cd2eae7229cc8bfe2ea54b72cc8929528c30a6798b3680d537738ba7ca77550270b79c6938fce2619086f92d3c2b228847f70bc83d671c43f75288e3a743a78e52c8e3e1fd94b62d383f62b04e3f5288e3a74387f638f937640983169e394ba92592f14dde22a1fd52fb27683f1409d4a274387f653092fa2d48eba27194c538fc7f69e494a274387f65308e3e4099375530e15a1fd526f2d49ee538fd4a274387f638f92fa409ceba4bca22938fd4c238f80da49b92f2409526f5288e3a743a78d38fd4a238e9d0e38f8992409a78e4bc4e3f38f94a1409c7f67b8926d38fc28e2d28aa64099f6238f831a777a535409d0263b98319406cb4a2aa901a9cc60530f9a381533c30a387a025528d4a2533602f0a49f457a3ce1e8415e832aa9e8d798ca563ac5de706d899221382da75fe07274d5d0f3558eb22959e961fd5b332d4a065534e31a89454c71fda0224bc8b8d52bc42a10984f1529cb4a7c354a388587f54fadd0e98d53730d890c145dc36284a9da20ea4fcf3838e727e28fce3a751733849f5d0d6c35a1d347f71fd94c525ada9219c9b31221cd9e9a447f72219d7e52c87f686e8ad653494a252b94b67099de625aa3c27e38a7e52984ae02b937125ad1727798ad670994b645d917a25a94a612b97120bd93730d583ee4dc926e2d193e925acd7235d8c922b59c260be8e1e7a684a21be87f2367869e2f88a361e79cba1c885de4ec8cee25aa635779d17252d89ce49b87fe4dc8b464fa94a60be8e1e1c043b306da5fa97b83b145cd1727a05c273868c7a39857531aca35545cd4b65128ad626680de45c8e567a697525129b3e5c4984545cd17645e91728f092f73868e124bd517351294b6037899a07b8c9239297526119b3e5c484a20be917204a86fa1fc807e367869e37d8b569935b3f6eb9b3e12d9aed5d4d7c261154af45d917a221a1ba7808ca63868e1239589be4bd54a345d917a221a1ba1fda10a82a8caa3868e124bd89be1fd888686e8ad675f94b28428a7e83a926e38794a653494b61ff93ea2d193714fac3da42293724fa9e6241b52f7363a17a36247f722194c64bd9d7e52ca1ba5d494d252887f652994ae4fa87fe0b794b24bc83e2377937249b8e562d18ca689294b552bc7f65298e0e0b7917652c87ca52b88024bc8dde395a0aa4dc8c92855a51e41a54af1f287521e1937252b8b460d8a15684b90c639c8f36530827a7b38aba3778a221c5a0aa739a4c11fdcaa252c8e1e7819d9a52d94c24bc8b421fd9de64fa9c2680b5de703380e2512a0aa32aa05220047f73879d9a4bc94b20c287f6779a20d80bc2da80b831e36c8f067a69cd286294be52b5f73790831d5d4c886534888653192f686e9d7e5d4944a2a894b27dc8c7a3248ca652d80e282594a60b793728188b463c1a24a734926e8559fda4fa609752c944a52d80e245d917a38787fe1fc92f27658db23728be21d4917645e86624dc879e0a2a33e72e85260c6835e1d38f0a1838fae1a35f734bd8e5619893720a2a0962ae8e623879f7252960974bca0955d4d2f652ca0aa32a93727dc94a63878e622ae97517dcd17645e8db20b7a7b67dc8f0e53090762ae8dca375a006398898a3868d8e85d8d899e1cfae3c2629360b982212d9811883d4b23879d965d45df377c85dd825c2c26605fdb0f887fd7f5c0768255f971f1a629738c3ee20052370fb92353eccdbe3ec5c570b099ed505dce201b4887531888650594b27f2a785709c28e4dc54171f589f270992f2505a0ae4fa541770992f6715926e88494a60b7941637f8e0682394ce52b9e021ef836e52d899a5655c5727c9c55709e21270994a645d917a05894664fa94ce38194167a0e68a)))) (q (q (q (ReplayFast.packedGroup 6 0x8d2ce7e9f743b326483b18cdca969cc62eb385a6b9051c542051590f8a4990d78ac67a78a629f2a5a7218a4c696987627b365a68d1cfc5961cf60f7169a369501cb5650156c35b080495b2d6ca0125f1f0129f1d358cd6290960e3069a505046c11a8ba55071ee9505836c6ae02382b982cce1a315a3c1812cbae2f18e1a322a7ce37d5fbf26f9dfd7ebcb4683d5fa79ce90897c3c4a61c05e7f01ca1394e1c1b21409e7d4c1d3060a3938576dce868385cb32879c5316f83f56dac072056823e06b5b435d4a75d6cacbfa714414705196716bec4c28a45aab2d5a57169edaf615c98b5608da7a6089b2a1369b4169eda7a13084c66125a7b60b84ca6ec5a6769e9a669905a7b9f09a91699c4b612f9bb15fac6da6b653b72ec9a7947acbfa8ec51df2998b39476c67269951d30c292e145ac112757514735981e65ba4ae335982f2079a6fa0f48a768124a2f2b583da83642971d886121ef836e0b9a62a7dd8ae228b419f2d2817e0a58391012c04a451819e472a1b262f51571e180262f58bba88786265cc8de61b09ffe9458475451c04a45193b686c819d09fc27e3b35153264a0b144fcaca0ff512f29fa08d44ace060b7904d1aede4e1ae8a19440e74e89e50d70dea08e29f99e5419c3620eb45f71f28e0e17da155012c04a47ea216484495b4218f02087480b1e287f1012d212256911247a9212067895a2de804200d804a44081ea44a9dda44ba536102915244f83f23488ad620296be47790d60b482e6469a6a68749e9a28a85de41987f1454d12e47a96be45483f244e51532658e9a0ec91d944bd1028f4512b0679dda1ff9809440c19e5e99dd2602404b4469212455895a06791522a891ea2658b7a2f58bba94da4c22df9076421901e3c0804a77b9dfa7c0841237d81b21f594ce440821e1fc8e561e28c6e4bc98fa0609129012d1ea930819e4678aa22658b7a94d8b7e41d8f0e41c9cae41b8b5e009804a01080360b7916a44b912a277884e776904e383913d45acaa245a828e47c516b0b7a59e7a091d245aa72232a9fbd455d6be48451532568b7a47aa53693096be2a889962df906e734802601282be2de840200d812645482da85990d60d89129454d152447915603697e9067c19e46c57eb0a397e95a8ca7e842495b067895a46c4a2b2d596a1256ddda6aa980a9a291ea2d7a49644e92228e0916244691da0d882da2a8a006213906e734902e7eb8e9a3a58a2a2565aab92e83e2776980b4728ebe4884aeb348a73d28acaea41343f32d1836226581b628aa0c69ef419f06783f248456170fe9ee145ecb467c343f36aa83f247e5123202881260243f344883f247a913a585911a2d1836a2a7880a2039afa8058eb6262898e48891da5bb917a6da83967ec8f220338f0e22f9f462958a5a45883e23aa5b6b09e828e76391f16becb460da880a20490723c787f21d483960e6828e05d91f2602cb56602517b1d99179585d11244e91220fc91ea2d18996446910658591424615123448a68a0fc51236aa91fa1c191ea4449afa72c9db66daa2124485db772c89962a78b462df906e76d91621ef9cca38b919d76dceb64885cb32658a9e44e8b462df906e28f91616daceb644f5afb99d83f16aac3f2451e22a0fe91456a9db8a6da855e6aa59e30f582f28a751970f582f272c43f3472919644e83f24515963074a6e50fcc9da80883f244691f29d1914e45858e30369fb162fceba48856ef27381a667856bb2d5973158bc9e62038abe58b51970679589456c9be346a701453cb527ab5147202802620480422d49e9626e89c62aca10224a8d1a06b510b760830a9a7510303680d645a50fb296a105067c19e44091ea43ea5fa453910a450e3ca0fd510b265911a44e91070da8b4680181821d9a34943fdfa646550fb88591fa47aa216440819e2659186446a5365859139067c19e7f2922143ddafa8cd867698f419f06791ca456910a62f96ee88591ea94d90f6009804a01080367f6a51e44791463879e061fc91521d4898e801961641c91423c79d9a0e5828e45550f743f90fa43d830a7818b760da87f286e91061d492ae263828e76da1a1456d6ee44298be444915a7f6911d456e21647a8e722a88e0e1f0a5360b78b5e0daa382805906e41c90da3a78952413a3d20f896b9442d8be885910a7f6915962fd6ee885a53652f9cd241b91fa8e0a0155bbd11a440d14e99d9102885a63647a911294da3d20b991fa43596be476560b3298129463d8e26af9aa614f98bd462ca6e39646836ff86829af514f06791c9440e6362b5a21606791ea01080364639102462967a7e9914e07a840a582518f658a63688591ea009804a01080369b3919643f89968ca96ee99d91a646391461f183b1658e6362b587060098bd6012803699d99620be8e1e7819e9a1be812a19686aa0d4596343f91ea009804a010803607a914665887c67f291a5658c1b665856bf26f96bd83de0f68546637067a68a47263d3009804a01080368f465fb) (ReplayFast.packedGroup 6 0x4e86b22988e5e016949a168c44a5db813a29880025c18186297a2e2143444b05d8b222788b0633c844a9798fa1112ccf2168413b05d8b222c1870a000970605d8b222c1850e1638c8235d9ce624b405b0009706112805a10781391fbc5960fd413b04e84b65b6405b04e84b65b6844a04e84c61308186000970610b817627989ee1fb96865dd976e5839766016838a01e97c2182975e2fd9d3242985163bd804e74b80a659b47ef04e84c613080025c1960e5d285865f09765112c5725db853204e84c212d84b25b6a36e583441f16383f504ed6fa06180025c186625a1805a107844a1708c56097a51e5b6976e33a87ee3d596763bd813a33247ef1988bfa33a87db32fa3ad097c42e27a89e6097444b10784491ded6e21349791112d6da1349765107c44a0009706107850e12c974a1619ce6168c5a25d7444b0009706107968612c842e1de844a30aa6a21f6960d112c38a15a842e27a89e62e78be29a887da588851a11247db27989ee01e96951dec50e1368b0605d8b225d9870b24e860b2c889e22c18fa22298935143c42e27a89e63358c222f8441f315841e1369765107c41e583444b2789ce64db89f6586441f12c80025c18bae01e847627989ee10b80ae145804d097ccd67d2418706180021729705028c4c60284187097805e198818610785325b6966e12d81f642b843d107c0025c185c65be4187061825f000970610b8ce2107866227a96865d99756112974a99286b217285c65cf977a59b96fa09786da13180a231d861d112d7565a180025c189e21d4856a0e287da11285ca52c966e1fb81f648d92f1112c42e27a89e611991b9107c9ea2798c4a3058be1063c5860fd40d32988a6603441870009706338842e10781861b285c6063850e112a51d061c722061444b27a89e630691b9107c0025c18ce210b86d2171818e143856215a96e1063c9ea279a191061c9ea27b8a62299865e034c5c61c0400305d818e00080d21408186107418f000844a06380d1143c4f26999449063c69614f8502063418735b85b9000c44a14f850205d80021a58186939405f017805a59f418711280021a580d21989686016976210ca1765d9818613496d9061c21214f96da42ba4bd000c44a10c80d214f813e05d8b2227a89e62c181865a282121438cd285d968e24b8c1e2f88c36317968213185fe3bb8f920009cf9143c17614f85023ba418714f850205d8eea5d8844a03481860e29749061d74a04f805a084853e0618ef63e581760fd843285d8cd214089ea27985ae1198be2317976614384c65be450f1f98609112c50e5cf418f05d8d6e93940d314380d206386965cf418f14f813e5d296865dd805a0e2818d034c0d219896da14f805e1128f4a3b6843d112c53e04f8eca5959775034d686143870a5cf80d25d2869e5de40d3143870a5cf842a14089ea279844a1de86965e48c561388c1603492622f8978a3439ce51dec05a14f813e19897765958f7a3d4877a5b6444b016973e14f813e198974a1a597762fa96563de8f5211296d91decc02112470b5a1838a198870a016853e04f97ae063d6563e08ef6063450f1408b2a2c9860e14387521c3874a1de96853bac5ba0fd477b1d4853e1408176198838a4da85ae113935214f813e141877a3e085f243a4edb12d96f9332c1f60624ba72c9a48d143c50e1c497552e7c4660fd450f14f813e14396da5a1974a1ac8cca5de450f14f813e198805e143825e5a1450f2e98b9e1434ed711883f5332de2a3b58f7e14145a305d8b062058b2224e40d320581762c88b060348939107c53e0fd40d35c1853e97e813e109a17603484b2138960e5dd8faa5be40d3109a1765c1853e97e8bfe201813e305841e27a89e603496865dd808e1a88cca5958476987973d034c53e018880604f89e22998a4a09e89f60d48eea1a585a24bb944a107960e5cf9776034825e3b696553bac53e04f974a583977608296563baa64597ee5fa20581762c88b0635d892d987cd923de908e30d8e6597ee5fa5f0817616e65fb5f0881605d8b222c185a224e65c70a39315967c44e0fd657308da42d94dca5e29288c624288c9028cc3a028650708f85b585dcc4a85d562b58aa505015c892015617727a89e6302a175939c5b60fd64df2c88b0624e6423020a66d1aac9e227b80761aa82c96edc07227989ee054a4dd6dfca4a908593314e9931156db7e15698d615598f5156c5821569b5d6dfd90a6db85526f356c793996c614f9b7d631e4e66ed58af62b856215c853e6ab58af62b98c614d98e962bc54215998ad947c56215c96f128dcc1a28d562b38e962a9258eb65666507568a49758a8ebe3ae95f18ecd4fe3ae95016ffceba4f546831a0a6be6ff46839b086816cac06e6ca9c393eaccca5808faa1425d3b3899d3963fc26e0af588362098fd743dd0e8ec9ab614f9a9d8ecc5621529b5928ece82357495328e8951786d6c27864057015a5c58e0caae7d1636b2ab8321454caaa4544fcf1f08fcd)) (q (ReplayFast.packedGroup 6 0x39a8b0e25887521d8877646c91ae55d95120fd8a9e0b98e062e28b7e8d3906e41c907606c8fba72b905217885de7cd8482145956a1ba89e619b82ae0a8a15e2f28c6e7978d1635f4b8b2628f763a08b2e39a8eb21fe8a760fb89764a2899633a49630d8a12a7d0827a27995e655a9ed254d468f1658e6a06d8e8255485860f1e212548405f0f1805e3588d5606d8e82258a4261a349630b69f0a3dd828a39f8e822c391b246b95769639f7a3c3956a3aca2d641d8a5693ea77d1a3d4128d194010f1c05e06d8d620a28d563a083c61a3957250e829690995391a3c05e06d8d620a28d563a08e6a90989620fe868e1d894124a283620b68f762e2a3823c19cd20e9a16606c96ea33a468f2588d5601781b63588f760fea4260a28e8239a8b8a2ab8eb21a383620b69f463c19cd20e981b25ba8cea8598b9e4a2468f2ab828a39f8e82457916250494027b086128888fb23c294363eb868e36ca4ad2e2c28a55d94420a59541258cd562c39e622e243c701781b63588d56165941e3a095520a282963b6405f35581b61658e820f1879655487629098e825548e7a194805e54843c7358a1b616581b635583c63a095723dd95f225895de1d891f647e828a39f8b2e2c3a4263aca2d654e8a5693ea36a3c28f1e0e3817620e89390f1ce822d18ea23c79efe55483c641d8f0e9eda5590f1ce822cd8b2e801898a3ac8a7e29d83c625d83e29554ea33c290729eda0063a88edb90995213a8c98a2cd8b2e9098eb229f8a760f189760f89532265927d358cd5606d85964c88d624b6a1b64cf8b46884930a3a8907286d933e3dd93422a78b362cb8b7e2628eb229f8a760f189760f89336265922d3a8ce824c58d624b68f764d08fb24cea1b64cf8b460da876239e8b0e3c7839609e9e627564d633a0931639aa4264c285871ef85867aa4cf72cd8b0e2ae9d963988c4a4374beb55c943a57c8bea54e496f0fc896d33ad566575953250c8beb1d89ed12e7c29649f496f35995c9258ca960daa7a9105e61a46641b71658e822cd8b72537917e4e094e246191820da81b64fca36286d930253e8b462e792762fa8e2e0c283d206c8cea348896e539937653f841653b8996801906e41c902e3c79cae259896221288562359d0a53d819e8a7a33636d8dba41644174e0859653881b64fc8b9e2fa8b368d8930286d94fa49d830a0f48cea25b94e62cb841525bcd2206c91824618e825378b0e0368aca266906e421910640b8f020fda73e08794ee05d8d6225b8d1e7fd4ceb9098beb49d8b368d8930286d94fa2d18e7a2c394d60b78cea3dd8bea8928f0e5399076805899626794ed2fad4fe8a1a36a82e8bea5394ceb3a881352e7c5965388b3606da2aa4fc41b716594e24e08e825378b2e2e794e606d8cea4c082da2aaa21253587be58594fa7eb898e53ba54e3548cf329d8eb133ac1b6165a68a53841b72e794e616594e24e08e825378b0e49d81b681994fa2b2899a41b9cd283294d638ba19a73294ed332c01e04a41b70e8859653881b6321c4021ff41b72e794e64c092760b689b253b899221381b675f4b9f26e8b9d2fac27a53d8ab67564b9f3a094de2e787be88494d52e7c59653894fa1fc93822d18e82460918616594e239e8b0e1d4879e2e792769a293020b68aa284b90c67eb94f609e898a2ad9d5a3dd8c862fa4b9f3a094de0da8b2e2c98b0e2e79d4e83290660ea930253581b60b48ad238b9fe253b4b9f2d18f367348f1e41b839a84a817609e9d8e53da1a2262a5852b2cb4642245971658aca53e8ec27f294fd2b2c5962b292762c39eae1658aca49d8e8253793821d787d64fc87aa4fc93824be930278ca12e53d4acb165938207b8e82537875e1f587962c38b9e4fc87aa69f840a0ff8aca2718b852e7c5967f294fe2e78ec253e4b9f2c39ebe1658e821f587964e09fca2c39eca4c081ee537875e39e94e60369f9a53d8b9e7f5983d31dcc0e3984c03788a2d52face7a2c39e269068d8d2e7cab275649e72af9d59229c08e11e45af16b882389983f51fbca9a570475716c9aa20fd470b17c9ba5168c5ce90945973a081861f5879670187e26e945879eb8fd5132c292680443f60c84ca6f241871d5a4a504ecad67a640674fa8701017c6126fb405b2988a661be4003000805a1f987e25e0405b198805a04e80660178586736843d000c13a00097061fb859606186620168066017813a161843e3d68ee2000970610b89ea279976e2fe8d7e3268c8233d8be1165c18604e8586198805a019805e10f8f5a3b880025c1944a165879235f8f561c29692361944a2c98a623a9901210b851a27a89e616897be20897b23048be22718c7a58a45a327a89e627885a11c2cbfa34045a3303a5a6379458701996d904ec06615896d9019c05a168813a5a180665d2444b15c979d04ec13a06180025c181762978a62112870a5db850e8b885861ac8b2a2978a622998a4a308850e11d8c6a006807a170a44e0d487860f4a2020ff9a751c2ca4a) (ReplayFast.packedGroup 6 0x55a95364f2933a20aa1da53d482b2d182de47c91ee9ed8f063c39cd241da15680194362628b760f8837a4aba24a26595b25728ace32992d62678862726897281f882a2c183be798de6e2a05e3399f9cd578acf0e9ed5e2379b9e01746dd1a7888ae644b9569788dd1a55a95360dea70a4f2933a53da7b63c39076801a2aa8a092ae26595c975fc1820e35d1b7469d5b55a9d2f74b9d4f5798ec25645d2f7768ae5746dd1a9c29569746c7fe4ce959250d95364f2a6b253d5d0b266910573ec9964415cdb06087760e65bbb0609bb9732d0863c08f816eec5ea63d512f44b9c716ecccaa33d5b9f46b91361d791c16e6c6f65385b972dd8656193a5ae36aa7296e4c4b66cd5b8b699982201ea43d6e0c08611e46f74e0875e537466f1bd866e4b25b7739596296dbc0e29e55b635c2a2d20955b1b356a2d94d9d47a4d9949d25ac96a66c5af73af950119cd9ee6ba86726fc5aaf6739bba19e9b9d6a9ccaa58a5aa32c48749151daa66ab85466a85aaf6ab9b056bccbb69e85adb0fba0f15c2c8125c25acf1388c5693f5ab363585d56abdaa614e9ac56a8db8a14d9bc56a7c5366944977203881225d80496a6c2422005a7b0fd9a776a89a7669e853a15b9aad69edace1559a9969ddaa289b857a8fd455b15683f5689c6327464fd31c69fa23f459c73538c7e36259bf056852d669ca527d4598f35f85c613c598b3208be164cd8d6361590b10b98d563bcaae94458eb34e8d85637cd863128d8d5c2c80e5c28049635cd5a01291b9632c02201182be26a58c70d882da9f9a71962be25a62b993a14f9b9562bc56a14e98ed614c24e60ec5ca361455b156983a614853e64c585360e9b9215a98e960ec56e15c854263757675d9998d5c2c9b625e42970a28295512d70a51257bf00b80160b257b398691a15b6db9e6b685666fe544b5129ab5474c48e474565759596d95ebe43a795454f62b854d5e4c07a5f0a252395578b66f9b8219e9b755e0e4165b1567f59fa29211f56c75b198c55dce3567a28e553d5d4d2793457f1f1a12d153cf56153857e9b6454f62c854e63556db5b69abd5c2d70a5dc577b632853e6ac57736a785426bd57674ff8542669571b88d96365c685665dc576339c836e1f1a2c652f575f2b58db27a657570a299955cec24236156f762d84ce5f456eb6ad99ce19c9b9d00ec03a00781ad5b6dbda1539b615a5c01a8d056930ce968f01d82b95a2c2fa9a9568769e9ab55a0c5726bd468b1a299ce14d99bd59fcbb22eda01214b56770db9fce832491b305891959bc29266556575959b1a14d9b99595c542689562330aa185586df269a9550f01e846d51fc54e675544b5bd9b594ffd9c666e856666253af0228fa54ddcd5a875535f060935d4dbc28a2aba0714dac21607f98794d4cbae81d531f1e283f54bbc5120fd52370b68aa27eb517f0d382ee45250eb917a0e63954347385805e77540ff0fb80fe0d150af18d8dad429dbb21339af1416ce567c986c61b28c9275787925ee50135ce9fd25194f972d5a145369c3ee044a67213b8c1613e4653194a6663699f5d3e0c182089495b256a1a13dfc3520d182f21024f5762b9ace6db854a6424f534fa86fd3bde4d61fa4eef54393fe1e9940d3badbba6ad86766e74edb2b38e167fc4ea30c2a0fd358ca623379e6d33de0aa4bd8e6133acb567bd4cdb2ae8a8131dcde27944713614982a1c49839300c42a10b85d52face7a39f8c0128ccf1a28ca715110c4421c64bcb005a0912e7c28a9e64b8b3279191258cad6709449f12787011bdc29a0a2931d1a3c98e7fe466f0a493ad017e21201745970a48dbe67f41b731d9e99017c05e19b92d23a093a206d8e7a194939218485961bd8f76385913644e8b7233d459706d805e19b8e8239e86524e8939218489624b493d21a393ce3f1934e2d68e060b785964ee8b368aa92462e28a562ad8eb24f0a24a2b6a6aa35493c52e2c05e3a093a239e86524e481b6184866e258913644e8b0e35581361ba9d29258d2d21bdc2c251f93c91a3c05e4e48e824e885964ee81b686d8fc64d3466f165805e4ee913a44d866e2cda3624d381b63a0a2124f493a23f1939119bce7a3dd973a8ba8cd9017cb36017866e8d881b61658e825548d5690995221848e7a19487621e59bed19bc05e35581b6165866e1bd868e47291c29ee468f19b859606d8d56017868e1bd8e82554876239a95a27b48ed91bdce8239a8b0e909a0662fa91fa47da1951a3cb0e507a06650e466f06d8e8219b9412458915e0178d5639f8b0e3dd94421a394023ec94362afa2d61bae4fa35f8c123039e4d1a3cf765108a9e3a094120da876239e8b0e38b82fa1bea45227986f650d466f0178d5606d868e9098f762d18e822cb8e6a19b8f1a3c79cd241c86ea2df898a3ac8a7625d8cea2638b2e3ac8a7625d804a39f8e8239a8b8a16191ae258955d2e2cb2e3ac8a7625d804a39f919a54a8963973a2d51baca322a7a15255d87be550466f3dd8b4639e8e82))) (q (q (ReplayFast.packedGroup 6 0x188826241563137e59d7e0fd50470de90454c1c1e69d2519709d82f20dea74a83f81b20aaa70e0884f530a6930525cc2f22b58e1e25c9e1294e919627b826e3d463073838b6285582e67335d2f38782fa74b62530de99e538ad05a884a2528568e298a4c75e55d43df0f79fb538ae2927f28e2a55094420d882e61ec959689ba2da4ae62eb17987e98b6d20a1f5958a2628d5696a95d6361898e3448d065709ec2671a0b58b4ca5629fa4e18b1e5028b3626f265899a89b95d58a4dfca57c626f95495c138ae2527f295f28a4886255d875e2188ae201299e248292ba575957635581367ca8bea265836a38a8b0e2cb8d1689b96b635f81763259eba24e62938948ae26789fca0fd877286c92ba575957606089960da96b589bc44e3558c022b8804a0bc8a563888e2a0428e6689b849242e81b283e85c20a785b60d481768a0c0ce256626f30084f21758c9a75e625b14f8399042c2aa042602f2a594fe510876e0d8a02e7909f41894e2127f293427f2a1b2550a7ee55d62371049091777cb4a7ad9dde8cd547738b947588bc41244b61e33ac8eae29fa69d875e08e29fa07986de3721b2619b23d89122ce619716c9b8216e619300b82ee853615f16ca46a16e613f102a13d69ec5b269e454f153a4e5854ce6635f6087821933d851c432008804610982be1b2610f263942980ee03a4b64a330d89f4228c90c9359cd660129e2583cc7d61db9b9940fc3622d2839640f9dcd827c75e55c60934a2a7ee49f5f6b7d09f6a1fa608755ca7ee54e60771d79315799c9ca79960731db94f980ed4129fb94017fccd163268d8d44ac9c69614b5f2d78aae8a189922138f0640ba30644a5fe37f89ff2804c1362959e957fcdff25794ff70b787b63fd5ff7123a3fe7f18c82326862e2f8851a6ac5ff37fc8eba57b5ff32bb95917f8caee75395dd55ac75e55a5fa30da875e0e65f971dc83f57b4c3e692e5d5b0de9a415afcd0a78d43570bd8355572ce6636140ff0aa80fd56cc9b690355370fb978553dcd163258d8d4f2c7627e553af076816e177533b2cb8b321d0522b017a03547bc45e13f4aef2bb91ee6cc95dd47bd22a88a91ed48ad1ee26e83fa0fa92ae47c95ca4ce943677995b147cde9629489c637e51ef2bb95dd39dc28a7a04d5f363892a4eb89352facbea3574aef07193c925ccb76327967a2e4496f8b0a0fa0f3485b2bb8e7680e82ea216904d071c1c625c8ae67538e16775805e47c91ee07241c725c896e071503706aa10d3aac9ce34696ee8e38d8d25bd03625b82f20f68eaa47b8a76867804a058496f40d94f650d922a909a68a348896e4ab522b2d1922a3cd8f1e9a292ae34d914153dd036416c05e7ca503799d9d5a2d190367e8953650d858683294f63cd9cd23c7906e41683ee4ab8d362b283f67b495b1416e0ca3cd9ece3c787be0da8b4620097861d483f659da12a0e6871634d854a14f827a18392ae6889ada1ac905948ad5368329435478c0720494d370da8d3525cc9722b98d563dd9d4d25cc1c625ca2124ce9d5a78187f256c91e28f283f648a9d0a4ab522b8849d5a1fc875278195b27f6a62250da5e20b6836a2d1a00641b90727348f1e815839a06c817688080ce76451e31c194f61e7a096346898e4dd95c925ccb7a25c9f2a04d933a47b8b3639e805e29f8a7638a9e1a867898a27389be012a0064ab8bea7009086441a28e3c083f63268c161e485be48a87fa05d821e827840125cd33a75695368d194f625ca3ca7f683f64ab9106265899a26295b25af9c926719e0277f91e23849c0125ce34653d8b7a50d87be48d8c86262a0ca3cd8f1e1ef9d5a7e8836a2d1a62225c83f61d9839a59d81761409fe23418d120129d5a47b95ca79b898e78095b17f8d4c29339ce61535fd310088017f3c4025e15fa339c95ed7e1c9962df5f8361485b533dccaa2b38cf525cc79225c5f533469dfd071c1c64f250370be8ad6387a6a67a687f206d8d9e40d5f4b017a0ed0a1c9ce7e141c70a1956905cc196239838207181717cdc1e6012878e7cda50a83e5c033419c017cdc78e3469f0b06aa40174be6f61be42870a19d2d7bfc76e53d5ebf348a2cd261c98601242870a19efe7af9d867565eff8749ebd7bdc9be9214d1f2f88d1e88b5ebf7afa1b27565ebf7769ebe57b5ed33469fbd7afddd22d1953650d83628558f363c79ebd7b2cca678092f63955ebf1fca68a1d4878a4ab839a06083f50a1d3ca0a1956920acd1a82142870a1882a7af8e922b95eab26fa5cd0a1c28655a4d0f343851a16e42874ce882a0a1a1e20b09eaa7afdd8657b5eab3a49d5a0c29f02387870217394f60a299ee3a699f9746cd1a35f428720a9d1a4ce427f0a1827d746dd86756a1da7465d5b57b8eb65795d1b3878b7a50d94f60a29e021fc87fe56c8752100a12a9888f1e57290728c45cd7069a5b14b5c1d2880899f0659f81218c78e1449cd520add5a20a886125cd6ee346a0e27ef8fa1218d56a86c95ed20add1a3ad95e6) (ReplayFast.packedGroup 6 0x52692ba0e380d67e44e2b0428e2a57f461b2d491290d9c9c6346912a24a817616288166e89bda6af90b62fe83661868d01423c10a4d08262550503f510a75a5504ef72718931234c8d224a4afb0fd81824ae4a330d8836a50342639fb826125cce2a04284bf1f5a495042e2163bd810a28c8afa2a38ebe1eea07212f897253e44bf12f94f93d4c116275a7052bee2162be8a323bd810a4238f523af8e1e5da967a0be8c9e2b589f21f5a09e55c813a780903e8f6508f2be8ef60428e2a3d493f68e09c5e0b98f3a3af8fc2827957239c967617d85027e7a6313d4c10a2a38ef52bee21628c8cc63bd810a28c8f522be87d610299052beca320428ef63d49f961d48af93d4ca8e2d28ebe1ee83622b587d647d91fa54e8e0e71782e676a8f363ce9cd209e8f1e3f08fee0e681767098ff2524a2ea1b983f6183878e1b196be96c4ef728c810a38a8ef688591b64234ef78858e2a0428a323d492025da8ad627c87d647f8ef63878c9e0be967a04e9e028f6957a40fcdb240f827a7848352102823a97c8d0693352031d795793bdcf524fd87d62d295fa2a2a38271782e676a9cd27eb827a3fb8ff2527a2ea69c83f6102898a346a6223638ef632995c547fce2a0429445465c7221be508f42394453d4c9f23d4919674b51b7511836257e95022a2876e5d790c9465ccc63d4d4463d4908f551946e5404f538858f513ffde6e8f64f5351183622b58b4a1f595fa55187b27178f367348f1e72b8fee3d4949e3ff87527e587e66938afa1024fff488921a0e6a2ea05d8ffe0fd4f53842a0aa29f8db29a68f513ffc78e14485ba3428efa8f64ff35a88f532b5a4e21029e1d3bece1a3848e652becd1a7354a8f3af943928cc10a38a8a323af8e2a0428a32885943a1eea1aa4cf4a335119346201c28e77d44bf51b9539118c7b61eb9509088c99a5ad421b4fa81e671d41df63588128798049042e2162018e2a077810a08682223af8a8a2d2950255e829a7928f1e52e90727e195d9088c21a3af92c248692220a1421b83c82f257e957253e836a39c87ae9e99f4254e8f1a3878fca71e860e1be410b04281de2018ebe55c91fa47d8b924ac87ae086949217c9ba9086cad670991f647e8caa842a0aa3848dda78d98d63418d7d042c80627c810a2dd967a3278e1e0bc8ad67a482aa1be8702757862e129810e97c80722dd94ba4fa9c02937410b20181de38a821a55e95461d7836a4868ad64889f124b087a62a28b4a52e95da2658b7e5ad907205d81823c783f67928d1a09e810a52785f2782410b0bc8ad632a810a113a12616d84f214585c2822421b38a95f9077c80627c81de77e9d2d077cf522018e2a077821a3af92b281c953a1ed8e0e53e829a0bc8ad62dd89f27eda74a078822252485f28d89f6a3fb8ff22be90da3c78e9e8c48d228b3972a918422332aa10a82a99ee384833a37d8c2a13f421b57e92c2086949e17c95020a68a8a2d2a74a4c181b257689962dfa0d67e9908620595c63c08ca626fa1be088421b32a95021db829a2a28ad62d2a74a4c181b257689962dfa0d2835906e41c8db2205902e3c78e5e7d09c662bda3a257141df3d4880638a81de4c1804a2b584be1188ebe08644639d281e209d82f22dd878e2e08512411a50a18d8b2683ea4620aa846228c91b66ac421b4ac953a95e87b66ea41df52e804a09d82f22dd83a22d2a74a07881de7cd821a2a284be01292c248695da95e8996465a3662df44bf09d837a0bc8ad632a810a52ba0fd086c1b20128ad648091fe57494ca013818217b810a0aa949675780ce043807a44c964608695be62da4623be8a8e26498ce40784be7d84f531fd88053bdd5fa26395d9217d6ee0fd4807885885d108c36a3bd42632d88a962779f6e0b7a0ba38387b67778f063c28f0e41388062ff8fba4369cae98c842209886e53b3ca5a29f8e51217ce2a3d4885e3af8e2a3d4885e8279ebe4cf9572387828e2a5836a7738db275a95ba3ffa0aa524485f71887d655e934657e95460da875e38790c27808db2976a0aa3ff949d0bacece42382ea2178edd718c6d67189ebf3afa085718d57a9fb93453d4ce2a3d4837a1f59a428e04f5327c9c620b08e2a1f58f5238387b63afa0724cf828e0b7a0ba3c18f0a3ee90da3c7a6327ce9a021208e9e7af87a13d4c9f20b08b4a1f593463d48a960b7a0ba7778f0a3c388163c7907657e95022df876e262838e05d893234687a267a5c6338a9c618e0e3ae5515c631f5a25277e9f2636c9c628e0a3af3af95398e0df6e8dbcebe4cf5c631f5a2527c98db277e93467db9545311d2e617983f528cc5121e3846216c49735d78a31075c2f22dd8ad60f59c6225c8372075426331182618d8c7b61fa63430a3a0ba790a3117a4c2f23878c9e59e905577de1aa1f783622d283963c88f0e2a59f4550fc2f241552034ad91fe4809c6250f50571be870218a84a29d84e6f31b9e91331c2fa77d42633648a962d88b4a2778baa3708e6e42f8e9e3c58cc6)) (q (ReplayFast.packedGroup 6 0x13e908e39784921258dca63590e672e8be214990fe1148e664ec8d828e18cee27588ee864804d43fc7a273d9aa253450e701289b625d50bf3f495f92c2c5122ae908e8f09c267d79cba37298d62f88e669278cee2c2a061190c7d61c086fa5a784a61e586423fe4ff70be87021be84a63fd4b6f0128b6e86e4ff70be863e1908ff63fe508f2ae8dd697d4ffb6359df13fdc23607382ae0d44f5305c870a3f4943a3af81725114dc7144a2c51ebcfd21eb8dc63af8dc61c593462a89af60a28f1793ca129371d5fa4cf8d931eea28a3ce8f0e53e828a944831a2aa80ce0c195b91ebcfd218846e72ae9e8d188c7ae50e400f1c2a6ca1c2a38a00345070458ca62368f51003c70a05c8fd200385063afa3824d187b22a8a7267dd45073f487ad003c1721c28fd250e953e1f584063778662042a3820b99c5e3ce8fc23fd875e1dca09e7e587e657e85126989a4638386e63648dc642f8eca3c5850600386213fdcfd250ea3827179cd23fb8f3a3f08f0e377a0aa0b9953e2ae87ea57e933e47e91f6524a63217984c20fd83262aa908e56e4fd376783453cfc2ae6aa4ea31cea2ae1d147af3af94451c2c10a194c1c6577444778da0a905ce21605c42874faa2cd05cc2863af870a04281720a190d22ae89e22dd84460bc86528e2a3ae38786fa1c0813a780821b0869ce9194c44682787d61b587ae1e5957219494f920cc5f252447af8e284478278aba1f5841220c90fe8eb8e1e0c294ce8f3a2c21119e166f581e283e9dbe370879669f98021eb92825179311370caba3779f0520ce09e1b592b220c8dde4cfa0aa52480d617c8ff62aa8b8b28595b920cc8324cf497310e98b11c2c28604281723af90d21c289722e2953a30fd3060128aba38782f21be863e1c089e22dd8a827c0837a4c18ea23f493ea04388d925ce38a47e91f64aca072278837a2dd93069d295ce06c8fd225ca3623fe8efe5018b56763846256ea10a2648f3e524497347e91f617c9492842a0aa8128e1240f48d30dea6ea83f470b3a487d61049dee8e087d610487b669c42870a181721f58c3e2ae88d24808972370a38a1e5a3824b09e8e1c2949d370c9720a18c3e23492021f586d68e2957a5408796194c6121949bed25cc9722d1828630f88d24808aba05c8dc24b0a3824d19e8e9b2957a540949e382c36a2e74dc325c828630f88d24d1957a8d18dc254049730a18c3e57e88d305c88d238287d688d9d9e017a0ee354804a25c4e0b8e28345234dd9e234805e9b4804930fc10a7f295ed0a1c10a05c82863828c3e7768aba278837a2dd87d643982f28e0980a04e9f8e3879bd63728c4e40f50e777687d61049dee8e0503f27894062d5900372ea0a5382c10a05c9dda0a189e20de8b761f58c3e2d18e0a602921a92494062d595da11889964009346842949e9d281b27e99e0297650031f582de764a24a033a5da0c1c9be0c14fd30a882ae83e4e0b77692c130fddda57e44633869e6e72e9ca10a1c7d6776903d05ce0520a1810a05c90d21188e922dd8c3e8db82f20f59e0e3828e2a8e04e0b0f5a0f21f587961b599622c48b320dc9b9669a8ebe55c861253e4c3f4348c3e8db44633af87f64cf4173042828605c84623afa09d118cebe0c590d21f5846238288333a4a38255c986a53e4463434a6ca43491fa3778e9282a949255c8e728e082de38391f61188aba2dd81d23f48d223508e9e43990ee3c38fc2400a6321fa84c20c9831a2aa827a56e8a22329883279c4fd3377a0aa52495720da82de47d8aba7c889e23f48e1244a8e66946512b1f583f61e6a20d3f4d4927c88e526648ca617695ba1408aaa0388fd105cc10a0a18172434ce921f590b72b995dd423cca69288efa394503f2b995e138acc9e59e90d1382c30a3878aba0749a4271d8b128bb9cea1be49732ae9f4e3758971234caba7d38dd62344c3f0bc83d60ac9e1d25ec97a01242d78079ca90a1c10a8149fca0b589ce81487d605c8dc230f980a6bd957a4868e0a0a19345382caba1f5a7968d180ce8e08306387a5da038a1065274dc348087d69c78dde8e2a0aa09e8a164d195fa2d1a5da55e9f6652741732ae817130fe05257e4bab6929a2e6a783f525cc05e83b8aba7d38dca789918246b91168d19199234c05e83b8aba7d38dca47d9e250c1cca692d41732d581d205c970a81e9c760c188660139dbe4b5486710a842e174482b27088651c5c76e54042d707195e1098cd1a0fd410b25ca15a0b589f219882c21db829a38a826204287d655d87961eb9a010b5ce2a09882d5187c81623442d704295764d09206483a7ee87d87ae39c836a1d79faa3c68fca1c68cce43087163648f2241090da2d28a9627f8bfe2d88dc22ea90be3828f163a7861e30f82d689a426325ca15a098866227c82c21db829a25c810a1f5934280b9ed24ae934227194ba7a589ba5758a5a570899281e80da6119a0a826882a1e8426325ca15a38a897204294fe4d0908e0a38806098a5167ff903e7e58afa) (ReplayFast.packedGroup 6 0x4595e51ebc2b66aa41179e4800e57c800e04287d6753800e1f5a5d604587ae0038ae20128b8a482a2dd2e2c7ae0ac90591fbcc762f8464326f80f69c041172ee800e55d86421eb8b8a0ac87d60038bba04586423bba5d651095424ae82e689b9fae76387ed2e2c7d60038bba045840a975a2921e5805e1f5a5d62e29dd69f89a69190c7d6045840a1eb9eee48a86412e2d4fe1849541261c98e5704643003a5d1045c7ae045864237f8b89190c116003810a3afa21257a41171eb800e1f599e23cc8d92045962a53f805e5509dd60b98642717411733b800e1eb8bba8a499e23648eee2d187d658a958a35595424829c5e7348fee41b8116526a2ea0fd898657089d653d99c63619e5e3429ec277549871f5962a2a6a2da2df41171f5962a0ac81168b495c27758a9a2cb898656c95d53ccc00e2ee957533bc10a0038ced3a8c9ce73c4dff2af89e22dc8e2e80d8b2e01795b20aca6b5371c17688040f72399d8e20989be0a880f5364c00e5104cef1f59d4d2f5c7d6236e1b258a411704582b22af88da0464bbb00387d62ee8e9258a4bbb003a1b257f47af1eb8b8b00384bd2c2dd3656d45133838e723ee8fca43686ee1c685123a741df2ee8bd607747af88487ad261cb7e263997e57047af0038b0a2e289861eb4b8b0038b0a2618cee2e24b0b042800e7f887d62a384122c247af1eb800e51093424aea26e48d4cef1eb87d61018b4600394424d095420b69c5e48d8aa23cd8f3a2628f1e3c39fa293b83252e2c00e86c95752c2cd5604d9f2a300a2965629d2a2c386e92a3cd56074a1e1261d5421ec94411fae6ea13e8c9a66247af00395f11c5dff20fd470b0ad82a683e4653203881226146433ce8dfe71b45f32098931144c482140a5410d6ce164238dde3728359003e216003435b385805e871434b72e835a2f84173748903d003c17204287d6003840a0d28e1e144864217c89e22aea2121948f521c29e1280282ae7a39e0204a96ae754470b0d88aba2d18ebe6bd93467a387162e7949d194c642884862117cc5f2190c51238787d610295de2788aba50ea21257e8d924cf9e128029e8e5ab9cde9d54513144a6ca17c46233af92c117cc7d68848ae5144e6ca577434b0038172042834a18886522d185f21db9efe461918249d94d67179cd241b908a5399af63859f4a1448ed917cc6522d186220d886421f583463afa3824b087b276a9f1609e85f23fc949d194c6220d8864281c834654fa3824ac95de47e91f67c5940617c85ee52483f632aa10a3468e1298b464319486221908b463af834655187166bd93461eca629190d2b21c2a38246486411c2e0721ec9c5e3cd8f3a7348f1e3c38fee4cf94fa1fa828a0e3820a0c646432ae8b723859f4a7d3a7d21444623194943a2ae8ebe511a3d24578e167d29f4e144d08e9e0434b05c800e042834a8e286510d2c34a3a486224348dde3afa4d20d887ba0ea8f3a3c392b24cf9d362e2434b14487d60d2a4d21908dde767934657e92c22d1a24a285a5d9190d5ee7769569144c51219086523af8dde1ee8e924aca38282a9c5e3cc9491190ca8e144c34a19485122d18642551a72676a46433778aba278976a385a7d24239f2282d803201183127c78d523dd451376795f90d2d4365118dde2ae976a385a7d24239f22457a0b5039c7b276c400f05c870a00387ae03986423afa072387908e0be8b6e3278aba1f5a6ce0d2879604e9c261449491190cfd21c58e1e1eb908e0be8b6e3278aba1f5a6ce0d2879604e9c2652785133728be26e985e60fd8e66146a15d0d2c2fa1be8ff618f834a0738641039cf5205c870a00387ae1448b0a3718a7e71f8e1a846a0de03984ae3af9a4e68f949212d90ea68a4b0b1eb8b0a1ee9a712c2cfd21c58b0a1f5908e57e9a6e8f09f5e1e58dca3a84b0b1f58cee1e5969d144cf521c2800e3f48dc62c290be43f8ebe1ee836252494fa47e953a47da24e7c582e671795721798f3a0fd8fc21448efa98c848244998220918d8d449ce123868c922f898d672ea60543fcebe32a94ae82a91fa27392f52c2cf5237187ba05c870a00387ae3f487d62c2879683c9c052c2cb0a42fc76e6bda0712c2cebe1f58cee42387ba0d88aba47e91f654e94927c59c267d785e637283f646e8b0a3999739371c70a42f90fe05c870a3f4800e1c58f521eb87d644a87164688e123868dc63758e4a4494dc71c591a23958e1238687160d887d63248dc648698d6602a38272e8be27c5949e149a6061798efa0fd51a329f8b4645a827a76aa38143fc1721c2800e1eb8f5242f8fd21c587d643f912b1e593f670151271c583621f58dc6602a3827c5949e48685e6635a1520fd4dc71f587b24688dc543fc7d633b908e7658dca8f08ea31c583621f58c7a32990fe48698d6439a38297682e67c5949e2a685e67eb83f626295c9371d8d64398dc62f89cba1e885263a850ff1ec90fe5ec91a646e50ff1f587b2371945a1e8a20e52a4cef2ae89e20448caa13f9126))))) (q (q (ReplayFast.packedGroup 5 0x1fb9e5e997846a91f9a75108e1b23d085ee06087720d9953a57795721e98b4a1084f430d98ae201291f61c24a7727f8c9612f81821dc85320d9810a00399e22dd87d61e8805e6459dd62958fb63d0496f0bc82aa0a7943e25ba0fa9d88a760cea3e5433c37a83f4c9743a89fe0fd84be6788ae2012836604292b247d95ce3558bea8788d1606c8d7e3268c9652490ce56e4c47311949134ac09e310848a9498d29468d126054a1ee13b4fb72d5a3093d0cdee9269c1d1fbce7e2c3962e2af82b21fb4ef70d995f9311cabe0ac9d8e79595ba36ca33912fc36600384bd2b0c9b61bd49ff0d9810a3b0933d276c1a6936480720590fd0d9c10a3ae83650eac4966ac43678568ac24688806468836627f8ac23bd89da0d88b660428a9227793164d19116446a0761ea89b28848d564cda4d24c28d8636283aa3818d923d08c6e3ce8ede18390522138e464cc8db232b99c67968e663114ef748ba7464a24ac327f91a22b08ef6884a0393bdd14e2b089fe0d991a248ba2128244ac30d992c2453944527fc36627fa1b23ed49ff46889fe201a1b24d149ff0d9a1b24b09ed251147e70f9912d1f7cd1a3aa81a67e04367468810a2a4836620187de26ca21285683a207b810a1f583fe4c2a4d24cd8ac23819c5e82f93311f7c36646888063bd436780483651dbdc0224a43675118ef627f92020de87de1f99f961dc875e1d4810a1db800e8ec91a22a4828e46986d61899eea78b933a0d951a7468810a62f89de551a2760b79dde205921a2d489ba72295c69e295d927fc9fe3bde15a4d149ff4688b4a0a38ef655e836a7e689fe63880ce0358816571949e274a0313bdd1a23bd95461db800e8ec862690e9e953bdc10a0a38a920b783228d09dde3c288163c7838e05d8d1a3bd51a39e4800e7f84fb74be92c11dbe15a042876e9e4800e7f88a922d2829a36f8fb689f860e10d86620b08dee43d496f0bc896d147c51e1d14d2f3108d2d3a8c1963a846f70799b19061c1861bd41b738781b544adf5a6d049ff2d289fd077c80e07750af3a190ad449c22a79f50ff2d2a3353cfcabe3cf50eb3b08109003ce3a00350d31ef9ed942fcbbe6b74ff725da6fd3fcca727a84a0730a8a053fbc59e9de49ff2a589fd3f4d7da9b781fe5f24f5376386b62854f3372e91ba92a4eef0e088e67a94dff09e961d364c2e679e9c5d33bce22775470b355a2de1c2a1e12eecaaa7dd4b8b378a4ad18cc63280f411707488669cb410b042800e) (ReplayFast.packedGroup 4 0x42836600387d63b0889f58aa1b255c442343a84211ecc23617844230428eba10847ab60c9bc62229bc1108c9fe1088a763bd87aa0d9810a827a0727e5953a2e08e061ec860e36447ab0d9a09e7c6a0711bbc45e3268c31108c366108a21257e44232a9842227f836604287d629d8b664ac896e3bd91fa47d953a38182e671787b23ce90523f086ee86c8482227811213ea3ee8fe8cae1ea879a7a795ba39097468c095cd227c10a38187b2364836635582e67178f3a3f086ee407905218391f647e8b6652485e613184c20fd8bd657789de2a48b4a3b78e4676a8db227d9e5a22795ba27599c6572489f212884e22795ce26289812f5c10a7178f3a0d9905231189fd25bc36625b4aa712f805e80d8a7686c83660428bd654e496f29d80e654e483304484f91eacc6e32b8e462a995b9108c4220d987d607b840a29d896e55c87aa69c43b70d991f647e81ee04280e620c85ee0fd8d1a8638d565739ef60ed95b92f5d5723f194f929dc366108943925bc3660038bd520cc8324ac429f0a7862a80f47ef60c81f2655442343a89fe10899e20d992b1108c9fe32584be00387d629d84229868ae201282f238b9056006896e51d84a676b862e7c6853280d879a)) (q (ReplayFast.packedGroup 3 0x3875e54e400f04284be0d984220c587d60e8840647d91fa0ed83f60b68b662ab800e3819c5e0398f3a58a85ee17992b25248d5686c879a86389ce5ac9a8a5739a822528edd12fd0ea0d9943a10883160d9800e1f584be6908b3676096291dcce327c344bf0ed83f61dc810a3b084220c5836600387d612f896e3b087d6227879a54e8a8e1e9841269f449f38c849d25bd0d650e43b70ed875f88484bd0edc10a3b0896e1d784220c5836600387d658a958a54e91f69fb9fe227f94fa1c2840650e9d8a0ed80ce27692b127fc7a610882de0428aae7ac49830bf8372679496f) (ReplayFast.packedGroup 1 0xedcdb21a443672af82fa2799e523898d9e1be410b05da069039cdbe57f400f0ed9f9643a8366))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14524141822477),(1,58550957),(3,33309),(4,501291623607452714929156),(14,23124058253),(18,105667),(21,14110969353),(22,55406258),(23,66975412),(25,2272956331818542526102),(27,20075359784997),(40,20217631886863),(47,4439367835568381575),(49,26757124263),(52,32133443243),(57,8953889882942005),(61,3844223148749304452),(63,13287192601221),(64,29980981429),(66,31729945101),(69,3970782159786032785),(70,14870436729489),(76,13766483845257),(77,130806),(78,33484271257),(81,20493046666767),(87,2309849960698873192589),(88,8985372407709337),(91,27295045803),(92,603189996239212356823485572),(97,25011716669),(99,25412061740),(100,3500891359399975558),(103,9998206727889413),(109,33480356023),(112,6836922257056388),(113,28479629341),(114,8989152118129817),(115,6836920374337156),(117,2300445528026483864209),(119,51201183),(134,156224856922732721310769897881238),(136,896200884034449449484),(137,4902736166918562316),(151,16317849118379),(152,121388),(154,7508109950531217),(157,25146241683),(159,3662868847197848605702),(161,595917477960425690568153750),(165,2079664646142489),(167,12599999410835),(176,28501422229),(179,19246962976785),(181,4403127722137700997),(186,35880720423296479511119624025877120553988),(192,8672010659784870),(193,33476153992),(195,6838365632402564),(198,37587527688),(200,19253279076884),(202,11839114384521),(209,66974388),(210,300138674135202012153770493082),(213,14864921989255),(214,8989158971638946),(217,4475326054068728468),(227,19524392069132),(231,14592727393421),(233,19657937923086),(234,8530522890916514),(235,19662099985422),(236,3418322745441809),(237,10853630942136340),(240,11016497343630),(241,34275885110),(242,34267545230),(243,21516594318),(244,21381065870),(247,30248091289),(252,3876957330356753),(253,88108),(259,16247776430125),(261,83510),(262,39487557129),(263,31854512684),(271,4185964470067024423),(272,760321491809964851488109581),(273,4493834203495223970),(274,4258834878076049933),(280,603213589625130022402344090),(283,12392635386500),(284,15692245061797),(285,15691170269828),(286,16035841395332),(287,15692245060228),(289,1839724165220814887),(290,20217226874374),(294,1968079664698010981026),(295,31052354198),(299,15829951401606),(306,3391920056344537625),(321,17138167654545),(322,20492642702858),(323,16317441463973),(324,1951649366268569727022102),(327,605607847985859090846139546),(330,16797136153241),(331,16105367230090),(337,7331291516149805),(339,31720032396),(342,16243074618508),(351,2290823413427354137),(353,4296555239849501),(356,17063669973534),(357,8595173534886425),(358,29968112265),(360,34273578639),(362,7857888732201615),(363,25277581452),(380,16246439514764),(381,4476813809827357),(384,20555726346256),(386,8319551822711436),(390,30252030604),(391,16247378974277),(392,17474099905040),(396,12874877315219),(400,4258906158188278404),(403,12806297577106),(404,62490254),(405,16654588274322),(406,16655125145234),(407,16655125669522),(409,8597929985124405),(410,6626090876424741),(411,7472301440264725),(412,12254117395509),(415,13766481745545),(416,16792832002101),(418,5991529455049253),(419,1750639056302920217),(425,32939009701),(426,16864638741129),(430,7755433906367141),(441,33476144809),(442,16386029105365),(443,8601235373517481),(444,48063654),(445,54632095),(450,8986678216967327),(452,3392981438594840072),(453,30790472236),(462,25282045098),(463,31859234459),(469,16243074091068),(475,2236207099458710766754),(476,60649110),(478,4186777297999651369),(490,3753903964436068400),(491,29046958725),(492,16377557885577),(502,20149733476396),(503,14596491790481),(505,17553714658961),(506,1182827898958222831727752),(507,3391712454533718541),(509,25140474513),(513,23391085279769),(514,50689709),(519,22278551144964),(520,12942391724172),(522,8776811893065873),(524,15965644993169),(525,17132664727699),(529,15696547383940),(534,17999170370864136937159026613852957728838660),(535,51454508),(536,17548612819615),(537,83598),(538,8177645701632135),(539,31058927306),(541,15833181032070),(543,1951427411780842859825686),(545,32931145365),(553,16035841395349),(555,8741766837915785),(560,15970888681608),(563,15147331820165),(564,4510438267477894276),(566,33344815291),(567,62496401),(574,8812409389681306),(582,16037050403477),(588,31730010252),(591,4229353627995654),(592,1970353771341206349712922),(596,7516304312079519258),(598,1750392826890819592),(599,11757088458443790),(600,65392281),(601,11759150178274318),(602,6274247715482150),(604,2959290816234017292),(605,62496963),(606,14320815146638),(607,16245758184073),(608,15418974351507),(609,8739484304974415),(615,6836920374336134),(618,25280464532),(620,66962127),(622,115401),(638,11970670340647492),(640,11970670340647444),(641,8636830852667557),(645,64072393),(646,15147331848340),(647,16243072505901),(648,16796599290004),(649,16797136160916),(650,33476151444),(651,17137095488136),(652,8738527338576411),(653,32945579700),(654,17554119161506),(655,14536653850295825),(657,7786378383466204182),(666,58554549),(675,66928273),(688,54345361),(690,24202294082065),(695,1173118888356141088273),(696,34279866009),(697,17483251630676),(698,11768014854955534),(699,55673428),(702,8737563386853901),(703,7786519121491432474),(706,1324554053739040414641169),(723,17139789556377),(727,2182526808952676878),(731,17139789295254),(735,24202299093072),(737,30256771280),(738,30794951349),(739,30256767136),(740,4492423457056567953),(741,3842183266588712),(743,849632958894326690321),(744,49156775502),(745,66968787),(746,6626504562786364),(750,2572723938406932),(754,24199113351),(762,34285388962),(763,43514104329),(768,122019),(783,4493092375262477977),(787,8213862748890262),(793,8142874722520726),(796,794261314190603526017667601),(797,8072368540183188),(801,15419108307088),(807,33468270233),(808,33484294825),(812,33472999081),(817,17136296487577),(818,7048439057683078),(822,4494255868762229910),(823,8425243860378778),(826,17208512716442),(827,66974963),(828,66968775),(829,8775229329986210),(835,31590537868),(839,1144975108061447125816482),(842,4440872982695433),(843,25166254480423),(844,352233379044355081683901618184),(845,9998691795745297),(850,8315765930383413),(855,8318658606634184),(856,1178151740606210692957338),(857,17556010027170),(873,3483440601131201169),(875,17212950832818),(880,2300590312476094567558),(881,19498864653),(891,33350330548),(892,8742591207155380),(894,54632134),(895,10002613238786589),(898,849633170826804343313),(906,1177920686343361721344650),(909,8953906156891316),(911,32664022678),(917,65399016),(921,8530935482505890),(923,1551522952028839123104264),(925,5046603687848586257),(935,13449173917031486),(936,31733129867),(937,34291182830),(938,28499583625),(939,66974958),(940,66972910),(946,199467),(947,33484296343),(948,203559),(949,24336730668),(950,34290919625),(951,7588219999861902358),(952,208749),(953,221977),(954,16791486097968),(955,1107159247668908716278923),(958,8777914221419170),(959,217873),(960,221969),(963,215833),(965,1750497007500538388),(967,213789),(970,219933),(971,221981),(972,8530454177740450),(975,55915141),(977,221983),(979,201509),(980,28641163957),(981,3970782160059717797),(983,199463),(985,20287171644479),(988,17143954770068),(989,66974446),(991,4042838305208869000),(992,4902736166918568465),(997,16246436337803),(999,22348487510060),(1000,28506688165),(1001,16040144767620),(1002,2001149307240846345),(1003,213813),(1004,4263158111562269),(1005,4511425430014730381),(1006,211767),(1007,4472477100292630),(1008,215863),(1009,8322989976095),(1010,211771),(1011,4475982331013661),(1012,11014211964945),(1014,17488091893800),(1016,199487),(1017,204607),(1018,7444245549811274778),(1019,3771918435577307277),(1020,2309813013807095421572),(1021,8989158038151330),(1022,4367592539003110542),(1023,4493834069012474530),(1024,586208347920316429987824794),(1025,7859056284825641),(1026,201541),(1027,33065624735),(1028,8989154671674521),(1030,785430348292074779144),(1031,215881),(1032,217929),(1033,5588619562386745881),(1034,7516303143849202714),(1035,211791),(1037,760321565868956414349702682),(1038,1071661547869930533913),(1039,1178105461404711634420890),(1040,215893),(1041,17205151226527),(1043,7444104811786046486),(1045,2272450765577216928900),(1046,130740),(1047,208751),(1048,201581),(1049,19662099986958),(1050,4403548216751642792),(1054,181065),(1055,220001),(1056,13689750181400079),(1058,24202299085329),(1059,33484819157),(1060,34273575071),(1061,17075373435059),(1063,16792828323893),(1065,15964957594121),(1066,6556824359491749),(1067,16937804199605),(1068,1750498381620848652),(1069,17484867534932),(1070,3500504125684649092),(1071,4132135488346203270),(1072,4087236378506265),(1073,1659510221278818836),(1074,2092772301066222106),(1075,3501383942355362948),(1076,1127379202644571864598),(1078,211839),(1079,603204246493442935081223322),(1080,56512227336),(1081,62490257),(1085,16791486146613),(1086,33484788375),(1087,23376048437785),(1088,7894518627901582),(1089,1750215465683399185),(1090,34273574542),(1096,28639568524),(1097,23123008137),(1098,7614487032058021),(1099,34274623647),(1100,13766481484425),(1103,7931421658528912),(1104,50686508),(1105,66952863),(1106,3393263744272378002),(1107,59063953),(1108,2784586084132881),(1109,4474445070914644633),(1110,28641432237),(1114,8772542816397457),(1116,33484301977),(1117,1749582213826227220),(1118,5119507910001701913),(1119,1021768511336910826844820),(1122,33484291800),(1123,11704359484461),(1125,8668368661730966),(1128,6063347908812429),(1139,30254925972),(1140,6556893076340370),(1142,12253555608085),(1143,8811378326975639),(1144,7047339142615686),(1146,10281332988987913),(1147,15973701997192),(1148,115407),(1162,66940596),(1165,3418389980396057),(1176,4295746193206367394),(1179,59063961),(1191,8601302889474189),(1208,6556893075549330),(1210,6768202503454263),(1211,49108524),(1212,7470928281763884),(1213,4494292636231894178),(1217,27832172185),(1219,31988454023),(1223,25953662508),(1225,16036109831814),(1226,13217241003549),(1227,15420046226005),(1230,27295577778),(1234,8953903055929372),(1236,33350340308),(1239,2182737021568825873),(1241,17484862279720),(1242,7328126363509257),(1243,2181856928273281548),(1244,4087236379032089),(1245,121039),(1249,29120015),(1253,8949346196026908),(1259,8388132783872145),(1260,31737101994),(1261,32945055924),(1266,2291069634507192857),(1274,2272956331818542517910),(1277,8949636802314815),(1279,4257390681363076116),(1281,65391317),(1282,7859056560601129),(1285,25091881586725),(1286,17488091903034),(1288,2346201817042747686455),(1298,31720032301),(1305,34290919577),(1309,34273578143),(1311,4256608639892867604),(1312,33481150168),(1320,8987433863298712),(1321,9998210889430041),(1325,16247379036315),(1326,106143),(1327,19670831480345),(1328,33482186921),(1329,1736990112672209195556),(1331,33468273311),(1332,4421283068725254309),(1341,30790488749),(1345,6768205724679711),(1347,12392635386505),(1349,7048441742037636),(1350,28600345596433),(1357,13287197848209),(1362,4204719950711295108),(1365,1071499418283345197590),(1375,1903624281370101055505),(1376,2069753352429886537745),(1378,33344816832),(1381,1750392832935080982),(1388,54367377),(1408,20218434833929),(1409,17488091900982),(1410,4493794751793138820),(1412,29973614633),(1413,59081361),(1414,33484271282),(1415,9998691797842452),(1416,16860476164749),(1418,34156429504),(1426,17488091881488),(1428,15349719308333),(1429,16240656546861),(1430,25028816295973),(1432,34156429340),(1433,16448426692230),(1434,7587727005261271560),(1435,5780418927544345),(1436,20493045356042),(1437,2199942180328199199),(1438,17140997254809),(1439,3411278005076580005),(1440,8314788395632653),(1441,16239844940324),(1442,33468277913),(1443,12389946041481),(1444,12391154001033),(1445,28501420683),(1447,49365057),(1448,33464595095),(1450,4087236386372121),(1453,1750392832666121228),(1454,33341933209),(1456,66953411),(1457,31720020013),(1458,66946705),(1462,16241730282541),(1466,12254117390896),(1467,51468945),(1469,5779876015788556),(1471,15829951401609),(1474,51192462),(1475,33464601736),(1476,31320526473),(1478,16247770126381),(1483,15965241806889),(1484,17072014067353),(1492,16861684125861),(1493,5780414628117017),(1496,4472546355854873),(1497,4257390681363073044),(1500,17135354073253),(1502,2253571004612508670500),(1504,3248655148199774253),(1505,25951558304),(1506,8597241712372266),(1507,5922471102452356),(1508,17135354071689),(1513,17556937981593),(1514,15691170269837),(1515,16796188763284),(1517,20218434833935),(1518,15691170269833),(1519,28501420679),(1520,31317904009),(1530,6274096696151588),(1538,34142519393),(1543,23128252557),(1544,31182098473),(1550,31729997455),(1556,8317828453439624),(1562,4472477100292633),(1566,3752000702277491721),(1568,4402419562538360844),(1574,3068228997557279244),(1579,8597928905074733),(1584,8175715634696237),(1585,5845323887116),(1586,14593809532568),(1589,32543459490),(1591,61984464),(1592,849867391540517939217),(1594,34287507152),(1595,4261576751987225),(1598,11547633910583816),(1599,14592593963652),(1602,32543459499),(1603,13012050987658),(1611,16310720090277),(1612,16661848629410),(1617,7469548514339352),(1622,33464600712),(1630,6626916073285685),(1631,28641153681),(1633,59081375),(1635,16248979935908),(1636,2273100658525699920039),(1641,33484296391),(1647,16105367230093),(1649,60661961),(1652,4402422312391178288),(1655,17556937978518),(1656,41759377),(1671,6626366317419021),(1673,17205151230611),(1680,7894518091035800),(1689,31182112809),(1693,16243074091053),(1694,31724754084),(1699,6837678436326022),(1702,14388324016781),(1705,17486078640297),(1706,29046941829),(1707,16791481903664),(1708,16660759661730),(1712,4258307126458343469),(1715,16036109568655),(1718,13285581990033),(1720,33484298981),(1724,17075106320552),(1726,5851894027407911),(1733,3419216906848264),(1738,1381111266239533025348100),(1740,59081369),(1742,22323166249),(1743,14315974336553),(1752,1921511527896924363914),(1754,14385500985993),(1755,1749969176155666969),(1756,4401504215877311013),(1757,17487557148864),(1759,17209454072986),(1760,16035841395341),(1762,8354663306972201),(1764,6626077451768357),(1766,13219151247924),(1767,25818646077),(1772,8775780025324194),(1773,14521590422153),(1774,3391636861094214161),(1775,16243072465965),(1789,7330603511881781),(1791,34123055644),(1792,16661983364258),(1801,65392344),(1805,6625946055496231),(1812,16243072505900),(1813,14592728136724),(1814,19670830431770),(1818,62496941),(1820,25140739734),(1821,41756302),(1822,5660817893912503325),(1824,147225),(1825,3100283360254984),(1827,66968763),(1828,54366879),(1829,31992928910),(1830,54366862),(1831,4475607460997318804),(1833,174877),(1835,213845),(1836,31724750988),(1837,17143019446473),(1838,8847113526539938),(1839,30253354126),(1840,65389216),(1841,4475783382857762964),(1842,6361902446186609169),(1843,5174290599591316502),(1844,211743),(1846,5119329787104736273),(1847,4439367835569164935),(1848,25953383057),(1849,26486067365),(1850,16861283575442),(1851,203589),(1854,1750180281311310353),(1855,32130567823),(1856,26488164517),(1857,13012184418957),(1858,1749969175078777361),(1859,22860077101),(1860,17280321822860),(1861,8812409389659277),(1862,62509229),(1863,31193126567),(1864,6838640511356036),(1865,16862759955090),(1867,17139651930265),(1868,25028816324652),(1870,4457805617201508002),(1871,12389946041485),(1872,12393570708109),(1873,8178677569393288),(1874,151333),(1877,32932193941),(1878,7894518634200728),(1879,17131724417160),(1880,2310120247737564354731),(1881,31858448013),(1882,33484826825),(1883,17075365308565),(1884,20899189512232),(1885,11842739051140),(1886,4367592538999445154),(1887,9996490889242641),(1889,66942647),(1891,55939732),(1892,3419217028459528),(1893,33484826837),(1894,33484810933),(1895,34290903733),(1896,147229),(1897,10104245042033684),(1901,32812922551),(1902,219935),(1904,14868010840724),(1905,8989158574228642),(1906,34291176167),(1908,25953123993),(1909,66974966),(1910,66974395),(1911,5850289943062),(1912,4087235438981654),(1913,5438644695569),(1914,33482711241),(1915,25146769567),(1918,17136296487583),(1919,33482186953),(1920,65400009),(1921,65376951),(1923,11016496292491),(1924,17135753573012),(1926,66953378),(1927,17132664728724),(1928,8777019662107810),(1930,14819293834525209),(1932,34274899615),(1933,4494221511301360290),(1934,2290928897293041177),(1935,30254924441),(1936,146201),(1937,9893138809500692),(1939,16797136956100),(1941,32805857940),(1943,8989294401258658),(1944,603152198860711980064916630),(1945,59093137),(1946,5066204208534424598),(1947,8777913827689634),(1949,3418735993172502),(1952,9856644067895313),(1953,4511953608862442138),(1954,16035842445477),(1955,33476931241),(1957,115416),(1958,33484288183),(1959,34291162769),(1961,566865534806481813436712090),(1962,117449),(1963,30256742033),(1965,19252869607958),(1966,8741766838717096),(1968,8989020060222626),(1969,7444104398663094806),(1970,17139119785122),(1971,213819),(1973,577218187818277337052182),(1975,3500503712831706249),(1976,59064465),(1977,28641159833),(1980,14502291553137676),(1982,52260530),(1984,25146769038),(1986,16243076979333),(1988,3897948306243662481),(1992,33484295896),(1993,65398935),(1994,130810),(1995,16248585134732),(1996,11548799724179985),(1999,9355663004185),(2000,9998210895723034),(2001,19253272785428),(2002,34290916532),(2004,33474843309),(2005,4494256488447059094),(2006,13011110677141),(2007,33484826777),(2008,5912387943879447048),(2011,7982882241049),(2012,10033596720490504),(2013,3100489519739412),(2014,4263157299952153),(2015,11969020535539732),(2018,11056628142729757),(2019,33481125529),(2027,1750498386051349014),(2028,1659437721558722568),(2029,25140739737),(2030,14868009003144),(2031,65394889),(2032,2273154701721233337481),(2033,48063657),(2034,130809),(2035,4042028311423561872),(2036,7894587481338000),(2037,7049264363806857),(2038,50675345),(2039,65392839),(2040,65120340),(2041,8742729321386152),(2042,7613663612576392),(2043,5921439235773062),(2045,6838368188322466),(2046,1750639125022396953),(2048,4439684908055106198),(2049,24202295917081),(2050,17135753573000),(2051,30256759441),(2052,130785),(2053,24202299088921),(2054,8989158037357730),(2055,26488166565),(2056,59091664),(2057,33065620118),(2058,31991878286),(2061,66974903),(2063,23932512403),(2064,1921961886897453207684),(2065,33479303328),(2066,17144093698217),(2067,6836922120737924),(2069,19657938711054),(2070,17144229513944),(2071,11757088458445326),(2073,30256759449),(2075,17551302427810),(2078,25140472974),(2079,31595798214),(2080,11839786261130),(2083,66972859),(2085,3418389583510041),(2086,7047339143139972),(2088,17280321816716),(2090,65398953),(2091,66928799),(2092,33480855193),(2094,19252876425753),(2096,4186388964260782212),(2097,14538715573272081),(2098,38401764895),(2099,2183160609359280660),(2100,7984500744212),(2101,6677218756628),(2102,13010166950546),(2103,33193800328),(2104,25278367889),(2105,31320001161),(2106,17137098109585),(2107,34291184366),(2109,31853726349),(2110,6836922119429764),(2111,3500504126223623300),(2112,3970641079784511620),(2114,33484788377),(2115,7047745135484446),(2116,16864778488461),(2117,16247379015308),(2119,17133874524820),(2120,34291182799),(2122,9999035523676692),(2123,2994940296313369),(2124,14868010840712),(2125,34290130107),(2126,11839114910340),(2127,542620646486747451172659332),(2128,17281938989236),(2129,16796054013592),(2130,33350340276),(2131,1163827537165161588665478),(2133,19670830431773),(2134,115353),(2136,1750639122602799633),(2137,10068163423644689),(2138,17211459729050),(2139,1750639120719555601),(2140,27025822344),(2141,16455825729186),(2142,15146924716692),(2143,22725857415),(2144,31186571940),(2145,15692245060237),(2146,29174361781),(2149,4259608950400701608),(2150,8811376986633357),(2151,66952902),(2152,47270111824),(2153,15146255157773),(2155,32928516757),(2156,130747),(2157,4402984785355550855),(2160,8811378325157022),(2162,62496398),(2163,106126),(2164,17139652980377),(2165,34274623118),(2166,50689717),(2167,98877),(2168,34287992462),(2170,3500820990655270020),(2171,11841933744778),(2172,600590176353983160136721),(2174,33484292791),(2175,8635867705732787),(2176,19498866824),(2177,435270455049298007042056),(2178,4474264337791513),(2180,130743),(2181,127713),(2182,6889819702431378494),(2183,15212957494965),(2184,9857678894709273),(2185,14665084392072),(2186,115360),(2187,4601566138545811600),(2188,8738252460667415),(2190,8740317004098064),(2191,8953894178684471),(2192,31856872077),(2193,23380216818196),(2194,3419216088935441),(2196,7894518627905686),(2197,25945779345),(2198,2621097097565259446810),(2199,6414433838246534),(2200,4401504215877573157),(2201,12942121703469),(2204,17484860682810),(2206,33216123572),(2208,2471391331789052940),(2209,9859949053882897),(2211,66967784),(2213,34282487967),(2214,14595412521561),(2215,23380213643801),(2216,12528190827145),(2217,4474263800920601),(2218,25945781393),(2220,2114708356470792),(2221,7515245269902177297),(2222,60924077),(2223,2861375151289443052054),(2224,42024595),(2226,31998448297),(2227,31992928934),(2229,8988401584932002),(2232,8671741968485545),(2233,16936995753129),(2236,4403268670215775896),(2237,7894171539812496),(2238,8600477307580562),(2239,17075377134260),(2241,2290930479854796317),(2243,60661929),(2245,34286444177),(2246,1660425014953128468),(2247,32805046917),(2248,31736307343),(2249,17555470255266),(2250,34290881177),(2251,16310720352421),(2252,4263158245243418),(2255,1749511363776492040),(2257,3416945937627673),(2258,17555203658922),(2259,2183160605466438670),(2260,12392635386509),(2261,16860476166309),(2262,59093199),(2263,4087445900257821),(2266,19257708261908),(2267,15413597209112),(2268,28494080647),(2269,4404040798633028260),(2270,7048439730082438),(2271,3392345773231579661),(2272,17484859605558),(2274,33476143769),(2275,31328406153),(2276,60140239),(2277,16860746704530),(2278,66974871),(2279,27832184479),(2280,11758256689549838),(2281,12943195449397),(2282,48883879468),(2285,19257708261896),(2286,8775843361131652),(2287,18281157157),(2288,33484820633),(2289,16034767653517),(2290,50686637),(2293,3418735867608593),(2294,4494256693794400930),(2295,106185),(2296,7083486392946823),(2298,17074032578728),(2300,8740318624148032),(2302,8989294794986146),(2305,7471476821518872),(2306,5161068573101145625),(2308,16860475116164),(2309,16310720350852),(2311,24606495374),(2312,28367202957),(2313,66968759),(2314,10068163423646225),(2315,5921439236297348),(2316,33350342324),(2317,17488500085946),(2318,56979122),(2319,16310719302276),(2320,8316455413437068),(2321,15354027149460),(2322,25278367372),(2323,16311525660298),(2325,16317296232584),(2326,16310720350869),(2327,32927468181),(2328,2051487103507484191878),(2329,16655125669509),(2330,16860475116173),(2331,9857681307480598),(2332,33350314147),(2333,4186954599251923601),(2334,15965644460167),(2335,4475924120346118292),(2336,34270170254),(2338,34291178679),(2342,7895892067936864),(2343,16242940659852),(2344,31736304273),(2348,13838564274833),(2352,33476150936),(2353,21512920204),(2354,15766344002196),(2355,31726838412),(2356,24467488279),(2358,21512919176),(2361,16240656586796),(2362,7329984501064332),(2365,14588969297037),(2367,15829951401615),(2369,4258763493333869193),(2370,49378979),(2371,20218437193225),(2374,62511249),(2376,12392635386517),(2377,188199),(2378,6345029452370052),(2379,276136581482163432424215556),(2380,24201998485),(2381,15971291306632),(2382,4493056915609301650),(2383,4602273061315110050),(2385,6362747906616496648),(2386,16248977302157),(2388,66952905),(2391,14868009003017),(2392,16387099430029),(2393,31199154852),(2394,17488072983064),(2395,4602519283334468258),(2396,5922058785329796),(2397,794076782710791342316096580),(2399,31733161612),(2400,8174410238603925),(2402,8530729728574626),(2404,16386970984645),(2405,17139119786120),(2406,33484286612),(2407,24337795628),(2408,28324242140168),(2410,66952849),(2411,28367743155),(2413,16868814727348),(2414,31199154824),(2415,15692245060245),(2416,16035842443925),(2417,6554749992712725),(2418,16868808157349),(2422,17481641017928),(2423,4088064381053465),(2425,16247377465996),(2426,15145449642636),(2427,14537822081400337),(2431,34290916539),(2432,16866929109171),(2433,17211874989738),(2434,4494221854898743970),(2435,62509253),(2436,1172901587402880727578),(2437,16310720088708),(2438,93859),(2440,106129),(2441,12390349482628),(2443,8530867040388258),(2444,10915891057019926),(2446,31181586473),(2451,4422057950488651924),(2452,15417355334196),(2453,8742383027040916),(2454,3768428022059512854),(2455,17273598334602),(2456,54350990),(2457,16861284100275),(2458,17478938051124),(2459,28367202948),(2461,50675353),(2463,34274629279),(2464,25953131168),(2465,1750498381890070540),(2466,50672273),(2469,11016496293518),(2473,33468277910),(2475,8989157359977634),(2481,2994939356789273),(2482,33476144821),(2483,33468273305),(2485,62473870),(2488,8740314044197406),(2491,8740317007768094),(2492,2584130318511991168525),(2493,8775501788309145),(2500,17140733536921),(2502,9998206727893516),(2503,33476143764),(2505,33476143637),(2509,65376885),(2511,11759150042456590),(2512,4902700979855825932),(2514,25140474510),(2516,24603868817),(2518,15487029034641),(2520,3500504125685697668),(2521,16861684124292),(2522,11839114382980),(2523,3608941878620525188),(2524,15971962424516),(2525,16797136160921),(2529,158489),(2530,1118156606040701152273),(2532,115413),(2540,9858297366852113),(2541,9858297369999897),(2542,8989158027117721),(2545,62509201)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31687,get4 s31687 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31687 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59c800a8ea8489468ccaa46881ae056a48258a52d700d8caa1d5815a4b5807206b806a00d8caa562913e58aa3fa1d58c9a3a9851a7b051a74699bc54b5c4ee00d50a33018e2e1024c073019a5100dc0361fc90a1459c07a90450a30148f6f0039479391d48e263923533ed1668069365131ce4a3939fc232f443f14c81ad051c43e13184c2617403700d9b3501acd5658a40374bf8036014800e4b59ba61319c126b99c165f0814601a87f2329807a83997c2305974e44f80520038cfa472a4ce4a38fa62738e5a2d592323588d8533ecdde3aa414714c81ee162822a6de995e180814501accfa0919a6d00ddb361fc92de014800e01a92fe00d9ba61319c1201e8ca604a80a6645995e07d929500dc06a4b792fe44f9ba61319c1201ea3c63059b82329858a44c813204a8ad600d8ffe35085d902cd296037958501ad2de4bf806a33e9ba61319c1201e8c165f0a0e622c800604c812a7f980b25d2834269b4cfb6378d8e22b893101ad2de4bf806a6e984c6704a3c635c8e46162930d01ad2fe6378d8636388ae3dba3c621e85321629b7a7059c0a3308bf669b8cfa104833a42899ea73b80694c4d8326f198f60838bf94bfdba6130983d4becb1252d52df6cd9ae64b5c4b66e944bb01b84ba6ae52c730a8e554a3caba2b38fa14a0cb0e744525f2c3a0a148ec66e4bf52332c4a115488cc16395493f027893d480d3663dd80bd47fcc922b59e613e6dae670484d660f4cdb2788cd93abe1b29978ead014c0523558f9a88591ea1fc93b947adbfe4f451bb4a592ba3ae92c13e6c7f23e6805146de5da56e44bb12e98311fbc7ee63d51a708099550d0c3420cd8a8144fc42610b875543ac02a006812d435cdca7654f9b3558f613d3cf9a3d350d388a913e7a5509b4ee93d23b093cd417d3d24f58eba4ee505341484b61319b09414da961349b4d22dc42622d50338128e55188d29618892b1402c42678da4693f9d80a47e4f9f81383d12fecbfa4a54f9b085820a64a4f6f3128c1632d4f5b3db985a08197e5301cc066524a932a484fd223c07a5e346ff0c386fd014c0526e940bf2239479014cd862718d7e0148426269804a02fa01a1fc8f6102fc7f236189c6269804a0148d7e30584263d640b707a80b602f4f6b5108eb65114f670b990d13d8d3ba3d7d3ce3af93d53d6cf422fa93493d3d7d608498453d2cf4a5f581f65f9455b16e85593d2c1fe08298753d0c7e27014d273988a5231a4cbf04a81322b59cdd310c4da1309b4d02dc0b607a488f2239499301c1fe6004bfb4ae8ec24ac49d332d89d258a4ba370484da60f488f3b094911f6d82a61881465f940530149ba51f4c56671140530149cb21f487da6e49ae51f6cd7e3bd8d851f4dae601484ce60f406f53184ce12d9825014c05201b98321f48d8614c9cb26da87551f4cd8672c806e6f39bd232f9aba2fe890a33e94166f0406f3619c1a72c80521d5806e14c87d26da98151f4c53272c87561599b6a618406f72c890a01b9b0e6c08cbe2fd8cfa3b88f9a75c9afd01bc05272c890a2e8875635f89c626989be3bd8c061f4888e2fe965a1f6909a01b8f5e5ed9965301c04a10b913232a8c9a2fa85fd2e8d8626159416596488f65c9c3a5ed9d4a01b47d36d2905201b46e33bd983d014cd860149ba517fc7f258a405372c890a17f80521f4994e07f89ce1b847d30fd90ea72c83f615991a607f86e30fd9bbe1fc87e248e40530fd8f6626287560149b0e1708cbe3109a95014c3f63d9875601485665e8979a70e8c061709b529438ba23d8900a2078882223a50e3da8fe606c83f672c815a3109bbe32e88d634987e214ba05e1c190321f487ce0b986e23b745ff72c890a14c85fe7129b1270f91ea3d28f5a3d78ee28ea8f4e6d58f423e799753d3c09e12245ff14c87563d39b0e6c08cbe2fd8cfa4268ee23d78f9a94385fe6a585c26534f4f14c87560149b2a3d28f5a3d38f5e3b88f8e94385fe435965a1709b513dbc21607f99693d9dc4a1599b11310cc425808f666ef4d2f10b9cba9974ba30fd8d2e712a50e3db905e2e88e9a6ef4d2f1599b1232f8d2d469c2426a150eb655856665c50d7659997665c8c0674c50533d38f8e75c9b453e7c06e3d38f8e17f4f43170875501ac06a20748b730a98d5048c0ae3bd971204a812222888b60be8a8238999313bdc0ae1398e452fbcf9e2fb4e4701c823e5524d2f943a52634b45ff07f85fd390d2324b180da4d64e2f355a1e1364c07290b47b736493964e987b64e24d934e693be1f0938d325d2264c680de4b747bb1f187ba5544c475d993fe14d947d2f5c03a93d461f27790fe1878afd2e0c56268b4aa701ca76d2a4c0728304a77020807693649ff158968111bc5321e742d78d582d611b49e70f89ded276cabe80794d29dd496f6519341252c26e0e746433cf8641227dda681547a73cf81711d7c1a693145ef1c986f9179e37e629451f147925e038928d147c0da035946912fdcba147442309e828e9668aed) (ReplayFast.packedGroup 6 0x30898d62039e6e179936642d8446842a242807a5be26088c246d87aa13281d21018259132d29649d922e1f884c9203c06a010425f002804235a814613d9365015c00a346962a002825e30884260108d6e1638cd2353805601ea4161118475015c0420028d6a58a825e1098cd235b858e3089e6e63585e642d8d4e0519366111a10a890a01e96f8372880922e49d829266d9a0e5fd8056681425f002804235a84f209745e72ae8dca39442ff0bfa695163c80e204897912dc58e61d425f010800a35a85e64d940431fc85d6002804230884b6097404309785d6002804205984b63458bf1010c04200285d6097842e335865213c8c0a00d40430028d1a01044b712d8f7656244b710ba325010c00a175825e335842e2fc8042056816612d8ba602fa01a9f14ba70108ba62dc85e601b8c0a35d9ec20948ea639e9e5e9628c520d090e92fce1b291344b7097a1b219483f600285d60978cd610b852e75984b680685e636289be19f837249944b702f8bfa17985ea12d8d7624fd95607e9bc5163d8f60819929097c7f22fd825e175800a24f858e3088cd610b962a3f99e6e13e807a2fc847d2fdc7f2097893e175800a1638c2211d807a05193652fccd26111493f09784f20028d1a0fd825e362891663089a601289be27385e634485d6335842e3f6926638e9e6e8f081324d8818262e8bf2634893e5f5425f175825e0028d7625d85fe1ecc58e3028cd610b8caa31e9e6e64b84762f89e3600690ae913460308481f665a425f1fc962a2fd800a1758cd610b8c7a0978c3a5028c621ec8601318cca63028d7625d9e6e32a8cbe01c8d1a35d89760fd8f626ee848912dd8f663484b662e4c435b8971e158964d2fdcbf601b87f230eccaa4d94bf713b806e3f64bef01e8c2210984768ee8efa3984bab32a9609051c1466cb81462ea4be714f98292eacc426094ba32458d892e6d88a64989f664e49d3592818259849833d3983263d820e6f148b35628be91fbc5ae0698ba900ddec200d47db26694851d5cc1a6b8466b68798a5180c66a68b45e74149b2e70d9bc912ecd1a002406f12e806e6cb42331799a51048cc6293f40532e89ba5002c7f208c8d560488d8e273800a180823217187561378d5a0128d421738122014800e10a962a4a5a0aa3018c2a1049e6e8f0460308c8d560028232180800a08c85c61d58232356804a350800a0488c5e58a900a3954123002823204884e21718755048c2320028122180c5c6156412308c8d5608c800a17187568f1860200282321738d7210a98d606989ea6e081020218052003800a10a9296048847b3d691a660c423335f8d8608c89ce11e46e330584e211d80160239fba4c9447b002855a72c85c2014800e11e83724a5447b13888b201e951508ccd86273847a08c800a35f8d863bd842a17086529ab90a22fe447b35f9aa611e4603324962911ec00a014800e35f8d862f986e108cc00a35f8d863bd8c56014800e10a875613880868f18c1611e853249881021fb81ee43989d6090823232da01a33e91b61f6932203886011f6e00a2b5a0de664460360c86021f647ef35f800a1d584e2021847a3058d863bd842a2e689d261887ee2fb9ace077a0fa0a789812fbdbce014800e65c81fe4a54b9b2e6880e86780492e6cc5610a9e5e4bf49d335f800a1d584e2021847a10a8c563058d862e69ace02e81524dd89d23f981ea387830e4154b9b35f800a1d584e28f185323618ef624280520038b9a2f9d29626f936603791b52e6d8321f698666158f862fd8ee274c47ef1029a8517ec4c604e44eb005a769122cbfa8068621115cbea58a400b0029b35106ccfe2e68d010dccf4a1fb40a732a84f1002c7f200240a3056858a87b40378fe8ea5002c0a20029cb200d80a613a89ce36340a7028800a156a2022739839028c00a72c855a44f805200d80a23638d7e2628ce217280a682a8db230a89a60129e6e398a10a2ae841269499160dc81f66524373003929248992ae0a3a0d1029cd7e15685ca6e98bfa64581f665740a30029cb244f80363268caa13a80a60288d72269804a58aa3fa3a98d0e7b040a700d800a72c84ea32a8c9a44f805212c83f60298d72269804a58a8bfa3a4a3fa3a981827b097d664d8cba34a40a772c84ea32a80a34c48f4e2fe400b00280a2363823e4c640a3002803632a89ce027c06a361400b014800e44f803612c91a23638d7e4b580864d285321628456027800a8c88152029859a6ed804a01381ea26f891223d98d6260837273fa2c22ce8da20d0400b6e985fa3e48f8a3b48eca028908265c996e59c8c3a0028489028db8e0289951027cd8e014800e4b7890a2f9809e17e8f923e38ed2418841a122a3aa7114be76f39b5e6f29bc22f98cc22fb534b46892d60218d7e44f803606b80424c68d42353806a11197914c6c4fa00d52d713c8035468d13e00d8c9a32a92d602191a2162958a58aa3fa35592ff3a9a6067b052df60c986260a85fa3e48f8a3e38ed23b29062)) (q (ReplayFast.packedGroup 6 0x29481e672f405b1ce95a61cea22a0ff93ba46e89c68089fe2277804a26e9322568958e561828e38089929e282de548805a8fc8dee0b09a191cec00e47a46ef1a584f11bac0ae04b46e339c8719194d78274346233d49515187ca960a39f720e3461b2a594a60a39f71180d5764d0857e51045ff2ef8bda379a14517ed2424af925615f9285166d7fe69684d6688425b096942254944bb12e95a5132d41e1f2952112ec7ba507425b5418259122d3161f192d9115d3220d0941d0e1cf5256143730c581826288bd666043430b683622d2828e7919eb5096d2ea4fe42331a686f9083c69a7f1419b239819a1864123192874d016c30a4ee8b4a0a38aae4708b522718b6a1d481220de878e9d6862652c9296060838e3c88f0e41082ce28090fe51e8db2205849e0169db64009c021bb41234ee8b4a0a38b621d4879a5548d1a39c836a0e58f223cb904218740c303693c102ec20608497c5014c20e61b40430da955100dc182631402b00392d1002c036010802a03080ba10a85c21fc800a16b859a08a9bb636491322b4805258aa21204d8a7e918405308a8d9210a9bb601c859a01482fa17e9f8d014c22a364a0b293f400b010802a03080361fc800a014a2120488135014cc225ee8d0a01ea43e02e842a58a8fe68ee8ffd00dc7f2010802a03085ce10a800a170805283d825a909962a4808fe63e68ca646d823212e83f600d80de122423308b87ed014c25a1fc804200a80c2173a42617085ae58a8e1e480800a0d09e06766805246d8d763e887aa3d084ba0fd823203893222b586e10d0c02a01080c217085ae0028d1a8cb425b00a80421fc80c217380ba4c9805248042331809831030c02a010800a17085ce03084e61378341030c02a01085ce1fc80c210a800a08c84fe3028d7625d845508cc04210a800a30881db22c9629030d95a00a8042173800a1388d8a24587f203081da08c969e4a541db010800a1388e56346a1ae104a10a29f9d5d030c04200a85c209681da012842a00280c22fa8c2291540c303085fd096c22a13785ad030c04200a85ce32aa7c500ac0c200a8042002825a0e187f20dca0f602f8f9a132862202b80727fb95162b4962a86c8e2e884a4628e6a2a20bb914a0174373010842a00a825a1fc8bfa0e1837202b958a58aa21212b8bae2fa46231de971d0e1c25a030800a1fc806a3628916010825a1fc806a58a8e2e0e184de562842a00285ae3358d128b5438700a8bfa1028c050c3ca561ba425b030802a010825a0c380ae1639fee0e1458f02b9f8e2b59c2612b438700280420c380ae096802a03083861948bee16b8cd610a84b604c44cb5e5972213496e512dc756788438702b85c65999f8e7fb888e16b425b030802a010800a0c383863628916002804210a802a030830e0e186521258d8a395875613785ae3358be279b89ea366a10a3988a4e34688f2243825a69b438739584de124842a35b85c616392f616ba10a78091e10d0cd8a24585ad0c3c0c20c383422e880090d0c02a0c387f20dc8f76188430f1fc802a0028d6e355847a18840c300a80420028d6a35d87f20308bfa11e97129099629030c00a35a86520308c0a0108c5600a842a329830e02b81325c48baa04e807a01c85ae3358be236796890c3c00a35d847a010842a35a865280687f200a8621030c02a010800a13987f235d8caa11e8bf900dc4b660c402b0d0800a00d802a83d80c20c38d8a08f82423e687fa02f430f0d0970a010842a0028c56302830e7978ea63889c010c3c5fe030dfca03040c73db9361030c342002803600aa0f60308d8a08f8f9a4d9802a0d09a9a36240c3002803600a80421fc80c21288c5610a8d063878c0a5c28be206581a2267830e19186f9030d70a83d93665c4900631584ae03080c6302842a3d8800e3419c0279b89ea3368a8247fa37239386d242794e10d0c00a35a803600aa0f6355838601a83423f6438701085c6355800a35a8c5e334970a00d802a83d842a1fc93663e680ae01c823a599a3ba9d48e1e7e3a05a3948be236c9e363678dca1ce90b60b0997a0e143431fe823a3e6402b132865200d804210a800a0d0a2122038bea2eb8c2212b85ae00a8bf1203c4ca010800a345865210a8bea0d046032f997d50d0c4ca9f184ba0fd87f2132865200d804210a800a3158c0a35d824e09480ae5f0971216b8c425948cd674e962a329a1ca21d834243aa44e7568405132c036010800a5c28d6a35b824e02b8d5617185ae2fb85fd015c00e3d74037015a7c6015970a010842a00287f232a8c0a341803658a44b760a853660543874e093024dc90c20da93ed015c00a35b8d6a0108c5e334970a10a85c61fc806a111805613f85ae08e87ed015c4de890824d010c0423558055097c03a0e1425b758a2f62ce414712d860224f40571fc800a3468042356804a3538056172800a33481460968426308807a90584761118069096d12616b41470108d5a0128d4e015800a35b8d6a33481460978426) (ReplayFast.packedGroup 6 0x6c81f20f488962ef92310bacfca3fa88d60ba8f7a142871e1c686de94b8edd2fdcabe2d59d8e2869586205884e95d4bf338e81622e894b221895524ee836a47091ca01687524c894a254882de2fb870a7f84bef7ad9e4245e4be72739c692f5c00e4f34bbf26f95852e8c16214ca1b21e64b677ca8bea355a56d250c05a42645ff0b78e069e244570ac8ba1058c7920fd8372115920a48485fe058944117fc45688495424f4878655d805a57c8b460dca0ca3cd8f1e34da68a4ae44570dc878617f93a2115a68a491445744d913a058934e88493921ef805a4f3a0ca734906e44e91361158aee2d0a3d642293c681b93c117fc3721e18942884a68a2d1875299d85fe4a291b246b951250481820b983620e68f1a3c79cd241ca166422956681b955d17fe6762a78b4617f925a34d8f1e41c908a2df942a265a55250c45ff1d4836a1158aee2d982e61ef85fe5654b6749f818217f96b5250c3721e1805a47d91fa058943a250a68a4ac494301691fa47d9572884953a8328f363c78d362d281362bb44577ca830e2c397310dcc372115934e4b49fda491805a4f3913a4d391362faa21225091464e48aee4f182de2d0899685b9d924d880ce32691ed250cd560c38c02077911d115c3724b483721e1805a0b689424f393d24e88aa20db913a2d9a2127ca830e96a939239a8aee4f187be83289de2d0845656549430e8805a32143730dc87862ef93422509fda4b649434c5805a4cf836a2a78b462d6911a8849f2a0c3a5aa4c2a4d239a8aee4cd87be83289de7eb84573cd894211545ff26285fd2efc3721e187525b28a8e884830e2bb83421a694025299e4282e4ba71ac86ae1a597ad1a6c35e0daa2aa50443cb2d583c90c3cd5630081373559f2a04d8bea2c3830d17fde1a3558c010f2c83a3789e4e289869a90e43731e483f60dc922e0dc93421e183ca2d18a9e4c58d363c790722df8aca265933295493350f2c05a4cf43730dc87861d48bbe01285fe0f2928a2a88b462ef804a0da910e4aa92a22fa898e2df90723c7839645e827a2bb8ba32d5a4c90f2c05a4ac43732e98ba22d181821e187520dc8bd62668aca036910641c90863c78f020e6821e0d881b20f294112f5cbd647589a678643731e48f52071828e0dc4ba3060878601687521008bbe01285fe2f98bee2668aca44190865588f022e8a7412fbd5aa73e95592f9cbbe2d181822f5899a2b280da441907241d90863c78f0e3c08d328a1830a5444bd75579cfa56b4bbf3548cf286745ff3d49eaa17f8be92e9cba61e1805a55c91f647e836a2ef95ba0368bd62fa8b568e48de220e95ce7939de68a594392f5c05a1d48aee17e861a50e82de42495392efc05a47d89be7864ba701695f201684021e1957247d91fa2fa9eaa56e8ba62d2870a2bb4ba70368d363c88f263c38efe8a18ba62628d565b08d869098eb23448d064649ec12e9c1820878ba306c8e2d2a5c3627d09da241945970c589f21654a3f77683e528ce0222bb489f0d8889d280c8f239080de4b349cb34d9da285549a300387ee132a12d25ec7ca84b493f3ee902523cc3160358e41239ce724e848b30a2a319223c9f2003828e48e45970b08dee16547df53d9931115cb660b98e06733a0c9016e15a01643fb00393210f9d3d200395a1016c05a7b883fa0f99e662b18752272a0227f8845629589ba82387dd203d3c6003958d1fbd41e003934d1f7c79a5bb8fa21f74457417800e11547bb4d18eba4d0425b4fd8259016e21601647ab8318e9a28f477b4dc8aed1d5c1824c743ff0b79de1089c9f20a49c55016d1f20899342016822648b405b9e483fe0168aee08987561de89ba8a687aa4c59302901a35d1eac7521e283f64d793011dec7560168aee2d2822626e87521e1879266193464c593324cd83f64b6848a0da89920608a3e7bc42279e482260ffc04a2d489ba7a589c62958779089e7921d583fe08992a626e95aa036805a1d48aee17e998650b45fb0d882da18642279e483fe1d5805a08999862bb875249585fa4dc878688e42271d5805a2bb83fe0a389ba1d4a22a7a583ea2958a5a08987aa4128f2e529838e0d88a32060878a4f947ab0a3a29e9bb915257042270a387d61d487861e48a324bc94a60608f1a3c88f267348f0e3bfa42a50989927a0822688ca0264f743ff1d583fe4aa87560ff805a9e489ba88a8aee1f587520fa87aa03687ba06092f21e48dee0b0859653b47bb18782da50c43ff9e4805a0ffa22a2bb87520fa92c21ee878637b82c288e85964dc93f11eed25a15f92890ffc3fe01647ab0fa87a90ffc7d626e875288a9e9627183ea2ac8aee0a387aa0ff80da20587ba3c8838e05d818224c8d1a4bc47bb0a390e11eacaee1ea8dee0b0859653947ab0a387d61d487861e492f2060838e3c69cd290294291d5d2d201689ba88a83ea1d593c11deddd63ac8b2e39e805e3518d5e17f9c011d5d2464f19de64d343ff21380da2649019016e0120168b528d689a22e383fe))) (q (q (ReplayFast.packedGroup 6 0xfd87861d48e7210882de1f08eb651086027eb85f62728aee34892ba2378f5226195d5108ceb655041c71e483f61e180260169fda07183973ad9575071ceb659281c6441406b0dd8aa21e180160e5939223993a238382de1f0806a4d3836e7168f3a3d18f0e3f090ee3a78d22108936282a8caa3778d8a9968aed108c2de0c9a63203380e212093c2329982101ad13a44d87920fd9fda49189fa4d8a0aa32a806a37386b213c98d61258d8a35f9e362458cd646343970dd878600587520e584225049512934897a1f291769c98aed108c3962d1837601687920fd80161d48e72058a0aa1088e0e1f0861e100869a4f889ca499461f1d487920588e5682a836a1e1861d1a6c2de0da87520588b462a887926938bee7b58aee1838aba44a86ca68a827a133a205187cca6218861e4f88e46521461f0b787522fb8aee2ae912a6ce971225044232d194021f1842243143972d183761e483f61e180161d49fda0e595124a282de060848a518a0aa32a8dde1ac8aee13f80ce187448b858899652e95650e5c7920fd8752058a0aa3958ca604c83961f0848a44189fa1f6448b4a89f3e499439749f9d0a54a43771e483f61e180161d493164c292d239c87c22d1836a3ad93420dd92da9349c5a45d89ca17d8f3609e922e34888de9c793362bb89522778a8a8c143771e19316005930a1f087924b48b463ad93420da8e0e39c911a44583f61d49fda48b8d363c68f1e3f290da41c86e23a7908a1408d224cc85de1759e0232981e221489be4bd435f2579585026c05a5984017009805a005962a009805a1e1941a009805a598835e0168c861e1835e0268aa21e487522188eb6510860257582da1f18aee7eb8f52261435f1e18026016941a009805a026966200987927f6805a0d78aee0fd8f523ad964a74295c10d7c05a1d483c63c790728018eb659281c726594ba575409b3ad9341005c752387809a47291c24c893ba005941e07195521899efa90e83963c79072801898a781a3da81f8223561898e20341c715f8b4d005c09a4ee932247091ca387805a1d4830a77e9a4241587021be879a5548b120d7837600584a618b8e723708e6656483c63c68fca40d409b01687521e1879278187fe9b28aee2d081c6100886202693a250493165578a26559836217e889e26396b603381b2371409b1e1879201687fe0718402218804a9b28aee9869e0639c822202693c24f1934e263836e1f182da56542231e1879201687fe0718402218804a9b28aee2a2a61a781848a4b692d24cc93362639fae27382d2235869e9a941c79b28aee2d08a8a98687920fd87861d483a27f6830a077a6a61a788d62628b7e41c8f1e07193a21a69315071e6ca2bb9e060888e5631ba61a07794ce9b28aee2d08a8a78194ba235898a2df907241d8f1e40781c64f092464f188f27d842234b4933248b836a0884b4f9b29591289e5c64e8483f2aba46d1ebcd1a06989ce48c42b70ad87ae20fa43a1a78a251c7e3c23be871d2bcc1b2140a6612b8c05a3d849fb17a9ba9257cca67808efa92849436109baa1339ae9214e0aa4c98e55201d04220196ed1b7cad67099f5e3958e123248f3101fc2f237782b22d39d5e1b7807e83f471f2b59c26395a60a35f46af21480111a5c05a592462b1ac86ae3959f265f09d5d08dcc5e36242332738d863628c7a70041cf26398fa41ea015026e6ca2bb8e1e1ff87520da816245e9f26395961a3c68f2208c8c92183862a1a5862e3f290421c798d643f8502177881608b81ce08d8099235ce565868c7a324862e6359c02361489734d91060588f22266a0aa3958f0e329952e9ec9489088c182088486335693ae56c469b0a3917a0e3869a0609289216c13a1a79689058cdb237796aa2bb406b3768ca1009dfca009804300387d625040270099fca058402701a80428ca805a2b58e167809f5e1ad885a009a13e5b291c207240270088026072485b3859e028ca8ad60bc97a60d3835207283d600c802204a48576759bde27d9be9110d3ba1fb95920d895950dce1a241b8fca0da84425ad40430dca212016804256641172c48a5a04540434c8806a385875254893ba0b79d9e5648bee82380411b7c43210986c9071c3c607143737f28371142c36a430959101ac06a56843c70da91790e5c36284a917a0bac27a9c795910a7c5ca16d417f791a36901ace3a058805a01a817b2f5959901acec22a78e3a05e81622e883f61fb878e01693ba55483c60b987be7eb898a01a9c6905ec05a05e800e4f38ec205ece3a058817a016959905ece3a0588ba252c88621d48b5a2a793ba47291c25548b460da8bf20bc8ae2678880e4a589962df906e41c90763c79cae40783960e6827a05d8bf6564817e548817a27e88167ca8d1a497417b4ee828227789f636d8dba05e417f0bca03651d829e2cd8e7a39f84a612883d22f885c242f417b4ee817e05e8176407902e0da91be47091c647294b21d48e060ba8af239a885a7758c362158e22399895e) (ReplayFast.packedGroup 6 0x11b469b2b3882918ac01663245e738485e5188ce12435461f00586cd183c0161b1460700586d117fc0161b045f700586bd177c0161e7459300587a114ac0161e541df2f781dd144c01628d450b005a421141c01626a45030059d05132c01629a41030058101126c8663fe44632988461125c03e3bb4483770917d03dcf3e03d444307787090f2c2fa38a41d732781d50ebca6e35843973869f550e1c0161264373005a47d0d7c016731434f0059c9d0bac4b26e242b7898977909fc4826be41e7079804a83e420f3a2a169071c0161fc417f1d98009009caaa5298f1a3c88f0e41089de0a390fe41388820c740170168016009817901fc05a58a4027016802600595fa1d487861e495720fd93ce39c807e4ac87fe05f83da50e87c6071953a272967617d8b3e2d285023488aee177852a3cfa13a1ac918d071c05a00587fe05f83da50e879201f93ce0fd92b2060878655c836a00995fa1d4885a57c8e0206f8f1a34d838e2cf8b4a09e8aee2af852a3cf9fba1a79fc618886f106fc7c639c9cd23f290da0eb86e24e18e9d05fc05a005817e2bb8f5256e805a005933e01f92b20368aaa05f8aee06f953a0b7802657e8e0e1ff840252e95ce0718ada7b18f0617f831e9c995f1071c05a005933e01f92b20368aaa05f8aee06f953a0b787924f3878655c836a0fd875234da2063c8827a3c3a71e8ed95f105fc05a005933e1e483f601f92b200995fa1e1957206f953a1f089fa52493ce0da87522d2828e5aa817e36ca0aa57c41bf06f8aee3d481be2bb807e01687fe100a6ca0c2805a00591fa47d8b560f282b64158a5638c8e262f89c026358d7e8fa9fc6083869e79541bf01f805a005933e4ac93ce1e195720da8752529828e3c88f0e06f95ba0b394927f1848e32b86ed06fc7522d2828e638407f01680164f3878655c836a1e483f600995fa1d49fda50e87c601f83ee218933e57382da15f94be5d88aee3cd8f3a1838f1e7b38f0e1b88f5256e8aaa21381be54ea3062b6a25a5c941bf9b29fc657c883e524407f005805a01f81639a2933d01fc016016878655c802657e87927f6943a1f193ce0da83f61d4857e52f8aee3cd8f1e7b386e29888f5257395ba2138aaa01f953a8c18ada89696a501fcba6695853668c401700980160718026005807e51195a61e1879255e83f64f58b4605892c234d8f1a3c79cd241ca0ca42295465719e0657f8a9e2df89968f795d9058c02600595a605881bb9a29345058c02600595a605895fe07b807e51193d62d187861e4921e48587520b683422bb82ea21895da3d495c6263a016833a34e41d81ba06f8f0e09f883e3e486050bac75200980164f5807e51183422bb87861e4886257689ce3d495c62639bad058c02600593d62d187921e1957a1d4a68a4d1816282a8e565278c6e32995c603881ce21895d901fc026005807e088d5a6071c00e4f540b372495d901fc01600987861e4957a0fd93d62d19fda4b08d363c7907201f95fe2a78b7e26594ba576407f00980164f59fda4b08b461e1957a1e483f634d8f1e41c908a57187527818ca62b39e022258e5629f93461ad83da0d340173af8016009805a1d4807e02c81c61e383f658a93ba50783622d18cc654884ca0b99c5a45d8f3609e8f1e0e681824a5a38a98885060888441071c0b24ee807e50791c24728016009805a1d4879a55484ba39c962a8e2871e2b595923248ffe3428d42361898a11083720b986b204e952102cc07e009805a1e187920fd80b2071966216483960d88b4601687521f18eb65928d363c69cd23f2a5ee41986e22bc95d5071c07e02c87920fd80161e18b5a1d48ad6216a38a18a8aee2778a8a2d081c623993a2491934e4e487c62b7836e38382e671696764f18f3a1408d5a3b7918e595884a95841c72d081c60d882ea4a2a1f254442eb2d08a8a7098e721f182ea0b989ca17d96767eb91124438d22140898a17585de6eca4fd0bac3622d08a8a49f81822b796b654c899a8f79529071d412496836a06096b6265899a50ca3de50a40b39a2801501fc016009805a02c878e1e1837a1fd82764c1a74a0fd93ba4a5880e06c8182265962a47282f2470a0fe0aa807e757a28256440b3009805a071962a07193ba2d182ea4a5879a47091ca005a38a1c7959231b8caa3298a8a51e958602c899a42294ba41d966a20342eb47091ca00580260168b9258a41c799d80173af801501ae16226594ba5634017009805a01a962a01a932200595220b793ba1d481c6132941e26882ea45d41c701a93ba2d18016548932201681c6554a2520dd947a0d79296440a1620798996203435f016a2524ee8ac20d7880d0ddca7e43e435f29f93225488b4651e868e7809585071c06a4c8801654882de4ee8b462a887521c1836a1e6837682a8bee56481c64a5a24a0e141c74c891c2472875207481c60d7437736c8dde14241c754887c20b7947a0388512968406b009805a01a966201a87860e580161e4837601a81c62d18aa2)) (q (ReplayFast.packedGroup 6 0x563412b82a8129052caca41d901e2668a8a0198ad605f800e47191be4728e1e04e9f8e7a3a3da36c8c6e51e8cba83480de0a0838a256889a63e814a1ab430705f8b7a005800a019800e0c1929503dcad226f8b562098a1603d892e850915a3ed44230ac85050f2c9be2d5882628580f6372876d0f1c0167c241cb67781c90edc43210985fd04acad67578606183807a04a802e19789ea3849cdd075c2f20f59e0e2dd83ca59e81d50c1c70600383e66e787622b594e24729f11087cb462669cca422417f99d806505cc0165e1800a0fd87664a240ef2de941901ace1a80040671a68b7a019962a05f806603b806a08783060a28b7a0038b464a581723c28f0e3c790761e6a0162b283f62629f5246d430700380664c8421f2de80ee019841201a9dee1b4417f01a800e538806701a905a01940b311b817d019c3062a880ee2de83c6087828a01980b259282260eda221089c42255140b30198306087828a0f1837a2a88b7602c81de1bda222089919a82a880a36c83f61e68f2241084891bdc28a2d18f0a3c38f1e41d879a8058aca0fd898a265878a41186f69428e8656b8d1a1f743b71d58f09089c28a88882ce51540b30198306087828a2a880ee2d1910e444927e8888f0a3c38fae41da01626286f64aa898e4a89eaa2b38ca677f9bb23468d0649983f679b877610e83b639440670c1821e0a283c603b806a01982268e780b241c87573c7879502ccb468058aca26580b21b8ceb657542270c1828a78194ce20283f61e68f223c78f0e41c82ce2b29485019df020c28b7a59280662de964a38787022bb82c24b0878e3a68225087c3c60de830603b806a2dd8b4649d810a461918208794d6204a00685890725139cae82a8db2122e29e1e18aed087cb467c09e0606c94e6036899a42290863c087f21d5821d019c9e22ae80650f1c3062a880ee01a8b460f181de20a87a21b887da46b95120b7a2221228f0e892946241d955e8058ace1e7482b2de964a4a2a34649f94ce78192666db92a10f1c30603b806a2d1927604294de5408e720f194d61f08e0e204a006441a16241b83f651390da32a8e9e3489d19204c99a26594e672494ed0f1d4de2d183c67818f1e54694e51f6cb460daa0968d18762262899a467919a2e7952a33d94551e8c28a2d18b7a1e88eb689c836a82587627eca33226689962e780ce2bb95c6576a2263f647a32d18b7a55d836a8258762262899a0028b9e57085de3f68cae8ae46e30a28b460869e062bb87a21b8955d1e8caa22d1836a82587628d7899a2e78db282a94851e7c98a6ec43c708687f22bb87520f1478f17399f90c1c06a416830695a878e44581de0de8b761e140672dd830a3879e068e780651e3c0ee48b806a4c083062bb829a1e387971e5879b1dd9d7d1e3cf1e41c878e868479720283f51e4c9e233a478f26289961bd93351e1caba1889c2640f43070c1869b01a90590c1d3160c187861a6934603b8b4648b930a7e28fd641f8f2a2b2961e4cc827a76347871a6806a95a821b0c289e22dd8aba387a6a678187020869d951a6d31695a83062bb80ee2de8762002829a2d1922e177961e3c78d1a41c9fbe2b293310c1c06a4c040ef03b8786074a1d5041c24622e40ef1e39fda01a8b762d18b7a003932258a980a47086d22b0958e0418ae605c8f0e41da01626380ee46d41732a8800e538a222548410700395a62778b7a0039322538962a04195222139f6e9cd91b5041caa22d6800e54882de8888e0e79a40ef0c18a1620980ee0418dca1a681711e3dfda2de830a89487877f6806a2de86d11bbc77600246d3003852a0029b9a1a3c7625544443329a4a1042e66a53f406b071806a1a38b7a10486ee424912e1b4800e005800a1b29b9e0fe95520da810a1109fe1042c2de82e9e763c2898a34681091b4c6ee1e19d9e1b447870058b7a00283fa6e786ee0a38d1a1e18db23768dce8348d662628ff51e1c3fa0a3800e2d18eda1b387864a546ef2de962a2de800e4c892961bb8b461e38ae6377a0aa285936646d899a85895211e3cd1a2de8b460a387867ef91b51e1c0da42290e241d46ef2d18b7a9b29e0642d91b60a386e326680da422a0d241d8db24078f0e39b8e551a3ca8e1a343770058d1a06996ee2738d8e63785ba0dd88ae614468f1a381c62de96291a3dfca1a346d300395911b3c00e561468f01a81c62dd800e60291c21a383ae2b946cb00395210ebcaba27887ae2f994062d583ae337a3d91a3c01627c8d1a06989ce3aa985216e4377005a44101ac01601a9e321b2406b0718b7a58a8b7a00586ca0de800e0718b4677e86ce077a252083a50a2968a7e54883764d9806a4a58ac2563868e9768ca62758e526719e351b3c00e07193211b2c00e07194b20058b7a00286c7003876655440b302c95c5045c3e289581168aa410b72b8f1e9c6810a43f45a351d85a2442425f055825d1b0cc8a40c46bf27c896d03dc81203d46b73278c3d1acc0168dd469f005906911bc016) (ReplayFast.packedGroup 6 0xfd42e3761a1d204242d387682850a3c016347428702780122bb80662d181c653793f20da905a46191822a2810a54087c62b794ee0a394e626695960b482e60a194d50a3c9ae7b242879bda6a50a0c6e2576420f5708eb6571409f00481ee2bb8a8a0198b462de8402083809e4c0828280182860a385fa080889d0aac3f602c94dd0a0d0763c390723c7906e73483620a382da815a6f29c6420f01993f2027c0120058b7a01981ee7f440270198b7a0fd80b2504401302780260048b7a053e1b2592409f027801277680260538aee2a292760a692c206ea1d20a0927d06ecb7a0198c85050e1d2321409f009806649640270048aee009809e05081ba08383ee86c83622a280e643282871d487f9083caee0048026027814206e83620a19d8608395427de93090a1d5fe7dea56906ece9206ea68a95a428385587ca38382e63ce95560aa917506ee1de0a68a8a3c541439a28aee009829a019809e9b8814e37b82c267f409f2bb80260049dda0a08142027954606e82e60a68a8a2d1a31a7778776205885d027c00e0a08aee0098e3a0508ec643c8fe20049dda05387061b5809e4d187ce9b141430a083622bb8026004814e2a282869a2829a87781410aacfc28af4143934a12a45d8f223c787ca3c3904241c919a050a1a10a1caee0a6809e38782c21fc87521e290ca0fd8db282a9f2639591967a2868a311999e35a8e9a66a42830049dda01994460098aee01982825008e0e9a2812b2a289de0198b5a4b682de9ed9e76777812a3c1898a205942a4138ca62b3884a22e42832bb80260a6814e00480660279e060b092da50a87f21e283f627382764f880e210e97f2543999509dde8e82a94c290e8c1a87f412b2a289de2d6812a7ad420f2bba1de2a29f424328f2278a86bd009c01286c80260539501009c14e2bb80269a29301009ce9204280664fc8b5a00994d68778979009c2da0d89e0653987f21d4a12e3a58025077c016689419f01e8076181414f8768011050c98a2a2919e4c29eca0a390fe54a888a0c7401300480630719059004c01203b81c600480624a28aee2d694de55e81429a29315050c3620b6a6c61f28e9654487f27818752009955d018c066504401305081c60188aee416836a2a289de0198b462de8b5a042964a0a687628d79f428cc800a0398f1a3c88f1e3cb920e48185de39c87c61808fca41090722bfa4b271e871a45d8a967dfa1a25708616333814e0b889462068011050c1c60188aee0198142017a03606793f23ec9401067c06651041430198f69018c06207181420da8aee2a28b462de819e083829a1d89f420028f1a3c885de73490428329f7e077927d083e68a49d419f2bb8a8a04e809e36ca35e49d4063071834607181422bb806249d922e1d8857e4b040632bb81420718b7a067800a1d887664c08062540419f0da8a8a2d18752177819e0a69f423c890427df81df20596ed067d30215f9501062cb7a02c914105cc98a2638d8634f92a9052c40205c41432bb81c67f281420198a8a052944649693f25009ce23f385de3488be5052c7fe04e83ee36ca35e49341430da80662de93f249692da1d89f420028f2220185dd04ade76777887e3c140ff1dd83f503dc01603f83ee54d9ada11d8481018c7c639c836a2a289de2d18b5a0a394be0b692363cd8f3a3c79cae40a8f0e9c690fe050831e018888a0628ef273ba29e2ff881d027c3ee0bea53a784826e9a94067027a1b2019409f027817e0039551019c17e00391c201940bf0a6879901adee603d40672de817e58a817e60280be0198ad60bc8b76003814a4a5819e278812a01a83c9072cd7e37598d504ac0be05f800e05292960678b7a1b480664c1958e9d281b253891b62b2906e41c902e3c78aea04a419f003817e2de86d2019930656389969d281e206c94e22b58ae674b829a868a0d2835906e41c8db2205902e3c7a0aa7c8879a12b83f68b38d229cf896646d884a329a771052c0be05f8b7a1b487f6019412b05f80664c1800e56389e29d281b20de81de2b582f22dd8b46561a3a22bd9cda2d5940652c84620a140bf0198ad6709817e602801602782f2003955209d837a433820e0aa8ffe78d846a181409f027870605f8b7a1b480166e78009027cb7a05f87061b480be0278b7a05f80668e2958a1c240bf019809e2de817e1c186d28e29629027cb7a05f87061b4812a38e817e02f86ce2de817e005800a4ca8d1a26f809d02fc12a38e8b7a05f8016002932a0dd8bfa0038a9e2668aca41d901e38e962a5628c722d980bd04ac30605f8b7a005800a4ca806600383e6472812a329871d04ac00e05f959205f8b7a005800a1b38aca41b8b460da8b5a277800e01982f207295a639c8fea41c8f1e06790764079cae436899a4ca8d1a052952238387c23a7828204a827a891a0d60e48db2205817682a8e5624c947a31b89a603798fa563412b07b8b7a005800a1c180660bc8b76757812a0338db2256838a834428334881b2255a1ca)))) (q (q (q (ReplayFast.packedGroup 6 0x35c60609b85fd00cc2e200c93625248063202802500cc2e201887fe00c840205f80d605c880a1fca3ca1d4821a2bb8b4a4cf92b255c8e0a53e40d701887fe00c840205f81724cf92b257c80d620295720da85a257ea3ca994814a0a28b9e8aca3320b38b3e05d8aee3c48d1a408a57e5739f3256e81bf26f85f105cc0621ff8032100817e4cf92b2035880a8f295720da953a0b791fa05294fa186986a2bb830e57e40330a9880a05c81c600c4173018880a06e87fe071802657e95f238083da50e81721f191f60da964a05294fa8cc975a2bb81be4058d1a01a937656e9f3257342a706e880a1ff83da018802655c953a57e943a8328f367b39f8a8f294f906ee3ca416406306ea21601842931888e6506ec30201887fe49187f21d480161e2938206e803278184024b4813208680d62bb82c20a497f106ed38249182a60f692d24e893d64f381ba4e442a74e093d64d393a20a993910c0c0621fc80160d1406301896620b8c05a1fc42d3005905900ccad60be968a04e9e0600c42ab57c82aa55c41bb06ea7b10aacfc654e42a739c8e0e3d9429f2a893924f59e3a4d342871f29f750a0c42610b8d1a16c422755c95fa54e94fa61a933d06ecf061f08e0e24f418b009966105ce27255b414b55c876253e40b316680b25fe84da68d41377d19c82815412b7b0a08d03bcd8e2428c3102cc59a13484ce601409f1958681017e38a0ac85062af862688791567ee85f631d83865ee40337559cea0398351009c0b2416802604a80ed009c12a04d80b20098012019809e017a0ee34883f22d58b72017a1c2385803284891aa404409f04a813602c80262d18b7a55e809e3469fbe557908a266937641b87aa55941430b68e7504ac0b2416814204d80b200980122d58b7a027810a34687a295a8172083814a04a822505cd6ba190a472285412b04280122d1908a41c8f1e04a414304d80b200980122d580660508b7201780327d28e16519a1c28488d220d683f247941432de80b20278d1a7ef80122ae813600981ee06e8f3e18881420a0814a551952a1f183b24dd9531052cb4683285867348e7241b908a571414354094e61f183b24dd94ed04dc0665048012019916204d830e3da41372de80b202780664fc8762458915e0da80260048b562d18aba3469fbe50a908a266906e41ca0963f28f1e4b6961e0e6901209e81765118a2a95f9f8a2059432500a55e6c540b300981ee00480662de80b206291b205040b32d581369c49fcd009c012019802602c814a496928a443911249d8172017a036404927e3f192b905cc14a00980124448b7a02c809e346910e19092a22a6928a49d8762019925a0d88abe2d1964a4b0940670987c61888be205c9fae2df8a4206f906d0a0c2fa3879e9a7a3968a0c09d565458351052cb7a02c809e00980f70fb81a634689ce5bb8be61d7a4ea740829d02cc0120098abe2dea38a11582b25ae80f60c39649009cb4600980b2052928a48b92764f282964b0922a49f4033930805e385a0368488031052cb7a0278d1a0048b5627381a65bb87ae2f991224a0a57e24d883a2098b16238814a0a1828203b428706991220c34283083810a95a8282263a095052d8de2ae94c274085b610b990a4379e6e8bc8dad027c5de02782a902cc0662de814a0048b7a00183f602c91b204d81430c380ed04dd4069b28dde9c7a0aa1a786220a9865d001c9ce00581a6001a44a8388d1a5bb91220eb844e36398de2099eb9009c0122d580662de92da504915e496916200993f21d8a09600285de0698d1a5bba57e209a10e50c4027004806600980060eb81363da412b37f836500cdf4a3518e165018b722d5812a00c804694c83127638876336412b7d28aba0d6a2f294f40ff16f85ba1199d79039c02e332409f03f8009004c0122bb8a8a019809e198829a0a1812a050a1b20b482260b980e6834955626689961f282828f795c5039c2e62a28362277806636f80e688fa3068f5959621283060a042d30b482862bb8a8a027829a0048066198812a050836237b81ee76d82fa1dca61a877880a8cc8afa48490b23cc9c0226689967aa937656b41439bba0d23da89967238d5250c412b0a1809e00481ee2bb8a8a0198b7a776812a0d881421fc880a1d483f6432a7360d8829a2a2818202f90b23c6899a734952a85595c504ac2867768aee027829a00481ee0198b7a458915e51181425008e0e04a880a0fd80be3c890428918db21b7428702786624168aee004809e0a18a8a0198b462de80ee3daa35e1d880e60028ade177828234693750a1c09e19883462bb8a8a02780120a1836219889de0b49d2e0b8957a54487ca8c182e68f5959621295660c1c98a37e42e30a68a8a2d1a35e5878db23c68f1e3959cd241c8ca6832908a54a42d300481bb07b81b90a1caee027829a00480662d18b7a504961e1d88f1e00290721778d1a4229fbe50a409f00480662d1809e0a182d24fc83620b894d686c950285587f22028f361d4a2b6) (ReplayFast.packedGroup 6 0x621412b012803e0d1a43204a431f67d9bfa19e9c310aec01659f42b700c85dd0aaceea5b689fe648867662d41af0ad9b726b5418b06291c100fc18a00f91c1062c00e44d404710b8426912882100fd1820c782aa00c8426011802200f842a10c84f20c981ae36982ba32a81890c9c0320fd842e00886510c7c41645b80320fd842610a843210e9aea5fa9a910aad1820aa80320fd800a1dd91350aac0320fd842e109802200f82aa899431b284892d0c5c04a10ba1e90c4d4e20c3c00e4e0430b13ea5c213b43071ac869e91984750aad61606b404b01289a63568975054c22e054a08287b861d0a9c9d6965421f10483cd083ce321c041cf14e987e27d98e5018c56a15499ba27d9b65017c0620099d862de81ce087805e9a29649017c062009801200c81ce0179d86087810a0198f6a0d88b460fd9cda3c7907242282a6083811e85c42a70428abe00c83f62de82d63f6827710e85ea6ad421f018802607382fa38f80122afa61a387908e2db9c263cc8025073c062009a61a7618b46019801200c83f61fc875200582760528e1e7818aba42386227658e627098db231b81ce44692e64b693322f88a9a087922e0a98f1e41c8b7e263933634f82310a9c3622d1839a05d8b562739c022388935073de062d1806600c83f62a881ce0a288b250a93e2038843a0c682979e18691073de062d180320fd944e46194e62f8821e038927607394ee23a95b1052cb46019814909dc06201980261fc80161d49d862d180121b9814b3da810a95a8aa222c406300c8b7a018814a1fc87fe00585de48a9662387a10a0a58276100414b2de814a4b487f20be936244d80320fd8016177922a4e08e3e4f5966210e8ad674b81b60b587fe0fb924617a98d66b48e9a6af414b4d88b7a00c83f61fc801648a9382598843a78193c2038814a5dc9811052c0620c58b7a1fc9362005938248a966278193c21ff840200c83f610e85de091823a5439aee743898e05288de4f140632de87fe0f883da49192d20189e064f080da0aa936204c82a660b42ab2de87fe0f892460189e064f0899a0f692d21fc9e8e82a80162ae8db24e0a5de2bb42a700c83f617a9fda491429f0a7855e15e9a5d0a7da2215b9a390a5de8e82a8aba1a9a43909dc7fe7a38caa2ae84fe09182750a4d89e629855e62541f780789ce9338d8e326a18506eca1e75d9a75041c10623141638078f55052c72217186f103dda1e626866900cc1c600c4063884966100cc0620a994fa01882a600c81f650e403301882a64f380f60a4803282a829e7a3880a36c933e2ae814a1de403301882a600c81ba57e93ce57c880a55c87c663b81610a4c0620a981ba57e91fa47d93ce03d953a1f282961b0829e08983060aa8292577429f83a80310a5c2e601882a600c95fa1f295f263b933e3ef83ee9a0957106ec0620a993ce202a2120c3957254e82964cf406306e80624e041bb0c380f620280264e881ba4f5829e07d92d24d3836e1f18eb64f4a0aa7a38db22ae903a2bb429f202803200981ba0c392d24e89fda0a742ab1e280322008caa530a54a35f824616e85c65c340f70a9830a53e80f60aa81f620283460c282a60c49e064f3933e57e95ba55c943a0a287c62ee431303d82aa20283460c282a608940f703d80310c2c2aa0d1880a009830e07d93624e093d64d392d24e882da2a89e3a52f93923ce9e063c3a46e4f042ab0a982aa06e830a0c381f657c94fa57e933e50e98ee1f1880a55c430f9a280310c2c0620aac2a606e96610a9d61600c420b36f949907ddfda00c418b109a47243d41732d5a775050d24a00492b504de49a57c403307182e200c40c30a28aae04d403300c818a20282a60aa80c24f394fa4ac957257e933e05c8cb256e81425339439050d4be720814105cc80a03093ce05294fa0a9933e0a2957247e91f606286d600c84b214c87d657c81f60c2849e1239fc6474826e19199ce66c8e661218b9667d40c30aa82a6202818a00c802649193d64e892d20828e1e03081724d340c32a894be0b68f3a3c39e060308325082c80a00982aa59841f74cf8aae4f392b2100943a693936e08281f672142a7202818a00c82fa0aa830e0c48e1e04e8ad60a943134f3814a55c836a53e82fa57ca3322bb848e7f192e209b8646995430f009a6ce59842ab48a818b00c82aa06e880a089802606293924f593824e886121f0a0aa9999bf1089c2264f342ab0c3880a0aa802653e953a55c95fa7e28fd676ea15699d94390aac2aa202830e00c93924f593a2239a6761f08e0e44e91364d3a0ca3d1a10a32a90ee3bea2190aac80a0c3966200994fa99d82a90c3c0328ca880a0c7831282b82ab0c382aa50e430f009830d0c7d38201894f90c4c3da0c3806250e82aa53e430f4e493d24e0934e3f193a10c1d3ce9b1933d0c0cc8a52040fb03e8869086dcba748804e1d0864a12f40f303c835505cc30a1be8cb232a821a05ca0a90a9df8e5a2870275584e67ee417373a86a6007a0c1)) (q (ReplayFast.packedGroup 6 0x102811232a84fe1149d5e30a826200f81220b28dca11848274ec8105048c03214a80160448caa13f9d5e30a837e0a88df636681211e0cdaa3a3420313d878107ec20607e97cd07cc20207c405361e821601440433db804109fc27e25a44db086805a1028391010c0424d544d742984da1359ab51f5c392086464f2439e8509cc0161c9827219347a3367a64d1e0d72e4d9475b070874d1b1e63a4d944db13690a51a1c37a14a4653089a135010c0420e9c00e1f58ae10e6ccaa20c435b0a8804d010c0421f59dda14a421b016821a00594f9086c0161d694e21dfa1b20178016535801654087821a186c62d18012005805a0e6a68a4c0803e1d487ca0d690c609e82190e6c0164e0865200592761e086860d88b460b980320058752060839a3c68f1e734907285583a68598aca06c94f272694e9194c05e194478300580664e0477f0ad8529121cd56121475b00386c700593811a1c0164fc44d30fe92c90f0d37a00394d90bfc782003877d07cd36a61e81f26404257338852d074d54e003939d065c6866e640ab1b18759001c9ce07480aa09881a6093897e02a885e74081960018fa1094c4be336419702a81a621781d2273824e20987a102ac1d227384260f083e20bf825209580aa06543c3453884a20e419727381d2214842606583c21ab883e4be40ab02a84d1065c9ce09481962134853021807a093484f0bf9b61212c9ce2128d56361484b1098c22123483f3088476098483b015882b3d888230199599048c03214a818e048475b1d693b9207cb2e2c38086025892d1d6c75a4e8481b8a3962914cc05a01580161d48f6256694e2019829a507a246729a129058c532058481714c99bd0aec5320ae430714c8305054c532054481314ca3510c2c5320c242d714c82d507dc53207d41bb14c81b90fde5ea0fd404b01283f50a0c2820fd45fb17e83f50f1c3c60fd428f0a383f5001c0060fd403300c83f51ebc7ae0fd480b14c8aa5201cbe60fd432b14c8329177c5de0fd419b06683f51fec53260744eb14c84e91fdc5325ee47eb14c97a9097c53209747df14c8ead1f6c53294847d314c89d91f3c53282045bb14c85b91f1c5323ed47b374683f51eae49e0fd47a786583f51e8ceaa0fd415f14c815d1e7c532246479714c96211e3c53287b478b14c912500ec53200e478714c9d611dee5060fd476f14ca44d122c48a0fd476b14c9f591d9c5327a2476314ca7651d7c532281475714c97511d0c532807471f14ca3551c6c532861470b14ca65d1bfe0e20fd46f772583f51b9c53294a46e314ca4151b7c532916419306483f51b5c5325f046d314ca3c51b0c53284e46bf14ca32d1aec53286b46af14c9ce505bc53205b469f14c90a9169c5a60fd445311483f511fc53211f459f16783f5162c58a0fd41ab06a83f5146c51a0fd451714583f511cc53211c447714c847514bc53214b459314c8591069c1a60fd40ff03f83f51a6c4be39741631ae81611a4d89e15b98a91a2c68a15a85526d6468b63c853a63641cf1a281ce15a856e64f994227d988d018d8ae01899d22e6853e67089f66e141cf2158582620406301881ce620468b6748b9a15c9a1270e89f6713466b7109b061599bc50a7c29e6a19a2e1599a51194c01653546473728dd61264643598828a186e56a4cf46172f2a379184cce2041460305296610fbdfda5859439086d4069668dca6358231030c3ee030404b012821903fc04a03f45fb0129a8d0a3c04a0a345f70129ec9045c04a04545f3012878508cc04a08c45df0129ff516fc04a1ec44b701284b516ec04a34b45b701286fd16cc04a3e745a30128ffd111c04a111459b01287a5165c04a400449b0128499125c04a125434b0128349161c04a1fa457f0128f31141c04a9d844fb01288d1139c04a40f44d3012899d133c04a70044bf0129e6d12cc04a83f449f01290cd123c04a2fa448b0128e65121c04a9ee426b0128269120c04a813446b0128ff1119c04a28e4463012a62d115c04a810444f0129ea510cc04a81b4417012a3f9064c04a06443f30129d210f3c04a78d43430129edd0a1c04a77142270129ec1071c04a79741c30129cb9042c04a42e41070128be1013c04a01340c307180c21b5803e0428e3a585a68a4f3933e53e82260a28aae16595de041828650e410701283e271c81c229683cd030c10a3808b62585a68a00c83f64f3933e53e953a0a287762ab800a17789ce279943a0b683420309f467dd936e8c695de06c8ee63a681762b6a1ce2918252573884a213894e56e9c2e2ad882606f8d6a04143ef3ad810b58595fa2a7a68a4d18e3a00c83f64f58b460199446071810a1dd88b10f3ca766aa43cb0f29b0a1f49bc90f2c3ca157857a6f943cb6c9856e6b243b329e8a5a7fa43af1da93b90e4d9824769a290ddc37658d4137005805a04d438b648867664443872988a6e745437714f96d50dbdb7e396436b29391890d9cd7613f435b04294f90d5d63a5b385625c043276738572) (ReplayFast.packedGroup 6 0x271848204285d212481ee0d3813207c4147808884502ec2e249b804a01682620f180ba0c3404b26e80220b8998649b89c6016804a02aa07a2969e95012c1ee051880a11e40375c1803614e85565cd40375c785425e7402326ea2160b8998649b81ee0168022098803602ea09a0a0819a27181e27a58ab2361871663785ca0129a7a9678dee0b0816e067983e065984d067c19e6e98216703419f061815105bd9f25fc821667340bb06a80b9054c4d203686ce4ea403788582e249b803600882620ee8b52271805a2da82822e189ba36198de3638a4a33785ca6bc828d008c2e20ee83be661926e07b8b52271805a9e480221b0815295c803605b89ba07b86c28408b2e0d3819e02aa50a07784b10d3c1ee147800e280419f5f59816158983105bc6ae20f8931054c1ee0b880221b083be9e4805a011815206ea26605985ca1db81e2141805a0118b5227189ba362a102320933a19284cd054c05a07b82e200886c201183be9e4926e2d489c605489ba8408fa24ce893263f86e20788632141415307b82e200886c2661926e271805a02a898226ea099008c2e20ee9986271805a05b8022207835e1d180a9008c2e20ef83ba05b819e008805a07b801a0d384ce27a8d06344a0126618b522718b6a89985461e287ce2409d16113878236680aa19981520f087120859ba50d7c08601e89810d3c55a1e39a79067c1ee008a79288582e249b8b52271805a0d780360d38772067434f2eb801a1e387ce0d3435f2f18bae0ea419f4d48bc62eb819e0c187462cb9282207892e0248371067c45a899416f18fa792885816e20b8fa202488420d3416f0d7863e0b883ba170a7928858b52271805a24b89322cb88e205b933a3448636379819e16182e266186420b8a21680499864174643003818251e85ea63c435f18f81ee00685ca9e4a2161e387ce0dc835e35f463f0b881ee00685c249b803618f878a1e384ed18fc2e266189c601686126e999160849c0d184c6120eb9381184c00e1dd94e117ee15a804a2161ee93210b8c2e207b90d117bc6ce4f0420b8048209129e2162d4a00e0f9420b885873900dc0364e085ee88589c615ea02237b40370c385ee88589c601684a6585a22a80883ea0b08dee7f880361dd829a6669a1610e820900dd3f24c0803649d44a717ba216271805a80884a50c3c5ee88589c601680321bf830d15ec05a42786820b0826e8be44a737b82c20039fe28fc84a50c3c05a80889ba0b08dee15e909e0c345ef2719d0217b826224c9b8236345ef74088121af893115ecdee04ca3f2147984d08dcc5608d451f1478c9514cc5325b496f215b96e114cc532157857a5cd45335e785665c744e3022843d129d9fe427888e4df44530f38e5510dc00e49141fb0f390ad02ec4527144053014984607e80ba5f743270c99be107cd8465f8820660b405307c80510a5c436129829660344a7159856e605443760d981a15798610c9c57a6b1429715e98310a4c2960a4856a2e042970a49a5215d9a2107fc76e1074163019935504acc8296e41173cf8ded01fc01630a846e04a80161e5807e1ae81621d896c6045875607f84e21718d7d07fc17e01e970d05fc21a0168641045c0160458ad62af8ded058c32667d4117005879601f876200696c6643807a1ae87560168c2a7ee835229f85929a2846e04aa10a5989606592818263c97d2644991a07f86da61c85c2633407f14c807e17e84a501fc6ba005874214c87961d5843636c85ee17e875e365861237b81622968a8611b821a016875286c807e8098296045964a598817e060933e0a298850a5c40203096625819342888828a0a5407f86c807d184c7561d8807a1ae80161d0853217e875e366851230a87a2365861102ed36a02e461332a970e3988a4e1938d8a171874e11b45fb11b80162c3876201e87562d5890e1a98dee1d38caa747970d14cc0161d087962c48b3224b89ce129853217bc7fe1644533016a2f611b44a71d78d961d580161f4a10a37b44a331286110e5d51e019938d0e4c39613941931cc870902bd77e19d96dd010c03214a82fa387804202b86f9010c2620be8e1e465801603c8ad60b28032016840a04881925848041064c2fa09891960488352939850a0648a8209b9ef90b2e45e4598351064c2fa1c09196098801600fa4e61288191048c23a93940af1ca863e3678e1e0be85ee1c091962b5801600fa132784a53a02b807628386aa375804e04884a63678262005803e20941232ce8c6623b8105044e396221883503cc11230a803209880f232a8d7e363898a36c801600f83466358dca086805a01590b619ba0d2566411303c8caa04482ca32a826236389be04842cb13f8016086968e0e4a1828e5412332a80f2007a0c213c84fe09894c235f85c61de40f30448db201680328ca80f20bb9e1e0a8853242d40f30448ad603c801600f85fa0448262005803214a87aa114a11e00f8ad603c804e7498f960b2411300c805a10196a200580320168406))) (q (q (ReplayFast.packedGroup 6 0x5803e13993b503cc77e11b833a82a87fe1649fb603c446f82aa10a1df8e1229f8302005803e39284fe023a5ca1ae8c2a0a880f207084f9116c59203c444f01993b9112c2c22858615108c4226a19a5e15a98a9108c4221608691108da5215c98a5106d36201994910fdcb362c78b2a2c487361e143bf88f95410c7c3be0c7412701f821a0b681265b143eb1c8876d0f1c3f21d643c3612a3be60443bf6ab85425e241271c881250eec016252a77675043b72788df10ebc03201682d258a435b0ab83590eac086305847d0b6c31e0b685726ab438b0ea96e90b6c38a621428f9a282c102bc0ae5d0422356682221fb82da4ee83620a384ba1f295220eba00641b90867348f02859a05620381b27268d5a56186f680a8f8251e43af266899617ba3de203428f4ee8022566828e48d43ab5a18562159991d0e8d0f608641370868aee04d8dbe00493d10e2d92219e99110c0cad60c043770d8a611094cdde00f8dca375825221c81050dcc42610b9a790c9c66a0c9856e1579b210d7dc2604142277239dd63348225032e3e20328c527ae435730592c5027c0d602781950d3cb2e21b81c50c4c022002430f3a096290bfc15a1f381dd0b5cad616842bf0068475058c40a05894710a3c99a26591b68f7958d0a2d582266957d013c04e4a6426f013926906dc04e4a6800e492413f09b8c4215a85765b440db3388cd269e40d30139249017c96215f404f008804e0038ebe48f404f4a58e92017804e0089649017c02648b404f008804e086802649192b20199fd1013c04e017804e016925a0fa8801017d24649680664ac404f00c82da0139cc249187760a2805e49f87ca45d92b1017c05e4ac404f00983a20088401009c0320138abe034a38a036805e0659246009927e019811e49692660b587ca04f40db034804e18880328e280da2af9e3e48f92721bb846e258828e06d857d0a3c04e78f8032034a38a49c923e1bb846e77492522af927a1f2811e49982d604fc43a6ba411f2588622036a0aa03ecdd615f40d30139e3e3a49649013c04e6cc92b1013c01249140370089629000c30e00080161d0859e03e4003278830e30b89ea00080363298de500dc002278830e30b89ea2988a4a3988de5000cb222c1804e0008036034a5360fd40d301380020c388aa36340370c386ae04780362c88b06028a5e5000c04e000830e2978a62292890623282621ab82be137850e0348c69013c9e20c3842627aa38e013892285d828e0bf848a5c18c5604f428f0c386ae0af8c8e143404f000830e2988a66182804e162a0261ab404f2989d6a00d89ee01389ea00083121968c7e00c84262c889ea0a380228d296290c4c30e1898cae74042ff162841e18242bf5c180362488311000c30e00097165d2856e0dc89225db411f2978a4a270a475000c30e27b89ea013865e96b86a21c186625d282fe3f78ee25c580025918922106976d013cb2601380322ca974a5cf80fa162835e5c1874a003835503ecb222c183f5013d7160c3809610989ee29286ae04780360d380fa15b804e593411f0c3874218386ae02589e227b8a5e292892224183125c1850e32388ca04782bd0dcd74a15a964503ec30e1ab809610989ee29280360d3965e013c90a056804e32b80f90d7cb2a2c9858a5c1874a1c393a10d5c70e554413f59197165be960e5dd813e1308fa90d3c34e112971d0d3c56a16097350c4c312593853a58f4313154853e5c7430f26f8b222978b06292892a24b88be22e86d6169426f09b8c410c1c3560dd854a14d96410b8c6be01fa0a90aed6f625c42b30e298b5059e67e1db816638b426f58f855e58c40d707780d609b8682065420b016949107ec61e199819507cd9da14d99c9078c2b285e41df181909e06541ab14b8bb22f38305067cc220238475065c1960c4419b30689221e8419708687f1063c9d677a416f2f681f9054c0ba1a641471dd83ad04cc42e12841270ae818d042c62a00f40db108803d02ec3b600f404b35587dd00acc4e7514023008a21603692ba03680ba082804a008a21627192464a59e9628c9986496802a8829f7a49f928a8629275036c0ba082804a2d4a216271805a80384a603693ba00aa7927f8a20a7de9552538952218982da6319dde4cea1a500ae2a600a40db2d4a00e0829eae50740bb008a0122d492c28038221012c5fa0088b52585a06648b402b8089fe1008e22a26e82e2661926e271802252e880e17b899261181520368029008c19605b81960b8926e26e80ba07b812600b8132042805a012828209880222d489c617792ee0668b3224a81462ed8b8a309865e86d414700882e226e80ba012805a0a0819a09889c62d48b320518929066c19a16c41970b8810a016804a0a0819a09880ba00889c6162923216c416f0b8998605b810a01281964bb9b99065e2160b8926e26e81ee7f580ba04c805a830a3a615e8c9a425416f00889c6016995e70382066e9410b012805a0b8828206680ba26e8022661926e) (ReplayFast.packedGroup 6 0x36b8106635a2e5052c04a0288142278873e23e80161df872201aa68a273814e2f2812203087921b7814a282a43a11280e1052cb562788d120059e4e37aa14a3658149053cbca099a25e5a386f2170824d052c0c21df80160168e3e2a084ae21d80e222882ea3f640b72789fc665fa25e853406b01281422d5877e1ff8d121c880161b78122028873e086805a100833a0cf832e0528dea8528a12365806a2c5961224b83663f6406b1ff805a100804a1cf80a21e48b562788d120488cd6005803e01a864e4fa849602d85e213b805235a972e09b414b2d589e29dd80ae23e41431df872201280161b78122086805a0b08dee9a289d20ac4123028801600f877e3448225044c04a005807e8c7a615028c7321df404b044807e028804a007801600f821a1df87221cb971a0e282c227886222838aba3759c260d2411301281221df40a301282b6048804a0ad872e007801600f805a1ff80a23038c7a32981122c08b762c584020908d5e188857d044c04a0ad87fe007872e0288caa01f8db21c8801600f821a1d4811208e824217c8d862bb82c217196ea09f93624b980124dc83ed044c01601282b6007872e1ff80a232aa27a01f8722056821a01687ce13a832a10096ea403932609f8419028c15a064805a9528d7e363840217288f62448b7647783d1012c77e012807e028805a00587fe37b8722086838a41696621489d6e09e803e93381be04481821e68f223c38142100833a0d682ba85f8fd9050c05a0f6806618682ce3f69fc658182de8da8b09028c15a012807e0058dee1cc872e1c8803e1ffa1b202881a208e82429528d8689e80c217185b61b980e39a2801601687525818fda18089420fb87ca57d40a3278821a016843e1f3832a6aa8f3e35296ea2938566592817e86697ee08599a1012c0a21c8821a0aa80a21c8821a43d815a00587ce9a282c2285808205d821a01687521ff823a090804a36185c6030966218686e6052a2b23f680e256d4113016814d028c01604480321c8821a1ff80a20b6879e1f68d7e36385ca0508162171a581058c05a8369c76100414300c82461718309028c02e0284123044812205080321c8821a395879e0b6414300c80160ea8e55048c01e1cb8722005803e086836a43d85f20b040071018006104411316480e5043d8d612fa2e204140fb00580f30d18025039d2ee1df404f8e09521009c05a0e980262088ae1009c05a3d8800e016801e0868752164826203980f201d80264d98362013844246d80e28cf959903cc01e0fe40e70168056039805a20a40e7116a0a902fc68e4ee405f0f3862e17f404342b810500bc01689083aa952402701582224c8401f0098016007a6f62b580f201782fa0b29f8e3038e1e02f8d9e00f877e01087021ca87221648c569a28106133854e4ec87c5007c05e03c8016009a396007a412999872200ba68a16482628e582ee2218ad604481220d4402f0178016009a3960bb801e00b88862b581d201780f200580268e5801e904a6661c88d9e00f80e600ca3c200e8e1a133854d039c05e005802602f805a102811102fc05e005802603ea66677482f22b580f22dda5ae8e5888600780be0168f7e13180e67f7810e9808c269dc410f0bc80be03c805e2dd801600980fa96ba396007805a2b588869999dd23df84c61648262367803e07240fb00980169bd86b61df40bf009805e00581d60f5811101dc0565074027009a68a14a80269a28592009807600580f2740885d01dc02609881a61ea40271df80762b59c2601780f2005968a00984ae93f82f60d486465ef402703e877e5a2801601780f200c871e01d8a2e0e58ad6709803e02f82f60d480263728dd66ac80d3149810502fc0fa1df968a005805e03c80321c7807628b8396086805a1d480be5ba827e4d880d22bb80124f694960dd9451034c77e005803e2b59c2601d835229c805e372859902fc01601780f200c871e28b8ad6709803e0098dca37582a20ab849a0c59ab1009c03208680165a587ce00980d209d9361009caee00c821a016801200980be0608f1a0ae9cd24f69496855945103ec77e5a2805e03c805a2b580763dfa45e0e59c26005803e16482624bba4e602080fa12b83c6324820103ec03e5ef8dca03e40771df801600f8076043814226f85f5050c0f200c8016017916608696ea0e58ad6709803e016867e0ca838a1338dca00985ea4d8801252440270098141043c01601780f245980761f5833608696ea0e58ad6709803e01681b6136a03e4c1849e5a2867204380725bf87e20a281626cf9a6617a8d761ea4077005805e03c91660e5805a0cc833a01d87fe99b96ae13186c50e5c01600f84850c0c18210e98b5017c0163959f5e384803e324805e1df41d32ea8351047c7b600380660e5959e1f081d103ce0aa005a10a32a8e1203c803201f877e047a5b6663944903cc0f28428a7e45a8e1229b8caa8478302005803e016840a164826235f877e1a1846e12f8c2a13c85ce9d2446f)) (q (ReplayFast.packedGroup 6 0x363898a00f834606580563d890b60a6959a0198a8a9a18075060c09e02640fb027802205f815e32a80fa026d2ee026403f05f815e00f8aba0608caa3248c7a03e9d02229851a2888dca041418305f8d7e17988b6395417f057826105cc09e17b415f008815d058c09e4d9415f00b809e184409b026802d00ecdde00e414f3958e6238683cd004c012108414b004837104fc01204f41470048531050c01207e40db00480d904ec0120a441370048295018c0120184133004832504ac012073412700486fd048c0120a0411700483c9011c012011411300481b903fc01203f40fb00487a503dc0126b040f30049651039c01210340e30049bbd035c01216b40d339e8ced01bc01201b40c30049a7902fc6d216240bb194852d02dc01210280b6133842102dc012109842e03d40af0048311002c012008800a051819602a8046119883a58a80a20f38dce3538231028c0121028291027c0121fc409b6e6818602f4083488847501fc012102829d01ec012077405b0049cb20049a7a00482fd012d59a4a5899a561403b0058e5500cc0120a7402f0048009005c0120058caa1b480ba31e8c920da802e2ae9d961888e1e12f809e1ac81c21f18012036823100bc0120058caa1b481de035802e0048caa00586d269e8c7a324815a16e85320da81de020803206a85fe1cd863604ca19a361403300480d6077809e45c82c500bc13a93d40270248fa5005cc9232a801e11d8766005808e183401f0049cb1005cc9202e8c7a32a84761d9808e006801618d80d1006c01215640170048c1632a8476006855a095870a1d981aa92286ae073a71e1fca1fa42d40130b48012007826201f80161af86e21b7a242012821a009a0aa8c7809a04d8aee0a699ca624853e67640270b4805a0099629007c01e005802e00c80f1007c03a00b801d00ec02e00c805a58a801230580a100bc01201f804a086807a02b81260c78016004871a2ed8086140804a00b86c200ea41e195402f00b801102bc01600487421e7876a36380ae07d8fed02bc04a5b1407b01e801201f805a02b879e6dd40af01e801201f805a049850282a962901ec59201296c6004807a1e78d8e00587423fb802f00b87fd01ec01201f804a0868016049831e0ea8d8e48a80160048b721a7a5ae09c8e82866406b13583c1007c0320168819004c0120eb801200c80f9004c77e004801e012801601a807a8bf944901ec04a5128012007804a0168d12028966274385929a2801e012821a005892200e89269dd8aee04d839e0a681f266b406b1648e8627a80129a2806a2c48b1e1c9838202d801e0868016057843e04590f501acbb6004801e0288e8627a804a01a8d9e02b854e0c181ae23e807902bc01e016966208680ae2c080e6248a7760ee8aee04d829a5a640af0129d16512406b3a1804a1d34013012801600f80b600480827508bca01a8bb62f183c501ac59200480b60059d420b09d3e00e850a020a62609980ae27381122eb8236028820e030806a0c280e1044c016012803e133944902bc04a02b8b1a1d340af1888aba005803e0e4401316480b6005803e0398d122458922341811228a85f612f80ae2bb805a4cb801232a995a01a8a9102bc92624080161ca819a1c9836d004c21a5ba90f636c801202b411334480a2016817e186805a5988926248817600587520e38f223c39042044929e286819a2a1a43a0c89605044caee04da29d039c04a51240b70129d0d028c01600f848d01ec17204d406b08e87fd012c0e60128591014d3228db9345012c04a335873e014815a759890224983ea06483866df9dd60288c1a1448b3a2dd8a7201e88ce10f80c25d6806a46583bd01ec04a014873e05681920fa80a20058dee01e80b5028c9022499b7e24880168909e4e0e8807b0a387cd014c0520128122028801600f877e1c88d1202d814201f8472985811201e9fc62bb813604a84ce36b8a5629f8352086805a59896060ff8619050c05202d877e1c8804a048821a01696ea59881423f6843a17a9756592a68a1864143012801601480b61df872208690f637b8b5634483b65ba87fe04880a21cf805a0508d766fd814a9a2a17a59288fa084820616a9625052c17e665856262141432d584f21718d8a983a44619340b71df804a3448722028873e335801600f821a016801e0b884b612f90f65ba8db2144806a2bb932e00480ae32a84f23988a4e1939d1d004caee007821a1d4843a59b85ea4b4922e00490ca0d883ed02bd362004820901ac01600f8069014c04a335801600f8052344801e0b0806b1888aba0d7405301280161b78122028873e1ff8142278806a2dd83e21938696014821a01696620c08fd9014c7fe0f883da01280161b780525a49fd671d85ca8b2405313b85c2014406b01281422d5877e1c880161b7821a01a89ce02d8b160c680ad02dc04a005806a9a28bca1cf80a205087922d589e2344877e1c88122335803e23e814a7f1814e793a14a38d80b5053ca522958a0a) (ReplayFast.packedGroup 6 0x36289a627381ea0274033109845100acc0a007cc7a005401303080d60048d12007802a00f805a00c803e035801e00a82d612f80160248c7a353809a9598041016c0c20298261010c0767fb80b100ccac6168401f1fe8121005c3ce12f8041004c03200a80d603080120058c0a35a801e86c80d201181063159dca1768b0e08b8b8e00b80fa098401f00481bd005cd8a35581bd004c03200a80d6030803e005817272d8ca6671818e2b38d5600483ce1a64013004823a8118069005c03200a80d6030887a0058c0a32a8d6a01d801e016842a9b5806e08b80b6811a1b201ac05602a405b0308d6a31e8caa302803e132802a0f384be0b5810627a805e17584ae01e9991007c03e01c822a4c3a6d60b5812d005c0d621e803e00c802a3628d4e0078072005842a111858e1ba403303580c208f8d76007402b2f38bc22f484ce030401f13f806a01d401713c81a1000c01e030800204d815a00c8329000c01e005808a0008111005c02a016815200a80ce02b80f600582a6046402b01f80a23748de203380ae03d80fa051814a1328b5607880ba28280f205c826a0ec89c200a859503cc88a273813102ec7064739d8e02e818603c40a3030801e05687ce2d580a101fc0ce02b80f601f811626f88c1045c0ae03e8c0e3298de63658022047407f02b80fa05180c2007815a1328172224888a045813204ea19a0de8022273807d04ecc0e02b80fa3a185ba31e8de5046c172224811500cc23a00c40f703d856e046411f8238199046c0f61579b1d000c00204940a3473a17a0248031027c0a20928fd200ec43600e404f027804d012c09e012407f027807d001c09e0014103027828903cc09e20e40ef027821d03ac09e1b240e7027880d038c09e09640db0279099032c09e3d840c702790b502dc09e6e74053027805102ac09e47040a30278405024c09e104403b027929500dc09e563401310a84265cb84f601d400b02787ed000c09e00880022c48b2a2c78b36011801224889063078d0600d80d605a81760fd87860df80a204e83421158092002814100dc01234180461d086ae00d8caa02a4037027803a00d4013027803a000802202d923200789be1d08c2e025884658a809e007a38a001801102dc002008890a02d80c60328d8502ec09e02e40cb02780c205582560de80b9031c00203180e201d80b6030804603a85ca2c48b36022846a03081562c780da09585c60df83f20d0972e032a3e200582523e940e300080c602d80c2055890a00e8022039822e0388d8600885c60e6819903ac90a36140e302780c2101837a038825680a811d039c0b600c40c7000815613840b702786ae242803a00894c258a407b2aea37201e40ab4a3814d011c09e062403b000804602a86ae02d801e030890a63a803a355a59102dc04602a86ae00089223078d0600e80d5011c14a248804502ac0aa34e8d0600080c62f38bc2008a51a027817e09780b5031c0aa2f38bc22ec857d02ec40600c40ab000848e3448c2e3098c1221080c601683f203aa479029c09e00880a900ec16a35580b9000c03a03980a60278742000810223e40a703980a603c40e702980e600e8c1e03b8fa20278426341802212d81d903bc74200e8c1e24180ee109811a374a30e13340ab02a802d046c09e008a0aa10981d900ec09e046874205789be3e8802200e813e00b415f03b94c2054c02200b809e008813f02a809e236411b029801d03bc6ae02980ee03cc0f2007813e23e40fb02780a903bc0a61ab80e702780d600880ae05780fa02a40a7008891e242892203981ae3a880a61ab80ee030870a16e80fa35381a903bc6ae2488c2630480ed029c0e6248890a008811a2ec8c2e30480c60308d8203e85c6029411b06b891e2488ea2039890a04680c263785b9046c92206b891e039890a0088742046928e054411b2c68b260468153363814a06c411b0528caa3608cde0548dde0f3a112316811906bc0e6248890a247802206b842630b86ae06d81ba07081c60278b1a2c98d86337a43658a8caa05441bb06b81b606e8d462f08c2e1d0842616881bf027803506ec1ae1ab8c82242892235e41b706b928e1ab84260398922242802236381b3027841658a41af248808a04441ab31e8d81039c9220398146000c9e20008fa1039c09e24888fe2478b3a040874203941a36998075066c09e58a419702783e5064c09e507417f008809e064800e05f8e3a426417b0278179061e1b2061800e4e8418702781864a595521f98191061c17206081860f78193027844e566418702781ee88b809e0619d8626ca1d606c93225488b5e20341870278a3d060c09e554417f7f2800e4f441772c4837a1e1413b0278139057c09e057801e3448ce610b802205f883a0b5813b1018139059c09e20e80a1057c09e0078d1210b802239e8d6608c816602840fb027830d031c01e20580c1026c87212a8c6900fc09e00f802205f80c2057809901dc09e031403f027817e057802203e81820068176))))) (q (q (ReplayFast.packedGroup 4 0x584be0b58ece66987f62f18d4e0268c6a08c804217080ed000c012066803e000805a0098ce2353801e00c4013066803e004814a03080621178caa82a8dce1184063030801a021819a01c87e9004c19a004800682a86ae83d819e3dc806203140130048199001c19a00f8dce109800631e84cd001c19a00f8dce22d8d8a001802e2458689001c19a00f8dce376842e635805a33583ce0b5823231e803a01a8d8a058891617a81660019a4d016c19a00f800235f8026149801d009c426066803e00b80760168caa31e85be02f802637380fa03f402701d805a0668caa02f85be00f80263b5808e025806d009c076016819a32a80be32985be31e842600f847614680fe12f807a1a88dae7658b0e2cb802624e407b06680760168caa109803e11d851a0b58c7a16f80be03f807a01d805a0668ca69668fa60318caa109803e11d8c7a16f80be03f860e18b80e267b9c2227d9c2901ec516066803e120860e18e81e60f487ae03b40770d5819901ccc2a020406f3dc812a031405b109819a00f806a016806e35f8d4e114406f07f82be107405b2f3805901ac03e82a9fde373810e016ccd6118401f1098c16007404314892ee149842600f80322eb8d4e1fa82d6) (ReplayFast.packedGroup 3 0x4c346767810a97f8d46385834634e816e0a18451001c0020118485000c19a0018e56000800605e8012066803e3768dce63587b1004c0aa3af9219001c19a32a8162329817231b80020989376001801a069803a0328056037810205e8aca00d8a9a951400700082624dd814a0668caa0588ca605c8c7a324803e4bb851a00982d60418126014805e00e804e032805605e8b460409ff9000c19a00f802e004842e0008cd6001802a03e40070048002335842e066803e1148006004800210b819a2f18d4e08c8d8a2458165001c0120008cd610b819a00f802616f8c22001806a)) (q (ReplayFast.packedGroup 2 0x12899610c80e5002c00286c80020058a8e00180da003819600b80b605e80fa03a80d20048a9e00280e606082e61ef9fae263817220181a60989f2e35940178848001004cd528c59e9e26d8d86302834d001c00200180120d19d9e00b80fa04280163958dce3768d661ec40170348285) (ReplayFast.packedGroup 1 0x22000a1b205e8006036800a0198002884803a001802e06580da02d817a2a7800e03a818206487be0b99fae))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1372:=zu 26 0 [24,30,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2357:=zu 45 1 [44,47,37] (by decide)
  have Z2360:=zu 45 1 [44,41,37] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  intro h16 h28 h62 h64 h78 h87 h88 h92 h95 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31687 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 31 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z825 u78 78),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨bk49.1.2.2.2.2.1,(zp false [24,29,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z179,(zp true [7,31] [32] 0 1 (by decide)),Z179,Z179⟩,⟨Z1042,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1042,Z1042⟩,⟨(R u102 Z1979 102),(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R (R (R (zl 53 0 [55,49,61,37,21] (by decide)) u38 38) u56 56) u62 62)⟩,⟨⟨Z360,(zp true [47,62] [32] 0 1 (by decide)),Z360,Z360⟩,⟨(R (R Z1225 u23 23) u56 56),(zp false [3,5] [46] 0 1 (by decide)),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2178,(R (zp false [9,29,30] [] 0 0 (by decide)) u95 95),Z2178,Z2178⟩,bk43.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R (R Z1411 u92 92) u95 95),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨bk109.1.2.2.2.2.2,(zp false [17,29,33] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 41 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z905,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z905,Z905⟩,⟨(R u102 Z1776 102),(R (R (R (zp false [3,27,30] [] 0 0 (by decide)) u28 28) u92 92) u95 95),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,39,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zp true [14,25] [32] 0 1 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1099,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1099,Z1099⟩,⟨Z1997,(zp false [5,53,57] [] 0 0 (by decide)),Z1997,Z1997⟩,(R u120 (R u87 (zu 54 1 [55,52,22] (by decide)) 87) 120)⟩,⟨⟨Z394,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z394,Z394⟩,⟨Z1293,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1293,Z1293⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u64 (zu 59 0 [57,63,43] (by decide)) 64)⟩,⟨⟨Z609,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z609,Z609⟩,⟨(R Z1515 u95 95),(R (R (zp false [24,27] [46] 0 1 (by decide)) u28 28) u92 92),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [18,27,51] [] 0 0 (by decide)) u28 28) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 10 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z936,(zp true [19,35,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1841,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z1841,Z1841⟩,(R u120 (zu 51 1 [50,55,19] (by decide)) 120)⟩,⟨⟨Z261,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),Z261,Z261⟩,⟨Z1115,(zp true [31,35,47] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z2047,(R (R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z2047,Z2047⟩,(R u120 (R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88) 120)⟩,⟨⟨Z466,(zp true [7,28,47] [] 0 0 (by decide)),Z466,Z466⟩,⟨Z1325,(zp false [9,18] [40] 1 0 (by decide)),Z1325,Z1325⟩,⟨(R u107 Z2241 107),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk109.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1544 u62 62),(R (zp false [29,30] [40] 1 0 (by decide)) u95 95),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨Z2479,(R (R (zp false [20,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z2479,Z2479⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z995,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z995,Z995⟩,⟨Z1886,(zp false [5,17,51] [] 0 0 (by decide)),Z1886,Z1886⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z328,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),Z328,Z328⟩,⟨(R u87 Z1186 87),(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z2088 102),(zp false [9,20,29] [] 0 0 (by decide)),(R u102 Z2088 102),(R u102 Z2088 102)⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u62 62)⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1355 u92 92),(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨Z772,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z772,Z772⟩,⟨Z1585,(zp false [53,57] [46] 0 1 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 33 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z829 u78 78),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp false [3,17,27] [] 0 0 (by decide)) u28 28) u92 92),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z184,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z184,Z184⟩,⟨(R u87 Z1070 87),(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u102 Z1984 102),(R (R (zp false [5,24,27] [] 0 0 (by decide)) u28 28) u92 92),(R u102 Z1984 102),(R u102 Z1984 102)⟩,(R u120 (R u102 (zu 53 1 [55,49,37] (by decide)) 102) 120)⟩,⟨⟨Z369,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),Z369,Z369⟩,⟨Z1255,(R (R (zp false [3,27] [46] 0 1 (by decide)) u28 28) u92 92),Z1255,Z1255⟩,⟨Z2201,(zp false [9,29,53] [] 0 0 (by decide)),Z2201,Z2201⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z559,(zp true [11,28,47] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1477,(zp false [20,33] [46] 0 1 (by decide)),Z1477,Z1477⟩,⟨bk109.1.2.2.1.2,(zp false [17,29,54] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 42 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z921,(zp true [19,26,47] [] 0 0 (by decide)),Z921,Z921⟩,⟨bk43.1.1.2.2.1.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u95 95),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,bk113.2.1.2.1.2.1⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1103,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1103,Z1103⟩,⟨Z2008,(zp false [6,20,29] [] 0 0 (by decide)),Z2008,Z2008⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120)⟩,⟨⟨(R Z403 u88 88),(zp true [7,14,47] [] 0 0 (by decide)),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1302,(zp false [5,29] [46] 0 1 (by decide)),Z1302,Z1302⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R Z615 u92 92),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1519,(R (R (R (zp false [27,30] [40] 0 0 (by decide)) u28 28) u92 92) u95 95),Z1519,Z1519⟩,⟨(R u109 (R u102 Z2357 102) 109),(zp false [18,29,53] [] 0 0 (by decide)),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 48 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u87 Z968 87),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1853,(zp false [5,9,57] [] 0 0 (by decide)),Z1853,Z1853⟩,(R u120 (zu 51 1 [49,55,59] (by decide)) 120)⟩,⟨⟨Z276,(zp true [26,47] [16] 1 0 (by decide)),Z276,Z276⟩,⟨Z1129,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1129,Z1129⟩,⟨Z2056,(zp false [9,17,24] [] 0 0 (by decide)),Z2056,Z2056⟩,bk49.2.2.2.1.1⟩,⟨⟨Z475,(zp true [7,31,47] [] 0 0 (by decide)),Z475,Z475⟩,⟨(R Z1333 u28 28),(zp false [9,53] [40] 1 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [17,18,27] [] 0 0 (by decide)) u28 28) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1556,(zp false [29,51] [40] 1 0 (by decide)),Z1556,Z1556⟩,⟨(R Z2486 u128 128),(zp false [20,29,53] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Z149,(m.conC 1 (by decide)),Z149,Z149⟩,⟨Z1002,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1002,Z1002⟩,⟨Z1890,(zp false [5,18,29] [] 0 0 (by decide)),Z1890,Z1890⟩,bk113.2.2.1.2.1⟩,⟨⟨(R u87 Z334 87),(zp true [35,41] [32] 0 1 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),(zp true [38,47,62] [] 0 0 (by decide)),(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨(R u120 Z2092 120),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z512,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z512,Z512⟩,⟨(R Z1359 u92 92),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z776 u95 95),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R Z1596 u23 23),(R (R (zp false [3,5,27] [] 0 0 (by decide)) u28 28) u92 92),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 28 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 35 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,31,62] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1756 u38 38),(R (R (zp false [3,18,27] [] 0 0 (by decide)) u28 28) u92 92),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨bk113.1.2.2.1.2.2,(R (R (R (zp false [27,30,33] [] 0 0 (by decide)) u28 28) u92 92) u95 95),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z188,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z188,Z188⟩,⟨(R u87 Z1082 87),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u102 Z1988 102),(R (R (zp false [5,27,57] [] 0 0 (by decide)) u28 28) u92 92),(R u102 Z1988 102),(R u102 Z1988 102)⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1279,(zp false [3,57] [40] 1 0 (by decide)),Z1279,Z1279⟩,⟨Z2205,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z2205,Z2205⟩,bk107.2.2.2.1.1⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1497,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z1497,Z1497⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 44 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z926,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z926,Z926⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.2.1.1.2.2.2⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1107,(zp true [28,38,59] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z2020,(R (R (R (zp false [6,27,30] [] 0 0 (by decide)) u28 28) u92 92) u95 95),Z2020,Z2020⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [7,19,41] [] 0 0 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1307,(zp false [5,57] [46] 0 1 (by decide)),Z1307,Z1307⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨bk45.1.1.1.1.1,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1525,(R (R (zp false [27,39] [40] 1 0 (by decide)) u28 28) u92 92),Z1525,Z1525⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [20,23,30] [] 0 0 (by decide)) u88 88) u95 95),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 53 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u87 Z979 87),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1873,(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z1873,Z1873⟩,(zu 51 1 [49,59,19] (by decide))⟩,⟨⟨(R u102 Z286 102),(zp true [26,62] [16] 1 0 (by decide)),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1139,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1139,Z1139⟩,⟨(R u102 Z2077 102),(zp false [9,17,39] [] 0 0 (by decide)),(R u102 Z2077 102),(R u102 Z2077 102)⟩,bk113.2.2.2.2.2.1⟩,⟨⟨Z489,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z489,Z489⟩,⟨Z1341,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1341,Z1341⟩,⟨bk43.2.1.2.2.1.2,(zp false [17,20,29] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 62 1 [60,58,54] (by decide))⟩,⟨⟨Z724,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z724,Z724⟩,⟨(R (R Z1571 u78 78) u126 126),(zp false [29,53] [46] 0 0 (by decide)),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [23,24,30] [] 0 0 (by decide)) u88 88) u95 95),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 62 1 (by decide)),Z161,Z161⟩,⟨Z1019,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1019,Z1019⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (zp false [5,20,30] [] 0 0 (by decide)) u95 95),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,bk113.2.2.1.2.2.1⟩,⟨⟨(R u87 Z343 87),(zp true [38,41] [16] 1 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),(zp true [41,47,62] [] 0 0 (by decide)),(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,24,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [11,19,41] [] 0 0 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1378,(zp false [17,29] [40] 1 0 (by decide)),Z1378,Z1378⟩,⟨bk45.2.1.1.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z811,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z811,Z811⟩,⟨(R u64 Z1634 64),(R (R (zp false [3,6,27] [] 0 0 (by decide)) u28 28) u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2521 113),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 38 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1771,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z1771,Z1771⟩,⟨Z2574,(R (R (zp false [27,53,57] [] 0 0 (by decide)) u28 28) u92 92),Z2574,Z2574⟩⟩,⟨⟨Z192,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z192,Z192⟩,⟨Z1095,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1095,Z1095⟩,⟨(R u102 Z1992 102),(zp false [5,29,53] [] 0 0 (by decide)),(R u102 Z1992 102),(R u102 Z1992 102)⟩,(R (R (zl 54 0 [55,52,62,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨Z383,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z383,Z383⟩,⟨Z1286,(zp false [5,17] [40] 1 0 (by decide)),Z1286,Z1286⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u95 95),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z593,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z593,Z593⟩,⟨Z1501,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),Z1501,Z1501⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [18,24,27] [] 0 0 (by decide)) u28 28) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 47 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z931,(zp true [19,31,47] [] 0 0 (by decide)),Z931,Z931⟩,⟨bk107.1.2.1.1.1,(R (R (zp false [5,6,27] [] 0 0 (by decide)) u28 28) u92 92),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,(zu 51 0 [59,35,19] (by decide))⟩,⟨⟨Z244,(zp true [19,62] [32] 0 1 (by decide)),Z244,Z244⟩,⟨Z1111,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1111,Z1111⟩,⟨Z2041,(zp false [6,29,53] [] 0 0 (by decide)),Z2041,Z2041⟩,(R u120 (zu 55 1 [54,51,39] (by decide)) 120)⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,25,47] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1315,(R (R (zp false [6,27] [46] 0 1 (by decide)) u28 28) u92 92),Z1315,Z1315⟩,⟨bk107.2.1.1.1.2.1,(R (R (R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u28 28) u92 92) u95 95),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1533,(R (R (zp false [27,53] [46] 0 1 (by decide)) u28 28) u92 92),Z1533,Z1533⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z989,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z989,Z989⟩,⟨Z1882,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z1882,Z1882⟩,(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨Z300,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),Z300,Z300⟩,⟨(R Z1143 u88 88),(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 Z2083 120),(R (R (zp false [9,18,27] [] 0 0 (by decide)) u28 28) u92 92),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z501,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z501,Z501⟩,⟨Z1351,(R (zp false [15,29] [40] 0 0 (by decide)) u16 16),Z1351,Z1351⟩,⟨bk107.2.1.2.1.2.2,(zp false [17,20,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (R (zl 62 1 [63,58,54,46,30] (by decide)) u95 95) u128 128)⟩,⟨⟨(R Z749 u16 16),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1578,(zp false [33,53] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.1.1.2.2.1,(R (R (R (zp false [23,27,51] [] 0 0 (by decide)) u28 28) u88 88) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 63 0 (by decide)),Z175,Z175⟩,⟨(R (R Z1037 u88 88) u92 92),(zp true [25,38,62] [] 0 0 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u102 Z1972 102),(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z354,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z354,Z354⟩,⟨Z1218,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1218,Z1218⟩,⟨Z2155,(R (R (zp false [9,27,39] [] 0 0 (by decide)) u28 28) u92 92),Z2155,Z2155⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,21,47] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R Z1407 u92 92) u95 95),(zp false [17,53] [40] 1 0 (by decide)),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [17,27,51] [] 0 0 (by decide)) u28 28) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨Z821,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z821,Z821⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u95 95) u128 128),(R (R (zp false [3,9,27] [] 0 0 (by decide)) u28 28) u92 92),(R (R (R (R Z1673 u88 88) u92 92) u95 95) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u95 95) u128 128)⟩,⟨bk49.1.2.1.2.1,(R (R (R (zp false [24,27,30] [] 0 0 (by decide)) u28 28) u92 92) u95 95),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 11 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z826 u78 78),(zp true [14,26,62] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.1.2.2,(R (R (R (zp false [27,29,30] [] 0 0 (by decide)) u28 28) u92 92) u95 95),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z180,(zp true [7,35] [32] 0 1 (by decide)),Z180,Z180⟩,⟨(R Z1063 u23 23),(zp true [26,28,31] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u102 Z1981 102),(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R u120 (R u102 (zu 53 1 [52,55,37] (by decide)) 102) 120)⟩,⟨⟨Z363,(R (R (zp true [59,61] [16] 0 0 (by decide)) u62 62) u126 126),Z363,Z363⟩,⟨(R (R Z1226 u23 23) u56 56),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2195,(zp false [9,29,33] [] 0 0 (by decide)),Z2195,Z2195⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,25,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1466,(R (R (zp false [20,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1466,Z1466⟩,⟨bk109.1.2.2.2.2.1,(zp false [17,29,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 41 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z906,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z906,Z906⟩,⟨Z1781,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u28 28) u92 92),Z1781,Z1781⟩,⟨bk49.2.1.1.1.1,(zp false [29,51,53] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [14,26] [16] 1 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1100,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1100,Z1100⟩,⟨Z2000,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2000,Z2000⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120)⟩,⟨⟨Z397,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z397,Z397⟩,⟨Z1296,(R (R (zp false [5,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1296,Z1296⟩,⟨(R u43 Z2225 43),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1516 u95 95),(R (R (zp false [27,29] [40] 0 0 (by decide)) u28 28) u92 92),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [18,29,30] [] 0 0 (by decide)) u95 95),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 47 5 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z958 u23 23),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1844,(R (R (zp false [5,9,27] [] 0 0 (by decide)) u28 28) u92 92),Z1844,Z1844⟩,(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨Z268,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),Z268,Z268⟩,⟨Z1126,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1126,Z1126⟩,⟨Z2048,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z2048,Z2048⟩,(R (R u120 (R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨Z470,(zp true [7,28,59] [] 0 0 (by decide)),Z470,Z470⟩,⟨Z1326,(R (R (zp false [9,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1326,Z1326⟩,⟨Z2242,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R Z665 u78 78),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1546,(R (zp false [29,30] [46] 0 1 (by decide)) u95 95),Z1546,Z1546⟩,⟨(R Z2482 u128 128),(zp false [20,29,33] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 59 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z996,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z996,Z996⟩,⟨Z1887,(zp false [5,17,53] [] 0 0 (by decide)),Z1887,Z1887⟩,bk49.2.2.1.2.2.1⟩,⟨⟨(R u87 Z329 87),(R (R (zp true [31,61] [32] 0 0 (by decide)) u62 62) u126 126),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1187 87),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u120 (R u102 Z2089 102) 120),(zp false [9,20,53] [] 0 0 (by decide)),(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,(R (zl 57 0 [56,59,61,41,25] (by decide)) u62 62)⟩,⟨⟨Z509,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z509,Z509⟩,⟨(R Z1356 u92 92),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R u64 (R (R (zl 63 0 [62,61,59,55,31] (by decide)) u56 56) u62 62) 64)⟩,⟨⟨(R Z773 u95 95),(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1588,(zp false [3,5,6] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.2.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 35 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,28,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1731,(zp false [3,17,29] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z185,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),Z185,Z185⟩,⟨(R u87 Z1071 87),(zp true [26,28,62] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u102 Z1985 102),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u28 28) u92 92),(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R u120 (zu 53 1 [55,49,21] (by decide)) 120)⟩,⟨⟨Z372,(R (R (zp true [61,62] [16] 0 0 (by decide)) u62 62) u126 126),Z372,Z372⟩,⟨Z1260,(zp false [3,29] [46] 0 1 (by decide)),Z1260,Z1260⟩,⟨Z2202,(zp false [9,29,57] [] 0 0 (by decide)),Z2202,Z2202⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z565,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z565,Z565⟩,⟨Z1489,(R (R (R (zp false [23,27] [40] 1 0 (by decide)) u28 28) u88 88) u92 92),Z1489,Z1489⟩,⟨bk109.2.1.1.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 42 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z922,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z922,Z922⟩,⟨bk43.1.1.2.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,bk113.2.1.2.1.1⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1104,(zp true [28,31,62] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2012,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z2012,Z2012⟩,(R u120 (R u87 (zu 54 1 [55,62,22] (by decide)) 87) 120)⟩,⟨⟨(R Z404 u88 88),(zp true [7,14,59] [] 0 0 (by decide)),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1304,(zp false [5,33] [46] 0 1 (by decide)),Z1304,Z1304⟩,⟨bk107.2.1.1.1.1,(R (R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88) u95 95),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R Z616 u92 92),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1520,(R (R (R (zp false [27,30] [40] 1 0 (by decide)) u28 28) u92 92) u95 95),Z1520,Z1520⟩,⟨(R u109 (R u102 Z2360 102) 109),(zp false [18,29,54] [] 0 0 (by decide)),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 51 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u87 Z969 87),(zp true [19,47,62] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1859,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1859,Z1859⟩,(R u120 (zu 51 1 [49,55,35] (by decide)) 120)⟩,⟨⟨(R u102 Z277 102),(zp true [26,47] [32] 0 1 (by decide)),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1130,(zp true [31,41,62] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z2058,(R (R (zp false [9,17,27] [] 0 0 (by decide)) u28 28) u92 92),Z2058,Z2058⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z477,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z477,Z477⟩,⟨Z1338,(zp false [9,53] [46] 0 1 (by decide)),Z1338,Z1338⟩,⟨bk43.2.1.2.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u64 (zu 62 0 [63,58,30] (by decide)) 64)⟩,⟨⟨(R Z694 u16 16),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1568 u78 78) u126 126),(zp false [29,51] [46] 0 1 (by decide)),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨bk49.1.1.1.1.2.2,(zp false [20,29,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨Z158,(m.conC 7 (by decide)),Z158,Z158⟩,⟨Z1005,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1005,Z1005⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,bk113.2.2.1.1.1⟩,⟨⟨Z335,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),Z335,Z335⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,⟨(R u120 Z2094 120),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [11,14,31] [] 0 0 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1360,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1360,Z1360⟩,⟨bk107.2.2.1.1.1,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(m.conC 3 (by decide))⟩,⟨⟨Z808,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z808,Z808⟩,⟨Z1625,(zp false [3,5,29] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 35 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,35,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u102 Z1768 102),(zp false [3,18,29] [] 0 0 (by decide)),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨bk113.2.1.1.1.1,(R (R (R (zp false [27,30,51] [] 0 0 (by decide)) u28 28) u92 92) u95 95),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z189,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z189,Z189⟩,⟨(R u87 Z1083 87),(zp true [26,31,62] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u102 Z1989 102),(zp false [5,29,33] [] 0 0 (by decide)),(R u102 Z1989 102),(R u102 Z1989 102)⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨(R Z379 u16 16),(zp true [7,11,31] [] 0 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1281,(zp false [5,6] [46] 0 1 (by decide)),Z1281,Z1281⟩,⟨Z2206,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [11,31,62] [] 0 0 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1498,(R (R (zp false [23,30] [40] 0 0 (by decide)) u88 88) u95 95),Z1498,Z1498⟩,⟨bk109.1.2.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 44 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z927,(zp true [19,28,62] [] 0 0 (by decide)),Z927,Z927⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,29,54] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk113.2.1.1.1.2.1⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [19,31] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1108,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1108,Z1108⟩,⟨Z2021,(zp false [6,29,33] [] 0 0 (by decide)),Z2021,Z2021⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1312,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1312,Z1312⟩,⟨bk107.1.2.2.1.1,(R (R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1527,(R (R (zp false [27,51] [40] 1 0 (by decide)) u28 28) u92 92),Z1527,Z1527⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 53 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u87 Z980 87),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1875,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z1875,Z1875⟩,(R u120 (zu 51 1 [55,59,35] (by decide)) 120)⟩,⟨⟨(R u102 Z289 102),(zp true [26,62] [32] 0 1 (by decide)),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1140,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1140,Z1140⟩,⟨(R u120 (R u102 Z2078 102) 120),(zp false [9,17,53] [] 0 0 (by decide)),(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z495,(zp true [7,38,59] [] 0 0 (by decide)),Z495,Z495⟩,⟨Z1342,(R (R (zp false [15,23] [40] 0 0 (by decide)) u16 16) u88 88),Z1342,Z1342⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨(R Z746 u16 16),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1573,(zp false [29,53] [46] 0 1 (by decide)),Z1573,Z1573⟩,⟨bk49.1.1.2.2.2.2,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u28 28) u88 88) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 62 2 (by decide)),Z172,Z172⟩,⟨Z1025,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1025,Z1025⟩,⟨(R u109 (R u102 Z1925 102) 109),(zp false [5,20,33] [] 0 0 (by decide)),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,bk113.2.1.2.2.2.2⟩,⟨⟨(R u87 Z346 87),(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1212,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1212,Z1212⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,24,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1383 u28 28),(zp false [17,29] [46] 0 1 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u28 28) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨Z812,(zp true [14,21,59] [] 0 0 (by decide)),Z812,Z812⟩,⟨(R u64 Z1640 64),(zp false [3,6,29] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 30 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z883,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z883,Z883⟩,⟨Z1772,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),Z1772,Z1772⟩,⟨Z2575,(R (zp false [29,30,53] [] 0 0 (by decide)) u95 95),Z2575,Z2575⟩⟩,⟨⟨Z193,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z193,Z193⟩,⟨Z1096,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1096,Z1096⟩,⟨(R u102 Z1993 102),(zp false [5,29,54] [] 0 0 (by decide)),(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R (R (zl 54 0 [55,50,62,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨Z384,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z384,Z384⟩,⟨Z1287,(zp false [5,17] [46] 0 1 (by decide)),Z1287,Z1287⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨Z596,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z596,Z596⟩,⟨Z1509,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z1509,Z1509⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u28 28) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 47 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z932,(zp true [19,31,59] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1833,(zp false [5,6,29] [] 0 0 (by decide)),Z1833,Z1833⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u56 56)⟩,⟨⟨Z247,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z247,Z247⟩,⟨Z1112,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1112,Z1112⟩,⟨Z2043,(zp false [6,29,54] [] 0 0 (by decide)),Z2043,Z2043⟩,(R u120 (zu 55 1 [53,51,39] (by decide)) 120)⟩,⟨⟨Z455,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z455,Z455⟩,⟨Z1316,(zp false [6,54] [40] 1 0 (by decide)),Z1316,Z1316⟩,⟨bk107.1.2.1.2.2.2,(R (R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk45.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1536,(R (R (zp false [27,54] [40] 1 0 (by decide)) u28 28) u92 92),Z1536,Z1536⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [20,24,27] [] 0 0 (by decide)) u28 28) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 54 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z990,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z990,Z990⟩,⟨Z1883,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u28 28) u92 92),Z1883,Z1883⟩,(zl 51 1 [50,49,59,35,19] (by decide))⟩,⟨⟨Z309,(zp true [31,47] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R Z1144 u88 88),(zp true [35,47,59] [] 0 0 (by decide)),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2085 120),(zp false [9,18,29] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨Z505,(zp true [7,47,62] [] 0 0 (by decide)),Z505,Z505⟩,⟨Z1352,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),Z1352,Z1352⟩,⟨bk107.2.1.2.1.2.1,(R (R (R (zp false [17,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨Z750,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨Z1579,(zp false [33,53] [46] 0 1 (by decide)),Z1579,Z1579⟩,⟨bk113.1.1.1.2.2.2,(R (R (R (zp false [23,27,53] [] 0 0 (by decide)) u28 28) u88 88) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨Z176,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z176,Z176⟩,⟨(R Z1038 u88 88),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z1973 102),(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56) u62 62)⟩,⟨⟨Z356,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z356,Z356⟩,⟨(R Z1222 u23 23),(zp true [47,59,62] [] 0 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2175,(R (R (zp false [9,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z2175,Z2175⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R Z1408 u92 92) u95 95),(zp false [17,53] [46] 0 1 (by decide)),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [17,27,53] [] 0 0 (by decide)) u28 28) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 5 4 (by decide))⟩,⟨⟨Z822,(zp true [14,26,28] [] 0 0 (by decide)),Z822,Z822⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),(zp false [3,9,29] [] 0 0 (by decide)),(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [24,27,39] [] 0 0 (by decide)) u28 28) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 33 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z827 u78 78),(zp true [14,28,31] [] 0 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,17,18] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z181,(zp true [7,47] [32] 0 1 (by decide)),Z181,Z181⟩,⟨(R Z1065 u23 23),(zp true [26,28,47] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u102 Z1982 102),(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R u120 (zu 53 1 [52,55,21] (by decide)) 120)⟩,⟨⟨Z365,(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),Z365,Z365⟩,⟨(R Z1227 u56 56),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2197,(zp false [9,29,39] [] 0 0 (by decide)),Z2197,Z2197⟩,bk43.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1468,(zp false [20,29] [46] 0 1 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 41 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z908,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z908,Z908⟩,⟨Z1784,(R (R (zp false [3,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z1784,Z1784⟩,⟨bk113.2.1.2.1.2.2,(zp false [29,53,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1101,(zp true [28,31,41] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2002,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z2002,Z2002⟩,(R u120 (zu 54 1 [55,50,38] (by decide)) 120)⟩,⟨⟨(R Z400 u88 88),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1299,(R (R (zp false [5,27] [46] 0 1 (by decide)) u28 28) u92 92),Z1299,Z1299⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨Z613,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z613,Z613⟩,⟨Z1517,(R (R (zp false [27,29] [40] 1 0 (by decide)) u28 28) u92 92),Z1517,Z1517⟩,⟨bk45.2.1.2.1.2.2,(zp false [18,29,33] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 48 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z959 u23 23),(zp true [19,35,62] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1850,(zp false [5,9,29] [] 0 0 (by decide)),Z1850,Z1850⟩,(zu 51 1 [50,59,19] (by decide))⟩,⟨⟨(R Z270 u38 38),(zp true [26,31] [32] 0 1 (by decide)),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1127,(zp true [31,38,47] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z2049,(zp false [9,17,20] [] 0 0 (by decide)),Z2049,Z2049⟩,(R (R u120 (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨Z471,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z471,Z471⟩,⟨Z1327,(zp false [9,39] [40] 1 0 (by decide)),Z1327,Z1327⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk109.2.2.1.2.1⟩,⟨⟨Z688,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1547,(zp false [29,33] [40] 1 0 (by decide)),Z1547,Z1547⟩,⟨(R Z2484 u128 128),(zp false [20,29,39] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨Z139,(m.conC 8 (by decide)),Z139,Z139⟩,⟨Z999,(zp true [21,47,62] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1888,(zp false [5,17,57] [] 0 0 (by decide)),Z1888,Z1888⟩,bk49.2.2.1.2.1⟩,⟨⟨Z331,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),Z331,Z331⟩,⟨(R u87 Z1190 87),(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u102 Z2090 102),(zp false [9,20,57] [] 0 0 (by decide)),(R u102 Z2090 102),(R u102 Z2090 102)⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1357 u92 92),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z774 u95 95),(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1591,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1591,Z1591⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 35 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [14,31,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1746,(zp false [3,17,53] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z186,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z186,Z186⟩,⟨(R u87 Z1072 87),(zp true [26,31,41] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u102 Z1986 102),(R (R (R (zp false [5,27,30] [] 0 0 (by decide)) u28 28) u92 92) u95 95),(R u102 Z1986 102),(R u102 Z1986 102)⟩,(R u120 (R u102 (zu 53 1 [55,37,21] (by decide)) 102) 120)⟩,⟨⟨(R Z374 u16 16),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1275,(zp false [3,33] [40] 1 0 (by decide)),Z1275,Z1275⟩,⟨Z2203,(zp false [9,39,57] [] 0 0 (by decide)),Z2203,Z2203⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [11,31,35] [] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1490,(R (R (R (zp false [23,27] [46] 0 1 (by decide)) u28 28) u88 88) u92 92),Z1490,Z1490⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 44 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z923,(zp true [19,26,62] [] 0 0 (by decide)),Z923,Z923⟩,⟨bk43.1.1.2.2.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,bk113.2.1.1.2.1⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [14,47] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1105,(zp true [28,35,59] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z2017,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Z2017,Z2017⟩,(R u120 (R u87 (zu 54 1 [55,38,22] (by decide)) 87) 120)⟩,⟨⟨(R Z405 u88 88),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1305,(zp false [5,51] [46] 0 1 (by decide)),Z1305,Z1305⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R Z617 u92 92),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1521,(R (R (R (zp false [27,30] [46] 0 1 (by decide)) u28 28) u92 92) u95 95),Z1521,Z1521⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (R (zp false [20,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 53 0 (by decide)),Z87,Z87⟩,⟨Z970,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z970,Z970⟩,⟨Z1862,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1862,Z1862⟩,(R u120 (zu 51 1 [49,55,19] (by decide)) 120)⟩,⟨⟨(R u102 Z283 102),(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1131,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1131,Z1131⟩,⟨Z2067,(zp false [9,17,29] [] 0 0 (by decide)),Z2067,Z2067⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z478,(zp true [7,31,62] [] 0 0 (by decide)),Z478,Z478⟩,⟨Z1339,(zp false [9,57] [46] 0 1 (by decide)),Z1339,Z1339⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨(R Z695 u16 16),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1569 u78 78) u126 126),(zp false [29,53] [40] 0 0 (by decide)),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨bk49.1.1.1.2.1,(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 23 5 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 62 0 (by decide)),Z159,Z159⟩,⟨Z1008,(zp true [25,28,31] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R Z1913 u38 38),(R (R (zp false [5,20,27] [] 0 0 (by decide)) u28 28) u92 92),(R Z1913 u38 38),(R Z1913 u38 38)⟩,bk113.2.2.2.1.1⟩,⟨⟨(R u87 Z336 87),(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u120 Z2095 120),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1371,(R (R (zp false [17,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1371,Z1371⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [17,24,27] [] 0 0 (by decide)) u28 28) u92 92),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨Z809,(zp true [14,19,47] [] 0 0 (by decide)),Z809,Z809⟩,⟨Z1627,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1627,Z1627⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u88 88) u95 95),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 36 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u102 Z1769 102),(zp false [3,20,29] [] 0 0 (by decide)),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨bk113.1.2.2.2.2.2,(R (R (R (zp false [27,30,57] [] 0 0 (by decide)) u28 28) u92 92) u95 95),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z190,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z190,Z190⟩,⟨Z1088,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1088,Z1088⟩,⟨(R u102 Z1990 102),(zp false [5,29,39] [] 0 0 (by decide)),(R u102 Z1990 102),(R u102 Z1990 102)⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23) u56 56)⟩,⟨⟨Z380,(zp true [7,11,41] [] 0 0 (by decide)),Z380,Z380⟩,⟨Z1283,(zp false [5,9] [46] 0 1 (by decide)),Z1283,Z1283⟩,⟨bk43.1.2.2.2.1.2,(R (R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [11,35,41] [] 0 0 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1499,(R (R (zp false [23,30] [40] 1 0 (by decide)) u88 88) u95 95),Z1499,Z1499⟩,⟨bk109.1.2.1.2.2.1,(R (R (R (zp false [18,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z929,(zp true [19,31,35] [] 0 0 (by decide)),Z929,Z929⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [19,35] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1109,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1109,Z1109⟩,⟨Z2026,(zp false [6,29,39] [] 0 0 (by decide)),Z2026,Z2026⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,19,62] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1313,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z1313,Z1313⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1530,(R (R (zp false [27,51] [46] 0 1 (by decide)) u28 28) u92 92),Z1530,Z1530⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 53 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u87 Z981 87),(zp true [21,26,62] [] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1876,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1876,Z1876⟩,(R u120 (zu 51 1 [55,59,19] (by decide)) 120)⟩,⟨⟨(R u102 Z292 102),(zp true [28,38] [16] 1 0 (by decide)),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1141,(zp true [35,38,59] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨(R u102 Z2079 102),(zp false [9,17,54] [] 0 0 (by decide)),(R u102 Z2079 102),(R u102 Z2079 102)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z499,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z499,Z499⟩,⟨Z1343,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),Z1343,Z1343⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95) u128 128)⟩,⟨⟨(R Z747 u16 16),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1575,(R (zp false [30,53] [46] 0 1 (by decide)) u95 95),Z1575,Z1575⟩,⟨(R u49 Z2505 49),(R (R (R (R (zp false [23,27,30] [] 0 0 (by decide)) u28 28) u88 88) u92 92) u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨Z173,(zb 62 4 (by decide)),Z173,Z173⟩,⟨Z1031,(zp true [25,35,62] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z348,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z348,Z348⟩,⟨Z1213,(zp true [41,59,62] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u28 28) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [11,19,62] [] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R Z1384 u28 28),(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk45.1.2.2.1.1,(R (R (R (zp false [17,27,30] [] 0 0 (by decide)) u28 28) u92 92) u95 95),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 5 0 (by decide))⟩,⟨⟨Z813,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z813,Z813⟩,⟨(R (R Z1646 u16 16) u28 28),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨bk49.1.2.2.1.1,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 41 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z894,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z894,Z894⟩,⟨(R u102 Z1774 102),(zp false [3,24,29] [] 0 0 (by decide)),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,33,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1097,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1097,Z1097⟩,⟨(R u102 Z1994 102),(zp false [5,29,57] [] 0 0 (by decide)),(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120)⟩,⟨⟨Z390,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z390,Z390⟩,⟨Z1290,(zp false [5,20] [46] 0 1 (by decide)),Z1290,Z1290⟩,⟨bk43.2.1.1.1.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z602,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z602,Z602⟩,⟨(R Z1513 u95 95),(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u109 Z2328 109),(R (R (R (zp false [18,27,30] [] 0 0 (by decide)) u28 28) u92 92) u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 47 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z933,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z933,Z933⟩,⟨Z1837,(zp false [5,6,39] [] 0 0 (by decide)),Z1837,Z1837⟩,(R u120 (zu 51 1 [50,55,59] (by decide)) 120)⟩,⟨⟨Z249,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),Z249,Z249⟩,⟨Z1113,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1113,Z1113⟩,⟨Z2044,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2044,Z2044⟩,(R (R u120 (zl 55 1 [54,53,51,63,39] (by decide)) 120) u128 128)⟩,⟨⟨Z459,(zp true [7,26,47] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1317,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z1317,Z1317⟩,⟨bk107.1.2.1.2.2.1,(R (R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1540,(R (R (zp false [27,57] [40] 1 0 (by decide)) u28 28) u92 92),Z1540,Z1540⟩,⟨Z2435,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2435,Z2435⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 9 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z992,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z992,Z992⟩,⟨Z1884,(zp false [5,17,29] [] 0 0 (by decide)),Z1884,Z1884⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z315,(zp true [31,59] [32] 0 1 (by decide)),Z315,Z315⟩,⟨(R Z1145 u88 88),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z2086 102),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R u102 Z2086 102),(R u102 Z2086 102)⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1353,(R (R (zp false [15,30] [40] 0 0 (by decide)) u16 16) u95 95),Z1353,Z1353⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨Z752,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z752,Z752⟩,⟨Z1582,(zp false [51,53] [46] 0 1 (by decide)),Z1582,Z1582⟩,⟨bk113.1.1.1.1.2.2,(R (R (R (zp false [23,27,57] [] 0 0 (by decide)) u28 28) u88 88) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z177,(zp true [7,14] [32] 0 1 (by decide)),Z177,Z177⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u102 Z1975 102),(R (R (zp false [5,23,30] [] 0 0 (by decide)) u88 88) u95 95),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R (R (zl 53 0 [52,55,49,37,21] (by decide)) u38 38) u56 56)⟩,⟨⟨Z357,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),Z357,Z357⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2176,(R (R (zp false [9,27,54] [] 0 0 (by decide)) u28 28) u92 92),Z2176,Z2176⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,21,62] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R (zp false [18,27] [40] 1 0 (by decide)) u28 28) u92 92),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [17,27,57] [] 0 0 (by decide)) u28 28) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 7 2 (by decide))⟩,⟨⟨Z823,(zp true [14,26,31] [] 0 0 (by decide)),Z823,Z823⟩,⟨(R (R (R Z1675 u88 88) u95 95) u128 128),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R (R (R Z1675 u88 88) u95 95) u128 128),(R (R (R Z1675 u88 88) u95 95) u128 128)⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [24,27,53] [] 0 0 (by decide)) u28 28) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 33 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z828,(zp true [14,28,59] [] 0 0 (by decide)),Z828,Z828⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z182,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z182,Z182⟩,⟨Z1067,(zp true [26,28,59] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨(R u102 Z1983 102),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),(R u102 Z1983 102),(R u102 Z1983 102)⟩,(R u102 (zu 53 1 [52,37,21] (by decide)) 102)⟩,⟨⟨Z366,(R (R (zp true [59,61] [32] 0 0 (by decide)) u62 62) u126 126),Z366,Z366⟩,⟨Z1254,(R (R (zp false [3,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1254,Z1254⟩,⟨Z2200,(zp false [9,29,51] [] 0 0 (by decide)),Z2200,Z2200⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,28,31] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1471,(R (zp false [20,30] [46] 0 1 (by decide)) u95 95),Z1471,Z1471⟩,⟨bk109.2.1.1.1.1,(zp false [17,29,53] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 42 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z920,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z920,Z920⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp false [3,27,57] [] 0 0 (by decide)) u28 28) u92 92),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(zp false [29,53,57] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zp true [14,31] [32] 0 1 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1102,(zp true [28,31,47] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z2003,(zp false [6,17,29] [] 0 0 (by decide)),Z2003,Z2003⟩,(R u120 (R u87 (zu 54 1 [55,50,22] (by decide)) 87) 120)⟩,⟨⟨(R Z402 u88 88),(zp true [7,14,25] [] 0 0 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1301,(zp false [5,29] [40] 1 0 (by decide)),Z1301,Z1301⟩,⟨bk107.1.2.2.2.2.2,(R (R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u28 28) u88 88) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨(R Z614 u92 92),(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1518 u95 95),(R (R (zp false [27,29] [46] 0 1 (by decide)) u28 28) u92 92),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk109.2.2.1.1.1,(zp false [18,29,51] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 48 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u87 Z967 87),(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1852,(zp false [5,9,53] [] 0 0 (by decide)),Z1852,Z1852⟩,(zu 51 1 [50,35,19] (by decide))⟩,⟨⟨(R Z272 u38 38),(zp true [26,35] [32] 0 1 (by decide)),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1128,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1128,Z1128⟩,⟨Z2054,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z2054,Z2054⟩,(R (R u120 (R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨Z472,(zp true [7,31,35] [] 0 0 (by decide)),Z472,Z472⟩,⟨(R Z1330 u28 28),(zp false [9,51] [40] 1 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨(R Z692 u16 16),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1550,(zp false [29,39] [46] 0 1 (by decide)),Z1550,Z1550⟩,⟨(R Z2485 u128 128),(zp false [20,29,51] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 0 (by decide)),Z141,Z141⟩,⟨Z1001,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1001,Z1001⟩,⟨Z1889,(R (R (zp false [5,18,27] [] 0 0 (by decide)) u28 28) u92 92),Z1889,Z1889⟩,bk49.2.1.2.2.1⟩,⟨⟨(R u87 Z332 87),(zp true [31,62] [32] 0 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1193 87),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u120 (R u102 Z2091 102) 120),(R (R (R (zp false [9,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1358,(zp false [17,20] [46] 0 1 (by decide)),Z1358,Z1358⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 0 2 (by decide))⟩,⟨⟨(R Z775 u95 95),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R Z1594 u23 23),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk113.1.2.1.1.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 35 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1754 u38 38),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z187,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z187,Z187⟩,⟨Z1077,(zp true [26,31,47] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨(R u102 Z1987 102),(R (R (zp false [5,27,53] [] 0 0 (by decide)) u28 28) u92 92),(R u102 Z1987 102),(R u102 Z1987 102)⟩,(R u102 (zu 53 1 [49,37,21] (by decide)) 102)⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [61,62] [32] 0 0 (by decide)) u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1278,(zp false [3,53] [46] 0 1 (by decide)),Z1278,Z1278⟩,⟨Z2204,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R Z587 u16 16),(zp true [11,31,41] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1491,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z1491,Z1491⟩,⟨bk109.2.1.1.1.2,(zp false [17,33,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 44 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z924,(zp true [19,28,47] [] 0 0 (by decide)),Z924,Z924⟩,⟨bk43.1.2.1.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,bk113.2.1.1.1.2.2⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1106,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1106,Z1106⟩,⟨Z2018,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2018,Z2018⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87)⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,19,31] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1306,(zp false [5,53] [40] 1 0 (by decide)),Z1306,Z1306⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z618,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨Z1522,(R (R (zp false [27,33] [40] 1 0 (by decide)) u28 28) u92 92),Z1522,Z1522⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 53 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z971,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z971,Z971⟩,⟨Z1863,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z1863,Z1863⟩,(zu 51 1 [49,59,35] (by decide))⟩,⟨⟨Z285,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z285,Z285⟩,⟨Z1138,(zp true [31,47,62] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨(R u102 Z2076 102),(R (zp false [9,17,30] [] 0 0 (by decide)) u95 95),(R u102 Z2076 102),(R u102 Z2076 102)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z488,(zp true [7,35,41] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1340,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1340,Z1340⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [17,20,27] [] 0 0 (by decide)) u28 28) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z697 u16 16),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1570 u78 78) u126 126),(zp false [29,53] [40] 1 0 (by decide)),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨bk49.1.1.1.2.2.1,(R (R (R (zp false [23,24,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z160,(m.conC 6 (by decide)),Z160,Z160⟩,⟨Z1018,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1018,Z1018⟩,⟨(R u109 (R u102 Z1918 102) 109),(zp false [5,20,29] [] 0 0 (by decide)),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,bk113.2.2.1.2.2.2⟩,⟨⟨(R u87 Z340 87),(zp true [35,62] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [9,24,27] [] 0 0 (by decide)) u28 28) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,19,31] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1372,(R (R (zp false [17,27] [46] 0 1 (by decide)) u28 28) u92 92),Z1372,Z1372⟩,⟨bk45.1.2.2.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 0 5 (by decide))⟩,⟨⟨Z810,(zp true [14,19,59] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R u64 Z1629 64),(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.1.1.1.1,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 29 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 38 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,38,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u102 Z1770 102),(R (R (R (zp false [3,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [27,39,54] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z191,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z191,Z191⟩,⟨Z1093,(zp true [26,35,62] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨(R u102 Z1991 102),(zp false [5,29,51] [] 0 0 (by decide)),(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R (R (zl 54 0 [55,52,50,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨Z381,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),Z381,Z381⟩,⟨Z1284,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1284,Z1284⟩,⟨bk43.2.1.1.1.1,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z592,(zp true [11,35,47] [] 0 0 (by decide)),Z592,Z592⟩,⟨Z1500,(R (R (zp false [23,30] [46] 0 1 (by decide)) u88 88) u95 95),Z1500,Z1500⟩,⟨bk109.1.2.1.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 47 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z930,(zp true [19,31,38] [] 0 0 (by decide)),Z930,Z930⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(m.sepC 51 (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1110,(zp true [28,47,59] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z2032,(zp false [6,29,51] [] 0 0 (by decide)),Z2032,Z2032⟩,(R u120 (zu 55 1 [54,53,39] (by decide)) 120)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1314,(R (R (zp false [6,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1314,Z1314⟩,⟨bk107.2.1.1.2.1.1,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk45.2.2.2.2.2.1⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1531,(R (R (zp false [27,53] [40] 1 0 (by decide)) u28 28) u92 92),Z1531,Z1531⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 54 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z986,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z986,Z986⟩,⟨Z1879,(zp false [5,17,20] [] 0 0 (by decide)),Z1879,Z1879⟩,(R u120 (zu 51 1 [55,35,19] (by decide)) 120)⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1142 u88 88),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 Z2081 120),(zp false [9,17,57] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z500,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨Z1350,(R (R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u28 28) u92 92),Z1350,Z1350⟩,⟨bk43.2.2.1.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95) u128 128)⟩,⟨⟨(R Z748 u16 16),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1576,(R (zp false [30,54] [40] 1 0 (by decide)) u95 95),Z1576,Z1576⟩,⟨bk113.1.1.1.2.1,(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u28 28) u88 88) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 62 5 (by decide)),Z174,Z174⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨bk109.1.2.1.1.1,(zp false [5,20,57] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z353,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z353,Z353⟩,⟨Z1215,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1215,Z1215⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (R (zp false [9,27,30] [] 0 0 (by decide)) u28 28) u92 92) u95 95),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,21,41] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1385 u28 28),(zp false [17,39] [46] 0 1 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [17,27,39] [] 0 0 (by decide)) u28 28) u92 92),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 5 1 (by decide))⟩,⟨⟨Z820,(zp true [14,25,28] [] 0 0 (by decide)),Z820,Z820⟩,⟨(R (R (R Z1672 u88 88) u92 92) u95 95),(zp false [3,9,17] [] 0 0 (by decide)),(R (R (R Z1672 u88 88) u92 92) u95 95),(R (R (R Z1672 u88 88) u92 92) u95 95)⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u28 28) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 41 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z904,(zp true [14,47,62] [] 0 0 (by decide)),Z904,Z904⟩,⟨(R u102 Z1775 102),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u28 28) u92 92),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨bk49.2.1.1.1.2.2,(zp false [29,33,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1098,(zp true [26,47,62] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨(R u102 Z1995 102),(zp false [5,33,53] [] 0 0 (by decide)),(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120)⟩,⟨⟨Z392,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z392,Z392⟩,⟨Z1292,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Z1292,Z1292⟩,⟨bk43.1.2.1.2.2.1,(R (R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z604,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z604,Z604⟩,⟨(R Z1514 u95 95),(R (R (zp false [24,27] [40] 1 0 (by decide)) u28 28) u92 92),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨Z2329,(R (R (zp false [18,27,39] [] 0 0 (by decide)) u28 28) u92 92),Z2329,Z2329⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 47 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z934,(zp true [19,31,62] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1838,(zp false [5,9,20] [] 0 0 (by decide)),Z1838,Z1838⟩,(R u120 (zu 51 1 [50,55,35] (by decide)) 120)⟩,⟨⟨Z258,(R (R (zp true [25,61] [16] 0 0 (by decide)) u62 62) u126 126),Z258,Z258⟩,⟨Z1114,(zp true [31,35,38] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z2046,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2046,Z2046⟩,(R (R u120 (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨Z460,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z460,Z460⟩,⟨Z1324,(zp false [9,17] [40] 1 0 (by decide)),Z1324,Z1324⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u95 95),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1541 u62 62),(R (R (zp false [27,57] [46] 0 1 (by decide)) u28 28) u92 92),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R Z2457 u16 16),(R (R (zp false [20,27,53] [] 0 0 (by decide)) u28 28) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 57 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z993,(zp true [21,41,47] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1885,(R (zp false [5,17,30] [] 0 0 (by decide)) u95 95),Z1885,Z1885⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z318,(R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u126 126),Z318,Z318⟩,⟨(R Z1147 u88 88),(zp true [35,47,62] [] 0 0 (by decide)),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 (R u102 Z2087 102) 120),(R (R (zp false [9,20,27] [] 0 0 (by decide)) u28 28) u92 92),(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R Z507 u78 78),(zp true [7,59,62] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1354 u92 92),(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u95 95),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u88 88) u95 95),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨Z755,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z755,Z755⟩,⟨Z1584,(zp false [53,57] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u88 88) u95 95),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨Z178,(zp true [7,26] [32] 0 1 (by decide)),Z178,Z178⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u102 Z1976 102),(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R (R (R (zl 53 0 [52,55,61,37,21] (by decide)) u38 38) u56 56) u62 62)⟩,⟨⟨Z359,(zp true [47,62] [16] 1 0 (by decide)),Z359,Z359⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2177,(R (R (zp false [9,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z2177,Z2177⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,25,31] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1410 u92 92),(zp false [18,29] [46] 0 1 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2312 45),(R (zp false [17,29,30] [] 0 0 (by decide)) u95 95),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 7 3 (by decide))⟩,⟨⟨(R Z824 u78 78),(zp true [14,26,59] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R (R (R Z1676 u88 88) u92 92) u95 95) u128 128),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R (R (R (R Z1676 u88 88) u92 92) u95 95) u128 128),(R (R (R (R Z1676 u88 88) u92 92) u95 95) u128 128)⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [24,27,57] [] 0 0 (by decide)) u28 28) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 31 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
