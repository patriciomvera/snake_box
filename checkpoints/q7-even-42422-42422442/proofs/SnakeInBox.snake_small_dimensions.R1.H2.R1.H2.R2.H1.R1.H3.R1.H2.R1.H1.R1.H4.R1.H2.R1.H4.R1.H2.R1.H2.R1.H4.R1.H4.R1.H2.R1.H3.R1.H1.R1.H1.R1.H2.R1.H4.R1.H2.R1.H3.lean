import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s34518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 90170691354660) (lf 57349)) (node (lf 1400995) (lf 954870336271843392) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 139648580960286) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 1004392886386851854) (lf 1892547) (lf 1892547))) (node (node (lf 110511187435657) (lf 3424585) (lf 8560226089090658467876) (lf 110511187435657)) (node (lf 92487031319406406334308386) (lf 6863008529720864587792) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644900102929432590) (lf 139650862661696) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 1098994318964588586) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559497) (lf 3441023) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339772813337) (lf 6863008534118911098904) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990867) (lf 7527136373262611120182) (lf 1990867) (lf 1990867)) (node (lf 8892402629997261095088) (lf 7674611221371986198536) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10330573028832560971784) (lf 12080930868) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9371810785588751548574) (lf 864791188308672540) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 680011) (lf 8855365006862502707272) (lf 680011) (lf 680011)) (node (lf 8523833403) (lf 882802288551657484) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1335443) (lf 3391773) (lf 1062942981286101034) (lf 1335443)) (node (lf 1035927981061849222) (lf 927853686511222860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 7600923336363444011038) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 1098994317488193556) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167620109) (lf 3490135) (lf 7231979454286396899370) (lf 5167620109)) (node (lf 1482805) (lf 7600977371862391160848) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 123159530176596) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 1099000916437008432) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 918841536031588368) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638576115755) (lf 9150449835259330035736) (lf 34638576115755) (lf 34638576115755)) (node (lf 974937) (lf 7527136375461634375738) (lf 974937) (lf 974937)) (node (lf 13724918087123332661300) (lf 765690004797243404) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 3959676955) (lf 13423370312) (lf 3959676955) (lf 3959676955)) (node (lf 565315) (lf 1116994970222805020) (lf 565315) (lf 565315)) (node (lf 2056403) (lf 9150666041026793046100) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 936856480001851404) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3195187) (lf 134151156957240) (lf 1105927)) (node (lf 127555161325704) (lf 711647907975233552) (lf 127555161325704) (lf 127555161325704)) (node (lf 13893197963) (lf 113261777895476) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 129757338665068) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 3211625) (lf 8781505959779352690736) (lf 113810124955787)) (node (lf 99517816152213) (lf 918817891967795224) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 8264979113515059462196) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788341966) (lf 1098994320709419076) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 117110136283269) (lf 107214463729692) (lf 117110136283269) (lf 117110136283269)) (node (lf 483381) (lf 864777994168942620) (lf 483381) (lf 483381)) (node (lf 2023647) (lf 9150593969139103825978) (lf 2023647) (lf 2023647)) (node (lf 2023543) (lf 104464342564876) (lf 2023543) (lf 2023543))) (node (node (lf 88521357615255) (lf 900827139937992756) (lf 88521357615255) (lf 88521357615255)) (node (lf 125907840344261) (lf 1144024264971190300) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 1098994316682887176) (lf 14832804045) (lf 14832804045)) (node (lf 17114800321) (lf 1062937482520002574) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 7010528450110397169700) (lf 40133852274697)) (node (lf 7315267597) (lf 9150296708473952649232) (lf 7315267597) (lf 7315267597)) (node (lf 130305886871749) (lf 105565599039546) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712016101) (lf 1071979317867429924) (lf 16712016101) (lf 16712016101))) (node (node (lf 44531361882121) (lf 3342709) (lf 8707800049377184710706) (lf 44531361882121)) (node (lf 34638307680295) (lf 102264782405656) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353741) (lf 7600977391653600460852) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312604388730732592) (lf 1062924286097981448) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893319) (lf 136350381572124) (lf 10268893319) (lf 10268893319)) (node (lf 69823216705591) (lf 15033171996) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120901657) (lf 7822347334334842257472) (lf 8120901657) (lf 8120901657)) (node (lf 66528440295481) (lf 765703198936973324) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 123705863954577) (lf 900827140340645946) (lf 123705863954577) (lf 123705863954577)) (node (lf 6912860231) (lf 1117015860944044060) (lf 6912860231) (lf 6912860231)) (node (lf 1585320401457315920) (lf 14965735436) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3219847) (lf 1098966279941685268) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 1098968479770247204) (lf 1106053)) (node (lf 12148056197) (lf 1080971125838446656) (lf 12148056197) (lf 12148056197)) (node (lf 99135754527527676485877828) (lf 9150395795362336374814) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 1004399483456716814) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3490125) (lf 6494019617145101828134) (lf 1006739467)) (node (lf 100617462112403) (lf 9150404794865009737744) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858267791) (lf 123158724870216) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 122607358115888) (lf 1941613) (lf 1941613))) (node (node (lf 936845489248256136) (lf 107215269134371) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 66524279136281) (lf 7822239225953552613400) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327135043605) (lf 8855301946572114755638) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 8707655911099364409352) (lf 16577896691) (lf 16577896691))) (node (node (lf 720660063086346376) (lf 12215148598) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581121) (lf 954863182198259740) (lf 1581121) (lf 1581121)) (node (lf 614427) (lf 9371900862525073948744) (lf 614427) (lf 614427)) (node (lf 2056427) (lf 1071953475719790604) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 855780696961564720) (lf 1409359877)) (node (lf 11879637129) (lf 1008922877850550356) (lf 11879637129) (lf 11879637129)) (node (lf 8560226109437932765320) (lf 9150449838557864919070) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 116010289201200) (lf 16443547813) (lf 16443547813))) (node (node (lf 43431850270731) (lf 3408225) (lf 9002866885365735079978) (lf 43431850270731)) (node (lf 64325255864371) (lf 8265069165716397735952) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412361) (lf 131956428636256) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438324303) (lf 1098994319501459506) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801155093) (lf 878288798956634136) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001528610987) (lf 8265096191712208519192) (lf 138001528610987) (lf 138001528610987)) (node (lf 581655) (lf 8855301948771138011194) (lf 581655) (lf 581655)) (node (lf 16443662517) (lf 1071934784021839884) (lf 16443662517) (lf 16443662517))) (node (node (lf 12550627475) (lf 15033720928) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 927847081589604380) (lf 1663171) (lf 1663171)) (node (lf 2056347) (lf 116007603634184) (lf 2056347) (lf 2056347)) (node (lf 14093884494345342271550) (lf 1071971067906097164) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 1098986071956291652) (lf 2617368583)) (node (lf 128654337392778) (lf 837748699420655632) (lf 128654337392778) (lf 128654337392778)) (node (lf 59928820162629) (lf 136351522422836) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 950352990869733412) (lf 1908841) (lf 1908841))) (node (node (lf 927820697673220230) (lf 3195245) (lf 8707746005082144538672) (lf 927820697673220230)) (node (lf 99517749035156) (lf 1116976278524887064) (lf 99517749035156) (lf 99517749035156)) (node (lf 114912858317001) (lf 7527136372163099492404) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946257) (lf 1062977069569114216) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230218758660702340) (lf 107214866432028) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362510365) (lf 1008893184392282140) (lf 4362510365) (lf 4362510365)) (node (lf 2023575) (lf 7600959383852160712768) (lf 2023575) (lf 2023575)) (node (lf 16712130803) (lf 129753110380556) (lf 16712130803) (lf 16712130803))) (node (node (lf 105014166282383) (lf 1144013269854748707) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377247941) (lf 1080976068271767580) (lf 125908377247941) (lf 125908377247941)) (node (lf 778319) (lf 14161281036) (lf 778319) (lf 778319)) (node (lf 2040033) (lf 7674638246268285353998) (lf 2040033) (lf 2040033)))) (node (node (node (lf 9740205143287027277830) (lf 3547567) (lf 8781415881189735350308) (lf 9740205143287027277830)) (node (lf 892941) (lf 105562780467216) (lf 892941) (lf 892941)) (node (lf 130306960629957) (lf 116560715481146) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145161) (lf 1044951123167608870) (lf 16175145161) (lf 16175145161))) (node (node (lf 10035389073414974177288) (lf 3424633) (lf 8781695118660283990078) (lf 10035389073414974177288)) (node (lf 93696104730988573316399126) (lf 113259898847256) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132505178546321) (lf 9150593965840568942644) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107185) (lf 720657313366704136) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546503) (lf 10603749406) (lf 10671546503) (lf 10671546503)) (node (lf 11732696719620923932726) (lf 819754091852234780) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 14564368537) (lf 8265096213702441074752) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466033208) (lf 801734195516096524) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 864779649745617040) (lf 1080971125435793466) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15503794375) (lf 1144050653250650140) (lf 15503794375) (lf 15503794375)) (node (lf 8302034753247350751392) (lf 116012436029452) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3285391) (lf 7010528441314304147476) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 1098969579281874982) (lf 1597573)) (node (lf 1368103) (lf 1144019866924638272) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 8264961087021922041886) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852597349) (lf 116009215361044) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 3490127) (lf 7010555475006696325162) (lf 11476885643)) (node (lf 133602810945683) (lf 7379562399781945344016) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405532717199) (lf 116561923440716) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177963) (lf 950373882396278832) (lf 16175177963) (lf 16175177963))) (node (node (lf 3422724115) (lf 810737552788455440) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 8264979098121896673304) (lf 66524816023577) (lf 66524816023577)) (node (lf 119311307415701) (lf 7822320307239519846454) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 7674701293364533772296) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972865490711134344) (lf 12483584058) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362543153) (lf 1144014369366392860) (lf 4362543153) (lf 4362543153)) (node (lf 1810643) (lf 8265069198701746569292) (lf 1810643) (lf 1810643)) (node (lf 16846315707) (lf 114354578456588) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 855781796473192498) (lf 4630683653)) (node (lf 15637815461) (lf 1144030866671910996) (lf 15637815461) (lf 15637815461)) (node (lf 1663051) (lf 9371900839435329765406) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 14966587448) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789794823) (lf 3514795) (lf 8707908131370195288106) (lf 43432789794823)) (node (lf 64324987412501) (lf 9371954874934276915216) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412305) (lf 139654083887216) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192058063) (lf 129756532932664) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 83418980840616371454885892) (lf 900827138058944536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372998078634) (lf 9371954879332323426328) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827033) (lf 8265042167208377647162) (lf 1827033) (lf 1827033)) (node (lf 136905641205973) (lf 936830091722391564) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164980977407000588) (lf 17046683683) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 42336097181701) (lf 1116998268757737500) (lf 42336097181701) (lf 42336097181701)) (node (lf 6510321741) (lf 950356287525617672) (lf 6510321741) (lf 6510321741)) (node (lf 17114783935) (lf 1099008059235991564) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 11208351879) (lf 3178809) (lf 1098992669026058320) (lf 11208351879)) (node (lf 352293) (lf 927820693310242832) (lf 352293) (lf 352293)) (node (lf 100344827939109294114947140) (lf 109963377180726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642313) (lf 950363985986175012) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187857) (lf 3457393) (lf 8781587024572645507120) (lf 1187857)) (node (lf 134152566636692) (lf 6715326495137909162008) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709085573321) (lf 8855301945472603127860) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856716849) (lf 1099008065611399276) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080579607) (lf 109964249595932) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 12080021532) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 9150485886046581620800) (lf 5973385289) (lf 5973385289)) (node (lf 17114783987) (lf 792723697592205324) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140627843104918) (lf 900827140072210486) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 1008919572671741980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827023) (lf 116009617113100) (lf 1827023) (lf 1827023)) (node (lf 1843393) (lf 8781587005880947834894) (lf 1843393) (lf 1843393)))) (node (node (node (lf 10268778631) (lf 3260741) (lf 8707655926492527198244) (lf 10268778631)) (node (lf 7583703057) (lf 116557896908816) (lf 7583703057) (lf 7583703057)) (node (lf 1062970472097464516) (lf 139650460008506) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449976939) (lf 1004399485335765034) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417992841) (lf 3539321) (lf 8781695128555888640080) (lf 88520417992841)) (node (lf 135802505322663) (lf 136349643374616) (lf 135802505322663) (lf 135802505322663)) (node (lf 8855446076609906966672) (lf 7084387493895012302902) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177961) (lf 87970057486344) (lf 16175177961) (lf 16175177961))) (node (node (lf 1253401) (lf 878301993499017246) (lf 1253401) (lf 1253401)) (node (lf 106115691372703) (lf 918833285130780700) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711885001) (lf 8855446067257749012544) (lf 16711885001) (lf 16711885001)) (node (lf 16712130793) (lf 936842186350477324) (lf 16712130793) (lf 16712130793))) (node (node (lf 8265006124671624741008) (lf 918839888039215168) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503777927) (lf 105563719991326) (lf 15503777927) (lf 15503777927)) (node (lf 106994141370981130044981282) (lf 129756532932620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 8781442893991406600212) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 855777398426681386) (lf 1597575)) (node (lf 12282290311) (lf 954873085252239432) (lf 12282290311) (lf 12282290311)) (node (lf 119311039013061) (lf 9150422816960100646942) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906709733) (lf 950356288330924052) (lf 15906709733) (lf 15906709733))) (node (node (lf 15944059559941) (lf 3424597) (lf 8707655929791062081578) (lf 15944059559941)) (node (lf 8929061901273753084066) (lf 8855301925681393827856) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092566125297806) (lf 116562057658446) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823949) (lf 1062972119417978928) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013756563) (lf 878304191582781456) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 7527136356769936703512) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406036) (lf 8265096208204882935862) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528305913909) (lf 8707800026287440527368) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1946378259) (lf 12886237248) (lf 1946378259) (lf 1946378259)) (node (lf 12953575585) (lf 927843783054671900) (lf 12953575585) (lf 12953575585)) (node (lf 1827027) (lf 8855392031758801862734) (lf 1827027) (lf 1827027)) (node (lf 2007277) (lf 1044939574134423564) (lf 2007277) (lf 2007277)))) (node (node (node (lf 11074183301) (lf 3260711) (lf 107762877497400) (lf 11074183301)) (node (lf 127555161342116) (lf 684626310076760080) (lf 127555161342116) (lf 127555161342116)) (node (lf 13893214411) (lf 102266661453876) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 122609506451536) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431691) (lf 3228003) (lf 936845484885475376) (lf 113809185431691)) (node (lf 64325255864341) (lf 819738698689249304) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 7379517383576880857140) (lf 44535388905489) (lf 44535388905489)) (node (lf 9372026984762366017742) (lf 1071979319612260414) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136283283) (lf 1144021517937393688) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227823600260169882) (lf 10603446300) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728711) (lf 9150503897146556252218) (lf 1728711) (lf 1728711)) (node (lf 16443547829) (lf 93469226123276) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551960982613777399830) (lf 864790088797028387) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 954873077803057180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241755165) (lf 950373879711924232) (lf 6241755165) (lf 6241755165)) (node (lf 2089201) (lf 87970460139534) (lf 2089201) (lf 2089201)))) (node (node (node (lf 7305658333200028598407) (lf 3244349) (lf 1099008062188847212) (lf 7305658333200028598407)) (node (lf 7315218445) (lf 1143993478645252112) (lf 7315218445) (lf 7315218445)) (node (lf 100344827939107644646129676) (lf 123157516910646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145191) (lf 1044951123033391140) (lf 16175145191) (lf 16175145191))) (node (node (lf 26939175854089) (lf 3195253) (lf 8781713125362212110384) (lf 26939175854089)) (node (lf 34638441930791) (lf 9150296712871999160344) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595473) (lf 7600959377255090946100) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129454063665) (lf 792708304429219848) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691241495) (lf 116561319460892) (lf 3691241495) (lf 3691241495)) (node (lf 35738356211743) (lf 13422362652) (lf 35738356211743) (lf 35738356211743)) (node (lf 8120967257) (lf 8265060184905422045248) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 1044925280483049484) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521357598865) (lf 1144014369366392867) (lf 88521357598865) (lf 88521357598865)) (node (lf 1630279) (lf 1080980466318344220) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 122607358050316) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1144050660901912768) (lf 936836693356052500) (lf 1144050660901912768) (lf 1144050660901912768)))) (node (node (node (lf 9731907717) (lf 3211591) (lf 9002812838871671652388) (lf 9731907717)) (node (lf 16174686353) (lf 139647641436176) (lf 16174686353) (lf 16174686353)) (node (lf 61028197523471) (lf 116561118134336) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 950367284923760682) (lf 15906726091) (lf 15906726091))) (node (node (lf 114909770817679) (lf 3416479) (lf 114909770817679) (lf 114909770817679)) (node (lf 1107986125593821334) (lf 7379508360984463310872) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942163) (lf 8264979114614571089974) (lf 942163) (lf 942163)) (node (lf 132507057660081) (lf 7674593206973476683784) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573011789929414664) (lf 954870333990141982) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551866527) (lf 1080962874132037660) (lf 140200551866527) (lf 140200551866527)) (node (lf 761939) (lf 9372026958916594040896) (lf 761939) (lf 761939)) (node (lf 1121531563521933528) (lf 1098971775351734284) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 352291) (lf 927847081589628992) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 116558836432926) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 134154579509260) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 8707800032884510294036) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 936838893184614436) (lf 155655)) (node (lf 1466531) (lf 1008911880586788928) (lf 1466531) (lf 1466531)) (node (lf 57730333745221) (lf 6862999530218191224862) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892515) (lf 950350790370050062) (lf 1892515) (lf 1892515))) (node (node (lf 13490069641) (lf 3457353) (lf 8707800041680603316260) (lf 13490069641)) (node (lf 92487031301390908245950482) (lf 7084369458605781860368) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644899552838074382) (lf 112163608428616) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 950357389721616432) (lf 16846250155) (lf 16846250155))) (node (node (lf 114910844690577) (lf 3473791) (lf 114910844690577) (lf 114910844690577)) (node (lf 66524279136309) (lf 7084369463003828371480) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728659) (lf 7600923349557583544374) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 7231916385199915925512) (lf 1990771) (lf 1990771))) (node (node (lf 88520954912905) (lf 12080144436) (lf 88520954912905) (lf 88520954912905)) (node (lf 1144019871287689374) (lf 900819985864507420) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1007699) (lf 8265096218100487585864) (lf 1007699) (lf 1007699)) (node (lf 13946306040905086091322) (lf 936845484885409804) (lf 13946306040905086091322) (lf 13946306040905086091322)))) (node (node (node (lf 1597587) (lf 3440925) (lf 1071950180540858410) (lf 1597587)) (node (lf 11879637157) (lf 954875284275494988) (lf 11879637157) (lf 11879637157)) (node (lf 128107668971721) (lf 7822284265248361283614) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676933) (lf 116009483894820) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000833945388945089052676) (lf 3391835) (lf 7674701312056231444522) (lf 81000833945388945089052676)) (node (lf 3825639475) (lf 8265060158517142978576) (lf 3825639475) (lf 3825639475)) (node (lf 53331750412365) (lf 131955623329876) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856929871) (lf 116010422566962) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 15944596496389) (lf 1080971122617221136) (lf 15944596496389) (lf 15944596496389)) (node (lf 105015911276715) (lf 9371810764144247308312) (lf 105015911276715) (lf 105015911276715)) (node (lf 729111) (lf 7600923351756606799930) (lf 729111) (lf 729111)) (node (lf 16712114419) (lf 792711602964119564) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671579283) (lf 13691805772) (lf 10671579283) (lf 10671579283)) (node (lf 581699) (lf 1144016568389681180) (lf 581699) (lf 581699)) (node (lf 1728667) (lf 9372026969911710318676) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529118) (lf 1062957271447273484) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1006706695) (lf 3277107) (lf 1062953976402378814) (lf 1006706695)) (node (lf 129205167022219) (lf 9663905808) (lf 129205167022219) (lf 129205167022219)) (node (lf 15772246155) (lf 116560312827956) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 130856044986478) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124955783) (lf 3260777) (lf 9002866888664269963312) (lf 113810124955783)) (node (lf 134702322573477) (lf 927825091356753944) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 9150422829054728552500) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144045712696983758) (lf 1062965524495695952) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 810731505810817156) (lf 100066497314844) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959857181) (lf 900806791724777500) (lf 3959857181) (lf 3959857181)) (node (lf 1826967) (lf 9371954898024021098554) (lf 1826967) (lf 1826967)) (node (lf 8523817079) (lf 107762877497356) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521357615247) (lf 918841538447507508) (lf 88521357615247) (lf 88521357615247)) (node (lf 112713432342661) (lf 927853678659469340) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810645) (lf 116008006303756) (lf 1810645) (lf 1810645)) (node (lf 17114734817) (lf 1071944681774759950) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 9739988966106397196292) (lf 3375425) (lf 7674611236765148987428) (lf 9739988966106397196292)) (node (lf 303117) (lf 98965710602256) (lf 303117) (lf 303117)) (node (lf 121510062301381) (lf 109963645616186) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 950352991003951142) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398541) (lf 3252619) (lf 936856480001851448) (lf 44533509398541)) (node (lf 93696104730989123407855638) (lf 105563317338136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556881) (lf 9150503893848021368884) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107241) (lf 720654014831771656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282175639) (lf 136352529055772) (lf 12282175639) (lf 12282175639)) (node (lf 69823216705567) (lf 16107044892) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272277) (lf 8265069192104676802624) (lf 15101272277) (lf 15101272277)) (node (lf 66528306077753) (lf 792724797103849484) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 123708011454623) (lf 918841538850160698) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302181895) (lf 1144037459110920220) (lf 5302181895) (lf 5302181895)) (node (lf 15101305041) (lf 122608297689100) (lf 15101305041) (lf 15101305041)) (node (lf 3227907) (lf 738671706507608084) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 792724804620124198) (lf 1138821)) (node (lf 15369412773) (lf 1116998271643877440) (lf 15369412773) (lf 15369412773)) (node (lf 99135164195684672269221896) (lf 6863008537417445982238) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 122605076414478) (lf 1990851) (lf 1990851))) (node (node (lf 10403045515) (lf 3359055) (lf 8707800042780114944038) (lf 10403045515)) (node (lf 133602945179827) (lf 7527109330774125920272) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405666967695) (lf 131954818023496) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722662989) (lf 1004407182319927344) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 936845490254913678) (lf 878285499884830736) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 35737953542169) (lf 8264961083723387158552) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762974726248130400632900) (lf 9150449851752004452406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 8781442887394336833544) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969714099905612644488) (lf 12214362166) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362592313) (lf 1008906378532012060) (lf 4362592313) (lf 4362592313)) (node (lf 1007643) (lf 8855446071655795523656) (lf 1007643) (lf 1007643)) (node (lf 2056379) (lf 1098975073886666764) (lf 2056379) (lf 2056379)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 936845490254381104) (lf 4630585349)) (node (lf 15637815463) (lf 1080980466318344227) (lf 15637815463) (lf 15637815463)) (node (lf 8560262138234951729288) (lf 9371810767442782191646) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 122607358967856) (lf 15369543845) (lf 15369543845))) (node (node (lf 17043571204103) (lf 3440993) (lf 7674728333653995716650) (lf 17043571204103)) (node (lf 3557187621) (lf 8855364976076177129488) (lf 3557187621) (lf 3557187621)) (node (lf 62127843434569) (lf 136354475212896) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438291535) (lf 122608297689144) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46731190509573) (lf 13087473688) (lf 46731190509573) (lf 46731190509573)) (node (lf 102816351084699) (lf 9150539907251877609496) (lf 102816351084699) (lf 102816351084699)) (node (lf 974871) (lf 9150449853951027707962) (lf 974871) (lf 974871)) (node (lf 134706483601589) (lf 87970862497804) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12550627467) (lf 15033983072) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 954868679756480540) (lf 1613893) (lf 1613893)) (node (lf 9224371956932425629850) (lf 122604673400840) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 1098992666072973324) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 1044949473497514064) (lf 9597689991)) (node (lf 1053944578863022218) (lf 864770297587531792) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388872717) (lf 139650057355316) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 950356289404665892) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 927828394321764490) (lf 3162479) (lf 8781532981377116962864) (lf 927828394321764490)) (node (lf 134152566751396) (lf 1143997876691763224) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709085573325) (lf 7600923348458071916596) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946225) (lf 1071984262045827155) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087049461892) (lf 105564055535644) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 532509) (lf 1080950779503951900) (lf 532509) (lf 532509)) (node (lf 9076798002143725928598) (lf 7822320312737077985344) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114800375) (lf 130852622024716) (lf 17114800375) (lf 17114800375))) (node (node (lf 87421577519247) (lf 1144021519816441908) (lf 87421577519247) (lf 87421577519247)) (node (lf 117111747289221) (lf 1117004865827602460) (lf 117111747289221) (lf 117111747289221)) (node (lf 1040479) (lf 14966587404) (lf 1040479) (lf 1040479)) (node (lf 2040001) (lf 8707655914397899292686) (lf 2040001) (lf 2040001)))) (node (node (node (lf 9740205143287027277828) (lf 3178821) (lf 792723698129174564) (lf 9740205143287027277828)) (node (lf 1450033) (lf 109960827043856) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 123157785346106) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712016073) (lf 1062965521677123622) (lf 16712016073) (lf 16712016073))) (node (node (lf 10035389090457605750796) (lf 3449251) (lf 8781713133058793504830) (lf 10035389090457605750796)) (node (lf 105015642841255) (lf 116558433779736) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855446076609906966728) (lf 9371954894725486215220) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194345) (lf 7674512142180183867400) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282224791) (lf 13087522846) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405495) (lf 837768490630152220) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272265) (lf 8855392024062220468288) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543862660726840) (lf 93462246801420) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1008894837821472912) (lf 1144021520219095098) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512007) (lf 98966650126366) (lf 13490512007) (lf 13490512007)) (node (lf 843877) (lf 122609505796108) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 6567833605142233874452) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 792727003643379754) (lf 1138823)) (node (lf 1324114369164140578) (lf 1144021520621748288) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 128106595147973) (lf 9371765731446508404766) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 122606285127700) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3539279) (lf 7231916403891613597738) (lf 13624500363)) (node (lf 102816619585683) (lf 7527136352371890192400) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532684431) (lf 123158993305676) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873101) (lf 1044951123838697520) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 82814444134824463330082835) (lf 878300893047848976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11511056563710617616408) (lf 9150422813661565763608) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 134704470204565) (lf 8855337975369133785142) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 7674728314962298044424) (lf 2007157) (lf 2007157))) (node (node (lf 972865490711117960) (lf 12482797626) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1441187619047669808) (lf 864793387331960860) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810635) (lf 8855365009061525962828) (lf 1810635) (lf 1810635)) (node (lf 16846250171) (lf 129749620293644) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 936846589766008882) (lf 10000343173)) (node (lf 15637717129) (lf 1080987068958376032) (lf 15637717129) (lf 15637717129)) (node (lf 5302231115) (lf 9371954882630858309662) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 122608298491966) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961376916589078724614) (lf 3539297) (lf 801737494453698608) (lf 9961376916589078724614)) (node (lf 3825639461) (lf 711652306021744664) (lf 3825639461) (lf 3825639461)) (node (lf 62127843434513) (lf 139654620758136) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735759) (lf 130856849883192) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 83418980840616371656237060) (lf 918841536568459288) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1126004372998078618) (lf 9150666008041444212760) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777863) (lf 8855337977568157040698) (lf 1777863) (lf 1777863)) (node (lf 136905641205941) (lf 1062930883167813644) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1302559) (lf 17046986878) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1144019866924613660) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321693) (lf 1004399483054063624) (lf 6510321693) (lf 6510321693)) (node (lf 17114718399) (lf 720657313769357326) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13355835527) (lf 3211577) (lf 1062977066146562152) (lf 13355835527)) (node (lf 2885984269) (lf 1008885487810871312) (lf 2885984269) (lf 2885984269)) (node (lf 100344237589254090412032012) (lf 112162400469046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282196226605860044900) (lf 1004407181514620964) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9346855575561) (lf 3482023) (lf 9002947953457562779696) (lf 9346855575561)) (node (lf 1499191) (lf 6862900447727854010392) (lf 1499191) (lf 1499191)) (node (lf 132505178595529) (lf 9150449850652492824628) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695761) (lf 639585914816921608) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677910023) (lf 112161125400604) (lf 1677910023) (lf 1677910023)) (node (lf 35738356244535) (lf 12214255644) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901717) (lf 9371846814931498893376) (lf 8120901717) (lf 8120901717)) (node (lf 16577880247) (lf 90163711868940) (lf 16577880247) (lf 16577880247))) (node (node (lf 8191210140627843104910) (lf 918841538581725238) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 1080977167783411740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2089183) (lf 116009885581324) (lf 2089183) (lf 2089183)) (node (lf 16712081633) (lf 738678309751390228) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 110511187370119) (lf 3293509) (lf 8781442902787499622436) (lf 110511187370119)) (node (lf 62126769446929) (lf 123154966773776) (lf 62126769446929) (lf 62126769446929)) (node (lf 1062970472298815684) (lf 109964048269376) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8255283307) (lf 950357389318963242) (lf 8255283307) (lf 8255283307))) (node (node (lf 97316511015049) (lf 3187075) (lf 8781713142954398154832) (lf 97316511015049)) (node (lf 855784546461073558) (lf 139648178307096) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8855446076609906933904) (lf 7379535399074901999670) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856721) (lf 936836692550746120) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31337759301641) (lf 878307491057238046) (lf 31337759301641) (lf 31337759301641)) (node (lf 140200686117023) (lf 927840484519739420) (lf 140200686117023) (lf 140200686117023)) (node (lf 14564270233) (lf 9150593972437638709312) (lf 14564270233) (lf 14564270233)) (node (lf 16712114409) (lf 1044928579017981964) (lf 16712114409) (lf 16712114409))) (node (node (lf 1008911880453030032) (lf 918841539252813888) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8486430125394151096454) (lf 109961766567966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 129757338238988) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 1098959680723943444) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 882798996190953514) (lf 1204363)) (node (lf 15503646887) (lf 1080973874818842696) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035269) (lf 9371783745845017919518) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 1004399483859370004) (lf 16443580645) (lf 16443580645))) (node (node (lf 1946296333) (lf 3473749) (lf 9002803834970951778346) (lf 1946296333)) (node (lf 8929043885775664726162) (lf 9150449830861283524624) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092566125265038) (lf 123159127523406) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177933) (lf 1071972721602969648) (lf 16175177933) (lf 16175177933))) (node (node (lf 7748434236364146507923) (lf 864780748316999696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341811) (lf 7600923333064909127704) (lf 4228341811) (lf 4228341811)) (node (lf 9002984002601856041108) (lf 9371900852629469298742) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724918087124272316468) (lf 8781587002582412951560) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1946378251) (lf 12885450816) (lf 1946378251) (lf 1946378251)) (node (lf 12953460897) (lf 954865381221548060) (lf 12953460897) (lf 12953460897)) (node (lf 2056415) (lf 9150539936938691559502) (lf 2056415) (lf 2056415)) (node (lf 2007261) (lf 1062953972912341004) (lf 2007261) (lf 2007261)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 114359947362360) (lf 13221666949)) (node (lf 1044931881714614408) (lf 83572547584016) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15772262603) (lf 105565196386356) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 127554087092307) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 3309923) (lf 1062946276330897456) (lf 87420906365063)) (node (lf 3557072917) (lf 837753097467166744) (lf 3557072917) (lf 3557072917)) (node (lf 62128917192781) (lf 9150404814656219037748) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374758) (lf 950373883738456132) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516071190661) (lf 107212987154460) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362559541) (lf 810734797835190300) (lf 4362559541) (lf 4362559541)) (node (lf 2023635) (lf 8265069188806141919290) (lf 2023635) (lf 2023635)) (node (lf 16443416757) (lf 96767761055756) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551960982613777399822) (lf 864790095440904244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 1008916274136809500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305045) (lf 936823495659749384) (lf 15101305045) (lf 15101305045)) (node (lf 2089185) (lf 882793497424855054) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1122313) (lf 3162431) (lf 1099009161700474990) (lf 1122313)) (node (lf 401445) (lf 86871082516496) (lf 401445) (lf 401445)) (node (lf 100344827939109294114897932) (lf 131953610063926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915977) (lf 1044957720103157796) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44531361898505) (lf 3228021) (lf 9003074054247129382960) (lf 44531361898505)) (node (lf 34638441930775) (lf 9371657641756916432920) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709085556937) (lf 8855337974269622157364) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 855758700151930888) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3691175943) (lf 123158389325852) (lf 3691175943) (lf 3691175943)) (node (lf 69823350956087) (lf 13690830876) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288921) (lf 8855355995265201438784) (lf 6510288921) (lf 6510288921)) (node (lf 9372063017957968363702) (lf 1062939679260966924) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 106113677910169) (lf 1144014369366499382) (lf 106113677910169) (lf 106113677910169)) (node (lf 5302198343) (lf 1117009263874179100) (lf 5302198343) (lf 5302198343)) (node (lf 12986944728738600517712) (lf 116010422517772) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 1044923084413141012) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10268778629) (lf 3342663) (lf 1062939679261130788) (lf 10268778629)) (node (lf 131954281685136) (lf 6715425569931664982032) (lf 131954281685136) (lf 131954281685136)) (node (lf 100949364644900102929465414) (lf 123158187999296) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 1004417077522071594) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844559503) (lf 3359103) (lf 114910844559503) (lf 114910844559503)) (node (lf 1107989974220062870) (lf 7527082313574408159256) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 679955) (lf 9150422830154240180278) (lf 679955) (lf 679955)) (node (lf 16175145169) (lf 6494019600652427411464) (lf 16175145169) (lf 16175145169))) (node (node (lf 10330573028832560988180) (lf 1080971123556745246) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140200551833759) (lf 1116991671687872540) (lf 140200551833759) (lf 140200551833759)) (node (lf 761931) (lf 9372062987713613070400) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 801737494051029004) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 954868679756480547) (lf 417827) (lf 417827)) (node (lf 57729796874311) (lf 123155906297886) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876131) (lf 134155384815628) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 8781587009179482718228) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155659) (lf 3162383) (lf 1044925284241702948) (lf 155659)) (node (lf 1351717) (lf 1008913531800387648) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 7084360459103108497438) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 1004396184921784334) (lf 1990891) (lf 1990891))) (node (node (lf 13490135177) (lf 3391821) (lf 8707908128071660404772) (lf 13490135177)) (node (lf 92487031319405306755432466) (lf 7527091316375616405520) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858300559) (lf 113263120072776) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 1004400585250062384) (lf 15772246187) (lf 15772246187))) (node (node (lf 792721505079378056) (lf 3506559) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 35737953558553) (lf 7379517368183718068248) (lf 35737953558553) (lf 35737953558553)) (node (lf 1744981) (lf 7822284278442500816950) (lf 1744981) (lf 1744981)) (node (lf 8255348851) (lf 7674638242969750470664) (lf 8255348851) (lf 8255348851))) (node (node (lf 119307817394325) (lf 13087703092) (lf 119307817394325) (lf 119307817394325)) (node (lf 1144019871287656606) (lf 918834384642424860) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 679963) (lf 8855392028460266979400) (lf 679963) (lf 679963)) (node (lf 2089211) (lf 1044931877552914444) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 1098971778305130538) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 1080976073842098252) (lf 11208532105) (lf 11208532105)) (node (lf 8560262142083443769540) (lf 8265006123018195828766) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 122606553661476) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3318163) (lf 8560145027595900534826) (lf 1171471)) (node (lf 31339638579237) (lf 8855355968876922372112) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434573) (lf 136353669906516) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856897103) (lf 1044951123972915250) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 29139004497941) (lf 1144021517400522768) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911276699) (lf 8265042148516679974936) (lf 105015911276699) (lf 105015911276699)) (node (lf 778263) (lf 7822284280641524072506) (lf 778263) (lf 778263)) (node (lf 136905641320629) (lf 78069083783180) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671579275) (lf 13826023502) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 900825483422728220) (lf 1614019) (lf 1614019)) (node (lf 2056395) (lf 9372062998708729348180) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 1044949469739221004) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617319431) (lf 3309875) (lf 936856485370658884) (lf 2617319431)) (node (lf 102266058326154) (lf 810727101253779472) (lf 102266058326154) (lf 102266058326154)) (node (lf 8634004080183119200394) (lf 123157382692916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 130856850292846) (lf 15503777959) (lf 15503777959))) (node (node (lf 711647915559436422) (lf 3309929) (lf 7674728336952530599984) (lf 711647915559436422)) (node (lf 134702322573461) (lf 954846689523630104) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843385361) (lf 9371783757939645825076) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 1062972121565462608) (lf 1974385) (lf 1974385))) (node (node (lf 954846693886673028) (lf 107214597963804) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 483357) (lf 918821190502694940) (lf 483357) (lf 483357)) (node (lf 2023623) (lf 9372062984415078187066) (lf 2023623) (lf 2023623)) (node (lf 8121147447) (lf 114359947362316) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014166282395) (lf 1080971125033140276) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377215173) (lf 954875276826345500) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810637) (lf 116008409006092) (lf 1810637) (lf 1810637)) (node (lf 17114734785) (lf 1098966279539032078) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 9740205138888510980100) (lf 3440961) (lf 8560054952304818077732) (lf 9740205138888510980100)) (node (lf 892965) (lf 100065222246416) (lf 892965) (lf 892965)) (node (lf 130306155323589) (lf 112162668904506) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803273) (lf 950356289538883622) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44533509398537) (lf 3375481) (lf 1062963868517138488) (lf 44533509398537)) (node (lf 93696104703966975552176150) (lf 109961363914776) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132505178579089) (lf 8855392017465150701620) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194349) (lf 6493893499862860808200) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546515) (lf 139651063988252) (lf 10671546515) (lf 10671546515)) (node (lf 69823216672799) (lf 16643981340) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564368585) (lf 8855365002464456196160) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466164312) (lf 936839987327189004) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 106113677861009) (lf 954870335869190202) (lf 106113677861009) (lf 106113677861009)) (node (lf 98531217785703672605851654) (lf 1117024657037197340) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101272225) (lf 116011630624780) (lf 15101272225) (lf 15101272225)) (node (lf 3252619) (lf 9002749779680795328532) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3391763) (lf 91270202982438) (lf 1204357)) (node (lf 15369281669) (lf 1116999922857476160) (lf 15369281669) (lf 15369281669)) (node (lf 99135754527527676485877768) (lf 7084369466302363254814) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8929278100447367282850) (lf 1004407180038225934) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3440975) (lf 6567833617236861780010) (lf 11476787339)) (node (lf 102816485367955) (lf 8264979093723850162192) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532717255) (lf 139651399532616) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194637) (lf 950367285326413872) (lf 7584194637) (lf 7584194637))) (node (node (lf 7674638256168252850312) (lf 107212047613968) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 66524816023605) (lf 9150404799263056248856) (lf 66524816023605) (lf 66524816023605)) (node (lf 102762089264516544363790356) (lf 9371810780636921724982) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 7674647250169005228040) (lf 16577880243) (lf 16577880243))) (node (node (lf 972865490711134356) (lf 13087719478) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362592305) (lf 1080963973643681820) (lf 4362592305) (lf 4362592305)) (node (lf 104576584825608356753915930) (lf 9150666034429723279432) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816755) (lf 936846584397053964) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 1062946279820984368) (lf 1409392645)) (node (lf 15637733513) (lf 1080980466318344259) (lf 15637733513) (lf 15637733513)) (node (lf 8560262142083443769480) (lf 9371846796239801221150) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892455) (lf 97867272970290) (lf 1892455) (lf 1892455))) (node (node (lf 43432789811215) (lf 3473761) (lf 8560226092389193351210) (lf 43432789811215)) (node (lf 3557187605) (lf 8855446040869469945872) (lf 3557187605) (lf 3557187605)) (node (lf 44535523123217) (lf 139653010145376) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503584176538450182222) (lf 116011630624824) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 46732801187861) (lf 878304192119652376) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260109995) (lf 9371900836136794882072) (lf 138001260109995) (lf 138001260109995)) (node (lf 103367511432038938879508502) (lf 9371810782835944980538) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712114389) (lf 765693303332175884) (lf 16712114389) (lf 16712114389))) (node (node (lf 837756402512576650) (lf 16107724912) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 46734412161093) (lf 1008911876090232860) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810525) (lf 116009215262728) (lf 1810525) (lf 1810525)) (node (lf 17114816751) (lf 1062977062656868364) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 1062963872007028816) (lf 13355786375)) (node (lf 1053944578863022218) (lf 900799095143366672) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928820162573) (lf 102266795671606) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500755017) (lf 1004399484933111844) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 927828394321764486) (lf 3285391) (lf 8560226095687728234544) (lf 927828394321764486)) (node (lf 134152566751380) (lf 86871619387416) (lf 134152566751380) (lf 134152566751380)) (node (lf 132505178595533) (lf 7822284277342989189172) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 1099005866588143720) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087250813060) (lf 107215269134364) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 434205) (lf 1116979577059786780) (lf 434205) (lf 434205)) (node (lf 1777753) (lf 8265042170506912530496) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 134151156957196) (lf 16712130791) (lf 16712130791))) (node (node (lf 105014032031887) (lf 864791194952532022) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907840311429) (lf 1144026463994478620) (lf 125907840311429) (lf 125907840311429)) (node (lf 778271) (lf 116009482878988) (lf 778271) (lf 778271)) (node (lf 1974497) (lf 936826793187803150) (lf 1974497) (lf 1974497)))) (node (node (node (lf 84122371432583) (lf 3195205) (lf 7674638258362913259556) (lf 84122371432583)) (node (lf 4362477585) (lf 112159850332176) (lf 4362477585) (lf 4362477585)) (node (lf 990906280989769924) (lf 131953878499386) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9150666052579048063176) (lf 1098994318696153126) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10035389090457605750792) (lf 3473785) (lf 8707800059272789360708) (lf 10035389090457605750792)) (node (lf 100617327796375) (lf 123155503644696) (lf 100617327796375) (lf 100617327796375)) (node (lf 8265082710607389065360) (lf 9150666023434607001652) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194321) (lf 765699906710355976) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282159239) (lf 878300893987373086) (lf 12282159239) (lf 12282159239)) (node (lf 106115691405471) (lf 864790088797028380) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711950553) (lf 9150539929242110165056) (lf 16711950553) (lf 16711950553)) (node (lf 13872496542763149099064) (lf 855777391849848844) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1008911880453079192) (lf 900825489529700416) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15503843527) (lf 100066161770526) (lf 15503843527) (lf 15503843527)) (node (lf 942183) (lf 127557509644300) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 792714902036152340) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 801734202898137130) (lf 1204359)) (node (lf 1324114368157466630) (lf 918844288233209928) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 110514274869385) (lf 7084387480700872769566) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 950349691261059092) (lf 7315693637) (lf 7315693637))) (node (node (lf 909820593553129611) (lf 3375445) (lf 7674638261661448142890) (lf 909820593553129611)) (node (lf 133603213631667) (lf 7600923328666862616592) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297862) (lf 131955086458956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726093) (lf 1062946276331118640) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403094675) (lf 878301992559493136) (lf 10403094675) (lf 10403094675)) (node (lf 11511308769138242404404) (lf 9371783742546483036184) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9003002018649834406084) (lf 9371846809433940754486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306159701) (lf 8707745983091911983112) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269787) (lf 13087752250) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 900822184887795740) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056413) (lf 8855446073854818779212) (lf 2056413) (lf 2056413)) (node (lf 2056437) (lf 882809985133166604) (lf 2056437) (lf 2056437)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 1062947379332612146) (lf 11074084997)) (node (lf 15637815433) (lf 1144037463741677664) (lf 15637815433) (lf 15637815433)) (node (lf 7181279307) (lf 9372062969021915398174) (lf 7181279307) (lf 7181279307)) (node (lf 16040927463) (lf 116011631378500) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961593097067773902854) (lf 3162467) (lf 8707664940288851722288) (lf 9961593097067773902854)) (node (lf 3825639445) (lf 10200776728) (lf 3825639445) (lf 3825639445)) (node (lf 53331750395977) (lf 6863008549512073887796) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485263) (lf 134154579509304) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516071190675) (lf 954870333587488792) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004372998013082) (lf 9372026936926361485336) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023641) (lf 9371846811632964010042) (lf 2023641) (lf 2023641)) (node (lf 136905641074869) (lf 90170691190796) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 34636696838159) (lf 17046683715) (lf 34636696838159) (lf 34636696838159)) (node (lf 55531042086981) (lf 918844280247222300) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820749) (lf 116007603994632) (lf 6241820749) (lf 6241820749)) (node (lf 9408965512754617893054) (lf 747685508603494414) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208417415) (lf 3277113) (lf 1071984265401319528) (lf 11208417415)) (node (lf 352269) (lf 1080943082922541072) (lf 352269) (lf 352269)) (node (lf 100344827885064449117683724) (lf 113261912113206) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960349040712) (lf 950373881590972452) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 26939175854093) (lf 3506545) (lf 8707908134668730171440) (lf 26939175854093)) (node (lf 34638441930803) (lf 7084261376612771282968) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858284177) (lf 9371810779537410097204) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722695729) (lf 87970057125896) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691192343) (lf 112163272884252) (lf 3691192343) (lf 3691192343)) (node (lf 35738356244511) (lf 12482723868) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973385241) (lf 7600977398250670227520) (lf 5973385241) (lf 5973385241)) (node (lf 17114783975) (lf 855774093314916364) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140627843072142) (lf 954870335600754742) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 1117005965339246620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826975) (lf 122606955347980) (lf 1826975) (lf 1826975)) (node (lf 16712081601) (lf 765699907515662356) (lf 16712081601) (lf 16712081601)))) (node (node (node (lf 13490004103) (lf 3342661) (lf 9002803831672416895012) (lf 13490004103)) (node (lf 12953460881) (lf 131951059927056) (lf 12953460881) (lf 12953460881)) (node (lf 61028331806735) (lf 112163071557696) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 116009885696042) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 3219847) (lf 8781713156148537688168) (lf 114908697059465)) (node (lf 1107989974220161190) (lf 6715425574329711493144) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8855446076609772716176) (lf 7527109351664846848054) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177937) (lf 1062937482117349384) (lf 16175177937) (lf 16175177937))) (node (node (lf 31337759285257) (lf 900827138461597726) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911309471) (lf 954862082686615580) (lf 105015911309471) (lf 105015911309471)) (node (lf 16711884953) (lf 9371954901322555981888) (lf 16711884953) (lf 16711884953)) (node (lf 16712114393) (lf 1062942977795899404) (lf 16712114393) (lf 16712114393))) (node (node (lf 303139) (lf 927847081589604387) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 112160789856286) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 130856044576780) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 7674728321559367811092) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3490073) (lf 936842191719497770) (lf 1335435)) (node (lf 15503515783) (lf 1144024267454660680) (lf 15503515783) (lf 15503515783)) (node (lf 114912455598217) (lf 7379562407478526738462) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 1044951121959649300) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143965709) (lf 3359063) (lf 855777391849963562) (lf 42333143965709)) (node (lf 8929061900174174208146) (lf 7527172381168909221904) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8781650092016033906830) (lf 131955220676686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 1071979318672736304) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 878307490117713936) (lf 1220629) (lf 1220629)) (node (lf 4228341803) (lf 7822284261949826400280) (lf 4228341803) (lf 4228341803)) (node (lf 9003002017000365523092) (lf 9371954895824997842998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724918087124272185396) (lf 9002947931467330224136) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 3959660571) (lf 13087801408) (lf 3959660571) (lf 3959660571)) (node (lf 106115624206496) (lf 1008908577555300380) (lf 106115624206496) (lf 106115624206496)) (node (lf 1826971) (lf 8855446074954330406990) (lf 1826971) (lf 1826971)) (node (lf 1941725) (lf 1071961172301299724) (lf 1941725) (lf 1941725)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 127554087092280) (lf 13221798021)) (node (lf 127554490237064) (lf 7526956208386795044880) (lf 127554490237064) (lf 127554490237064)) (node (lf 13758980235) (lf 109963242962996) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 127557510103144) (lf 16577847527) (lf 16577847527))) (node (node (lf 113809185431687) (lf 3342691) (lf 8560145030894435418160) (lf 113809185431687)) (node (lf 7852171301) (lf 864774695634042904) (lf 7852171301) (lf 7852171301)) (node (lf 53331750395921) (lf 7084387492795500675124) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080995317913796814) (lf 1044951125180874820) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 117108257235077) (lf 1335324) (lf 117108257235077) (lf 117108257235077)) (node (lf 532539) (lf 819741997224149020) (lf 532539) (lf 532539)) (node (lf 1728663) (lf 8855364999165921312826) (lf 1728663) (lf 1728663)) (node (lf 134705544077493) (lf 97867272699916) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960982613777367054) (lf 864790088998453300) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 1080973869248479260) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305037) (lf 1004417075240370184) (lf 15101305037) (lf 15101305037)) (node (lf 2089153) (lf 936836692953399310) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13745036271623) (lf 3211583) (lf 6494019616045590200356) (lf 13745036271623)) (node (lf 401421) (lf 6715326490739862650896) (lf 401421) (lf 401421)) (node (lf 114912724082885) (lf 136351656640566) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016103) (lf 1062965521542905892) (lf 16712016103) (lf 16712016103))) (node (node (lf 44533509398543) (lf 3277173) (lf 855781789896474674) (lf 44533509398543)) (node (lf 31339772698647) (lf 98966247473176) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579145) (lf 9150485879449511854132) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 882780298318807048) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893331) (lf 131952334995484) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956063) (lf 13825064988) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120901705) (lf 9150503900445091135552) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 1071946878649925644) (lf 2039929) (lf 2039929))) (node (node (lf 123705863954585) (lf 1144021519950659638) (lf 123705863954585) (lf 123705863954585)) (node (lf 6912811079) (lf 1144030862041055260) (lf 6912811079) (lf 6912811079)) (node (lf 1585320401457348696) (lf 5570494476) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 1062937482922655764) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13490004101) (lf 3375433) (lf 1098968476816965668) (lf 13490004101)) (node (lf 1466419) (lf 7084360451406527102992) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 131954281152576) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 1044951123436044330) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773257) (lf 3383707) (lf 97317584773257) (lf 97317584773257)) (node (lf 9076653868811560468630) (lf 9150395792063801491480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745107) (lf 9371783759039157452854) (lf 1745107) (lf 1745107)) (node (lf 16175145137) (lf 7010528434717234380808) (lf 16175145137) (lf 16175145137))) (node (node (lf 84628054252196339615170568) (lf 1144021518340046878) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 864796144299327646) (lf 1144013269854748700) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1007709) (lf 8265060189303468556360) (lf 1007709) (lf 1007709)) (node (lf 8523833459) (lf 96760781733900) (lf 8523833459) (lf 8523833459))) (node (node (lf 1351843) (lf 954868685058244672) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 131951999451166) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 116009215311886) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 765702107344224292) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 1062939682751217700) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 1080969474624847936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874249) (lf 7527082316872943042590) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 950356287928270862) (lf 1925315) (lf 1925315))) (node (node (lf 7379382255801213173892) (lf 3457357) (lf 8781713118765142343716) (lf 7379382255801213173892)) (node (lf 102816619602099) (lf 8264961079325340647440) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967751) (lf 116561655005256) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 116010288349232) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936836693155233928) (lf 3539327) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524816023607) (lf 7527091320773662916632) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327403610181) (lf 8265006136212335362102) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679219) (lf 8560081958509419560968) (lf 7852679219) (lf 7852679219))) (node (node (lf 119307280490633) (lf 12214255651) (lf 119307280490633) (lf 119307280490633)) (node (lf 1144019321196298398) (lf 927841584031383580) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1007691) (lf 9150539933640156676168) (lf 1007691) (lf 1007691)) (node (lf 2056435) (lf 1062946276330831884) (lf 2056435) (lf 2056435)))) (node (node (node (lf 872488965) (lf 3408159) (lf 96767761121328) (lf 872488965)) (node (lf 15637733541) (lf 1144026468625399884) (lf 15637733541) (lf 15637733541)) (node (lf 7969930299079227113608) (lf 8855301933377975222302) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 122606956314666) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204107) (lf 3375457) (lf 8707718980185845383210) (lf 17043571204107)) (node (lf 31339638579221) (lf 9150503874056812068880) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523155985) (lf 139652204838996) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826572574799) (lf 1062965522482430002) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46731190542357) (lf 107212584484888) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 9371846792941266337816) (lf 105015911211163) (lf 105015911211163)) (node (lf 974919) (lf 8265006138411358617658) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 936826793187459084) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550660251) (lf 14228676692) (lf 12550660251) (lf 12550660251)) (node (lf 1630403) (lf 918839882200645660) (lf 1630403) (lf 1630403)) (node (lf 1663131) (lf 9372063014101892137072) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 1062963868517138444) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764803079) (lf 3326259) (lf 1062957274937262148) (lf 4764803079)) (node (lf 128655344099490) (lf 819734300642738192) (lf 128655344099490) (lf 128655344099490)) (node (lf 1679437) (lf 131953475846196) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 134154579869812) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600770206283894702214) (lf 3342697) (lf 8560172052492199690288) (lf 7600770206283894702214)) (node (lf 134702322458773) (lf 1080947480969052184) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192721) (lf 7379562419573154644020) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946281) (lf 1071972723750453328) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087250813074) (lf 102265520603164) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 532533) (lf 954849988058529820) (lf 532533) (lf 532533)) (node (lf 1630359) (lf 7527172407557188288576) (lf 1630359) (lf 1630359)) (node (lf 8523800631) (lf 127554087092236) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521357582479) (lf 1116991671687872547) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111478853765) (lf 1008918473160097820) (lf 117111478853765) (lf 117111478853765)) (node (lf 794719) (lf 122605478772748) (lf 794719) (lf 794719)) (node (lf 2040049) (lf 792711603501269006) (lf 2040049) (lf 2040049)))) (node (node (node (lf 9740205143286557491204) (lf 3506497) (lf 8707628904894762926116) (lf 9740205143286557491204)) (node (lf 7315169293) (lf 102264245534736) (lf 7315169293) (lf 7315169293)) (node (lf 130306960662733) (lf 113262180548666) (lf 130306960662733) (lf 130306960662733)) (node (lf 16712081641) (lf 1004399485067329574) (lf 16712081641) (lf 16712081641))) (node (node (lf 10035244958226898321416) (lf 3408249) (lf 8707908142365311565886) (lf 10035244958226898321416)) (node (lf 93696104730989123407757334) (lf 112160387203096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085524113) (lf 9371900851529957670964) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107217) (lf 7674485120582419595272) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282159251) (lf 10603487262) (lf 12282159251) (lf 12282159251)) (node (lf 11732417495893935570974) (lf 17046683676) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 16711885013) (lf 9371873836529263165504) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164280) (lf 792726996127137804) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 123705863905425) (lf 1008913531397734458) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893181639) (lf 1144046255204073500) (lf 13893181639) (lf 13893181639)) (node (lf 15101206689) (lf 122608700391436) (lf 15101206689) (lf 15101206689)) (node (lf 3260675) (lf 6494019607249497178132) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1062940782262845478) (lf 1335429)) (node (lf 1026919682161262724) (lf 1144019866924613667) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135754527527676485861384) (lf 7822239229252087496734) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315726437) (lf 1062965520066510862) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3457359) (lf 792726996664057898) (lf 13624270987)) (node (lf 133603213615283) (lf 9150422809263519252496) (lf 133603213615283) (lf 133603213615283)) (node (lf 113813078204559) (lf 113263388508236) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429734148749317144652) (lf 1004410480854859824) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 936845490254913672) (lf 13087408144) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 66524279119897) (lf 9371765728147973521432) (lf 66524279119897) (lf 66524279119897)) (node (lf 102762974726248130400632852) (lf 7600959378354602573878) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 936823494652919816) (lf 16846315699) (lf 16846315699))) (node (node (lf 972861642219094152) (lf 12482723875) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356228145) (lf 1116992771199516700) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827037) (lf 9372026963314640552008) (lf 1827037) (lf 1827037)) (node (lf 17114816699) (lf 104457765847052) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 97867272749106) (lf 4630618117)) (node (lf 11879620745) (lf 1080980471888609364) (lf 11879620745) (lf 11879620745)) (node (lf 8560262142083443753096) (lf 9150539910550412492830) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274567) (lf 14161281080) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789794827) (lf 3490145) (lf 8707800044979138199594) (lf 43432789794827)) (node (lf 7852171315) (lf 9150593946049359642640) (lf 7852171315) (lf 7852171315)) (node (lf 62128917192783) (lf 136355548954736) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 127557509644344) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 83417800140907063963435012) (lf 878307490654584856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855786745484361882) (lf 9150593950447406153752) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777875) (lf 7600959380553625829434) (lf 1777875) (lf 1777875)) (node (lf 16712114357) (lf 792714901499052044) (lf 16712114357) (lf 16712114357))) (node (node (lf 1946329101) (lf 16644595832) (lf 1946329101) (lf 1946329101)) (node (lf 55530505183301) (lf 1080969471201902620) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321749) (lf 950352988990685192) (lf 6510321749) (lf 6510321749)) (node (lf 17114783983) (lf 1071986461069115404) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 10134610055) (lf 3522871) (lf 1071971071261786192) (lf 10134610055)) (node (lf 401451) (lf 918813493921284112) (lf 401451) (lf 401451)) (node (lf 59928551661581) (lf 105565330604086) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642341) (lf 122606552809508) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 927828394254614662) (lf 3375473) (lf 8707800048277673082928) (lf 927828394254614662)) (node (lf 1098977826827436180) (lf 6641539518842936737816) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912858316945) (lf 8265006135112823734324) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856913457) (lf 1071986467847127148) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 109962102112284) (lf 1237015) (lf 1237015)) (node (lf 1423172670513905692) (lf 1144001175226662940) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 6510288981) (lf 8855337980866691924032) (lf 6510288981) (lf 6510288981)) (node (lf 16712130743) (lf 765702099425329164) (lf 16712130743) (lf 16712130743))) (node (node (lf 8191075032088930599054) (lf 878307492667850806) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172896167502018) (lf 954876376337989660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843423) (lf 122606552645644) (lf 1843423) (lf 1843423)) (node (lf 1974465) (lf 8560226076996030562318) (lf 1974465) (lf 1974465)))) (node (node (node (lf 9731907719) (lf 3227973) (lf 8560081973902582349860) (lf 9731907719)) (node (lf 7583834161) (lf 113259361976336) (lf 7583834161) (lf 7583834161)) (node (lf 1062970472298815690) (lf 136351925076026) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1925227) (lf 950356289807319082) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605734408) (lf 3506553) (lf 8707908152260916215888) (lf 10035389090457605734408)) (node (lf 105015642742935) (lf 131951596797976) (lf 105015642742935) (lf 105015642742935)) (node (lf 8855378520966094717072) (lf 9372062981116543303732) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194289) (lf 792721504474628104) (lf 16175194289) (lf 16175194289))) (node (node (lf 6715326495144419672198) (lf 819744752982736926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200686117051) (lf 900818886352863260) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101272217) (lf 9371900858127027437632) (lf 15101272217) (lf 15101272217)) (node (lf 16712130805) (lf 882798990016725004) (lf 16712130805) (lf 16712130805))) (node (node (lf 1008911880453079184) (lf 900827140743299136) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893165191) (lf 102265185058846) (lf 13893165191) (lf 13893165191)) (node (lf 843811) (lf 127558314950668) (lf 843811) (lf 843811)) (node (lf 3326211) (lf 8707655917696434176020) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 93469226237994) (lf 1335431)) (node (lf 10847144912192639614982) (lf 927851487487967304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035271) (lf 8264979101420431556638) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 950352989795991572) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932939) (lf 3391829) (lf 8560081977201117233194) (lf 42333143932939)) (node (lf 6863008549520194945170) (lf 8265006115321614434320) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191291231262545068174) (lf 139651667968076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177957) (lf 1062965522348212272) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013707411) (lf 837759150552727568) (lf 12013707411) (lf 12013707411)) (node (lf 11511308769138242387992) (lf 7379562404179991855128) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 8117540287063797563540) (lf 7822347328837284118582) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306045013) (lf 8560226073697495678984) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2080612379) (lf 12885426211) (lf 2080612379) (lf 2080612379)) (node (lf 12953575601) (lf 918836583665713180) (lf 12953575601) (lf 12953575601)) (node (lf 1810587) (lf 9150593979034708475980) (lf 1810587) (lf 1810587)) (node (lf 2056429) (lf 936853181466918924) (lf 2056429) (lf 2056429)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 104464342564920) (lf 13221568645)) (node (lf 96768164659336) (lf 1144046259834699888) (lf 96768164659336) (lf 96768164659336)) (node (lf 5167996939) (lf 100067638165556) (lf 5167996939) (lf 5167996939)) (node (lf 16577798375) (lf 116012436684880) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 3195235) (lf 855780690384846896) (lf 87420906365067)) (node (lf 7852204085) (lf 810731499300290584) (lf 7852204085) (lf 7852204085)) (node (lf 62127843418185) (lf 7084369478396991160372) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452495) (lf 1062972120357503038) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108257235091) (lf 1080971123154092056) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126002723126591642) (lf 9372062965723380514840) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777815) (lf 8265060181606887161914) (lf 1777815) (lf 1777815)) (node (lf 16443547861) (lf 91270202834956) (lf 16443547861) (lf 16443547861))) (node (node (lf 10551960965571011592206) (lf 17047249022) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412128261) (lf 927851479636181020) (lf 46734412128261) (lf 46734412128261)) (node (lf 6241820701) (lf 936823494854443016) (lf 6241820701) (lf 6241820701)) (node (lf 2089209) (lf 792721504877281294) (lf 2089209) (lf 2089209)))) (node (node (node (lf 13356032135) (lf 3195197) (lf 1099005863165591656) (lf 13356032135)) (node (lf 892971) (lf 1116971880478375952) (lf 892971) (lf 892971)) (node (lf 100344827939109294114947084) (lf 116560447045686) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282196222757368004680) (lf 1004417077119418404) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 44531361898509) (lf 3178869) (lf 8781695110963702595632) (lf 44531361898509)) (node (lf 31339772796967) (lf 7822131139562495524888) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573265) (lf 7527172400960118521908) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722499121) (lf 765686706262343688) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3691175955) (lf 116559171977244) (lf 3691175955) (lf 3691175955)) (node (lf 69823350956091) (lf 12885426204) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288969) (lf 7822338327135587500096) (lf 6510288969) (lf 6510288969)) (node (lf 17114783927) (lf 936838887815544844) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140077751713934) (lf 1080971125167358006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 1008922871206674460) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 116010288283660) (lf 1843297) (lf 1843297)) (node (lf 16711950529) (lf 87970862792724) (lf 16711950529) (lf 16711950529)))) (node (node (node (lf 84122371432581) (lf 3162439) (lf 801730897383931940) (lf 84122371432581)) (node (lf 16174817457) (lf 136349106503696) (lf 16174817457) (lf 16174817457)) (node (lf 43435743043599) (lf 113262583201856) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 1004407181917274154) (lf 16846266603) (lf 16846266603))) (node (node (lf 97317584773263) (lf 3244411) (lf 97317584773263) (lf 97317584773263)) (node (lf 1107989974220161174) (lf 7084360455804573614104) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 696403) (lf 7822257256844736544822) (lf 696403) (lf 696403)) (node (lf 16175177905) (lf 1098966279136378888) (lf 16175177905) (lf 16175177905))) (node (node (lf 10330428896601853558792) (lf 918841536971112478) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140200551866551) (lf 1008905279020367900) (lf 140200551866551) (lf 140200551866551)) (node (lf 9150593986187708924056) (lf 9150666030031676768320) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712016089) (lf 1071950177184858124) (lf 16712016089) (lf 16712016089))) (node (node (lf 319523) (lf 927847087293972544) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 113260301500446) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 130856849883148) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 8560226080294565445652) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597579) (lf 3375389) (lf 1044928582776586282) (lf 1597579)) (node (lf 127005875298439) (lf 1144024269602144328) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906181) (lf 7527136360068471586846) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 1062965520469164052) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167521805) (lf 3424599) (lf 936842186350592042) (lf 5167521805)) (node (lf 8929061901273685835922) (lf 8265042144118633463824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1712209) (lf 139651802185806) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152652) (lf 1098994319367241776) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 15944596496403) (lf 900827137522073616) (lf 15944596496403) (lf 15944596496403)) (node (lf 3959840811) (lf 8855301930079440338968) (lf 3959840811) (lf 3959840811)) (node (lf 729159) (lf 7379562422871689527354) (lf 729159) (lf 729159)) (node (lf 13724904574675183108148) (lf 87970459795468) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2080595987) (lf 13423108168) (lf 2080595987) (lf 2080595987)) (node (lf 1597507) (lf 1080966172666970140) (lf 1597507) (lf 1597507)) (node (lf 1728715) (lf 9150593983432754987092) (lf 1728715) (lf 1728715)) (node (lf 137455329968348) (lf 1098982770468175884) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 882795696851320965) (lf 3162419) (lf 129753110380600) (lf 882795696851320965)) (node (lf 127555161342088) (lf 8264825971336519286800) (lf 127555161342088) (lf 127555161342088)) (node (lf 15772278987) (lf 112162266251316) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 129756533358700) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124972175) (lf 3178857) (lf 8707718983484380266544) (lf 113810124972175)) (node (lf 7852171285) (lf 900803493189877784) (lf 7852171285) (lf 7852171285)) (node (lf 62127843418129) (lf 7379535397975390371892) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144046262788374734) (lf 1062965523690389572) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 117110136316053) (lf 1597468) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362559517) (lf 837756396002066460) (lf 4362559517) (lf 4362559517)) (node (lf 1827015) (lf 8855446063959214129210) (lf 1827015) (lf 1827015)) (node (lf 9150688575524852891828) (lf 10737877004) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 86441664369572064459407374) (lf 878307492533633076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 1117002666804314140) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843421) (lf 1044951121154342920) (lf 1843421) (lf 1843421)) (node (lf 17114800369) (lf 1044923084010487822) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 13745036271621) (lf 3244351) (lf 765702100364902436) (lf 13745036271621)) (node (lf 892977) (lf 8264852992934283558928) (lf 892977) (lf 892977)) (node (lf 130306155323595) (lf 139650191573046) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257865) (lf 1062972118612672548) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175837705) (lf 3309941) (lf 1098976173398360114) (lf 26939175837705)) (node (lf 65424767508519) (lf 100065759117336) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912724066449) (lf 9371846808334429126708) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577312605488242360368) (lf 936823494652559368) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671562903) (lf 131954482479132) (lf 10671562903) (lf 10671562903)) (node (lf 34638576148511) (lf 14227767324) (lf 34638576148511) (lf 34638576148511)) (node (lf 5973286937) (lf 9371864829330008408128) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393785) (lf 1098968476816801804) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 106113677910161) (lf 864793393975787578) (lf 106113677910161) (lf 106113677910161)) (node (lf 4899528711) (lf 1080987063388209180) (lf 4899528711) (lf 4899528711)) (node (lf 1585320401457348688) (lf 14160429068) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195139) (lf 1071944682177413140) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10268844169) (lf 3408201) (lf 8707718976887310499876) (lf 10268844169)) (node (lf 32439284441139) (lf 7527082309176361648144) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 136352327729216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1071979318270083114) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817673) (lf 3408255) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953558581) (lf 9371756720948718764056) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728707) (lf 7379562420672666271798) (lf 1728707) (lf 1728707)) (node (lf 16174948529) (lf 7231889363602151653384) (lf 16174948529) (lf 16174948529))) (node (node (lf 10330573028832560988168) (lf 12080021539) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1144019871287689398) (lf 837769590141796380) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 761883) (lf 8855355999663247949896) (lf 761883) (lf 761883)) (node (lf 8523833451) (lf 855780690384781324) (lf 8523833451) (lf 8523833451))) (node (node (lf 1368227) (lf 954868679756505152) (lf 1368227) (lf 1368227)) (node (lf 57729796874309) (lf 136350046027806) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 122606285078542) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 792723705108496420) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p34518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44cc28748978b9a0d540d081b890ff225c47c887ea32f16dc8cac4f70a9e143c8998cbaa327143c0bd9191912e23e440c518f837214ac3d2518d82c60632416c8b11059208647c8820a3171da48c4c8af116223ba8c3c82511fa218a8c2c1630eae0bda8c1c359060e40da40fc82511fa207a8c0c15f220d45fe0d584430b55457e2e7915ea2f706940e851758b820efc28b5173862215840bf4833906623cc3fb46458c8a190c2a551678d021aea8b0c6050c12046414e481d91de22c440e513b8c321a7a464c63b11913c7604885aa9e2f19ec1234f13818a3c46027854a9e1f18d435d4f0d8b76146277cc74f1dd715c433587789dcf02341244873914a21ca6dec3e9085936ee1f580249b730e8428483ba9b6f080c2fe86050442005414f48e18406004c00d82210bfe0a7a46ec5650a95236e01d913a8fe31fc447048cb835606a401248c980a20882461c117028522f647e88e4916f181435d47db8fb6001a45ac051049217f4110485983520cca421c1f705ae0a023efc7df000d00160028f0504ba3b7a420c6830b5520fe46c88f5118120de1d086170a120ef240ac5650a3111a623484610b552046479883e8fe7169423741318e3e04c48bf88de8fdb014c2a543d7874a0f5a02bc0570a951fa61d083bd0fcb1c7c3f0c871119a23723eec1fd22cd1ab62f8883511ea22da33bc1fd22c119c64798832885f1f9441b44038be21fc445e43f7874e014c249863f07e50b7e33b86790b55087e3068025043e1834012875905bb05b417d424d83fa18a4385820f001a0a6a002cf0f22e63bac15a82230009084e33d824883e31fa44214005885e00143cc8f1c800b3be4109800504623c5a002cf0f0c621d8c30891731dd619c432b83f50fc21c8446b87dd10663c3c3b1861122e63bac31886710cae0fd43f0872111be1fb440a88dd0fd221c446d87e510b2200c32982df05ba0b644208f0d0e2600140fc81f11e2507e61d2803d0c560f4a0f8d1731dd60fd43f086111b7636dc1d0803108060fdc1de852d113e1fcc446890103e21a3478c41f1919622d436286310c2207dc6dd86250d3e19bc33a867b0be23c6c780870503f21e94356843308f900168b98eeb088e001478983a100620ef2002c4471e1e0b6478891731dd607f46dc8dbd074a00f431583d50b8214642b385630ad2204478c8461049a3b7c387802d035e16ac09880051de60e5c05181c501a207c2408c6c50d8e3c6c1cb88018f661f623f0c5050a123c4c347c3a5007a18ac1ea46719e1e1d8c30888411e1a45cc77581fd11821f84400881110ae2364390871b0a0a14243818f13074a00f431583d7049a10be8ba8f18849b111c1698edf035e10bc1a7831904aa0a7c780801b049910be0d7802d1e1e0e24182812f0dee001405180d104f5084e77c81f722e63bac78782311e2e18443b18631042614142848f13074a00f431583d707aa111c1fa8657117e230446187dd0fc21fa441988c910aa10bc0248ee722f61b1437b86ef1e323c6c338868e842708c477c8f170c623c3c3b181f723021f744198212a2f73c3c18a838922f63bca8c0c61111ae1c828bfc7ed102945f633d869e90833c3c16b81f70e0e45cc7758111050621043f08835107e1f7445f885104623c5c30887630c6210bc18a865300923bcc1c486c51dce45ee07b827aa2e707f401c91751e321894107823105420b041638f171e1a3c743089172a2f320d48bbc8f51081000e0fd82d7000545ce38381fb22e63c3a8bac2691dbd45ce11182311df23c5c16b87630e36235c3ee8833107e000e2178003050545c629b82fa88e71714239516f8ae610b28b6c5c30a3121be40188e310dd45ae385829ca2d31a14049824aa2cf18a4385829d001a083a45cc7e5117217c28b2c08d22c71a041245161852e0a6400685f7041d457e2dd85630bd107e60fc80490429457647e8824a2b718d433640cd8a5a20a4475889e8197032c00980cca2b31c2c161873ea2af01143188214a2ab08fc11b861f0cd9454e04985aaa2a31834358869ea29f023c2d5424d8cf60932441c8d3110545362e7856b09ce17a28a5c5cf099610e424b51238ba2448a20fc41f0826152a8a4c6810d79451e3418248a28b0cdc8a1c7930f2218328a0d11503ae44fe0d28024a27b0fa41f58220885f18c410b4429885e14cc214513b874a144c31383d68f631ec43ec467d8cfe19f42d55139887e16ac33e849ca26f15cc0c751358ae60642899c8a9226323e444b512f834a025244cc5b70a1a06c444c88eb104544b62d981b10bb644ae41088f9115144a62198452a24f110424e489183fa07fc11e47f58fea2242292c52b0a4a1e92892c5d107ce10e42648496a2470f9c24d51218f161e7a88fc43908d544761b78c008d831a0412646bf8d8217f435f511b904a23f440b51198aea064288bc5cd03421e040dd83318f4a064e41688b1120906260c9853703110cbe19885a9065d44560b281a303ad444e30d866ca2231a5434e860ca21f0d2c19e8b9ca21b09cc25f910b813a03aa884c5cd032e43fa883c1a703a1441613f82e2a207021421551018ac20c243b450ff86b243f265dc5c70a9e16bc2ee4afd95fa32ec685830119a52bf65908b0d05fe2bf265dc30b060a32ea87ec159037143ee2d884bd08a543e62e384c70ab6178287bc1170535) (ReplayFast.packedGroup 6 0x21843f7487990c2231a43ac86110e91ff645287fc90ab233442a4813919a204a1f2c8f307c91f6e47987da90b723cc42d480591e620123c1c8f70f0517c645d85f08b1b228c2c6452d913e14b243bc8a10a590f9643b83e4901b21e41f247ef90f60f92089c80d0225001e3f780068fcf1f9c00347e38fc6001a948c74324571e040d0922aa51f18c410bc1f7042d17662e385d8a51b05640dcc5cd03714a2e2ad85db8b8e176a944c323048e1814122801b053947362b285c123994a1e0af81d08f53172c3d451018e8a440287fc5cd21fd48ce2e19232a3bb173c8ee517b8baa45ea8e0c203238146062ea9180906f00c441b48c983fe2322773c2011dcd45663149158a2d7080c8b547dd85861f72126c2c3049944f60ff913ca4df19048a451478402451a893c5d1224d1b0610086c0841f07f410743cf874a0f3a1eac3a507a91c4628087108237140c08d422183fe0882122c201048917a62e785e88a3b13f428e451789fa145a28dc4fd0a3511161d4844487a30e941e843d3874a0f4a24bc5d1092d0fce1d383f2848f0804123424b8402092a124c201049112662e88498892b174424a449b8ba2126a24ec5d109391ed62e987b4853b080c14e429f84060a7a14dc20305350a5e10182968533080c14c50f7840643da0eac5d503a9073e2ea81cea20f175488341d18baa07420e9c5d503a548962b5926e8f1b0dd491247518ea21e328b4c20122d144562ea9114a50b05740c541d78baa075a941c1b70b1211f2940c3e709aa10b293fc43908dd49f68d88024a4f7482c3b4417d80b605f293cc4df084d48ce27e87372465464e0949192a4ef17441f3854aa4eb06340c88137241946c62ea91b0a4e70dd40b582f6a4e3142474f526f8b9e16f426d85e8911322c4444526d82c6063a43fc87f081146762e3919ca4d702dc05d8024a4d3057c8fa45dd8b8e1772933c547085949960ee919ea4c70a1c16452618b9a05440dc525f823a473a412c523104949763c487870c19496e2cb85a90f3d22064758880a4b3475c0bb46918d2e1a4430648fd8ed6239447dc8fd0b9623ec3d252578f02172c1b087470f4906762d98781033a0d8c8c7d18f0a4614841985255813a3d12929c1a3227d471e36d847b0d12471a8e9c5d507ce13548e952518e8a1daa8f9c56923e5143627b850c8a2b10cc22b43c58a2a47341e2869ea49f04942db91938e32464a8c3c5b7024e464a431c5cd230d20962e6839310c6219447e88eb104a23a40dc924d8a561daa90ec5b92439492e0f3914ca2db159c8b6524983fa0b2a923c3ad0811491601c81448fd7001c45287eaa46b0ddc91a52438b66065c8efc5cd23bd47ce39d91f2a4830cbc91fc1ab22c708048b1523d82a205ea28cc4fd0b86146291dc1ab087a16aa91cc287059543f62e6836521f921a627b811d0a1d202e434880a911723f444542138f1646ea0c0c201042505de0c0852302ed45b627e916ca46f13dc2a9812d0e3216dc28751cd89fa47328bac4fd22e9234646988d0a46b0a1c8c25233878a145240ac4fd0b861cec40a51658eae45948ea516d8e5a45b28fdc55523f547ce27e85c323e548c60af85d503b2073c0c8818d016e04d4906522f8d3617143cf522d89fa47ca8b2c78f06ee069c8b29224a4570d8c198c5cb06610bd62b082f4a453483c3b45227828204e401252258baa05ac0d381d6a4470184328840ca443151c2a282f6a43f170c3cf521d813a06c290dc4390b55462e2ac8cbb0e32462a17ac17b103a1da2179c2f30a920bd290cd1e50ec90cc619881b8a42f058c90ac5690319484e2ca85970665467e2ea919ea30f06e48c38392a367165c2c791b2a423020489a520fa262239a906c07700da009245ec8bd05c5212647e8848a33313dc2d78cbb0e32466245ec8bd1091482e8d688e4a4130f6c44ec8fd113a14b2903c7510eaa1832902c58b234114662b48518a4071c4c3b452019206223e469888ea3ff01840bf51fd823a1c4c16651fb824e05ea882c745060644128fcc5590b6617728fbc5c70e8a1e041b087a5235e17728b2d165066947d62ea8379220d47ce09f8518a3e315748f7c6510ed547b614382cc8bb3155c26085d8a3d702fc89251e98a0216aa8f3c4d909354796293840ca3c317548f051e38aae130c2ed51e186da441a8cec5b323393c3627e8f0ca3bf46740a888b3037220be434882ea3bb16f427185e8909723ac42551db8b66156c8ce91d982f6475e455881b91d6206a457c74d0e921832433c86310ce23f44588825115e06e42bf85dca36f46dc412478d8a021e3438851d58ba61e3c1bc87b4a3a702fc24b51d189fa170428c51cf89fa14628e6c3bf0a29472e26791c9887211b2814d037072240a28e3c43108e1471627e8514a38722c4457513b8cea1b8c89d51c1822e0a5a88dd11b02f546fe1f5854a8e671a8436f47258e4a1ccc30651bd850e0cba8ddc287066546e618082e2a31f172c8c751b791fa229a8dac5d506e246ce0b581d0a31f177445388fd104a23ec8c7518d8aea46328d8c1a5016e073a8c9c55509ee464a427c869109d46962d791a4a35f229c8d6c8fd11f546ae3a7816b23530a1c17b51a78b961d1c1ad87a4a34b04a48ca5197825a465a8d1c8a7197546862e5874706ca1e928cfc37502d6441a8cec55b0bb9466e1f3842ca333)) (q (ReplayFast.packedGroup 6 0x4949db53cb86d60a1c90948fb91f6229a899d133246d05362e2869b08d5051e0a6800d028d4f2625e809d11a54f1e09388e28ccb15c433284248c7718ec11053c58016021a9e1c125061e238a9e0c08d0049228604688a0a77f0dc497d53bd850e1e3c9ca8757065e48fc3da53bb861e462a9dcc81b02f14ede180817aa76b1c4c43d9100a7674c0445353b185c6212440b4037806e0f5a9d7c3a90b554eb6459880b01d94eae2d785da8d671acc24a53a9a36e32ea0c9c1930f514e9e3a18764a74b192436f53a38a92075a97ac0610ca24bd29d0c35f0342229c8ae928ca73f1a140498248a35314dc29a836b235148164809204a73b0a1c10982cd05960454922518f83420d8c3c0918ea7371d0c3b446638cbe198c30653998cea18329cbc663078210929cac28727271e3c1995339815a4ce41035391815a06da9c7c8ab1036229c424815502f605fc08e805b059a08fc13e821105c94e3635b86b50c194e2e31183d2a713069406081cea70f19442ae87430b9610cc1ed86a708f6223444793731206160c3d150fd832e43f29c2c3f30a954ade0ac92b6a707483c3b25305911a24049825373910214b4206814f26e54e0643b88eea6ff14b448048f1905e23c2895d12b0bb94df647791c30bb94dee0568fbc8d2f1a6c34b83d2a6f30c0c3b453778f1e1ed29bac54508594dce02d8190a6e3058c0c8536f89aa4db61f38494a6d7161c22b5369a386177a9b3c54903194d962d3846ea6c7189c1ea536187b64a4a9afc5af0a9e12d41d692caa6bb02f401252d1a5a2143a9adc3d50c4611ba9acc763207d4d5e05f810c886b10dc21a85f0a23f133488f535586ee1ed29a9c07f03114d4603f8190a69f0a54388534d8a66151c0c746618cc21832399c0a501b21ccc24e534b8aea063a9a4c62b07ad4d1e2a48190a68b223c456534382be06429a0c6a1267f128c949533d86be0684946533b8d4e11fc1038529267316240db533787ce13c299ac42707561432999c6a10f694cc633a869ea65f0eac38991c4a4eb475c93a532d813a4c32995c155061247ea994c88f12061ea2993c6350d7948a6914850ea64b1a843d153238e26143a990c47b24021e8a98fc81b25d94c76898850ea5d70f6c05692ed11021032207c16b0eae0dec17b440b8abe1c4c28e83ab081e4bac205531b8b4a11c298cc75706f61ed2901d203239d4ade0d092b6a61f1d0c9875317802a050a98ac88f105546fe02791bea62749742d548698e2621a2988c30f02f614ac3b4530f8d4e1e8a986c5b9104221840d8858908a54c2e91b871924514c26888843b08d54c1e3a9828b0e214c1623d93038b0e1e8a03ec07d078e109a980d15d235a481690290fca5ff183497ec43f0d5e125297dc1a7050e1e34199832f0f263b9a97cc7430f454bde19685aaa5eb4b8440e9250a5e7069c0eb52f18036050a95ec16725794bbe0469162a5db20a444688f2a5d714a43b1817ea5d31a2436e52e78f024b963a187a4a4bf1c4c92f525186124942971c3e7092d4b860aa830902fd4b7e1ed847ca5bb10ec2d548f782da23da96dc151032e06da96cd1330a154b5e2d985dd032e229c8ae81b6903f207c0db52d381064b4a96ad1af0bb94b4e2b8866b25014b4689888a90bb94b3e1d6850d08a2221444d52cd8b5e1c6495852cb8a1a44c4964c8a90bb521fe2da83ad10fe14323fac47b0db61fd446a52c782ca0092962c1d52587073c0d3837ea3cf15c433591e708554b062029038a57f14b41fc850ca57b0a2408d4ff5875a3fd295dc0a5020d4ae621c8494a56f1e041af8330a56b162423e52b3814a06da958c5db2266143a957c16502354ab633e86bca55714740fc82d0a32316e409391fb075a46422f8c7eb0be14aa61fe889ca54f18741e952a58d8e11ea926c81b10f6158492691faa54703c403c88d885bb086416e529ba5361d92950c651081d4a5643d929525320eac389851ca53f00f4315820ea53b46242f0529b8a4e102294cc6510ed94a5e8ae88a70bc14a56440887b0ca21024293876aa52710cc23d52838582089c17c52758b664a2a8fcc28705e547de335842d23cf15143bc51e3a38a473c0a083d2a3b700ec1e951c78872125a8c8d1910a19465622f85aaa2a31a9c23d51418cd610a289cc61d079d44b63a78778a23b1f7c3fc511787ce109278bc033006e145a47cc3c9238923de0b3802491eb17248e348f38b924a0a475c56924e90f1627e83c491d319d48a848e38b8e476a433c5c710cd1fa630b87e891b317548a0489989ee2262469c5c7225923362d79194918f15648fb48bb8ba244e245ac363222d22c62e891e6914b171c8f148a38b8e47e2450c2011169227e1008f168f570db488e41bb8b9a06ea2f0c5c70bc10a0e0fd8282850307ec140428583f60a1210ac1f704290ee61d083b887770e841dd43bd87420ef223ec5c908f9143e27b850e8a1713dc28545df8b8e177a3d2c5cb0f4906fe2e681be836f17340db41bd8b9a06f23d3c5cb0f4d1e8e2e587a28907172c3d544818b92120a23fc5c9090111ee2e4847a840f172423f41f583ea081a43bc8b110ed1f8e47187e28fbf23d43ef488791ea2362436c8f510d9215e47a8856906323d4418488591a6221a404c8d3101114b6475852c90f723ac474458d91f21632089c8f90225218647c88848fdf) (q (ReplayFast.packedGroup 6 0x537e2e885d529ba08dc07894deaa470e341c58e88aa43174c2ea83230705547e1c58e30aa3b155c6a5551b8f320b2aa8bc5d52a2e54661ae835b06ae302aa8bc5d30baa30041ac8c5e9d573a2c1c88eaaaa2b173c2ea81eeaa27174c2ea8384aa2338ac1c88e309d6716742cd85410ba6150c2ea833305f20e1274ece9d07223acaa87c36506c23052a86c5d30baa542e6308bf106c63202a84c04529ed34b61af8d2caa0f174c2ea8382aa0b011410b55038b36174c2e7858f0fb21cbc3cf55018ba2174c35f54ff809253daa71c5d30baa538c1c254fd86be31c2a7dc5d10ba61ba435f54f98ba2174c37786bea9ef18cc10a54f58ba2174c37186bea9c7538c1c14c9f8ba2174c2ea8c01193e02b453c54f3863a53b2a78c1e526a153be2ea9402a9db17442ea8bef18ce02b453346c38ba2174c34086c2a9d71bb435f46c1811a1b02a74c1970b6606c2a73c59b0b9e150c2ea858f0a621e7c163839b29cb063c0f654e38b3a166ca7153ab8a9e4eaaa71c287066d1b0e32086c2a9c321e441e54df8096031aa6ec5d10baa023402880cea9b744541cc81ce90df00bc1dc886f014553663e794aea9af19ec77354d58c820e94100916324ba002c0488093294a16aaa69c8750ffd53462b781e723b94a5e05684b1252e06eaa67c3db095211f2a66c4af040d36362ac85571b191c2e385829aa997159c2e1872d23891ac635883ed092953262e08439099a1a641e4846aa98f030489753138b8a4c4aa62c5570952176aa61c11501160092a60c5570bc152fe0288754a97b315492b8c66a97705ac1b881df03a952e625786a7296e1e8c29085270bb64d1423d54b79206241444791c308f6147c2ed54b58ad201dc09e818aa967155c26088faa9631c1c42154af8cf652b6312869ea957257c3288950a95303fc23654538e86514aa32c55928ca1782a53c8d111595196a3288aca94b170c2e283d6a59312d496454a3a0ea098c7c5506fa0de3e1412d8f58a0df098c12e906ea94309541288f56a93f3dc41319062a93b0b4408b829ea1c3438412a826320cd43867ba82511eb53e367c6826921c1526e16c8c4ca933002c00d8144a92f002400a8144a92b070c04580c4a927524c85382551f35524e12b82691ed9524610587390595523e84e82551f1d4ac62a792b0a91b202c459548b83b60742545c09d01dd292652480a101362a2aa44cf3904a23cd2524ca49013e2e5a542ca85148e027c5c24a858142026c5424a8f9742026c5474321a16642dc190908ea7c34f843b554878d02091aa42c07b00e20092a41c01b02955206a40830906062b72a40cadf061e30daa3fc09b151951f631b875a961b1e849ef8b0ca8f715642ee5479840e51de2bd85daa7af19a49eb54758b62176aa39c5b10976176aa38c0c3018200928ebc55b098601842f091d725c108ee0ff81fd047551be01c851ca8db00e401e8516a8d7180430386bca8d317d435e475584421d5432087b4a8cf0efca0753d982b21d142ac836527b24ece9d985dca4bf21ec40d925ea53b1564260929d23dd519646886dca7e74fcc4545463865e0ccca30c1ab0491517e415888f1052173405683db0a5a160423e545d8ac205ea97ac56125e9497e2b0925f2201516e2c3847aa4bf497c0bd5203a38a480c8e75459834e07aaa2bd1cf238a045c901c03b0285446e3a28561267a0684414911b10f60474901419386ca064c87e545589d219a421654538ed2482c3d154518c8a0882a27c441004945d62b29174a89b19e4222544b835e3db2a24c5fd0cd949aea19926b227f50cc0ea81d302d244fa93ac07900de00928fdd27523f5511e2ad85dca88b020c08652c9875a16bc89488612591510e3c088faa883069c0e9543f8a6e151c21553a9a7524a32a1ed10123124672a1dc151278d50e61f780bd092d50de0418426a86b181439f540f8106503a9f7c74327dd441692b884f220950ce0d1816503a14b462d792d0a55f068c957543182ca4782a17c7fd118950b60d185aaa857055447154298866081a985c5532615509e48387a8a84b1e2c19954238d4e1ea2967c70f05354b1e0b492c6a2a312dc21983db22a14a9625b8433254a4b3aa10c09d1e5548260ac9208a83f05540a88b3ca83b1d143a18b90a7034e043b5541b89ae3f62a0cc56b09ce10b2a0bc5c92411505627380830ad610b2a09c05b084d5046302869ea237056488d928ca81f19a42748428a81b503412d825104c63d9aa06d40d1ea2095482e540d849e09747a7540b8cda17fc39f54099f16095484d540780725016314820ea807500c5f683631899500e1b0836517dd500662e8c6f06be2ffa9fcc55927f14ffe0a8911b24c12c363a38b0ca7fb15f42ee53fb8f5246bc2ed53f98aa6158459444238b6a143a20bc423082e152a9fbc6390c6e152a9fac5af0a1d367e595855b1b3d4fce430845691f723ec2ed53f18c4a083a9f7c5af24514fb60aa817aa7d71c642da9228a7d30eb428653e786ca315a9f2c7430e8a346a9f1c76927c346242ed53df8e861d1458753dd8ac221ec40d876b0a5605ea9edc333228e0cba9ecc57f0afa0cc2427c84f120d44161b09104a4f71d1493d92569dc73c7c77180df1f6d4f5e1f384d308594f5626385dea7a716cc0cb825d03614f4604293cf82c644d201bc03708494f3609288e2a76f) (ReplayFast.packedGroup 6 0x40a627f83a70aea1d2c2a5438da0520e2c1c69026a86f0e941d38565286d540e29a82f8a9f71d1ca5954f98ac616ec8e254e58752181c1d3860109ae5392a7ac3a5074e15ac2739436a9e7137c75954ef810a518aa76d0ef219a1b2c87854e78e86510aa72c6bb0929538e35d849ca9bf26b4a6ec6a7136d52862d788faa93f13a47595463874a0e9c2b9842aa7e75284a4f53bb86c61e94964c52b03714a96272814c840b081413290e0a3bf0c9c2d551038cd2440a88dc5d309fe0e9c73fc7571cfd445e3c585aa944313340a64a179442128c25a8a16944328842548a14829b0e941d4814c9d7316c4251843327e64eaa759c3a5074e02042b984268d670ea41d386b28ccb0e941d386649d13159c28b4e858aea13fc1d3874f1cff058c2a54e7b82d60bea73bca27143e0eb45184e6186225172727c2f30432086c4659143066539163a193ba9c8302e422084969c670f6c2dc855f075a049c286887f112a222c9524e3189a6445a706c5bb0a2d198632e86609c170d7c184911a9c1346748d792569c0b15f42c591de9a5b0b146f04843858a210c6f04c9f952e356425c8d4c9087381464f88431d11327e1608e090b3a166c2a08543066e541c17b8d2d193e39da704c2c71c16227c7274de39c12378a705c5410b360b041638711041607f42ce85d30baa0ccc727867b0302007c3068eb304360e12702c2c51b9738ac12e8dca9c03174c2e787d8993f09546f14c9d80b603ba162c59d0b360b147058351066a54a4a77952d1c1a09dc13a8223193a53cc1288e00993b17442e986bf0baa381473f8c9d29da327c353836317ed38362e885d51c61382e70582c51c1a538c1ca85d10baa37fc718c275019538362e885d51c1a032c07b8e329c170b14a7c8e0b1c6211d472286a71c821bdc37f8ec504ae39ea722c22d0ba6320413a8c9e9c8308b464e827518f938c611685d118ee0e5ca974e0b858a3ae4a7183951c8937de6fb82631cc10b161628e411c1653ec33d82470b36518c1478249003e3a141cd8e309d0b08c47424e41858a0e6c72082691b953ade1608332858b382c162822d2a1a38ca742c67b040214fc2a082230c4a191c3064e5f8a8614c49a842c59c160b14a9482471bc619ec1348eb6858b54fca8a80fd1c1608042ce859b0ba6173c199828f1d120b041628dcf0cf6092400f8e5f047a1864306865d0fb1397e2a085d30b9e14c411595129c17174c2ea8e0b072a0e0ca908eb31c160e54a9085d50ba60e1410082230596373c33d8249003e188410d8df38e5218326e7ce5f1b9e09946f94e0b9d0a0e5c7054e85872e54841658e850dee389672082651c49455e1018201066d3aae0fb91569d3b219c1c94e8b8402092c30380249d0b1e64a814e678a9e4eca726c22905f5382e2e985d50446399a704c25d1d1508b61168e4d1c1237fc71983890a82174c2a185d52a0e0e1414382f929ba538a704ce4d045a0e24a738e0929ea3a24755859d0b36174c2ea8e0b0582541c19b94dd1ccf54cc1c24e0ba9be538a704ce0b07223822726c22d0712547ca91951501ee0e2c7054e31aa72372a713c707050937866f08dd904b6373a6f0c26304ba3932421c5cf0baa54f40f746eb8aba4b22116ce2729ce38c40528389054215042e985430baa08b4a888de129ca549c37582331d3a1e647448ea105823a1438382272506399c1c0884329fd549ea8a85cf0baa54f4a8a85410ba6173c29881091d121bd416395138ef21f62a72c3911bc1210e18c883522ee210a744c5cf0a86175429894e49bc3539c7448de0aa23389ca738de12a223a2612e8e88aa23539c6f0839104c63932116c3892a2208b26f0cde107223762a88d5032a2a5444a8986fb04660422a89d5032a2a15042e985cf0a8617542988e4f05860b1c17c838103da551ca935511aa0654542e785430baa14c4a8982eb044e550c38080ff2a22393aaa1c5d30baa551c1c1422d8712174c2ea954307125454a81954501fe174c2ea83830712540caa38701045a3acaaa3c59b0b3a0cdc3618eb2aa8b042437d8240a9cf38c41c494e69cbf098c72f5543aa0e55061438384aa7f09e4a8a54e78ba61754a8a94e704f20e14a8187992a660bac16554e7aa2a03f42a085d30b9e14c4a7386f70f321f6411887789c6338c46f1838b1bc138c671895231c623aaaa9ec07f03d938c61c48e312a2954ee2fe869e9c6303f41c485cf0a86175429882631c62393c72f9511858e539272fc2691cbd393e2cd858f0f3d38c61c485410ba6173c29886f70f321f643bc8e31071608c47294e318462393a713c3891b9654447188e27071638ca713c26304d209547128e411c4e088c44f83231d6554e61318e24aa6f29045238a5714b24f6452954f581e25452375d4f50dd6540aa8bcc23075a3072696c5d30baa545ca9b950f185734b46155537aa2e174c2ea8c0d1a1a54d61b18cf0aa6715042a182fb05f25484a7155318d4e2d72a96c5410a860beaa94d5292a1b174c2ea8c812a1a46eca96552f873638ca64ec5d10baa29d45fe80ad193954b6a958bf106b62fb2a95c35d06ca313aa94c5d30baa54a4638835d17dd54a62e985d506aa0d5c60054fd86c62ce2a77c5d30baa53bc60094fd18bd46ee2ce859b2375549e38080ff031d537e04694dea56f1d1c95b55258b1e14c416082c3239d)))) (q (q (ReplayFast.packedGroup 6 0x588e1ac8b529e2f014406243c7878e3c5ca36803eac4349bc179536189424d82b0fc28725c20cbc10088caac2f15641ae874302a2557c70288a72c2e0cc2b0ec5390b5558663a2815905c621348e1882d2c31586eaf188e511de45748e19619a1fe585e2bf85dcac2b15649f15613890e152ab08c6510aba21ec3b6852723e116d625b85b4ac1f2d440938adc95eb0c1c186831115e958363a283592bbd54d61b29534abef33541818d0cab6b0eb4ada529b94fa0c0c54145b58b6a0eb4328929aab9710ccafb55b58aa616d4285489b82c256d2442c895113646b444295cb0f494f5e04293d6ac173c5c0c756098eae0ddc9bb56078c460f3a94dc55d253558160b19603810a44da6f9c7391be55806389868922412096328882490070adc3b2442f885e200aaffc26f2a9d491e25b9246abf357e458e529b8a16226c898888311ce4a6aafec685088944a62539128abf7450c2d555f9875a4112afbc4a708f957d632892509e1b158c7864dbb874e36eaaf9c3fd0a5957c61878309196d57bea7c938b0f3d00de26883e70ad600dcab2532f8ca2331a3b6c87b11021db49978408abdb194437055eb86ba31c2af4c4bf013e44e63468456a08b411489c904aabcf32f49488cd4abcb086c17c55e38e8a0c1c3b455e18c3219b2aefc31110f6206c4259251220239848b982e305ce1c1c088828522f23aaaad2c35d195923de47b8024aa8320d48bb8284a8bb0cdcaa08334917b0d6445e53b18e6e473a45ec74502a222f415f82af2762517245ec74502a2440445e95a4abbb0d6462c55db81060422aaed15d235a5572aecc4d52245575e32884b70dbd23de47b821900de02f41f78058abab020c21655d3857641f2ae8c6010c161d6caa845fb8bf6180c33645f98bf2180433655cfa7ee19b2464c23711920902a71c601074e181c1d494e2ab9b154c91446ed893a1bb424b55cb8b0e114aae4c16305f522f615688bcab8f0bec1798753053957168d687a8a69300f49a455c38d1a1b82ae0c11d2b2956fe041823eab7b00e49f8549da93a0b2aaddc117053956e62fd86090d3d56de3468271013e3e1aadac3eb11b950462fb9410ab6719ec125445b80de086411b445588aa15ec22d55b1a35a4b9268ed5b106c60d7c68e55b19a860d9467c557b8e7655ea859c2ad216556be29a853705f14a9e1cb90368837106c95355ad822e0ccaad5c4850b5548662ae8651096e48620a4c039029156a629a853705ed563629b853505f25514ac655a787d601d421555a582a20bd2ad1c0ad08f9568681f8fdd02ea3bd2acfc30919f1567629885aa9b07154c2ae8d82a96f52dc3d4559b87d610b2a3ac4a328e9566605c935cab2f32b41b18c6aa40b20a4902559586121d1443d884b22020b8c389827d0599564e1f7849caa7b1d0ca9e55918a660162ac7c5d107ce2372ac6c2190049562e2ac85b10e324b62ac4ccf300c22a028b8c53522e1561e2f98220ab0b15642ee88ab10f6206c988533788564cdc214558387ce39029bcc74526f14b6625a83ad25b2176aac0c499093a0f9c27a557f8ba61e3c8a98334a3270c3c8c9557baaf6473aabec309247955ee2b292aaa86b17d4a1a557983fa0b22abbc7190a1d55d62b0817f0ed6016c324823eaae71e7c1e2c565078955c608e93e8aadf16c4a23556d8c521e7aab5c6892ad31c4c3cf55679e2e062a57cc30d06222be2a9ec15124555466328937298370d641aa8cfc955354645548c1aa32754f42959192aacb15ac268919a904b06841aa88252ac555860a887432ac2557e8ae91ad2abd558e0d0835510c54dae2be936aa32716d48c955618622158447288170ed20afc730555f86ba5576972858b24c1556e8ae91ad0376162c972488991122352aacd037063a405aaabd07104a24262aaac7450e863432aa9c24b0bea083aaa8c3a709fe152aaa7c68d0db908ee2fd86030cda08ea942c569026e4a12aa6c3ef09d5552e146811aaa9314bc29e818aaa8f3e2c2848f2e8237057408d53678a6a4d9a66dc16100b1336666d86a719b1551610181ff05f1543e14e82f8aa07058ca818190a6a30fac02c4aa986aa543a4abc42d084e18741eb468b897e12ec2528aa880d7255c4ac802480d325144a18024800301a4000806a875f12dc34583af08a11d9e3b385210ed925c60b1935092df25bc4b88024aa8702140c452e389aa4b8aa9fc56b09a217a2a9ec56102524faaa9cc35706a62e42a22c4e9288954ce2e591ad113a54be2c192e4a7d316d49f4550f86a60d5c60954db8b664eca9f7c55927dd4ede0aa93b6a3df155c8f752cd8ab24b3243fc55110fd4a662ab9298a9630d6ca8742a9855252c2958c5af25614e560b294da9b3f4fe46cf407d8aca01f2970c377272949462b092508fdf1584970411389f6044a1d1c3a30fdd0f961d183e4901b0e8c40650298ba640a2a45c15f2915531e22094c6aa5b023412252fb86ea4beaa94c70d0c0a17fc35e870f0f6954560af95149c1b158c7065407858e501a919c5652465549e3c0835725c9548e1478750a89f1a9ca2d87a68937126c24c83ef289d54862ec84c12a3f22b446886e09c9f0a1c10582091c9d54560ed91e091bb13f446e447b89520f6c23d404d809a10541f95513834e17543c585c50b5554460d381ceaa1b07640af819123624832a83c433299d) (ReplayFast.packedGroup 6 0x175c689c75d0fb1343e1ed94c1114e222c99f4cf386aa57aa66fc74311fa1dac2be937c91fb1d0c47e4cd9862205442ae85cd0e86557c1ae833111ca205c93085830ed645ccaf98828943b0e0c81b48638d364482142d30703eb44443cf40b1816207d42df856f0f761f348a685e909ae25c49fe828519be1d0c1ae886322120d244178cd9284d218e1a48cb8850b02c40fa856f0f761f342df914d0bd2135c03f897127fa33cc3c581970b9e58cc88d8191029e14f40b082850e860d740dc882f120e1ea4a7b83071a261a9c6874285943e287468a88cb004a0c1c43185ab04d60a12679c1b3070206448c1814f19e64a4468a53fd83ea16fc8a68b5899bf0d2466f53cf91ca15f4ad8511b826a552a0fac34b03e90a16047810483eb2d840fa80b1050a446a98ec35906ba2e425e6c559179a2df45ee88a90b5e1c6498e533586ba2d9a88dc0810ae61d74908854728aa1f62142c34b016207d49e882850ab21ee4908814f2c46219c1c9826f16c507d664480b100fe07d267bd1ad23864ff2352c1630eae0ddc35293770ba61e2c27e85c30ad2446c2a588cb0c7e0fcc24685aa83eb4cd40fa93cf17064f645e041f599ee02c40b1933503ea1d749b882870a6a0bdc1a887d916b2065c45188a722ba06ec052827902094cd699a8b59279f228c453915d221231429b0c44f0db54cd605881f5246a33de5ac834918791a9610181ff05f907d688786a5067a07d2418c14f242107d60588cbf03ea2c9462641f5816232fc2ac857301024f3c8f981f51062137c9b088a7115245748988cf70b5e48440c48547023a4cd29b0c8a319762e6a418cb9726c233d20fac0b1197e15642d885dd114e45749a981f5060e48445bf814f032e0e2c0dc41f5997e4f3c8f985590b621774453915d19ee22a4898811d0a1a0edc1d584230e2e1c54455887b010205c406892111de250fc00086490fee1fe43b5881110621d1414081f5205e0b0480053ff86b2313267bcb9b221233da9e7ccb516d64d8688491b7114532fe04093ce98370d7460d4c8d991a0cfc19d8b6e991b32fc1a48b94816302c42df914d15ca02c42df914d191a1eec9b09561187932361888561016216fc8a687bb191a2d640cb93ff023a049c45e8c86991b0d74646536199be0d245e048bd8e763c32058c0b1117a2bb29a7c6690fb122f605888bd230f2d841a48c44917b02c49a791872b4a22f28c3d34f01624d8445ec3110ac20c645b08197230e22f49ff8c59023a47b29b0c351277a57728c3c1510e261cec8c38ca0a69f02c488753418e4e4d3a999c26f17bd02c6058834b15692c96186855906b2586c157961895f309e4a22474184324d42058c0b10622585c57c8b250e822d9c0a893cd1895487e5be812917b91d062ac87b90e82511cab788a3197617842bf8b5f093e50dc919878b06322d8c49e8b5b117a12bc8e68b5316ba1c9c3ab8377271a1ed23a0c31102a21564455881b247a1d0474e93cd278e310a74ecb5102522d7a3a0c55906220544455881b02fe016c91e811d10f6229c445878b0b86159492f9175239e1c4c3b487670e82149c32492811d3a4f3492183510f6a30fc9a08c409d3b229c4458b5316b62d741bb9333267d2ef61018201065d2c960588af92c2e0c440a88559164a2ef45b393c7194d2f364518cbb17b92ef60a8873b102a473408e923d11c6206c5e688ab2add2c963dc8bbd2ade228c65d8b5f164a2d6a5dec2a106320c440a88559114e22ac8ae881b247a047440a960d177a315c9e38b52977b1e2c0a882870eae0ddc109832f0f6a06542d381b7014a4b8cb104af9867a2be4188815116aa4f3461c48bda1fe20a418888bd2c192be619e8af92ade228c65d8b9717362c9639d91cc95f30c440a885591156206c91e811d102a2d549e38c6887631cec90f42cf8b8655ea058cc8915ca02c457c815116b24f3461e40b181620ec4572815106220b3c9e38b58859f1a94b0b831102a22c940cb88a32486238c45388ab06b204748ae881b036e05fc052805b190e1cec2e1851d22420b3c2328106859f07e41678c50964b05445dc8bbd17821cec2e19121164a1a54137936117060d6474e5361850e4b841bb9461065d2c962e1873b22421a245da956f0b6212ec45388a911564574430881b247a047428e83ab03f21144167858921fe2e0a352c33d18c51a8e0948b6e816302c41a58bba89f71bd489040b1869602c227cc0a502190ec62ac856116490b3e14382ce81632afcb0b87b9178102be9b0847d09f213ec1d784090d4a1a8c05780b10761592e02d9649823a0622b23d4d118f559162b48970ac8750e446556418ade25c2b1fc287070558f69428024aabb188c31091c4a57f55749308817112a20a495f81789127224c41781b6ac7721ec928524186ee4b84143924126ed0ec61d885f0abeb10f421c80cea38f133c8e34d3d8612313a699cd012bea356a697cd2f098212a469e4d2f9a5e12bc699563980fe09e40874f1180a63c42b1bc0cf020d58d62b984df085953de0d98385206d1ab635694f6a7fb4ff4972554b8352552a9add35b08d958ce03d813b0311218e1ac815910c558c6271915eac5f1c7c41f8654ac5b13942394285860e2d4a0cfc19f009218c41429179042958ae26180eeac1b0544b0656298872133c2375627823a4f72b12c6a12c11)) (q (ReplayFast.packedGroup 6 0x170c3ae873b104a467445488210b8602c48b99332904b44843ec86f70dea042a21bc11d1029025e2b08865032e02c404b8825086e35646b48127075a028444c443782a202c49e18437199a4904664443781624c748ce88a91042490c1a88cdf061210da66fc0b1230520962b080b1104a35649bf80b1104a28142e183f50e76337c69983092556341c0a093349a6702c44128cdf0f7235c46ac856126c202c46ac84b70ca21cec2e191210d12047428e91ed0756341c92888e710c206bc22a4cdf81624c24412c7850ac205440cb80b1233a4f0c45388ab115a457443d881b11a206dc05291991a6633243dc8cd10ca249444128cb702f2337c02d86a1020a09acaeb4825896a206c440887b0b860474412817508164862699d199233a22ac43d88a9104202c43dc919329d22aec0508d32a33305448ce88a910424f0c05893331876464e2e19173823a55ea42dd19d11560544471811d104a20663dc8c7c812f2194058917310b6025c6ac8d69024e464c40c8ccf26562aec68340978f0a15840a88865032e02c406885b3233a490c9e188a7115222b41a8915d104244c446881b7014a4d7457c8097061210dcaf88ccd1992334466f81270846143425d86a1233253a221bc43729d22aec0508d00886f04740938a0113fa34147279262812f4674455881b115221842d993c711c605fc6ab8d6b13f627fc091811f008612ec03287f70ff21f6c4368097086e114c22b861507754d768ce88ab103622a4898924306a205449e185611a8e352c663812708464cac389939d19fd216e8b985610162216c6ac8d4d26ba4dfe667937d861e04949b0c81924794d765028561102a04740a08819247a0c2468393358eae0ddc99a48198b72065c40c8821014206c242dc0b118e6216c9aac151278630ea42dc19702a24674453915d036e22ac40d88a91042490c0588815023a238c184885aa66b0b74b0f5173816245cc984931da33a22a4410931d266753a41a280a11a414c760938c78a2e702c48b99309868a349a8b9c0b122e605440cb919d2486229c45488ab22ba208440d81b718e64c241848c3b10b71e842b0815101a2205408e94e902f2010c01380650fee216c1a28368a6130544471811d102a30ea920c12726bd46663b19360a30705449e38c78a2e7054418793cd0686349a74ec5c509be020c8e683bf0e4e10a432f93090cc5344e25b91510d4e10cc1ed888d2642160c2964cf79af24a446944be79ade4a446924bd38b5e04a438c9584971b10e4a1c4b87898212ec6a34891895235922fdc5fb11212e1631183d690cb02c45ab484d81621f345d746ad822e13e601c814a81630d2c05843af86222b7a1c6c3df07ba0ebc35640b1816213e41c68865109a33dc5c685bf29a215bc4b885e9093e135c5e9830717222e149c38b8697a70e342b7886519ee25c498e94f6971b13e44328cf71a25213667b855d0b9a2f7c5f385bf29a215bc3a1835d179225c42f48b8d09ae05641838bd307b654cc42688e5112a0b8caf18e9d055e2de274ed1f326a655c45ec4cf78f762d8244bd35d092d21961c684f90eba175c4328307061a225c3ec4cdf8eae4d5244bc33d19ed21961c684f9016215744328b25112e194494e84c1179a149c455887b19be4a6438c8b5e912f2e344b893530ad204748cc8bd890cb0e3427c80b10aba219494e8bcd0a561d14453915d112e460c67bcb5516a648d45a84cdf8aba170c2b4876c90cb175c1c6807f09f202c42ae875d16f247cc9a98bd91de2047465d85af0fb2229c45488ab22ba44c443d850d080a1dac2958745112e2e3491a8b9e87fb086402c438d99be2ad4058838d16ce05442ae85cd0e860d74aaf8cd911ca205c2c2858b07fa1daa1c6c4f901620e3443287bb156a2d845b186510982530445593dd023a3a74412c4c10aba2092432c30d06222ada412c5c325290e4e2609426871b13e4058838d04d6209455d962307260c1c1888ab887270e4c432887b19ee4ccc8b9874523e12aee3ab9240904b09ac66f9335158e209455d533582a2558c5aa438d89f202c466f838c99e709bc1c9438d871a33ca999c7bb17154b061d68b84a2e71eec5ef4cf3a04e1eec999438d99e60e3467bcb63253a1d145a9438d86ee0e32679c33d16a92f3626085e0943b20748f844f9943a4ff49a9811d00fe0c3418382790f9a02c43dc8bcd16d22ddc5be897106ba15a45ba8cbb26be229c5b8955b09ca13e25e6ca1d060e4ff43dc82790f9a06cc67b878b19e6256c5e68b8a99e709e450e8cf707161e2c9fe91f301620c1c3dc9353023a06cc6798bcd17124d7c4668b850e26218e2e2886299e733cc4b24cf78f7209e40d98383071933ce03f82792c72041424f80a52982556c4534cdf86222ad243bc713238a473c01d86970f3d21363a1884d109621dc480952e979b446cb19807f12e20a1cac681ab28ba02340824a1da86e28749fe80b103661ee45e68cde91df239467b88ee99bf09e41c2838c979b1ee403f82790aba0fd44b893530ad2409c778811d19e62f3499a8cdf0c9210141209039007218ac1ea4cf387ea58cc143949126fa0f54960903c8bd717aca824a1d8f7206cc6798a1c87fb45cc97283fd26fd4ff63dc93fd286f1f345b05427914e53029fecb672c2e2ad29bec6f104be40fa99fc5d70fb123c647891f0a307) (q (ReplayFast.packedGroup 6 0x35a438c85b4871b2c7c05887cd18f506fe0588cf70b7e38ea057cb1f012e02c42e18569199234147ed80af1ab234043dd87cd22be0c0c6af8d5b093e135c1b296111aaa223448083db289d02be7ed855d1a0a02c404b8b1f199215a40df8cf70f76457caaa849f09ae21342dc905711ca239c476887b109246b44308883015e21dc9c389f51a0627e40ac830306ca4684a9982e70f52161c3bf877d071921de9028d08815f222caaa855d1422283c6bc8d6710ee19441ed8433015d415e8af849f0f7655542b491f32266415c8f893870606340a82bc55d07ea34240ac9379220a1c4c69494f91e1a1e2c01d9056a2675554afb91f11af121de2e68d0d2412359a0dfcb1f1fb615741fa8d050162025c66485690b861f345d68d07032e05643a287b91aea0d948828d270f1606fc472887726f106fe2ae81bea0af170caf7484d812e02c44268bb3270e2ea2822c3ed0a953f6e05885c319ee38ee8a68c72999315a42e191f3199e33243dd87cd229a457c66a8cd1198e127c26b9387199538b68998cba9a7b1a9c99492929a670c0c0c4811d17cd344ea6d8ba49a0b591404b4cf7963e207266fc553025a4faa58fcb1f016231d25f3ccb7259a341258fc5b10ab2287408e88650bba22a441080a129d128769a9809691e330ec458c34318c1216e9a285da837f45748d69533037e1ea41ec83db014a1a844588d62904b14d49a34817903a205c04b91f301624d4c08e8c7926be31d240bc0b118f602c443288170ab22094a6d8c80904b02c404b8899010215cc9b88c4e902f2194058889918f61ee404b857301021e140cb91f3016215642d985dd114e22b48ae88d1104a205c0ac928d036e0d4405296332422151c2a489570f6a127c350810504d61b743468c74902f025c040857326e2205a412c0b118f920760588c7a9033057409a818a902f02c462748038d4e2ea217ac8030ed5025e412809710ca02c417a84e322be206463c88171875206617a809709c6457c3dd85c5229a1f344328197016231cc63c85b7024e216c40e952b103120766bc8d0d0ca24cac40e925090b72194058819705ea025c3dd84e322be17148a68c7310b631e409385b70f16477429b85350ac20a1caa282f705f20d4410d92611032209c509913111e20a1242dc0b105ea1eec0a88c812522318217ac0b105ea31ea40cc74309ee15840a885cd257d1fd6093850e85eb219417a819702a24674453915d036e029404b875d0fb2139413c810a85eb054404b85c510ca02c417a881910b6051c3fa8817199e4f1c50e87572be1205e0a88816943b049c3dc85b707ea1e142b081510eba467492193c311520d4466891310f6a19442878fdb0e2618d4af0879e90b702c463d80b110ca0bd440c885b0b66467445488ab104221ec40d87b9143a19449288d05024e53a49e98af984d2548250ecd09265635aa478c1272645216e17a886501621d5c55d93090f0a467492188ad06a223443da86a10f72216c32884c10db6097c36f485b868a34a240cc819016221949aa8c7a903302c4432809705ea171439d8819157644843dc8c7b0d3a1a543448785233a490c45588ad06a221ec4688c7d0ca2130492886db139e273435092070f69206605882f51032216c6938d070f720c243a2933d11e235c242dc8190162219417a8d3d10b52066058809710ca0bd463d87570e761e142e2919d248622b41a888d10f6a1a8440c865109821b6c43ec6890f3d0bd604b8865016231cc26f82f4902f0c3c92742f5810602c417a919d18f51fd66b493c319990bd60a88197114e457495d81b6812f02c404b85bf0f9a453417a8b19163e2c5c25b86510f762c8c3fa8b1b09ae457cafc47f58e86157432884b708660f6c35391510fea4c8444686890ef621ecab4876485eb02c463a80b110ca025c3e685bf229a1eec17a8c730ac205443ae85cd102e31f425b8651143a1d0c689887d17ce2be466f84d7208a0eb4682963b2409337e2b08d611a060c248c84be7828e3334665812728352be625b85bf229a1f34143949118ee135c2f4904b0a6a14dcaf2866c943b12dc6b783ad1c66411426b8d66902f02c43e685bf229a1eec639815117ce33dc1d684b70ca2411471984d71a650bd643280970f7605442df914d0f9a02c42b18af905ea357c6ad87432522348443e8817199121f62b0830f024a287491e42f595f2025c2b188650f7616fc8a6887d05ea205e39d94f92242188c8f142f5816215848af84d710ca0bd49be8cca85eb173405887cd02a215842b188650b7e0f6c17a881719be335240bc56126f90bd62b081510b9a35e46688743061e049491e82f5102e1c4c44e9457055e38b243ed15f09ae1eec0a880b110fa34ce6b392911a4521f605887cd02a21eec67b86510b9a15841ed887d26fa579a43ed15f093e22f439d814129f20eac20d84091c76415c81e887d0ebe227266fc7431a252be604b85bf229a22660588c72904b02c4571409781622b8c43280b1012e209457c8c7b0ac2054443280b10b66467492193c3113222a445583512262206c63c81270a1e4cac9f487131a024e746644af9816231ec4328097104a05440cb80b10eba4674453915d036e029444c935d15f21f6244cc151233a22a441080b12666049c5f34825816231ec0a880b1278630ec0cb8151233a229c8ae81b7014a) (ReplayFast.packedGroup 6 0x36028b9c72d23991e4e1ec8527264a12720d0c1a1235a45743c093ba8edb0d743538fda8c4f10e43c591570c4d1a4e32091668c4f1a6c26687930d261e7c313876ca2a302b425890570bc215fc2bd851f03764c54ad148938a46224a899c57f0bbd224e0568893040d219605684b120ae177c1a888a70f6a457444586a110c93f269808fc8a257047446651058962344a292c1bb037a162c29250ff8986530282bc4b10bbe344c45348f38df61bc4239447d896202b42ab88a507b6229c23e888b11e53f6e8ae91ad0f4e1ea42c592c89f93229c2ef4f27a36e177a0a4c1170291397e8ec90f89ca3187c720c039041d38eea0395bd0f3d381679380df1f9135e628185010535359e29c84969ac3098c7284d578f52149ca274d53880a54826a7c05b23cd35261f68496909b10e4ac945b58b6a21346a745b5898216d2198c55b02a20d943a393b31c0a15fc1984d33a6d22412684ce8d0b551e4e3c986af1a11344e445915d015a06f40dd8529256934262e88439099a587495c4a0f8ab2283a581d5f115ee0c0c58148ef8ab223ba682c63d0eb52c9626a958287f70eb4950419f964a0fec0cf4cf7887a025239cc2850e52183439c828499e713fc9d74cdf830608fa664c62b2c0a0f5265bc4c70bc12f9eae288a6963f2a442588d4895f32be454884c71a9d2a5626184a915292be626184c11531046e149811a943b080cabc4a1180e644da433c4cf0c5f10e424c45798e324de21fdc3070ab205641ac886719e5067e2ac961b060e0d64b0c870702b21d142e6819f0bba32ec2f0857f0af243fc414887b0a5a1dac1fd86110c5e58ba0cfc30706b21d140ac88a711564574424887b267a43fc0de82e7033e1daa507c5af2aed280e409887093f316bc285435586aa4ffa4fac5030a020a7a4e6c4392c3a12723b3c439099a11ba358c4fd0ba210e426686b10ecd1a662e8921a87970f2c28b46938ba210e426686b1223e1a64349838c93775704455494b815a4cea476c5590ca22f3426088ab2c4e4a52473c39b04812396892866c91330c2467e48918a8a0162432c8651121225e43688c0912312c499c4877815a21da442c2712b85220e138954e90ff10e4264881908de1a849744877a6722196294847e906309c4370481d8c924e3a40cc43909924db223ec82b22ba223c453947708f91db62e886b107191d9ea6495fa8783133421c86b10ba20f9c97e838d0d320f0488f438d8c1a450c8f441bf836e4ce42bf888b114e4a2a057c82b22ba223c4539478812f025c03f80ae81731c6491b920f0ecd02be04b80af29a220741c681bf012e02c440c88310172287408e876d09822f9c3a2929d1a6630ea3b6c877175d02e64188819071a06fc05785c5012e02c42b4928526a604f4432887f129a252c3b684cf017121fe05880af037e157440c8097250a4d4c08e813d10ca15a40cb85b30efe176c453915d18fa19440c8814f036e0294082826b15f11db62ae85cd17022ebc5b68ba902b21d14328830307b61db49c088ab0af21762432c49f098221345048a07017310e4a1c80250172041a418c819071a06fc04b80b112e24d4c2b4811d1062219243bccd11c5a35aa432cbaf16da2eac26092cc909b1304448483198f238b461d438d812e02bca68881d012e06fc2ae80b110320e342d985dd115220849a9811d29d24f4c134881718f90e361c68097015e47cc0df855d016217344a68b811756252c5d781590e8a13dc2d785d9114e22741ec83db17524d4cb1984cf0872390409a88969033025c05784e52c710e3604b807f012e02bc0589647071a219404b8189023a02bc0df855d29a202c43ae85b30efe1774454882104d24f4c1a288171a5248d43ec48178ca254821c6c09723e606fc1fa80af0b8a06cc3dc838c8eff16cc89594e8871b13940c4813b020e4d6c1c695f48a1f4e0c287438d904a058c02882fb2c7e540a0dfc097015e534405881bf113202043bf88171032333c6838d690e32154c9bc88e7226248dc1c64819902e1dfc057889909be025c04081bf29a202c42ac838d032e16cc2ee88a722ba0d3465b810702b24aca40bc09727a222623bfc77f0162025cb2380ae8eff1dfc0cb80971132020405784df0ab216cc2ee88a722ba041c0528831036d1dfe04b8899010215cc40c80af09be53cc058894b26a604ec72f92110a7a151c0b0842d272e009432f843d2626022c08345b5895e35221c6cb6d17022eac5d6871906061d142a985af2c9248a20dfc097015e534405891f30ad206fc6828899010253cc26f91cd077e1c4c2138e9d07ce280c4dd8a07139a27dc4a585590e8a0c0c25785b327c506fe05794670162025c0578d050f7253446a68d5319fe156468940af812e02c42e68b1f015e06fc2ae838d1ab2355c2df856f0f761f342f484f71abe356c24f84d70e8635541ed86a72a324c121c6c0970b6a15bc0df87bb0b7e17a424f84d7109a16e4058838d2aaa157405788170ca21dfc9c38d611a064d4c1d68365023a4fa405088848eff35bc6b3877f26a5205e2da85bf012e15bc2f484d701620e343dd95550f9a06fc2ae80af1ad635e46848d6506ca05641ed9533112a55c49a945b5871a2c7c05780b1102e333c5d68d071ad20c0c3a28cde871b025c1c696410b691dfe1ed811d10fd16d60df80af163e02c440b8ccf1ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x36e2088c11105055596344952aaac71704a374a03906e00c42848a028ca718c402486529c4f0444713556190ea1ffc033552baa563ce412b8f489ffb3ff412b9006aabf09941289020aab718c4329552faa5e552e12a82631ff950be32b942f00cd2f16aa58bc4947b28f404f80a1147128f651e809b1581552e04f8a70aa5f54bc3cc952aaa5f404ca97952b2a962a9e553809b013e2f2aaa5c6f70f9609eaa99d053080a411aa97d013046254bc80f876304aa409280fc255203d54be12a9016a6b341649ac9052aa5709a412a9020a02754ac8094aa7954e028452b552b84ba093c79c5013a026095479d4a03940604ca098c5090062044438382b10261446603f9118aa43079c04b5519ac660092483c0850479224e0aa9198905f0d747ed482b905e241c415888f015a1a9c449546f807a51baa86c1f303de057c9795505a58e152aa81c27500fe0412994d329275553de2a785af28871d1ca2154e18ab212a4a7094cf1116223c45389030bb615f497254e18ab21d0c2c3857b11f553567438e8305ae3992983c787260d4c0e981847aa9a7049c286542786ba490a5f3cbe72339054e021815302f14bde19592f68feb16dc3fa414182820f1a42fc5b7024e06c23f1c66b284d0d9e3f1885f06cd44a62dc809d2251532691391cea97f170c2d55491834e057c0ec81d0a8f3057c0ec9510a8ef17144e654678aea47a207ac15f03b246c407a920ca8c34a542ef545f80c258aaa2ad5b1112951162a28426a86f169c2cb84df078611b2a13c5710859506e24586bea7ff1eecab286bea3830b048e053fd840607fc17952098c2648229fac1a70f1e0de419a4653842a538432950ab8e861ea2780d0ab080a3c029f6c5c1077e11aa9f5c0852269496692c85dca7d341e491c53e38e320c3cae653e1850e0dac8fc82cb279f088c1ce53bba2d219ec78e824aa75f034c0bc53a38406080419c44518a020a72204c4510d8e10229cbc15f039d28364df8a0d0606273a9cac08f01914e3e79d80d31ddd0d561aa8bed06a62fba860d0bd21821b1c85f4e7f8ba639fa9c3cc6117e20d7c62753838dfe09ea9c0c1cd2b5546ae1ba91aaa6ff15bc0f38970a6fb188c23284eb27160f3c01d87991e194dce05f94ba9fc73f8c15f95d2a0ef0af483b5369855e0aaa9b0cc6b26bb0d145b050f7822e43dc1b5829c8d5f1abc9b6526983b249a244bc0290c22101428483bb112e195a9aac15f03ba54429a3c74323114cee25d85dea6731d2487b533586a24b92999c53525154a3694681d482fb04740be5329a482229a953c55925aa549a039c16100e644d281ec5590e8619448c493cf0ec905ee0aa830902f540be9d187b4a01b14f4297818e9de32ef43c78757066a0b7446542e185c2409c12e8f3e85c30b8480082631e7d0b861a2834d05c23f5c0d78f3e85c300e4a0390412652083c1608223045e08c4817900d1de240f43838eab106a45dc14082e1254d4ca63129325a07e09a479f52c388861a1c2d480949fc34b0c7eb82b71fc14b0e15a82bf20811f8630e83d48e431f843904a6f86360c7c80c447581ba11d45374385a5860e12870c0d71e753d3e870826904ae3d3a141c2d705054c8e18293eca3ff157c8ff531d8ae636ec0128073084d03d607a93158346073a988c16103b202ec0e7412f822204ba2b6c56d266e13d22b6c5710ada13d2984c43f093934f62528d3ca60b04540d652fd8d4e4902974c5af0b6216cc5e252c983fa07fc11b52bf8ab24f8240fc197103e53a295dc5b329d2208445485dea56b156496b52b383c24532955c4bd013e4a8690d9295a91a03aa141c671102254142f68282a523184c202800129a60ee28c4c5590ca217648c48764a51b15d4945c191031a012c01994c2a50b140c27e814aa4c71d8c7d2522d8ad204f4ab350df82be46c40e7810d0346483283ec043004e034c0324f5b8c263aac1dc886d10693d467ad8f508eab069c3c791d525de0cd2206c755297e05a40eb41738abe14a40b9840c8e7b15a491643c78aca0f1a395c36b20f20a1c19782f305920b2c10d8219244e1cf439582430c1941e61b58e4e8d071a0c12542ab855641e415990de85570a8c155907c9c7338dc71c85aa9b0312c46c0525fa49e46bca93524f8ab21782920c88b235a224a3b4c56106221da27adc25b04ca098c7c34f519eb6097c1348f509eb741c412e8f5aa47b19149c24af587122bd457e52318e8e0b9a914c683048d486e2d884bd0bbd486608a8142a41f0214ab252018712025a899c7570f69224e23f82070a4e4c0a241c8a7235a549c455874302aa0d6caef44818962147c4539133112506f60de81bb0a5214ac2c4858b090248042415209880a0ee2902c0d115f235342628d709fc73fcc15e8fe2a3d348c40d1950ca3c707944b8515182a24f0a689c5b3118d306e0c88229073921de2d985dc881704740ba840a8a4b0d748d6915d0a49147e445915d10ed02be41580af111e147c23f48938bbe17842bd889291f3344c45391508e631cc42b388f89553306c55451d98a9e4fd208dc1a9023527e62a789f89b0715646c151b78aa24fa26dbc1a327292386175832311c236dc12551a18aba4dca8ccc30924bd464e25293868e67036c3994e4f83fa393a8c8c56126211b0e36194d4a30712b4a2f4e33894a38ca6c0c4c70986) (ReplayFast.packedGroup 6 0x1e040aa92f525ca322448087d78aca466213fc0c104fe1f4407a836d06e20dcc3e58c6f195629dc62e8cb324ae24148e190f915e247ccaee427f8f9e1f5a060c7d10f9e0db41b88373018232a462d8c6d194609fc3ebc7cb195d09fe2d788c719610306060837306da31c40bec34516cd0306060817d01ea0db41b888ef04fe1f5a477c4c70f9629da13fc8ef24ae09fa477c90523864eac425c7cb194909fe3e58c6e82fb03043e887cb195503063e8836d06e20d443a1935d018223bc62c8c6b072e495c0aa830904fe1e04480927b11fa311440d884b0e26192491882e3042209f411f817d059923be07a836d06a223bc6348a71207b4b9c6dbd1af21f123be3a1875d01ea0dc41a885af11de1e0447d84c7047523be1b68371189a055418493c716a903063e8935d0e861f3c07a836d06e20d449ab8a67189a26544c88c6b18d22b84263815f2756229c47791ad105615e43d48c6718721a849f5963318c640f43288713018236dc0e7849b034a13d44268024818358cc4c889950182030c012813505a20624119952d27df407c7a3535d8ab2154c650535786a24b9c48291c30fa203d49ab8ca1196e29c29abc3510f021d0c3e880f526ae29cc51d85af2966057c9f58a6aa6af0d44973890523861f449ab93ab26ba16dc5b05357898e1314576935719114d761a892e7120a470c3e885db26b94d5e0af93eaa42b0d0c623520b868631228f4c0d51da9437e08e93c8937704fc90a49b38f0226ca4c4c98916cd26ce97291af28f526a61a18a6285cf2b7c1738af291c70d4462f8b671966238c4cf42e7956a344c578423b94ca290c6898a7681eb08ec1b980f50fa232b207ac23b06da51543e5878101ea08ec1b883510fa2316465581550e8e495c1848561120223f443d884b0c9248c410887cf195247c4abd8c8881eb08ec07a87d115d908ee17380f506da08ec5708add068603d455a823b85ce08ec1b6837313522d441b9836d04760b9c4d48b6706e60db411d82e713520d4413f8b54935346744cf88ab1c12206cab48c38933f31c44c4c34318950b9e1b687cb047603d41b987cf131208ec07a837306a20b9c57988e316cd0b9e2ac823b0e8a077c13a80f506da0d444cf8ab516aa2d8c0aa83090f02495c47e89010c9219444258b592b460b9a4cfc5590e8a16cc4718ae115de1e04a5988fb15ca127c257808326ae2ba2471c155061246744dd88e293132bc46378cb31c122d9211dc37104761f5e3e58c5c847703d41b88adf06e6317c1b68c4d0f020d449728905238646745a940f586da0dc41b983512bae482cae187d7131203d46268c5f18ba26343c087430aa647a42b794a118b103d64c487d72416570c0af81df2bae46c41b6837106a2267c2d7854f13521d1ca2189950f9e03d413a823b0176437a4d4c37302be077c9058989236226dc9a99633026a009405d9502933f482cae9839703be57149a94989ab86057c0ef92112bae0db41b8837306a226cc4c48991133e24f43a387810aa216dc47d95cd13511f5eae1815f03be4844aeb836d06e20dcc1a893ef136626244c8899f127a1d1c3c085510b6e23ec9f787d713514fbe0ef815f2416570c90895d706da0dc41b9835128ce26344ca89b7134224fc3a387810aa216dc47d87d11355482e0ef91192bae0db41b88373241631346388c6f18721c641818b55025a4fbca2ac7d118d5482eaeb837106e60d449058c5f18ba30dc3c08b5328aa48da905d20b2bbb31241a18b64a417482caee95d318895776aeb920b16a216dc1b988c71895482e1b9834316ce575c2a99257241615e2aebd5d703be057c8d8836d06e20dcc1a895c32bba155caef8c57194e31a43a3878111f616cc5af55df82be53c62b494f0abbb48444cf89a111d6321aaebc1df02be46c4ae989a9135623ac65055d382be57362b794f0ab8b26ac4d491e902be077c8d88187027604d401280bb020907de0fb86330805570e24f81df072e01fc08754bd934212a44d240f583be570c0af92112362127c1b6837106a223ec2ed8781114e26544c88c63235a03d447587cf0f5206246348c6d0d4e04749af94bd099e3192ae1c15f242215342ab8191133e268407a55c1988a0d0c5b055bfa7b60924302829a8c7708dc31d8240847701fc90893532c6608ec09a80250c0256c61109154ab5709d41ce511982be4462ad2c5c50d31568e108957aa65312bc353932884ff1d1c13f9256ab27194447e558d885a10a41e18dbaa8b70f6c25586a728b64be2a36c1250b6e4f8a983c729260d4aa63289054909f002c107427f909e09fa8dcc1550e8a494495487ee84ff055413f91b8a77b1d4c14a82f6a34720bc8d15183983647e21b7c36f2779355e3aa92f2837b12cc0de482ba35a222c35384b31aad06f61ae86a7105602b40de4585a30614b42c29390a63f02747c851ff815a12b41ed8151263e47faa16c09d1e3d4baea3694048abf157c03092eaa47b0724065405780ae48f287ec5032859209e04e874721fa05641b288271052208442594e9055a0ad4171558584620b2aac1c5ff0eb20a7417b520980564822abdc2752b7d55e603f81eeaaef0064011816f2aa106de0db88a70a46176aab8c4df08dd55be232938aa8430494a1055698ab64eda358c5c10d61559e0948a0e9b7319d4374869e850715a48e240318062)) (q (ReplayFast.packedGroup 6 0x1ae47e886a712fa20ac513496d8bae25ec512882b83de4dea3b7d4df1fa111f64d787cb133a26bc05787b712de269448784b10bae0e94303860129964ba423e874b09e21ae43b785df114e25b451289d306b620aa4b6c4b1127e0274a6f8fa88edf12c45138a3712ca0274a6e8fa88e971f1c4d744a98ae210aa23ec5d5233e3a140f940af935e12a4057890e836f05144b640af934a26bc25485d7015e1d2c3b78cf31b6e07bc23e8965036e1f54aee447d89521dbc2eb874b1b6e07bc3ea89a508fa12026dbc74b12d533ce3e081ee92771d1c4b8476f934a1d2c3b780190952007c06386011bfe3a141108fb512d626342588fb905b223e23b7c0ad12d51d2eaf8896e815f24ac1d484ff135e25bca8980ae88fb1a9c4d640af92de12a42eb89a50022008c00f8019018e256c67981eb028a11f42b88e67015e24ec4bc81271b6e384c3a588ef2aed02be2ad84b10bae256c2ed88a722ba0e940088023003e006405680af02a244149c88fbb1f661a841a8819700d6257c28486a71f8a25943b7937688fb156c25885db114e45740088023028a175c0f58019010e3ba40a8939108fa065c4a84ee992ea24ec4bc8a2f80c228ba744c6a70e8e1e8a733c4dd0cc928be0938ee892e31a9c98144a9895225bea2a89948b1f0d6ca2744a992de12a42c7857523c625c22c7ce850b1e058c2ba83a507524634a54818e92e325bc2548e85074a004401188432996052a494c10308d912a64d285d72be24f1c4ad84a9127e579c4549131114e24a40f68011004633cc0a2896f136e25c425794bd135346bc4d64971836a1a9c93341b59fb649040da89a71256153c3fa91fb0e260adc8f68984925300449e3802319e605144d286070c0224a427286b9127e26dc4d6896d8d4e3f7c7a7892a925300449e3802319e605142eb84a912b626943038601254a1ae44b695e71156206c49484af1fb2413c35389a9127124a649b8929145d25b6a21896512be1a9c82749298a9e054409392d702f2029402d8106895357c49e3896f134a0044011893b12da25c44948cf312f205140938db7235e13944ba84a91fb136de4be89a50c0e180435c8ffd12f525c62ba897092db57c44b787cb1276175c4b981ed1d0a08b41a4896c92df4f1c0088023003e00644b78e8912ca01a42eb895b1cce36da744c96f278e26948cc92a51d1146660cb89dd23324ea41ac87cb14253a262eb895b074a3a2462d87cb0d4e532c4e791a313a93a260cb836529b64c0419893a90aae229c97394f326b925be9e395f1134a0044011801f003225f44b78e890f9625ca744c5d712b60d6c74494f312ea0f6c25494c5114e222c8d692a5289e25ea9e3d5f128d625aa744c93b125233cc0aa8305278e25e2679c3a50022008c2b385c1238a33cc2e08e88a8d71efc2eb895b0f822694a3596091e4f267449f898d135a44242578f26abe30ea427f9512abcf467497349a9824a26a44e5451f9e6206fe3e784f0815f054405684b1015e06fa0dbc5b3032e12c405680af0a3e06daaefc01f003203243c65455a8aa26bc49f95e71a2616cc4d285592bbe12bc2ed88a7235a57ac3de89b6abdf15cc1d283a7010a109aaf5c781261d577eaef89acabcf579c4d54ffb8bce3feaaf3c7d11a2557964e9932b1445578e2b28fcf8b860e9400880231f9e145aaefc7cf1a254dee253937aabbb537451b55d7a9be3f0aae9c4b1095e248a908c1d902be4842a77c64929dd528651a94a1192d3f3eae991c49a1f02b47e74409895e4eac4558881115221842d7855707b610cc1d684091a1d38361d2801100463834a7c95d38e76050a7dfd0551f7e1a9c0568924ab9b26bc04b896aab8b0eb489444e1874a0ea427055c389fe0e9c2b48e7eab830784b1855a39c1a501ca7c555f8bae07b2aa8c6490ca253bc4f754a1874a0ea42de947b89b611b2270c5bd09c211b2a31c0c903ad51563e58d129e9f049c4d34d139a263d3a96cc54f25b140c6537903093530e9408e8127135228c2a21c4a9095e25448d7895ea0ef12a448f4f4f868a2532102c2051e9d0aae1559077056e0aaa699cd3324ad50b6042866b28c5499e3ea89ac94530e94a65897892b7499c4ad85b714514d761d294cb14314d5e056942c9c6725945188a371c66287a88cc1d922311e9e1ab87a6a5cf53142ef8931093e12bc3328936a4cf16cc2d78db6a053057c81451af89d219923d3c7810d4e1e9a8ccc3a5299628c2514c3a514513ff63538fde9453532c5144db7874a0044011801f0032532c0354d13867e24fa679c73502852bb63c588fc9353159c39a851a93131d2c8ea87bf28d523f62ea81a719e523bea35960891c7557c7fe48c78e9e17540b595508faf127c7598a168abf16842cd854a86e74a542ed42e78b86471213fc1510abd08ee3a787570fb103d689a857324cd03061cc87d10f9e0db41b8837304fe03046548c5b18da32c46898b62818303043e8827f0b8603d41b6837106e60d4411d815f23e60b9cae08c6a85cf0b9c6268c7118721d1c181929d27d6318a173c2e7135216cc2ac84c70bb6229c8d692e713110b9e2ac8b6716a62d443c0830311fa19449f58b5884771d741a888c704760b9c570423b8eba0d443eb823b11c51f5e53390f9115631340aa92f50fae318a11dc75d25ce36dc11d48c798b231ac6568a7315da) (q (ReplayFast.packedGroup 6 0x8c00f8019033e1d2c47780688e9702bc03580f10bae26943ae87d90b663c9c477896e89c328244af819f13ae48d41a489c4894303c403580af0ab2269425084af0bc2229c3b6899c89431e84504895f1146229ca6f882e81d7026c07540f18fa226ac303860112de1ef435c806b015e26942ac80f112560794ae985e1114e457444584a1124a537c24044a1aba626b44a5890e81e315643de817102a203c47e795e3094221dc9e188a71156222c8d6887b09c228dc4e58a1f0ca246a492889dc89c34f64270945b13ae46a44e244e193a246a44e044a18eba17e42e494ab12be25944a886a70e860f6c23f8ecb0a5903c60b880110046051449f81710ab221dc45388a9226203c40dac98d27b226da078c9b7135a537c25781b480d703c4a2a84a1125a252403589e71c1a27940938011004605144d2896b0f7627ac30386010f9a27a435c86a71fbe07847fd84b3123112863a5896b034e231a0eec4ab094212b449084e1124503c64b585d5015e1d740af80f103ba1d2c2b792652ba11d2e03589aa83bb25ac47e80f192d601aca2a89e70f761f342df89a528aa27ac4f486a70c0e180435c80af03ba27a43ae80f113c217e4954447f911a2404a2d40f1a566489448c874b1e9501ae4b580f128aa01aca8a899480d751544ca806b015e15644d283a909fe007c00c836d08fe077c276890b0bc2229c455881b01921e349798973029e2454a8987bd144e24ac3e78e32922b0f6c2ac85c90e86227427b89a6921712c483b48f3a38a0b1c28b46eb85820b0c28e447f86da5104052806b09da26941d484ff2a261ef497487cf29be11fa035c96f00d6147e1b681bf83be56aa035c96f09da2694035849f0962128cae9814d124101ae4b7851f0dd60044011801f003223cc03580af0ab21784455881b2bbe175c1d283a909fe2514184817b2a2614240df90e291e725bcaef851f015e0044011919d028a22ac40d88f314e24cac48a48f3a33a22ac40d85d72bbe02bc1d484ff2a265794057809d0f9e13c479881271f220c244ea451f8dd625bc2eb89a500220ea427f8023121612c42768935275622a4a898861126605144939129013a142428f46eb92de13b44b780af134a24ac37581df125e577c479492f815e15642bc8cbb1156577c43d910112891bae8cf86eb11e72754a1e89588dd7478429b919f0ab20e941d385af0af225143a283092c2a127c25784a3084a257c47989548af3049c96840f192d625bc07884ed8b862bb2078caed133a0ea427f95130af216b407880af134a24bc4d180af0e8615644d280110046007c00c9475114e222c276898d0f1a0294a8386eb135201aa375d2fb0dd624ac4d3946d13091bae2b989a089db24fc4d280af0ab251d418384a3075213fca8985d70692120c4958573134225ec3758a7109da4c7a375d35f035e1baa497c3a909fe544c2ac8a31144e259421984a328ea22a445588612262206c91b89cb25f6277499589390ae639dc05084528af303c405785590baa1d744d295f10af228c45139475115222ac898881b12ca48dc4e592fb2ba227740af932b127115e6af880f1015e26943a185590baa1d740088023003e0064497897512aa01aca3a88ab10f626a4ae8894502be15e4241892693534bec4a0830d231525d64d388a3115244c491b88ab103625d497d898492eb17543ae95d1029e057c4ba892a925f15642ea875d13e625345009475115222ac898881b246e26fc97d95d1029e057c4ba892e90b75434a20447f815e156423f8a1710b5262645385da91fb0de40d3801f0032057c934946281e31e3c47e80af0ab20ea427f95130b861ee407889f312aa288c51288a3115222ac898887b103648dc4e192fb13a61d14183932b23de1dac49994ef142903c63dc878f06f2069c303860101e21af48174975824e4cac73089ce92e728644a889d1265624c2078c9a5015e1564a3a88b3101622ac40d88a71116128c3dc878f11fa170c1d484ff2a26175c052950728521a848ea93190a6a15248fa80f113de28644a88a1b13a24cac886893124d2247a078c3a5074e25cc07c80f1084d25ce27895ef03e511fe4d28a17285211fc1ed8a148943129c250891e918f173c1d484ff0b7e445a3a5c949013a278a204c39b1f1102be4d787c9135626bc3a580af12de26244db40af92de26bc05784090e96268c4d284a30b6210cc4b988c70e8e52dc3a38973094616c42e486a71352156c0aa85db11f6229c2c1889d07b625d24d4c97712f7155c25185b10bb6229c4459507014a51e44954977925626b4a4f89a0918f128c463898c92e7128c463835112ee26341ad897292ef128c2d89441230224ac052855b0bb6229c44592412a0e1a9c4bac9a9134125ce0ef899c918f17541d280110046467c46391ab0f1a3a1407c85670ae226140a1892b127e269c4d081251fe9149e25185b10a42149c2ed9345252525b6052947890570294920474b815e268c4d7874b0f6e26b44d2896b0f96128c2d885df114e26743b689b688fb020489b4409815e26bc4d2890f08fa102441587bf136d20ae258896b11f20d743ea899c8813269448784b10bae0e941d384f10f9620ac056897712f625cc51487b704e610249d5897d12ea22b43538571084a23449d2482b8f96175c2788019003e031c4d2890f0962181c300896d0f6e) (ReplayFast.packedGroup 6 0x2fc4b580a51356008c4ce89ad07520e9c49f81970f6e26bcae688a3256a03e445388ab115a14ac24a95ef22ba21ec46886a1134206ec260865123e20e3c36f44a1935a0044011899d13560ea403483a7092e127c26789a3093a1a8497189a1094222b446895fe8f070cfc4ca4087880a3c62011c011135601a41d4802312d6021c26a92e31d6602941d2c92b0ab6054496b893e810f008c4b580110c02181c4d5806907520e9c4d085570f7a1aec3b789b7092a03ec07c84cf134616c49d9918f131a26541b5839c8047004403480bf010d004600889ad1356243c01189a1094222cc40584c7010e029449f80eb84e203aa076c1db0739008e4d6890f04e226ac48789ad098e01a41d283a7004626bc2b88783014a24fc4ad88b928c222cc04e880b134603b426494128f070044043c7bd0edd008e00889ab135a243c263924f1166202c49f87bd00d2181c30086bb0ede2064052910b134500464ce8087135e0044011893f111a26843c1892b03e60c44af189a7028a049c7eb488d935a26ac48784c7010e26bc92788ad11a2344c4ca888d00d20ea41d386510dbe1a8446384948f07021c6898995118e57ba043c08711d6269a043c5050f06268448780110046006449f88ef1256021c0a281f3145d23be3008607135a26ac4ce878313421284453915d1a26265403485d1075213fc1d38e85131a44244b590290d761254a8984f48f0750b44ce89ab11d6269c65d893f1156206c45491310a9e24ac093878326461c4c77c898c91d70e94a6548c7935e26b424f89ab121e267492788b310160ea427f801f003224fc463876f014a031488695131345231e49f87bd0696267245cc5df135522364ce89ad04e6243a442c40507750d561aa93868eab0de43aa488380563d6a432c02b25210fee25b83fa905f1584abe46278b8a189a2bcc54f0af105ee2b0817a8263185c098482d83ca540a3fac55529a51f5e2d892d885630ac471347838aaa1fd2357c43f0d5d00c630b803089031e44240447782da11da3b7d4e300d11db6a7280688e97024cafe47318b821cc2359c6b300d11d0651080688e73171439c42858b8a0a1235cc1552b29087e9fe821e8aa7170cab943fb8aa60fea313ca210c4d19ce259894a8a1f154c28745f9807a33222c6c5d1139915fe25f888289c312fc44244a3835655fa250c557179912063a9934088ef01d43a0435d86ba54d21f0c4bd25410f2e0ba8066870f0dfc0608386873f17041e541d18baa16ac29e81d086b3128c555422d8402002c00f808d227d0776a9681d3034a09120dec46f09e606e61e18470836f05acae341b5a3ea15248ea40f1829600940b088ea813316dc04c812b036102c60b194f0815f0794ad5406b86d656aa034c06900d61f3c4ce406b80d21f344b7878b00d602bc4d283a909fe02c44d5855901e208b44db874306ba585c0da81950afe162c0cb85ab20ae23ec493890d0b8a1f5a0dac0af134a01ac05889ab136e0d742ac9297121e25bc4d280af00d601a405889ab01e226dc9ec835d0ab24a5c0da81b7050e0e240d9809703da47cca4f87d70bc222a489889a3037206f41a58958837b46dc8fe95b483730d2c4a841b7869625120dad2a5121d03c61a3834b128102c63dc806992de1e2c03580af134a01a407881b50f7a06dc5198a0912be02c42d989232ba6219447c875706b2316a0dbc96f036a1ef4078806900d602bc4d28097036e28144a6891d0ab2120405692d70d420564b0489ce836f25bc0da87bd01e201ac03480af0c0e025c4d28601121e12cc35e9609135623e41ac898c836b26b44d280af00d601a407886070c021ae449f89b713561a9c00880230ab221dc24088a7111646b4a2d81b5121e268465f95e3036d03c603486070c021eec35c80f1037201ac0d980af134a007c00c87d114261a9c04b80c7123a02b47e141b98fa22822078c06b015e2694078838912be259404b81bd121903c630386010d7201ac0d980af134a007c00c80f12402031c49180ad2bad03c603583890c0e180435c85d7036602bc4d2801f0032025c06380f1037224949ab94a0837306f448740f18712025c3ae85f91f7e194450f81bd123d01a603480f10f7626aa078c47700d203c44b7806b036602bc4d28607003e180400c86b9037228cc51b88c7032a179c1f08a1b19b224dc0f380c703ba248c056876e8373181c30086b908ee01a4078896f00d602bc4d281b90d4e28d42f389a5015e01ac4b780f100d211dc30386010d7206e43538a3512ca06cc3ae801100460f842fc8a1f095619441cf95211c1a24e40a28a31024e3fda1cfc06b0366269400f8019018e343c49241b9836606e451a85e7073e0f8450f41b98e860d740de9423120a20b43a181b30eba1f642f388c7073e06540dc92610a5234f41f08931123e534450a447780d203c403581b3015e26943038601141228143dd8a130d721a9c2f3839f13de0f86a7a95ef03d10e7e3ae83f5095619442fc90f080d303c44b7806b036602bc3ae9455134a17241cf85d70ab2557c25087d909c212bc2f088a7115222ac456913110f623440348909129a065c2d9874b139e1d140ac92b52aa24afc3b28a0d23e6280427b87170e2a22741f0847908ee1b6c2c6867311721e0a3a5d2352b8626fc91b8a0080d302bc035896f01e2175c3ae87d90022)))) (q (q (ReplayFast.packedGroup 6 0x28a60f29352944f14cc29a8646944b3cbc76c81751ef913663c5833687530ea426c4a23a12e09547c24a219f02095484943a7874e0ea424a8068943f287c510824f04be419a510d07104ae417250fc25b04ca555a50dca1b1efa097c7c94a1b84d2097485d4a19851a216250bcd1d1822305c1b08c32942b0d041a68b9c94271e2c9144a119efe096c7aa44d9874e13640344a0d93662ffa010c00f0042051450e4a05ab2e2fea0b3c759059a082410d814502ce0be24f9d40904ba093c7bc42a393e60a8c7f649f3a1660a8e15a82a31fd527ae4f58dd904aa39c24f5c24f04ba37523b6c76d049e097c12e8f7493d313f4a5f44d989b2125a4f3d565207d27969fe937300d249aa4f1c569139d2786ae382fb022e4d9a4eec9bf2609275e25b83ad08a92756ab2902093a7583c62149d181821faa4e7c5c313974a7c4e549cd8b861472427c247048a17d442749cba5d647124e2c1190359270e33a86e31e1d27062e183c6937f002ca4149b784c23a1a4d7c08303d526b63de8b66935709ac07280d91c0926a63a29188934f09547a049a5898e4eb487c49a3898e4a5487c49a18d8e3d1a4ced1a9132b058c8c1498d827e06224c2c1a7066922de2ff88b685770cbc967833485670acc80082bb1fad0ace15982b51fa50af64c282bd056e40024c2d04105664022152d00320760a94819497ba06229bc18e901480ef079403b818892ef0584508483b851e1c423f5c1db02be4a3494347e78e8a50f41849251023e1fbc02187e70fd607c441d82b11d560b924bac343188125ce13a863a900f077c06095aa816b02d43ef880692df020c8f3496b8afa514a4b2d4850311256e4ad934a92bf063c4adc18902be07ba1fdd64b07f5256640d86b9023a05ea19fc651098a1b7a19dc33f06920cec5d0433f96f60cfc6614955828e0e3c165495184924e7c12381ab0b55252e12384a3049120ce2e193b080470de4011444b811a032206fd02b1de6037c7a24267845e119413342538a96094c4a543cb80c620cca8442538896152c27e80fb01e6094c133c68f046210b2129c0f71c46094c13383cb29ae38fa225c0f701f6152c2258e36929b17cca9d444b8a96252c07d859f0b2211b4079842701ee36b471a84010896320a4a5c0f71b911c8e39187109293171423749458c3a107c2a5866d127f159c1ea429185221c4249cc5c10d3124de2b3854a926b170493f4933926632542608c82926712d425e8a6a9263171423645559b3e4fe42a78555165d102e260840b11d924be0049316925b133c24a492b84360bea493c12d024a2c72492c00b25e1248e988927c924304a45d5491f861e04a438c8ff2922b187430d91c4921f079465f48a58b6622920c5d20d03152436028945088a3140c228490b80ae0bea376c1e726a5113622686ed1d8524260e480f903dd23f629d853d05ed13fe100850109fe19ec312860c91f30c54463c85510711136225844c917f07240f648b98b4216443cf47839ba60f2c12e8e6e89f313f428184f8879723e46d788b91c9222fca038e170052088c1188e631cea39f402286310f0639e420283cb0fee19c410b82d305ae09347394783808a22e472494071c2e00a427e868f253e0fd415082c307961e0c73948bf91f222e472485a109fa14e429d85910a5e3a0447e82230462398c73a8e7d0ef218443b188bf26921a3c463842c917f39f43188daf008a22e472485390a5e39e4215802b080a195c45f88c50ce21ff410b806706020b5c66e82c11ce523f673a88f91b5e385c01488b91c9213f40ba82230462398c73e80450c6218443b188971cf21a3c1fa942e91f322e41178e488cab18c432a48ef8c6a23ba441c405110523be28084ff0c324e62475c6e90cea1af21c2c3970f660e121e8c59f09fa16441e848c788ca1e7a1e8d35b07a122e61318dd2911b14bcace478382221fda3b6c76d04d2095c7b3476d9f0e095484c46ed889e3aea359c5f30bea1aea226c44d1d7d199626184c71afd007e00c801f0189178e2b98085233514ae29584bf09762a7a295ca9d098e35f2292c593092913362e88539091e16aa250c54505f10aae9b482aa874b3f8c15a82b3056e3f92194c32923bd0e4e3ec87730f3d0e3e08b8144829b551c7c04023834e4e4a008c01100461ee44db402380d200440a684cd13461364487893f013a134c4d0802313560e944d7838f133a43fc4548861114e46b41c9849f24be265427689a72b160eb44c290fb25f6161c8d3898c872701a4008814d09b20ea41d3801f00320314376414d804626ac00884a1029a26bc33289a1096a0e4a0a6c4a1071e267400886b3136e0ea403483a7092e008c4d586c5029a268c25e84b5121e25dc05f961712d5128600886b3136e008c4d5838f133a01a41d383a9092a1a8424b80a5029a268c2d883a5135e15643a185db114e46b429290ab2a4e1e8c4b5835b132a162c05f898d09da4bec487893f134e261409693c8874b1f1c00843938e82268a1c7c7cf0021008e3e6801180461eec00840238022008c3e8899c804700443b68069074e0ea430386010d76125400c801f0ede031449f85e315da1e0a008c9ad00d20ea430383a70c0226ac0088023133a0e3c35d876f136e125405280bf09aa25ac4d0852507250e3e4d5801100d2128405280bf12d60e9403480110942) (ReplayFast.packedGroup 6 0x1ed2516c3790a924bca19cc379034e0ce2515c16926a1274e00a815d270915fe282857e90eb17fc43a4995823a06bc64e934a911334bc69f8d2f1a6234bc2558d3a90eb181435e4867817e219a413c0bf238d1fae32082fa8aff04b44e9451fa712030c01243e1817601621a4c37910b50afe1a5806a82ff15fc44495e882cf50dc465406b98f2001e5af87cf000e147c0bf8995000e147c1f087eb192201ac53881670f7a310c653882718ad059e4ca83e100d6001c28f87cb192229c425e809d0fd61ef490d92bb115621ec1a482bf1886059c65243499b4636840b38ce4857f04746d28ce7056a0afc94c96051b1101ae1f087bd0692001c0f2806b0a3d059e2ac81668fd754545fc8c910fd61ef41a4c7cb06911fbe25d84b51b091fae0b1836b133a46a48fc828703ca29c404e84bd257604740c78225059118560b081908b7300449354077827601da2c1ce850fd5147e1a28c6887c31f4465042e58bee19b2109cca704263262003c7d1000d084e3538ca2800f001c5af40e9813a0f82003caeb0f9e28dc109836d0f16069c199827d066a1ef44ca8c911942001c28f8ca30f9626546488a71013a4674455881b10f6229c4248ca718ae05546528747061249443f782e50c92016c108823d295e1a347c94007a33a22cc40588a910c2156c2dc919f0f1a4bec0ef80a514e2027425e80e900be018402e80eb145628b40038ce48777560427842138f9e28dc3de8ca1077607ac5378a710ab626546488213028e26546488a712842310a109c36b050e47e4109839d0446065486f82c8877732843de8a6f194228dc2c1836b0f7a328c4ca8c910b721f2c9ce871304ea329c652919d115621ec2ad8743268e1d94324836b0022321c0418e4f0481001e09293c9265a16240cc819b08ae001c30a8875077529be5378ca6953b16942d38332946f28dc6344a6b814244e251bc34516bd2806052882c933b0dac4ce49ff86e20e724cac7d1088e25e6650802116bd148e9d08cb68a4306844538cb70a461484915488f8b664f52425c5950b4a11b2304c609004900861a2802116bd1da60ec919e80430084634464582be45eca8c436784e25182010c02105e90d2662b8ca527b2329a17ac34b18f106e61b392e482cf0ad415f939a80433244010951517f21f2c0b3836b02c606e491a8287235247e491088fd132a46ec32281e514e20dac143832f0f9e084c8b385a705ea12746538ca51946228c453915d111619cc64c42f580a252520dcc7cb02ce06e42d987cf19460d2453884c70bbe229c455915d111621ec3398ca5188632642ac874305ea19243288c870992178a1a4c36b015d059e3e5816703731ef46534167aa2a059c5fc417faa2a2fe20b3c7cf18ae16cc3a393b327b2064c2ab8da10d421a9c6c388191b3500865af8c69037205fc0b3878b004206e4575817f0bae32440f683490ed24674453915d0fb258241bb92e1177a46f40ca868117f205446528011012e1ce453886b7272232623b4c5c50d361ee48908713233a22ac43d884b0ed2509c6534769985e1da4618484b909635ba1a4c1b900422bac1a48ccd184645446b6402182fe2bac0dc802086930d246214021992200840b3d2fb18860d2463c40218b8a223c14393070e5e0084890939d05960d440b3924312f24442447c7b7109635bc1a48ce6909731e4a138bf8905f12bc92041b995d605fc64881b918d24bec1a68c42837331a43de8ca7233a229c8ae836b177a1f3c2e285b31946160c14393070f96084c179939d0b4e1c4c41792db014a00446529347190e11dc10d88cb222206e2417c36b0426169c14382f30b8a4c1c5de897920f2086c10c82c92222232c01d84708b072fe462181512786212a0bfcc910b06223c5af890302fe315a3b4c7430ed105fe0bf834b1a4905fe1a582a102fe17144fe8a011ade20bc3db837927ea35b4a1e871322421a7434a92070eaa27ee4a5853d25e520be4ff89fb02aa4674455881b10f6229c424855b0bae07b461192d70f6e35b44178097024629c405387e682ff05548ce88ab1036229c8d688490ab61d1c63c830526460d6c8d38be702fe48c408f82e30efa5504a844903958a0d2c58e488f96be2bac62b919d1156206cab48c428b0731a43c587bd14d6069c1b6833304fa223c2c18d1b17ba28dc0aa919d27ca0c2445388ab109221ec40d82e50422240c170488f8f1632442e28aed0bae1f2c2aa87cf15d6223c5af8c57233a22ac40d887b114e21241b6878b034e0ccc13e87cb02aa1d1c652830905ca0844481c39b2ae9223e1b681a7066a4e8c8f081d303a208b496380a5086210e454e8bd917b62f3c35384af153e490444788a71206176c2be930e953b02948ce88a711162a7462d8a9f1a2d2a768ce88a71116029454e8c99153f1a9ca664a9da33a22ac40d887b114e222c6d08d990fde4944a67805b0c9236141e1943e94d71ef465387cb14d62a74537ca9f14de303a54fc33117f12a765ed8b8927b22d1a535ca6b165529be9f3924294d72c249ec8ad6946f1f2c3de8da48b071ef459645818b06160251ac08504810bc6178826504d23d62178cfad04c64212177c2ef05e2015a2c0c581264128ce02985390b5613349ca492783fa080450f4921924e248455e4a318ab64962517ca2f04b6528a517d07504ba3d7a384c7090eb5)) (q (ReplayFast.packedGroup 6 0x3fbc864850921b5277e2a7951c8673080c100833913bd335e10093c111b1302e0088660980f1cd42b3912c95f713046394ab78b62027c1b94aa9898612f46a34a7f8612302a205c40b02ea47948c4496b8e8a366a3b0ccd1265e334a13fcce319ae301c53f8afb04fe3382185c0d31c0d04be1858ab705fe2ae2014c029025d0c2e182830b16d117361a58c748b931d0c6874585869629a2066c5cd02b21d14066933c86bb2aa41ae4561861e1a9c4b5427f87b612b42e4856102a202b48ff827f25da1d842c2480390062eba0bfc4330d4e05fa7f5c74d0d7525ae2b087431a1e1c644b54c2389c611ca60ec34b16a927c61a58b5092a727c41a58952968f308c1a58b46968730741a58b429fcb2a441a58a4c96072df45658147123d2bf65818afc96432b5404b8b209fc730a41878c049fbf17d4a244fdb8b023202615c04f02dd0d761ae8c2b1a193f4e54d8a710e3229f21aec35d1fa53f5e271810e9fa752c46064ac7828e2de4563891f17b13f46a998ef486af0d2c1ab4fcf86962d6a7e2c34b16c53b4e06e80e31da53c8e0708f229f870d2c5b24fbfaaca3bd27ddc34b16b13ca67dd8f2901c23f427ddc0db01a63ea27dcc1510ab64b5a7dac8c70625239630c8db90c6a239447540cf811e033a7d9cde113d12ab61ac8aac9ef304e440a4f75844a04227afc1c503d920ee015883a895312a4275416582ca4c5273cc67b1cf13d6e00993c49e9f0dac12348918a922242793ca690696290a6d2cda516c53c6652a834b15313c5e02280269d774e7c35f916725de3aea789c5670ae21a3a3f9c5950fe53c3e2ca931a9de7165c9b24ef182be075a0e9c1f303a53ba663d8ee386962d82765c1ef11c53b0e279884d09e93aee31f84969d673a04789452b898a14aa14cd49d05313aae29a9444926f13f449b4e858d024c9a139c27316c524d60fc89350d1d3a062ea95049ccf4b1c0eb4b2396460c24686470f865a1c3c14f47ed9cce2ce2051c0890145031e0638e810fd9009e01380649d03013c0634e7d897a32a2420d52d1dce3c5c0d38840825f05d40974e7b8cea39e644f878b12a1028e01380d3014510be16c8c5a814753fc21780a2889701442254aa58dce4cc2332c4bd0cc90d661ac8aa49cef040427a4c0985b24a3a188c311181139d66ac8d69075a3532401c80317650d6e73a953917460d6c5bf4e7597262ecc1b08b8086a72d5c5aa835316a539ce5ab835796aa0d5c5b3427396ae09cc5214e71aa622d9a706ce0d195939be04b8ac89ccf290c731c0ad16b939865a58b4d0ca22d0a724cb65156a0c245a94e378c1e556a719cf2b1e8614247a64c159a56025c60a4e27aa2e307a711c143243256b270bc7990579384e3e687d104f538363538c9a9bff133c21c96430d3137661a5809b01422a4a6eacf51281a55748be4dd385be1a7a6dbd28b03a90fee1fd91b69b5f0d2c63b45cb827a232a2c0cc7d0d4e31da14ac753052a49ca23fc7430d4e11fc1ed858088ff1d0c2e5865108fe0f6c8d04da5869631f22c1c37127fa17542c14da3869630ea6d0c34b18f5367e56e834315c1366e181930a9b330d2c6404d8986962b8a495c7591255355e29e853b1aad361e07b823e8ed71d14183876a9b0b133c0844c438ad2310c90b467d8cfa1af23b3c5c50d361d9a1d4c069017e0ea43b74d7d80fe35f26bfc1a503ad35f6a5a963c9adf1d8c7cc4c31813630c269fc5c508e129ee0058a7a9a7b47440fc4ae595ca1594a2b482f8ec64272336c6a7105d105e20b866c960b2c141d68b0683ef07dc41e4d3ba69a109a698c4ab2bd929ee21e935a910b29ec94d449b874e126a41dc61311090446153811086731e3c19c47918f2220ea391c7490e451fd62db87f49757001c5d5439f8ad20e7a357c4d30d5d34be2b091b89a3b0ddc7784d1b8f9a4ffa68bc5d12701344e2e894769a1f04a49f1427f895a09fa1d7c307075d0366771938f01b247a2567c15f13750c461868311159d2b46183831115a133963ac8ce499e736ec2164ce784360bca672c5450ea64bfa1c6c1ab087a0e3253dc307061a29ea66ec46929f1336614692ae922b2454336411b826e046a0bbc30b02ed332600981ac994f1a6c26e8ca727d932fe2e8875920890f26306873707920a0a244c4890a95329e21e9175077e137409b931c8317057c0ec91b1031532969058c6e9947020c8a0439f827a0e7a33ec8cb0cf932861f6914a993b159c39a94c89933458433e4c9580a6124c2254c698e9a22bc8a192dc979b13b439a81a709fa17543c58bcd0b8631a2304c15f03b246c42ea81a70f16303c98885ab0c1211125e6c78b034e455c2ea85c3034e13f48b694cb00761cb42b38bcd22424e2c16f955d115e183432d8778990f00f42144c83a2924fd2634d4cb08d24482604cc0906162b62434c8690595315e2b993d6988755e49364c3380fe49b2618c0a1154529b60508a6c985f168c0eb4c1180220092607c0bf28f12fe69d98c4c83271d1c0c940b58b12162c0cd8199297202d25f3c16100da06425e6c78b0e920a3c3914b2f8b8a472a434c86905912cb626592b888d722bc3bc43cd8b8a44441e6846a963b1ca4a914b0983b24d4a2dec5bd099649fa575c62308512b5e1158a9e95574fd49779440953f1d5c1bd8e7a94df1d5c1bd8a36945b28b48ea4a378f0a) (q (ReplayFast.packedGroup 6 0xc0c2ac93df1146001c45585c310f64de438994570f9e159459a929d164d030e206807d0f960f7c1b681a70f160ccc0be80c30f9e2bba061cb0d111e22a4455913110f62bc456e9237000e170c2ac8adf29024de494e871315c901f657987cf15de103426385d507be069c1b687cb0f1a029457882bb114622a48989237000e170c3c5833513d21f3c218820706e613b427e8861011a0ccc149816b177a16cc22a80c30d321214248802515ce0274074845704d61a2436a892b00fa1e7c88994ec87c71aa42f8815b07c614b2206ca3b040f1e1c38b817d040e1e142d9834b0a5223c4295891d024a46741a193cd285628c4455814f19e2342c02d91f5034e0de49ee840d25e619246c34529840e1e142ea816b06f64c6429481a70f1a02fc3a687b913d219fc49586bc8e9b1c5c3c3834b0e9a36248ce88a92262049415f8a0f18fd1d36294878d017e081c3c2931906f605ac3df874d190514a6103878526321a843ab816b0f0e1c5c1a588f1123a04948ce8343114e22a44558d2b111644c443d881b061e4f0cab391910a52349438987b909fa170c6948ff711da347c8e6856524ee34849498d22923b1c5c6c448f18f6e081a3c3c17d1b461c5e3de820688b322ac40d8458840f081c0be834d1b450f760be8da2840f1f3c10342bb82fa2b72103c20707ba4674455881b0ab60aec0be834b187611669db8c4e886b171441385390d31081e15d8da505760f748ce88a711160d2c21a878d233e029407c80bf0d7e274c6d784af285219b41038ec71abe10c4a89443582fa0aec1a588f087bb0d2c57182bb87ba05f422c82bb133e4674455881b0ab610d41a193b718990f760be845907be0aee0ef81a706da50c415d822d07b919862608651257d11660ef817d233e52ec9b980a508b2198490a8c6c8cc3267c8ce88a70cda25d4633445995de52ec05287cb26e616cc579845595d22bc4257866d0ab2262221acc371c1230e21efc17d1b3d0f76adf82ba85d3077c1b895aa85c74474033417d82fa1ee422a427d87522472108c5b326be0eb425a87d707ba0f7c09084530e2a1c5c21a417d994e31a40d38455069605f42ea85b325f632648ce88a7115221248d6882110c21e2c6a782bf09fa1cec2e183b113d2218c37b86f10d1239e421884d9066a09f41a882111a1a35ec0aa8b232aaa0b8a108c27d0e7611640aa874705d2084416782c1047111661a58d0b1a024b9405084590b160eac0d8811d139911ae39787870f125274330820b08d511560be8da518d21e2c97d81a7194e05f42ea85b30bae3f6c1bc93f5036a4e7c0f989e9057e32ec45488ab1042218440d8d572a26115458b84bb0d1a028422b858910bd2c5e1a58d012656357222ac34b163212ec34680a108aa3ae41d68b1b23a62c5a6abc3791aad3f6e0be933e9a9f4674455881b0696313c9958c7e99c71c4c39d8579057d329e63487b7179a46ac0be8d89069632048ce88ab103622a489888a70ab61cbc2e3834b189e31e40aa8747024e1fd41fc81790756353c6394c9982fa3622645c89f076131a61a5817d168f0d14630417d8f9e05f257ec011244d2296452948d28bd2bd610482d082fb1ef40be4aaba33a156c3a2943d0e2620720dacaab03692076455887b0612207492840b58b6602d24e9c6c51fb515462a892468e831d044e94a7583be338a097c34b025d14ae57a8afc87fb0344295416d82da0ff2133c1df04cd28ce0038b4693c747cc4f147238f0e1c8a3f5d5251a591f9e3f3817a81e303c40a1460995da18221c6c53b18d1007600e838c879b17cc1e6474d8e9a1faa322d4330c89279603792a293a70e7c65349a38a06274a228c45119310dce29f8a3284cf0dc44f241b984ce4d220b9d19d1156206c440887b115244c4453855b0b8e130432891f102e60fe20ccc7910cc21de20bec17d0332201c3e581b918b64674455881b195e29d48eb817b2656405464541b9a5f60d14636419995de05f61b980c1233a22ac40d87cb0baa201c0cc8cb302fa31c497d81a70f16317c19a932b03374e7c4f48006833303048ce88b3101622ac40d88a91042229c8d6855b0baa06cc1a5900920020d147fe81a70f160cd49cf89e9000e4cac0938a651316261c04d8271098e217c4d180ef0b1606640cd815300be06e27fed19d1156206c2ad85b31ffa313497a817b2656318c80ac11d102a001a800c0c1233a22cc40587cb0baa29dc800809b04e2131c0d3878b134603bc1998335014a016c9cf944103ae27a41cd8169000e18ec09382c11e5d402600880c1233a22cc40588a910424bec0b593fd068a299c04d8271098e268c07780a500c2075c6318597032a11dc42f88d90282001a800c34518dd0dce1b98271100e28ea1b9c7cb15e21564060880714760d1404d84c7111e0dcc57088b3014a4bec0d3878b10164bcca20833501de14f40b4839b273e016ca89863b15ce52bcadb4ffd94ce3fcc53243738b66026c2638372958b153c2ad8ac49ff755948214ff79fee130468f43f989ee049c3fa889d07f205e27fbc4af0976348c8f58d209feb36946408c79265231da7f9d2d524ad36de0af8db7250d3fb6683834b17152b3e0ed8ace9b3721543fd40c980d203240288d9a9aff54b46bf8244969330941a58b489b374ff499982fa9a1f46c41d4920c99c70dc403b89e499c3) (ReplayFast.packedGroup 6 0xa4c0ab819500ba02d41a58999002231e463a83a70fae4d7c88d8713023a2bd4a3843a7869631e463a8c3b025a4d7a1cfc27118f90d0e30086070d760e9a0adc29302ae069c313834b016a09f40ab829300ba17143c581a702b616cc4ef815f061e16343c692f30d420d449fd8747189d0c3e2d985dd1166202c16dc0b5014a08461a580eb18f9056e2e285d7093e481434d927e82af02d41a5815700ba47cc1a68c3a82af02d41a589df0b6609f406882110bbe22a44308c7902ae0d0c1a58c732b8a31d20abc4f7061e09f405a80d1069608442d985df115621ec4549131114e0a4c3e38c7f0e8648dc1a18997133631cc61d941725f6218c627871302b6055c958939b0a161d9409582db07661934a7093fb11f602a4354877d0be10c3e149827d016a03441a582110f1616cc2ef88a71116069c3d085d50bae13cc18789e908620e7c4fb89ed140e274c23d439f8526069c3c585d513d2170c2d985df115201a43d0805d02be02d42eb834b0d7e160482787d9299645b41d5811d007604dc0c1932d1e3631d421e8731004a0e347948053126d0c3e2eb827d01a213cc05a834b04220a4c3d0805d02be175435f85811d8e1f642ba830f0e9e0dd4485430f816a0d2c4ef829300ba057c2d9830f014a313c979874706a21162187c34b0f423fd213ec293034e1e8402e80b50b660d2c187839f181e09f448d8a9101ce1ac42ab87c723e62a4c54d8a7d096a1d0c2ed88a9115621ec1f1878d15064de438983de87c716cc05a834b00ba303c5488557034e246c3588a93096a176c45487c715361e2c2ea89e90b8647cc2b484fd02be1334242854b07be1c4c39b961519ca22121efcdd9040d0e7e05a834b13320a4c03487a1016a01741a583a901cd0c3e14980b500ba0d2c18782930f42017405a85b3069616d41cf89f713da246c50394c528f2274c41588a6873f0f7c2e1829300ba13f405a87a10bae1f64a65916d073e00ec09b8609030d0e7e1ef805d073e01a414981a722da04dc206818687bf0a4c3d080b500ba0d2c07389f713fa246c503896d26510bd635583e2840f15a428c82e7023a0eac98640e780ba0f7c22a8293040e303c0734207816a0d2c5388a7d1fa6465a073c0e724220172073c0b50696081c54d8a7114fa08440734207816a01741a5947929221da4052835105ea31fc10394e1198e25ac67f4455816a01741a58293061e1152294c74f119a1c4c77544918f8e31f222ac0b5069629a4149805d016a51e4052845488b316d42c093fa88ab0d2c3e38ff487bf02d402e834b05260c3c149806900ba446c0d380b506960f7c09d8a69081b057c0ec892287bf02d402e8b091e4d0f762a785d726521a9c25780a527f60d4442d43a994d2069c0af81d923624c446be42f5816a0bd21a1c0b51b5d0c3e6078a68852f02d46cc4293869602d45a34267a3e60172108ca95163d081e1a58ccb12d6340a0dbc2110aa106561a580b518e5061e05a858481db080c92440e7825a4b3205ac7bd0f9e030402e815f03b64fac05a81d5014a03b4135818700b6039c40488ad0b661f2c2ee888f1b19039e04d80e6830f01740ed815f0322062408e854d2916065405a85b30bba22a4410820681db03b402e40b581820174a8a8293061e06dc13381db02be50cc8bd80b51b6e061c4b241b7836e244a05ac05d03b60c3c0af80b505261f2ca8a9433052e4fac0c881890ad2052c0048039068608f453182ab0c36502a1a1c2210be617fc39f82ab14c50c3e3e580b500ba076c0af83a927d601fc13a93530bf6030418740f180120054078430f83aa49ac01c88c885270a4c02e9515068a299a149c05d00fe0a4a172c6c721a10a4e03b83a902be076c8d88189026a09d49648025017620b2133c9110686245a0dbc343123102d63de834d016905f60ed815f06e25454a1981b70ad2306a05ac05d03b6057c1b881d5236650cc9fe91b52a2a02d40db805102fa485c916819b8022530a0bec5b300ba02d40be81db236a06540038cbb115220840cd811d040f026c0d8419b83b6057c1b89515286645ec9fe818d2b520a74305896482fb017c53140b580ba02d403ec1db02be0dc44ff813b00f902d602f81db236a057c1b8917b03aa50cc9fe80c90022147a03ed3671c9a062202fc1db06e250cc9fe85832a2a057c9088a751a1e099cac18191031200e413a95a90482043c14e86fb05c901761a5805d00be01f48ce80b50ab6116205ac5d7040e01740f9919f00be0d2c458407d80ba362202fc3dd00bb1ef41a687cf052601f48ce88b310160c3c1b681a70f160cd40be85d503660f7c3e5819b02aa4674459880b1156206c45491310ab6049c3fa932b02f20e846768cef138e017c02e84c7013603ac05a88d287bf05f4206830f06da069c3c5833300fa316c263809b04e203ac07788a5014a016c65c9441222a0a6c38586050aa60e6c0a38a24861f103403e855b040e16cc8ce88a9115621ec40d83df024a0d0c9db8cfd15021f2c67d8e45061e46440038a310e2656248e6856519ea0b9c1d584bd265910361a683df06e2069c3c583350f1a02348cf829300fa05f42ea939f030227a400381470136049c1cd8f2f04be3cca1efc17d05770d1461c4293840e05f453140c389fa24e203ec7bd07be0db40d3817d0f961e2c199807d01862bfc5878b3712d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x536c62e40198032011c3de8a7880d3021407a40478032061c003854f0b66056c65d94db115244c40b98a64803300643e58187000e011c65d88a722ba06ec0f2819700d106ee0c387cb061e09d40dd8c5b195e2aac57741bb830e1f2c00c8275061e011c0dd826715561ef45794267800e0a8418c87bd197622ac58789d913b6099a0ddc7cb00321ef46594173850e0b6a023c04703ca1eacad54047808e09d40b9805d03762aac3de8ada837701743de8c3482e701743de8c12808f001c02e85b3050e153c2ee88a9226221a483c836f12f900663e58187000e00640cb8cbb114e457402381e500d356ac1a88a010375011e18780070a9e536c62d82a10632153ca6d8c5d130e262c56f81130e8605ca00cc1870f960c3c003805d0b66011c88d8bed17fa1d1c00c807f04ea4b2200cc1e500ee1e8403f8a2904ea56ac08e83510032153c0348bf300e60094592810f17ee127c35393fa80d3153c260935f27f62fd43538bf72b32361200cc0190c0201a41a184d52b61011e003854f0b66061c18785dd1156206c150805d159a09f49958046861f001c2a785b305eb0a1c65d88a922620b6e4348297802241e2149c1e51339019662d93b31961011e8ce88a922621fd4455881b024e153c0aa8179005615e430b88a7235a13dc02e85c70e8e0fe444e804700ca1fdc3fc88870e3617b438283e51d122ff213ec05d17d9061e3e787bd030d099e0ca8112842301745f54187800e1f2c1a2818718de38b461c4187868a061c6384113997622ac40d88a922622084453915d032e153c093857902a24b6c42f87f502f6044a0cac6510af205cc3af924c830f0d1463687cb068a039c6378187032a001c2a794db14ce243c6264195800e32ec45388ab110222a48988a670e8646b444581e518c625c41fd807718ce31942e284cf08724d6a0c3c0070f960d140738c6f0542061c1fa819482271c540bc81530112044c83e42078d4e09a436d41959976229c2a794db1156206c4549131104245740cb8ae1131e264c093857902a24b6c42f87f50e2a05e40a98089004e044e01787f710221f6c1408112830f001c1a287cb18de1d0c570817318c5039e1a280e682b7017452d40e797de017602e87b900410176073805d02b602d401085d7052649a41a480a5069616cc04d80eb069a3342075c4c706cd039e13380e7016a0d2c15f80eb1aee061c7168cd0830f0d2c05a80eb00420a4c02e911b1412057c2eb926906920d1419c818728e204ecb01802100ba0d2c2eb80b5052649a41a482bf0b66153c2ee88b31016056c0528af90421061e1a585d700ba02d4010829324d20d2415f80eb0b66153c2ee88b31016056c0528d6509620842075c0b50042175c02e829324d20d24052815b098e0afc2a785b30bb622cc40580ea82b70174010829324d2061a0abc13b15e90086010829681d3030c1f7925281cf008405a834b0f6e3202010c7a100ba057c05a85d50b660d2c14981a702ae15cc01080e901ce03443c584ed0b8648cc4f4843102b6065490d84bd013a229c45483df10422184396872708a60eac28b811d243a162c8ab82072b1e134c7188ce528f9081e8d6874b18fe4cd419a419580ba0a4c0d38157004203a40ca815b8f16455c3a040e980421e8407380e9016a01742eb921b097a027445482070e5a1f62074c157004202d42eb87a1069631d48b987d881cf008402e8293016a0d2c27689990751008605a834b18f201740ab815b18ae1e8405a85d70fb20a4c0ad80b5069631f40738021013a12f465d88ad11a222cc40588a92262218445391ad0a9e055c1f385b304fa30ec0968423279214a438985890b16313c22b87470d121e8c89086c70d96164c0748733151509f6149805d016a0d2c63e80e70042027425e8cbb1166202c4548861114e46b42a7815f25f6313c3a382db25e60d443d287a90b164dac9e486cb132900860108195816a17320adc0b5069631e40ad819501ce32ec454913110c2229c8d688ab0a9e13dc0108157052601740af80b50b8e0d2c63b8c75132e266c63f91290e8648dc1da83b718764bec627827d014a02a4979835125ca1ea42c5877d2792048417a427d816a0d2c63a88a910c231dc89483ab114e222c02e85732b960f6488141958f8e056e01080e701a20a4c05a85b3069631dc63a858118fa149c1ee402181ce055c14984470042056c89285c515da153c0d380b5069626641e08c7d098e0c3a0adc29302ae039c223802102b6034402e815f016a16cc1a58c77032a31fc3a183dd18fa218c38992b1023a580a0cac0b5069631dc223802101ce034414987a10b660654627874707ba12420cac0b506961e343e380a51fe9056e05a834b096231da073c7a1016a0d2c4cc80e682af0a4c13e815702b606541a580b515520e9c2ab85b30bbe22ac43d88a900ba15a427e81a702be02d42ea834b1332004463a809d040e1e2c8f987130e6e1cb439389e9187631fc21f93790c1a32fc62743a78b660d2c05a8aa90bbe22ac43d88a900ba15a427e81a702be17544f789ed1a8e0274103878b23e61c4c39b872d0e4e27a46638d51087e15643069379197e33fa0cac4fd0872544a0adc29300ba09f40af80b50696277c0ad8aa9074e1e349798351032a16cc2ee88a910c20d2c63c8c75189e0eb404e874721f6161c47d43a782b6) (ReplayFast.packedGroup 6 0x7c2e1878b177a175c0f584fd139e03ac3cc88e31c4a4e7c4a889e904861a04195834d05e6488411482190456210407388cb037a0eec216812d04fe495453140a9808e13f402e81630ad2046c3c585c3027a02a400f839b0747058c1b593fd0746306c29340a982c6170c09e89e30f161f2c1b593bd27fa046c2b4839d1256007c2a9818300e220cc4658025015218322a9c36b073a4ff44738237122a198c10c88cb0152009209ec569027915460b1892b13c64ff42b4801f1ea2170c8888dd48a5b278c0c185190a531e647a8452791960bec01283350a82090c4a8451f9596487c466450b958e2f92276c08d273e451c2d544e186564e7c44644d3813629b2056c2c30159124630f915a890b552ca444459948a56dc5b8413d827a582a22ac16313c20bca13ec27d29fa2cfa229caf31556317a211c7cb16c9102e2e1878b073203aa0b9c17317220d7c5a743fd96d253ec5bc43fb86122e421fcc43912590f963308b58876b2dfc4d48b94825b0ed409643e38b42166c9fb925c87bf2df402e8cea837706ec53c43dd816a26b21ecca4700ba2a1a1e0cb31016a2b2a064ca5700ba2aba03ec16b06e245ec0ea9433236a032403e851e876f1f4465443b58cca0ff46c584b91b290ece1b094f6875301d4acd43a796062fa21d1c0710c2906ee0dd8a5a86df13f4ae18569004a39fc03d813d26990d9e5208a4714b24f6452b436385a2045c16543438e8a22ac9da881c867334cc59e430f861e151c1f788d8861f449c24e85a71ccd0b8e16091ce85b732b41b08c58832b0654635427d86c62d52133ca8d156228fc52f953d155d084643f8b5c840f32b41b28bfa83770d94532405b96222c4c569855900b506de6a28c1916260cc467d419598b20d7c5fd4187a83a2cf4a0f922a82ff1ef45f4417997462e845ce8b7f27b22cfa0b9c36306c22cf20adcb5316aa0d845b34153897a131c5e4414f892e12641f69166825b24cc539412b8066388a090c4af098e2942077c8a3233a2b62075d45710b2480a00fc01f0edd039e9cf9163093902be02c8c10815b0b0469e851a8153090c19a409d8ede03e41a1409980221caa032c4c10ca223b42ac840a80b7054c58a40478f9e00663de80070a9e16cc2ee88a92262011c3e58019195e48dc6234019800e153c2d985dd115244c40238065246e312c00c80070a9e16cc2ee88a91042011c03280a9032e02648989237114e056c05787cb00b61e2c455888110c2222c8ae87430ce625fc56e8983188202b461f809d279206dc08e9605187902b62a785b30bba22a489892370b8a131c2d985dd115a2344455887b013603ac0bc80a50ca2449461e40a98a9e16cc2ee88a9226248dc10840658f96011c1a68c4880b7153c2d985dd115244c402e8ca5246e06ec5f5404781ce1ef4003854f0b661774454913102e6016c0328019000e153c2d985dd1152016c3e580e70f7a44c40b9854f01361dfc09085b301d6029c05580ad014a1774459880b098e09c407781971152208404c80af115a234443088ab09ee171c02380a902564ecc0ac8745136226d464b852d0fbe138434689d7030d04ae629898b130e1a344eb82e2815309c426385dd115a2344455887b0f16171c2e280a9276605643a289b1136a14b40bc87df0c96194440640a98b8a317c62a812d224a314202dc05d17fa006400385b30a9e1774454913100b601743e580e702e61e2c5ff88cd0e2616cc2a785dd115244c428688611042017404d81b10b1257a45fa85b3013603ac2a785dd1166202c263827101de010c01588ad11a222ac40d887b0b8a09f43cf932b0e8a1a240bc88172ac2482202dc05d17fa16cc02e80190f96039c3de80070a9e1774454913102e62ffc2638127159a02a4095811d115a2344459880b115613dc2e3809b04e203ac077804300b606245f68745040e0fd489b8067029e1ffc2968c0117ea05fc0ca4207898e03442eb84f503eb0e6c7c141798eca55ac418412d902e58049a340a9800e00643e587bd024e0484095811d0a9e01745fe805d17fe131c02e85b30bba229c56688ad11a222cc405809b04e203ac077805b269a3004052896712d202a45fb8439224a1ccc3288bf281cf0064003854f01ce04b404d877e825b0d1463680070032039c1a287bd025a1f2c6388121023a153c2d985dd115220840cb80991166202c455887b114e0a843d0930102f231bc0b18743131e264c26381710b660d2c04d827101d603bc05580a700b61f7c89b885318c60c4c8f741b78ca206da054c043235a222ca2d80a905c504b6003854f0b6600642ee812d015e039a096c7bd00ba04b456641bb9872067462541958746192c27041878c9620320bccbf918e1054e2d9819d27662c02096caf3033a2b82057c8ab103622a441088a722ba065c093815125b64ebc42f4019800e02bc3e580191c5a29da089c5c503e90066057801914c502be3e7834d015e001c09680190a9e1ef40ad40af869a061c1b580af0f96001c00c857f15ba311c0968007197622ac40d854f02a205e4453915d25b6054ca1d85b3115244c428683a1119a1dfc0c387bd115a234400c831909ee171c0dd81950ebe1d8c089907d113a17bc4e487ff074612bc10341bb803231220adcc4b29b630da096c0190f960844003812d00ba233438c8bfe80331f3c00c40479966)) (q (ReplayFast.packedGroup 6 0x15a473f815307e6004c2e987850eae268c0d689e90b860a542228727050611a43cf42958ba61d5c2b484fd02a6058c02b89a323e61814a87411b8eae058caa285c309fa046c1bb82fb094608641b7427f8f7a1ee46d2427d940e0d2c4ae4229998e334466a8ccb08fe334a0a9c15313c6086c042865f0479084677481bd80ba2d420a9c1530eb217fc0b191f3043624ac17c81bd072a43dc90b41bd82a606f413d875902c6086c17c892b23e64a242b4807d0b86084428b869713c60812108c153037a09ec10d89e30cb208f43ac816305f224ac8f9928903061bdc47141bd82a61d6430085ff00fa058c2b491f304ea09e410d892b186601fc9bf89e305f208f4add92890cba34743ec41a1869a0d041a38b92833b0d2c5b29201167105f621e894882a7058c2b484fd13c6086c6f093f7047104f602e8ee8825704ac86690d50d92435a095c12b0da61b3486c412b85ca433a05ad4ed0da21b5c87a40b18d9e1b64879409d813a035406e8f90813b3f340718f2480fb170c0b1813c80f3086cad7406580ca09941318f4880cb3cd4134900680c3093c79685091edd017e12e82551fce1424849401f80fa018403c805f003e0e649fe804701621f3c3e587bd013a0d14570919d115222ac410888110360d141a685b317de065c6378c6d187201940d893d3016901962e1811d00ca205463140b5868a16cc050826918ca205c74e8c6280fb01e413a839d06a2018402380790162017c00f8345025501e603087cb00be007c03c807d016a0d442d9812b033a2832095cae124862fba05ac01f00c2011c2eb805f00fa07ac2e1839d016a1cec095848504460bcc8b882e2825748a464540b5869a0aea03ec061008e15a48f9801f00fa4dc405a839d0452115205ac04713c647cc1cb82bb1c2e3d4203ec39900c2011c4f1816300be1f2c3de87cf12560e6c2968f51048215443cc95e1239a504203cc7bd00c2007c1a28c7080c31ef45b3801f16aa108c3c0805f003e1d0c03087cf00fa017c03c8b3880fb02c448780070b5e09f45b194b316b101860308a4300be01f445381a1167101f62ac8cb716c501863a1805f1672290c0d088b500f2229c73190ff18ae2d6202fc7cf016a2d8c3e5805f03b6077c1ee83710f9e05ac05a801f0bae01840eb85a716aa2ad45b28a430f02156c87c84c7114e22ac8d688812bd64be45ae86a10f26560440c922316b1018602f81df016a290c052805f03b60f7405a82712556131c55a8b5b21f226942e288a7115a018403e405f87ba0dc43e7816b016a46cc0ea80a500be2d8c1748ab51486156c26390f904e2269455b88a7115a01845ad807d8cda23441088b5880bf1f3c05a8b6327a21ef402f80b500fa131c2608a4c80fb1f2c05a8b65002204ac00387bd00be0dc4a19816b22f64ff405a896500fa04749668b508257076c0b589bb02f901e6a9e8ab4803f1ef400f836b0f9e1e2c13a839d00f20a1c8de91bb279623f473c809d0762448483c80070e26054a03cc01f06d609d403c812b003e0dac13a839d03ca1f2c023800716ca2ad45e98b5082574a7c3c585c3139e38ecad4851d09c202a63cc876c80f3007c0548079008e2d4203cc27508b60dac1ce8bbd0f9e503404e939f00f208dc120821b025501e63c5807911963eca054c01f06d609d41ce81e50f96175c05482370482086c324812b008e001c0a3855519760e94455871316ca21ec9d3851e82570dac1ce81e50f961e2c3e785c3281a04ac48a84e12b5104ae1cd85650a52102a054c78b025609fa00fc7bd06d6175c00f93bf050e47e405481eb27c20e74389873b0446001c0a9d12b059102a68f980070a9e16bc17a401f8f9e0dac2eb801f037a02a40a9822305e645c44e781470f960a548ac81eb1fc102a60548b5082a706f400f80a902a60a561cd919e82a71e2c2eb81eb05660af40a3892f124a144c3cc879b018a373c471939f22c627a4238832b07760a940a98a42837b007c1b58bbd0f1602a42eb839d0f9651640f583350baa05ac3c68295125602349cf8181049227a430394350a16044c22c801f0bae0dac1ce81eb0baa51643c58335052a05ac49580a905464e7c4f480070b5e2ef43c6808d0492181c3e5943502260e9c2858181037a56dc29385c915810a8e2eb836b073a07ac3c680a502d624ac14a9459177a0a8c5bc8a45128209c49558b7122223d42151c78b06d60cd43c6808d0baa1f2c9cf824913d250d40a383a4837b0dac3c585d7003e0e74a2c81eb0f1a175419a87cb0152032451c8bd3000e13f42e184ec803f06f41cd836b015254541d189e3000e2d443e58cbb115244c44f18163277a24ac5de878b0bae120400f8b6516c6283c38c84c7023a581413882a322b2044c27a90d28a4f4a7c5f2896304e2044c5e58aa72b6e56f40a644818b5e296452a8a57141e1c6408e93472c0a29321d1c0a916a206f41cd836b02c64ef4a8a80a90f9615440038cbb115244c45b28a0f023a09fe29483a4837b5454054836b073a007c5a881bd045e088c8b89370837b058c3c582b3057a0474389879b119a001c27e8569023648b41d140eb84aa4242054c7cf0151039e79d825b1e6902a602384810b861e2c3e5836b177a01742eb80a903d613f41ce801f01ce14c429b85652b5245c4495822309c2238c8888e7909ea04b49f940e780ba) (q (ReplayFast.packedGroup 6 0x232a221c011227d108e0088662874700449c643878022497217ec0110e490a4e0089206846f0044474421f8022087a0f2c0112285056600888d880ef00448a240518022444200cc0110c19005e3e78237002e47cc02887d100ee00641a28c6a80ef09d40f280510f7a1f441ce83a3070d0146a8a8237002e1ef43c5829305fa00440f28be70a9a01cc11b801723e6001c27b8275145204d403f92c90f9601dc3e8810f020a127c05288c92b320144a0384eb047e1714324879f0d12108c00c8ca91c1a1b6c5fd8cad18b2322464d88cf02b2505c3a18caa88472d845b38b6326522d7217ec011145208dc00b8135052601dc03f8275259207944b988cb05820bf426c42378542108c11b4441869a2f82211c1e504ea0e743e8836b003e285211bc275046d0a0e86a828321751086297853d0321107e1348fa486df0dbc13282691ead105686a82691f0910365c5834519f1102e0a1814700760b9a1fec5470a6e49e21fbc26504d23d4a1f9d16304090f963e7869e87bb307c1a58b44804b00442a1853d009e232c8a78024879316d46a68d63095635c20e3c0110a963a040e3912e876b2be49028a96874f15d43bc43a3803e2d820e8ce8d24e238620e5d44103a2072c88343958c8223aa1b9d06904c63dda1b7d08304c63e9a1acc4f51e890cee6cd831285fb04b408242f59caa395c2d542e985ea0ba417e84a70962365217ecaad05eb1a2c17a84af09662a8a17ac68b1542131c6c842e99b3a0d6425e8d9285cb14d42a2842b08ca10b2171d09704ba3dca15dc34b12c10ace3ab81ff04060dec0b582fc845308a41a5893c845308a44cc42a3840207f4a064229854626041cb820103fa287c0fe820304510a8e151820104060cbc4c842a386822602114c799055504de2f99468825b004410093c0817b0fbc05e8cda81e3368c5a84017802e079403f8137003e03c40ff812c81e304340c4401780220a8c3c58229026e07941cb8bbd066a06ac0d4920d16a2005c0c485cb008d005e00b806d01e20622151c2bb16a108de03f92c9025908a609b801f040204b60f28275145201fc078810d025a18ea0bfc26320c904de62285bf0fa21f242b781e70f7653443e685e92496127c26b822906962df45bd8b6f16e62dc48c98b78825b561c72040f18022004c078410d847e394411b40c5868a1f446604069aa2a2d5403481db02be1ef41a08b7d27d60312034c1db02be4fac15087cb00d205fc062c01100d2007c062894313a22e3a062c01100d254540628ba1128e2742062c0c500d2495c48291c30f962efc5bd84c1159e4eac00340c580d22f94008895d13a101a65b189ad2a2a007c0348b530e86156400f830307ca0c0c3d0857d06822e540ad959280d301a40038acf16a101a64d69515003e16bc5b180c500d22da45b58b6f0f020d841fe40c58ab216bc38c9347076a2e0c181927a80d300440ed815f27d61d0c3e780c500d2062450e807101821912062c01f0f422dfc62d8b830f02056ca594069803e1e840ad8b55002206cc08e81db00d21c4c07681350f9e47cc003963302be4fac2ac9257026e23fc24f91310a1a0eac096827500fe0314086412d893e175c09685c5239204846c08a5480d347cc16980070b5e1d143ae91d90a1e22548988649235a22a492b93ab093e0a8ca8a87cf00d23982151d1f3000e16bc59f815f27d60ed43e78b9e85071d8c86d427f943e0e6c471417786da2612094c12902ed054e2d3859728f504de2ac94e6823747cc02340c583b210340e6926a81631d148f7407d84d602c405a4057882a10842a5405386e6022c02980c4809b1d5c0b1954500ae046c1bb837b00fa01349829604809b01f408d87b30eae058c02b958f2b86054c3dd827f0f7a022c04882b3239a0a8c02b811b06f61eec3de804d03de4f42026c4fd0ad239fc02b85c32b86054c03e809102361ecc04582b3050610443ab81632b1e01342e9841f02120b8c17c822327e501f608d87b306ee1d5c0b180572b1e48cc2b495c302a61e1403e85c309fa39fc2e989e922d204dc6dd808f08860acc30682830e22107c02682e385d6278c11e42a59ab20d2c5e342a39dd20a5625784bb191d04de0a985c302c615a409b8517009a063a08dc7570ba6015c44d81632b1e570c0a987b90f0a01f42e184fd226619f43ab805702c6563c3dc87852266054c8f985c30ba61af4228918480af15a4ae187bb04fe1e143de807d23e6170c27e8e7f0ba6058c02b83ef0d4a046c15186a10f66121c24685ab230a0a9408c8294854b174c27e87850b8616ac3db91f3026e4c14048916b2b760a0c2fb91db23e6170c237868913c60a94137833b221e32342609464854b4fcc57d8c7a8547015cae184fd0ad239fc03e815307de0a8c3c285c30ba60a9409b8025093611042d5809105660a0cab785c32b86054c02b84fd0ad239fc03e83ef05460a9409b80250ba61e1422085ab01221e7c159c7370e4e1e64961860c854b015c0b195c309fa15a473f807d0f7a1eec1f7811b18850a8e03e84fd0ad239fc1f786a50f0a054c2e195c30926123c26694c30116146441987270f3218341228686823729bc1bd83f711b1015e27e85690eae174c0b18057153e046a14ad16b0a31046e08d84fd0ad239fc0a983f30026174c3ab89a32b861e142e181ad13d20a5422283c909fa) (ReplayFast.packedGroup 6 0x181c08386890f3209ac21880a50d7e0824118807906960d343b089d320a901e6094818b095601e20c5cbc117722afc5b78561177d04a65e78bd51586247c5b94079a5be222c4678d3116c90086008807900420d2c104834d199d01e62768011076e04ac01e80b5165e066403c8615175a2ecc5d48ba527564ca41ed88a7014a222c8d6893b289e2e043c68e7280f301e42768011007a2cbc05a812b076e07343ec826f031600f459784ed076e4464104812906ff0d1c5ba4129833204a41bf86a7068e2dca1bfc34707bd04a69d588ab103622a489888a71116171436e868908e23c3c218879f0e2647644fc81290d462afa094c47b080a2b0c0948b7283170044104918680f313b4008803d165e02d40958039076e07340cc800d03fa01e40c5826f1759062e01e8b2f09da0edc0c581cd033217141378615174a200c9d583db268a23d20c5c26f175101e62e283b70fb202d459786e10dbe1a2403c8f0f0f3e1c4c397877503160dfc3538b73158646945e7437f87be2b2c8d28bdc839b0664467888b235a07345d68be317a22eec3d383db25fa163c5ce80a50f1a3fb20e6c8d52386233c44593ab17ba2f3c5dc86a70bb215ec23d419983322f442558bba833313042578bb682db1b84a5385e0825713b4008803d006a171426f92b3085219ac3ec407997c61a9c5e8401189da171400884df25661f642b880790e5e020c8fb4079a53e328a008c4ed002207343ec807902da50142e2812a82db1714397812b9e1e1e7a03cc4ed002207343ec80b503fa189434a87990f2e4fc427b850d08d6169c21e845f090e01e460884a3017605b4084837f044656440cc407983fa13b49f886250d2a13dc286846b087a10e422f85a709021d74223829100a2302c2e4812b00f20a349cf84d880f318b42d393f11b4a07f48b48513071e01e41d9837f0d7e03dc313834b0792274c868462786fe0d6c0e480f70b9703ac7bf45139b4a0a8495e851301fa27cc02f85cb04de18565d580211ad1172e51086170e420ef441b802f1e5d144e1bf80f70d7e0ecc4f9805f0426435c7f88f0b112e432a1bfc37f0a2511ae2e285d508d616ac0d281a31821143629785010b9511ae2408da505421a543ae85c50baa02eca4b806f059a05b423585ab111a06644fa446b8176005400981a704960a7c381846b116e213449484470c290ece137850d079231847748c810766313a30ac9f300be1c7410988df10e614347f88837219514361378c7888d70dfc2dc416d850a0fc40b641cd89da02d42e281fd03c2138c2f494d10b7214bc29985372362308c3cc8797025622343039513039a01bc0b6837e82574fc429b91b10a6a07f42dc85a7039e02ec608939f05220144095838f09b201e41bf412b99b24af41bf40b5ab82532c3ec401189da175434784fd2b8217043ec8011087a06942d58797025605f2008c4ed0d1e57043ec8f130c5607f42ea8487016a4a7c5e68011015a11ac39183b100a21a541f88614825713f422e951308ca3c4c0fe85d5253e0ec4008846a816b07f434784ed2b821f642e0850d253d01f6095807d0daa02d2228c5fd0876114230ac4f7126d13b627684e50d3609e4084962d0fe64a7c1d886148c37069467b461581061a3a306c647003113b62e280b7017613940fe869b09da304401e847289db1a6c13c84e50c1a1c0430f84ed001a083a276c0bb016e1a6c10481fd1822068c2ea850309da09e43b6460d8d3609e4305d2ef0ed9182602e8c7a8c0f175487e85fb83fa17ec60846018b4a16542fdc03d08d9171e29e89508acf50d412443b796c636941db802117fa36941a68c47076e011c8f98da5076e007c62d856706624f643e58b328acf36941db85b3008e007c62d85c7166a511c2e187cb114e22ac6d3887b10360c24449817b0aca06bc6c78ddd1a5d004639887350ace13f40b58c0700224fdc14245f397b20d2c6b545f1867a2e7a2f7c3b71b4917b67bf8a1104be52bc7cd456f85860b0402f451b8a3615ba2eec5dd0bda2ff402e8ca88bdb3f143e88c7c8bbb3f145d78b4b00d21f445ef45cda6320dec0af81d90ed250cc0ea80bf10ea0a748c245cb9816172627b87788b6b0afc5ec8bdb0ca22ee22cdc5bf0f3d163647989ca8b17097412f8fac8b0f3cec12f8f488b0b160c0c48269207e3f74ad0904305aa06bc55c458384d240d22c0c5811ef6093c7b4458184ba0954846457f8afe15f62be825d049e3b5a2bfc58104ba09542bf4581944a093c7b581751e5915fe84781751fcd15f676c82551df515e612b90908adf001c030c06104ba097c7d18fb10a123cca0a6ce3304aa406c7ea85092049017e02f89f280c33384134814c80bf017c030814c8ad3426c8478763212d05de3c581768aab285c08d817302f1154e1b593cf23f1154616d8c6a87c71a0400c401180220f8a187c011061d03a600880e882270044089452d802251c2293c01119ad11ae008846a833300440cc451f80223aca28cc0111bfd144e0088e66803b004400e418b8022062a1e6c011079914360088c9c871b00441c641678022059a285c01113c913de00888ae899b004434844a3802249d2249c0112b31123e00893e8891b00446f9448780224b1a240c01128cd11fe0088738850b0044142445b80223a7222cc01111ed11560088e4e88a3004498944458022)))) (q (q (ReplayFast.packedGroup 6 0x199601c803d28de199234bd52f0c4a4cc41c493f105423cfc79b8ed51e963d1c7a08f4d2a120b643b188f88d2342a441790a4862b1a44a0383892aca40fc7fd8fbf201e414c82c9359056e0b640228631062a231c10b4691aaca5682343c099073654aa217c51d0cc9026613a822f013253641118397073610bc179917126e21a1c34895a1147a3d22348c0390582230a343c42f003e02643e8867d99521a34649442f885e4bbc1cd8397045e0264a6c82230d0e09a479b839b072e088c04c94d9045e10bc9778687264a19f416c8c5b0d1a314a345cd6f1f3d1a1e807903f1e9219f477a8fc105b2034c532442f87360e5c118809929b2088c21746619f5a1d8c7d8442fa64a19f43308269066210bc79b4661a01e3d2416c8a84866309a43304099866213f42e08583058a02642fb4583a73e17640c5409989fa08bc11881fd058a082404c868722c6160a343c4fd0486161650989508b070b1418c939f044607f41cb839b0302451c9928a190b56304419580410b0a501c33e85831e963d3479b8f471e921b1c3b18e368b07160c13482d5201e414c82c928f22f20aa233ed04304d23d022c2c5851e824c9433e85850d22316a198c39b066208bc0c48421280e1714509879f1c7619ce1628e78866319cc1cd8397045e08c41118687113e0914198932529321a2c179867d0b0a316c7a0869185aa3cf2345c2450036091c30285fd245207f414f82c305091a1e9cf86870bb24a7c69f468783fa0e5c104868705825264a4b844527b50e36446838d0ef11a1e1cb8455058a19cc1cd822f04624e7c11187cb0f7a171450983b70d0e168c1958e790cf91a1e2e281fd284a16ac8ac828f0a7614e432381128ce719cc1cd839722c61a04a4395010016024400387cb0f7a1714509942529d61acc4a891590992083c1ea8eb70cff38d470885091c8d19ce2e286728cfb161433ac6611e9119ce9cf846d08de4a7c33d8181058a1e5c048895113d2223429c81b88cdb04845294665829a001a331d00504c63d1a330c9a11e9502be29e85390a0602ba02cc5330a6e016232cc65904ae09948314659a15e094484146559f4e0954857464dab020eec1748e388c37186c7b982692161186e12b82551f5905fe0bf82550c35192e82f82631ed519167d78263210d189e6f882631cb9186e1288f5886534e7c19485f686bf34d468a835f185918567ae825b1f11183e7b5824f1ef9181e1278f8487ef0fdc7c9826320f518067b582511ea517de9cf92291e3a09122f8c9f116d917be0038ccc82ff05fc7b945d98302002c9f84331909e227c03241bd96762df49d98b6881e303c40de87d1188906f619881bd17d50cc619887c70bdd0cc62ec8c490f82312c2f8833114c517c662385d918921f0462584c7003e2d4461b85b31f9117663de85d9189517be2f787c5189517be62485d9a7b2007c61b4331802e2b7400f8331186d16c62d8933a89c346c40b284a283ef07dc10b44518bea1142097c785025d0f8e07685c887c30cb427042ff81a21fb2153c30d05fd01a602e806881030204b1a416982d20f82014c2a700510f362fb83cc85670acc8b240bd84020f8a036c06d017903b607682288a171ba4472438d8a820e3223ace71076d0f3600783cc88633ddc7b38f2108ea3dc2071c2bf17350376a0686f70409035e16095bc813b02747be8fc701ae42e206ac0d501ba3c7c0718fb681bb037487040b9968230a451980b9180901e603c80050a1610c4772440f9cde2aca03cc079081d039e2ec825d01cd176607382631ffd173608c82cc8b733e9c12f8f828b1f111419b450b8a1626ac00242ff86960bfc5c7457b976201746b945799b5236ac2d545619b6636c42d545139d1e3422286cddf136e3ac2285c9ab1da50f8e31a83e289db15643b1951f28e506d61bc81b483431cbc1684129834204a41a2833d16d913663a783a68903341c02e8b8088f74e7c237446ba9ae0422233cf4504c6400a0c1c18303e510c606e80d71db101e606d8078881f38140728f2287bf119427a43db8ba2584a1d9c467232903568158f4501aa3ef2180c301152e12fc6544301897a12ec54c42dd87920d2c0cc429d984a30842578c2683174a7c238412f8f721732095c6e31d0904a65b5834b197902d6307865480f326ac70280d31f05008e2f88bae8043349c1a58b9c801b00443d984ed00f2008c9fa87ad025601742e280211c7621d409480b527e2003414e8b09025d04a6276802110ea00443d9807900464fd4095805d222a0a7409481d503b204be9fa840f06a604bc84e90dd03420c7c5b5412982be05ac0978353291d008e97794870316008a03cc0110f6601e497785c5025101e600887b309da07f405b8301041216e403c867500421af431a863f0c8207346c3911480f307f400887b3041202dc24393f50f5e04ac02e807902b20b741a99492871f0e3c85f824f214d0e3e12f8578860307f401a84870a1616e20e6c48707c2304205bc0b70c3504be0978abd16da0c045c0418b8f1a4bcc88a85470536209c43a412b80221eec77441298d0227eca4340b58d8201e603c80f70ed901e60fe85b9007a1db407d8472804310e42679439002217143c28435034a181a008c80709da17140088009001600e401e8035165e02d409580210bae07843e484e329a2308c2f78fd70c02) (ReplayFast.packedGroup 6 0x2f82001c7bd01ce0e643e781390f9603240f1813f05465034312894d070e0824073832f05e61e743cc82cd19be0ee408a81450a0a000c0ad80a104ba09541a285691a71000e13a8002827303240f1813f281a18943e7869f0cf20a8c4a68387282208244f580e70466089c3e883990f7a1f2c3cc9155027203ae13a80ea827f503416082cf000e4d2422a4139865e0bcc166815b28fa065427e813f027227a42b282e7082625140e38cc902dd065612d8047037e065222ac56f2819106e12e8255211d07d60fa8f6087cb28841278f6e83c71f3c0f142418c0e3dca0fac24f1ec5078e3e580e707321f443de83b703ea4cc40648241071202640f14389849e3ddc3678f7283c7032416c824103c63d9c7c2831d0f3a1e64307842f13e64fc43b18cab16ca31bc023832f05820b3a120c1e3019208c412082d984ea3dfa120c1f526621ef41db894d03c608c411380c90f3a1e6421793f113e6183c4f595e1046607f41c39411048209c40dd8017037e0ee42d182d9140a081c22a8c5885b3005c1198231003e1d6c7248047059e159409c88f30836104c4a28c2b021106ee5218a73003e01740dd42418542183c1c48f671f123b647b1831d05b2542441a883922ee215415483130b020b042bf422d9eda09447aa41f58c4a078e11680c98f32039ca6c809907ca07d40ef81e30baa19ec3de87cf0f3a1f2c34f83b70c32090406482711bae39e21f2c0e703ea077c33d87cb154e1f3ca57869f0c3218842a941f58fa207d212dc047186107d63e781f48473375c12d8dcc83eb039c11c867b129a52bc34f87bd0c32188404c824122ce07d43e58aa683eb41bc1db81eb03ea28d427a42398cf608e41f2455381320906517906f0ec60904131825d20d509067be825b1ea508e607386250c321ef43e783b7013241bc11c82410d2603fc0fa825d0aa61b3413190728aa7098c83641f58c2a1b3c36681f48a3f002c0c04397855603c2073c3970f9e52bc04c80e686db0db444f45118a222ed42618a4e8a2312f425a8a4c8887498c307442fa81a51bc01e803900be001a1f6c119022a0b321dcc9eb282256e44a6940d0c4a006433c82df13d2140c0039349248a017a1cdc4450116066c2e681ac872f02648094373aa5e3d1218ac37304aa09447ae42e18d22093c85e90c30ec642da162ca2d29ae4fd215eca17280613041af4003854202644f9858114461c1c308871f11ae19c440880030732172a001d0270006402a13ac25d049e3db2116c0992819064e168819283bb00ec249409984ea02620e5d12504ee448a0dec49709320fb437786ba83270e9407840998fa20262061c2cb01e1026604c80c303ba072c017839707361ef42e28799045a473400385af0a9e011c2e2801f090a0af40c0819329320b440de4099818607740e58099005e0e6c3de8ca9090a535c16291250d7d0b1624285c5103238346fb8e431cf108b604291350842150c73c8484818700bc1cd80c30909050e0628b768187072c3ce81cb030202441cd8397045a006c00581dd29ae227c33d939f013200bc13587bd0f2e1e641db888d05c20b9c4f480c323a211942a182c52a0237dc0a18e0d08ea064400f8235062a37bc3668dea862b026c0dd82631ca50b861db869d0d12001c53d849f09e6174434c8d13003a14f4350892b0dba23548e193ab1b9235840dd820701362e2a13bc6b3266107760e580990f2e1e743de802f073612144a6939f0302535c8b380910c99072e017839b00c9066683f82631f35064e9cf81dd045a451c0e54121810a0f5207ac6d30d9a191204cc02f07361bdc032402f84ee0264117839b005e3efc1cd839701321a1c0178121044608bc118819304ae279c807825504ae111c07a88831f4503d694f82a11ff601141c4831501e9064e1cd8099005e27520bcc405241200acab041218462275412b905281eb0b647da8c0880a7500ca008899162900be1cd809901d21a1c2e287990cca4fc43cb87bd0fa21f2c111822f046209d41cb826b005e1194029832f02ee154c160818901ea407480c8eed1e7203840dd40f584aa3cac79b8ed51e820b640ba8ade81d3405c12a8f3e80a7014c170955916a9014e23084650b8a19949f882c50c4a014c16080e9077e03d440c919b116e45c44468119053d03d61db86bf01ea04840238e0d204609547a541218cda04842598bd081eb1afc0bc40e985820edc1ea80ad13d214cc8b88119053e22dc24a80e901ea05e67a28fd9209e06bc23a40f5868a0662074c8890771014e230846527e20b1434a85c50c4a07f416682f312f605e40c980f5239a0ee444492b9093203a402943b99e8a41448258763151d03d61ea80f50289064e281811508d105e631281fd0d7e22dc68286bb0c7e125c0bc81b907aa223407a8115028905e627e89e90a22022c28f402f876e171433293f10d1207f421782c1065e0bcc4bd86a7005e26348e285330a6a153438880510c8e1a8435f843908da127ca0d86dd088623540bc91c300b61784acf8d40805f1a9c1db8447005e1a8435f843908da506c2218179008e33e46a18193182d00be34b901f151e194432786a3005e0ee443586710d491a9e170815b206d1a963b1905b2022542477b46a3a0721d8c82446979e6e3b547a388831e851a1e111822f046209d404c839707361a1c3cc879d0d2e)) (q (ReplayFast.packedGroup 6 0xbc236879903721e0c37b94ae805f00bc0e780490df2040c13d41cf805e096c29785390a7614f42cc8253045e168c0e78095201a13f4016868f1b9238446d68e2f04ea19fc0d781750e5e103a0dcc2551bca06e46e240958092088c01c822f03fa166429c853b0a7a14bc04a81d700ee094c0fb86e9042d07de0fb8048842f00bc13d41fb89fa140c0ed814483ef14ec28081fd044608c429c86470a5e14f42cc822f007202540eb807704a613340e840778b46167c03b41d7844608c429c853b09fe521c32340958a7614f4ade82c104460be411880390c4a00b42d185a10b3e13f429c85911d6e0cdca6b84ff0c8e36e49ad80992706040c1c24077812a02ba024c04900ee0b0c45c40778a061404024829b0a7614f403b878304464a2417d41b98a1237e2024c1d71d4e3ac427e802d0d1e3afc2cf859108e214ec29e80770f06088c17c8e6b05ae012425092c1170501261118e6b042e3ac416b81fb09fa00b43478ebf0742501c0dc86170e0e07dc18c82a9108e07c441c8403009219bc7738e0e842f140431986311d9e3b2430f80bc809339ac024821683ef1c1c16b94872a5a3b3c7078633009207dc337824683af088c0eb822f0b3e164427e802d0d1e11c4806853b0a7a0be42d185a10b3e164417082e305ce0b5c18282691b8a05d42bc430589fa00b43478ab9160e2c140508de485cf09a46ef42e384d2376a170c2691ba10b1e6da87631b81075ea0388b8837337e41348ed0805b06e40eb802d09fa4d242cf85910f3211ba0ebc1b9005a107429e81d7058e44dc01684fd2692136c26f8465057200bc17141d7a53e00b20dcc1b91171074604c827a8373075c0e884fd005a14e429781b9253e0ee4143889e83af00b427e81d70a024d240fe85a10cbe044a0ebc1d703a10ac629c852f09be5752130c1e9282a07b20ebc1fd005a13f49a4803d1af20b0429e96030a06140414f85a30b4214e429d85910a5e1e7c028886303721194173842d07521e0c1128083064604b432381d71d761ef40f4825a83a30744158825f04c10ac6016929f059a0744135803d09fa4d2428185390a5e1194173878309fe197c21680850289098613582b11be1074601685a109fa14e42c8852f03a206e43cf41d1805a074494f82a107ea3a7c7438e831d2e1c1c173878309fe18b432f8e930ec6184432b883f0e3507462d0859110f900b6130802d058e0b040e895850a7214bc20942b9856237c412f8dd683a314ec2978261005a0b1c0e887790a72109421582e70f060b0401c82e10a06082cad38083044a04b418d82b1060a13fa158c25d04d23a5a0e8c26105ce1e0c01682c705c2168429c85910a5e08cc21382b10f3d00b62978539005a109c21581d105c20ae46eb82e704d21e0c1588e96857300b42978539099101de12b82551be100b6130802d0586074415c822f1d0618a417081fd0b4614e429d853d0a5e08cc112842505f25354552864709fe01dc3c1831f18990ae60e8822f1d2e09a46eb41d183a20ae412e802d0c520b8429c853b0a5e097c6f884ff046610941128305954a191a15cc25d05c214e4297842b084e0744158825f1be10ac637994ae83a3093c3c1402d85c214e4297802d0856109c0e888b90de614320e8c52f0a7200b42644133a2fa09543c1402d84c20fd411784f9005a00c60e882b904ba37e2016c4fd175600b419e8b9a805b13f45d5822f005a09741c88dde805b0c6427e8bab0542375c74f8e191d1a00c4016886b10e2204440982b102663a0c1438e87060a2e2227cc22f0b9a0ae427c450da95e0ee227cc4fd057d0ae60e8825d057112866f881af1c3d0ae66e285091bc9098627e852f094213e42e58035280a4fc413080610a360afc2f842618a1a154c1308dc5057237e22e6ce21035e37e22e5c52f0a7210ac30f84f909420b8428084fd05ce19a433587830e7e52bc030837f857e0dfc03543758b4616842808503066a0cdc1ba829a8adf07b427381e88aa7143470f82b91da1098634482610a1a386415c8e9e894314e429784a0899308c421544a18462104e117842a85c30b8426d84dd0992137c2cf85390a7616442978471082610ac11782e7010a08943c184ff0c8e0b8c3de86be882708c417387830cbe13fa1dcc2e70f050c6e29d853d05f237e46f28ddf1bae376c6e88ded1b86185c16b87630ca609c454442e784aa093c6eb42e383e6096a170c5390a5e109c1198424859f001c481420d89fa083401e803904120b3c003867f09fa14043e5873e859f082401c82759b9238bc70881af056a17c212dc4fd0a7214bc6e4826904aa097471f87831c5206e411794d71b5a37f406982311b5a38d429c852f1c7a10ac2028fe484a356bc2138547094108b630082550c95078e1288dcc827f04fc83082630459065612a82e2827f095411640038132000a09cc2551fd1032625d84c7149d000e00180c9281a1894107879d0f3210ba073c25d1441000e06481e301ce04fc09c83990f320cbc0ca82e10006292408ac31b0b01000e07380c90f9e0a8ca068625129a0e1c09c87d100061e641cc819505c204fc166832f0f3a1ef400b81bf077204540d68013140a007c11041958192078c09f80e70f9e0a8ca068625129a0e1c3e587d100061e641668399065e1e745538017037e0ee408a81ad0026088400f8d970142) (q (ReplayFast.packedGroup 6 0x199c1d384d92671122622781d6825b080424a849b07de04b2240c03b0fc1115625f8e7c888711a45c2418ba2d2062a220c5c50b0510f60f6801103e5104e26b84d11fc90e8629a9374873b544c0f44389a73e11b21b8c2e306e2139c26b937c86e3072c171436d86ca36920e5d15f0b76158caae87bb0f32369478694f90076503407b836503960f4c230869503790d9635f831513a60d2c23a42e384f65032170c2bf05c60b845198bd7033e2eaa1add0b9049e427a192c7910031095e32a826904ae3dc2010c02106b90b665d98b8106ca2d02010c35b069601742408d7506c20082145c26907410a2612e8ee084cf097c1348ed88483425412a8f82843f1e5c3cc82cd0736104c57e420784ba0e220cac1950481080e04c9013013206346e581190f3a39e20c6cdc904ba38a208cc119205a09747a4411984d2161a085c2c10d59015e9a492250d1d00c6250805700621762060c44119d100c6085879d0942035c02b84890182000c34a87970fa21e64312820301320824147839d003204640bb84c9000e063401883b2831b4e7c498417788c2119423489e9005a4d6a08cc0d7000614c42ea85430a7e1fac003811908ca1a3c32f9603135e10b208cc11904ba371c6fd85091bcd046670d8ea10a123a3a085c89f00af030404c80eb0942000c3cc839d077227cc4f586950f2e1f3c3de87cb0f3a1f44312842f27e20c9423284690232042c02b828b003e087c0d28a0480af046419283b701d60a7c386805702b601742a8405781d60ee44f581ad0026022c2aa81eb02de0424119805728020af42668442821702641dc879713d6000c25087990f3a10bc9f8832508d20464232846101ae03041ce86950f9e1ef43e587d10c4a080c0bb828f091e11140d58019021625dc39e935a821708741f883b701320ee44f581eb0a32128c11f810928fa197c05280250a961534085818d0bc215fc4538af325fa2ba20c6c3b7098212bc642410b81d615fc1038b0a81831e5c25087bd0f961e743e880d700061e6404c839908aa4fc40c689eb077203041438289003e0dc4192846508d213e40d6808b02160354133418d8942026400187990f3a035c1cc845527e21ef41a886950f2e1f2c3e8848906da0604191952d1e9e10f44fa93bb111a150c3f5818d000e0b642328e3304ba38aa22ac00b030210ba060c79d0942000c3cc8099085e4fc406083258992115400340c18942026400187990f3a0e6421793f10f7a0ee44f583510f2e1f2c3e8846508d2046419284f9018206b404582d889f31cf4aa1868e85b3042c06a8a3b2a6e099c8ce92431156297435c8a6081d703ac16c44cd832a106c12e82550ec6500484844c98b821baa250c44f0f3a0264a0684a1065a48a2250c44f0132503433d8de1012a2542244c5a90b3a168c2cb832b2775113e04c8f5086eb43041ba86d50d9643a21bac37521cd113601a93f08893174424442599dfe096476e41338c2604ca215c5390a021832212cfa71f4a1b1c7d444218ab6397a20ec55b0ab22b22209c43d13d1103e02e8baa88071ee45ee43e58f8e09ea1d0c6c71f110e1603f8825074d0dd636790ea863f24944f189be86371a6c001430598f601745ab4303969212ec1ee42e78cd64d3a153c2a717620c0c5c042e397b60d2c6b642e1857e2e22099c4050c6204cc32b42c78122454a154c34b01360d340d8819718090a6e1a8913306a909d68508efd080a429212dcbaf174e12945d4424795de2c6c2528b1881cf039c1f24239806a321a106cdd90419085e37f86f706dd084e2d493ba841b292c04f8ba68333066413482651ea907de0f7806483af07cc03241cf9552327a0dcc099270502d641e8879106a21b420292090d1a02d2099c4051182231443687fd2412027c78b4095847209741318e4a80ef02641ce404980e23042017c4fd005e001c024802f09fa00b4347859f0b2211c46488077012a04cc11885e70f9213f42da8e3c826708c4297853b005a13f43478049005e167c2c88471192201dc04a84f5020639dc21081330ef21cbc16781472b4238d42278dc88267012401784fd0b3e1644016868f08e2324404a853900ee13ac297853b0a7a166427a8253093a07f42d085010fb255b41d1409589fa167c2c8847119221bfc03bc44d1bca37c42248de880931bdc099822f009207f42cc85390a7614f42978223041209ec129809500ee4774a57413380921894107820d04f60256312802f09fa00b4347859f0b3214e429d853d0b2214bc1298103092e11b46dc81331bea1eec1094049845e1894024900d03720254107820d03da17641ba8128837306e41188eae837308bc6da84fd005a1a3c756802f080a352c1a58bb8812b0a8404a84fd005a1924017853b0a5e1e643bc85b4812b08bc04a82311b7d02561178049201a1a24017826b09fa00b434782311d7a1e6427e853b0a5e1de470e8ecd057e05d45018b2b1652073c5774049845e1a24017826b09fa00b4347853b0a7a56f4a03823104460a8416082f9009202540dc8ebd1cd236fc7668ea500560b5c38387e91a32316c0e7c7ef09d906e629d853d05f200bc27e802d0d1e0b1c3b18ea91d8239b420282d71a2102567568db51d463ad475787070c2e1f9441d4049805e13f429d852f280e08c43bc82bf17b500be024809509fa00b4347859f0b22) (ReplayFast.packedGroup 6 0xdb2007c20504521a540c9940d001e138c3dd836d087206f407b8484801f12140c982290276503405b81570fb20bbc9fa8023001e078c10287970d3a013408193f305ba569443383a3038a4c1c092813e804732a402e8022816f064ca06813b040a08a434e80b707aa2cbc1b687bb090a040c9f9812f85ba369205bc1630696055c0c9940d027608143cc8229016e2cbca7c82a705de4fd40cd82dd004502de0b1834b02ae064c09d812f02fe078c102879704520134696846108ca11a41b893f30fb20bbc05b93f50346008c16e94391822052c328894e82c7055c09d812f02fe078c10287970452064c0268d2d02de058c230846508d20dc49f983c905de50e405b857b0346304410d827c82c704eca0682050f3208a40c98b2f29f2058a0b7c193281a04ec10282290d3a0f54597836d0f76058e1e4819a82af064ca06813b025e078c10287970f3208a434e8695009a34b4a6891f302ae0aec3ec83d503fe0d8c1658b2f05260e5451b82eb02c6075c0ec848482c707fc34e86950b8a2c7491d8019043a304209dc22909be4fcc097817f03c608143cb869503260134696808308520b94234813b062a2064366836d04fa1eec51b84851ebe020448383e908fe44f209dc2050452137c097940d010610a4230813b072a08f209dc5e307ce474c1308484825f08143cc8229009a5034097863511d6142c1b180ed05a20774597412f840a1e5c3cc82290d2a064c026812f2bc2206407682cb00a211fc147836d045a075c3dd92111dd20174724412f840a1e64026940d05960d8c34a86030bfe108c114863907f2064c1b6813b0396058c097413b8c6e17fc56b91d5053d04be10286950c0617fc211940d045218e41fc8193039604bc09d81d682c7013410287990276075c0f182d10d3a064c69681632b9e0614242412f890a04bc1b6413b84520134102879906c6078c16887970d3a064c69685c5247248ec6088afd027600ec0b78b2f2b9e15dc3dd836c83970134102879905a208a40c982e308ca12048f981cb05df07b424242e3801201341028799281a0b4411a82290456171424280f700b2336c8e28954857701fc11e42a9869601741a28c148453064c171421b8ca227b20c9c69b040903c621c8d4881bb0d741c0813e809b013407880dd076d03c60c9940d01e2066e9f98103090903c610287970f321a540f1940d009a064c0788229093e0e9410d843928722cbcad2803b033606f210dc21b0d8a01341b24193a81a064c34d82a8854f532ca7c87d88327086c15d87cd1d960a9c15d87670f9a086c0c986588577287c154c21b04f50a9e15482a70557179c24242a98d361bfc50f42a7843601343ec83e52819078e3c1825503c50a663e88345198a3304661801f00ba156465a94db1805086e078827f0f3200c4155404d8f7a0134a0641d786fa0d5409f404d8f6e0134078822d069a0a9a0dac34713e106c604b83111fc62c82026c485036206d43dd804d01ee08140f6837b222a08443cc840b074904be56b812e836b0814299804d036208a40da8051090a1ee43dd879903da1d441bd88272a5106d629b804d12560dec242812f8f7607b2026c7b70f72058c0d8807f045206d41158219043608140bf80510532013423e8799074a27c43b0404d84520144280812f0f0a1ee42e985c5009a26fc4ee83b30d324ab423481d7226610a40c282ee85330ddc9de41d787661a64b1b41b58eae57241bb812883631ee413d419786ae542a0c9cee91e4e01742588b5c82f71bbc400405587e2152c02a864682a30afc2db850e82970aec50540c1818216aa09ec02f0ce6160a092c13d06a5012688d804882474e7c9b6411f808a0f2a08bc53701dd04461a58bb481df07e49a483a111b9036e64d84a51925029e5f18acb17d2007c1fd409b8f860d2c1cf8a6880e71eec1a586090f721eec04d81ef01b6029c0779235010a01cc13d863b202652bc08c40ef869a03c206dc7bb03de1ee42e985c5015709ec0c6827b202639e408c40a786960ed4106835881371eec0f98f27036a026c5a487b90f6e02aa04dc34b15c636840a881971e4e026c2d9855b014e06c440f88d31046036c9dc40a79e4e026c1a583190f42049407789b9137a1edc0538cd281df3c9c04d878f024e04740f9834b0f7201ac67185c30762205428e83b507be3d12055c5b301360d2c56a8c2901de22a445588b31042206c4058c2704e2517c5a180ab15763034995817b086e01aa055c34b180a049415440a78ab605441a5877f10ee3ee4921811f0246229c45580a701561f7c424887b103621743f38368818314ec215402982ea0b5c088880f10a200a41a5831280671f34102939f1b9e113c0c9839700660914a969229012227a4a4c8ef103ed00ce0c9844f072e123c01982050656045c7a8939f03ae07dc37786fd0dfe057c0ab8ef1025a149c225804b047900ce1028299089e0e5c247832b065a064c08b8f51273e373c078922f13d2052c37e86ff042e00ec019842907ee03040e78a6881830d2c18685110181123e9099120872f08141cb82450646030a1cbc193089e3d441028091011a030c47081d703ee4e5c0c186fd04790996313826504d23732061c2ab01850a663e98205072e064c33382cb0faa07dc0eb83a709b21d2414c83232302216c0c188a104790e5e1cb84890326))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c7c340ed888202a206ec41b0c1d03160d78dc88187396c8408e59076502de001837c816b3d94134908a814f000c6d2409da73e0cda04ccfb104be3e2a025c49d0951011e6e282631c29000e00184a1013214a406140319e6e3d1c7a18f491e963c7c76a80b529fd009609c825528961a445b2402383fa1afc45b8ca100a1001e27b83a680071f44018800703fa000c3c587bd0416082414b80990406008c3e587cf065e484c54e94251432168c2ce8445008e48fc73c89510f3e02742fe84750e120092023c007041207f400180310046509422281ab0b3a168c3de87cf0f160edc50c8a9d24260cbc3e5809904060a5c1058e7912a2458c3cf83b10bfa011c38480251c1a0272012c12d07de127401288a10096105c11f405b88e24d8cab8897703d500c600380030132082410582c10f160b0c018805a803f13c400f409d80ee102412f8fae80ef09a412e90d8800f02640018007004600c42ec832e800f000c3b680070356496c3e587cf0ace496ca0280350012165c3c58e3b0eda0c9c195859d0572273c4e095a912a217f4ad840078eda000c3c5929f00ee0dac3e58333013a1ab4003409d8b860f844e74007800e4564030407780061e2c94f80230666093489085c3000e1ab403040698ec60272029c2671e11007e174801b803609a42dc401ba19e09747d3401784d2097485f400381ba026400180170fba007c33b91c104160824029805b0e1e006c8a3405b87621e7c00394a500c1014e00f80530f7a008c04c8003071e0d140ad401f80061ef40118099003e01a402d8a05071d01a600f8069009a050a034c01f0006037400b87dd0f7a1f3c1db802304060264105820905824c1c02d80690d26089c502837480d3249c8b8806880a7014c63540698a3652943cf91cf0f120f542fc807703d5016e0b58d7f0ed9014e5aa800301ba005c3ee87cb0f7a026400f805d008e19dc8e085c313c6473c1d881b700b615343bd88a3114e0d0c8d68cfd28064b9200bc0a7068a000c04c8a1b002e029c06e8069280e496c01c87bd0f9e0edc3e589270046080c02682990416014c5028d410baa077c0ed81fb151a2c44adb83091a6e103422880b680a7005c05387cb0f7a007c02e811b00a5005e05380dd0f7a1f2c04c8003002e007c02e804713c60d1450d81b700b6490c53f40178132000c011838f014e037403494070f9e249c00b824b0d0617f430281130bda02841a28d36802f029c3de80990006008c03487cf076e03741a280ed002e0312076d47f151a09c47bf40c5803600e40a284fd0b8603b2053c06916c2037401c80230132000c062838f014e0c7caa940a78132000c01180c5003e2d5406e80390f7a1f3c1db87cb0406029c07881df03b610740fd81151fe616b40764115971e2ae481e83d881e3007c078801723e60d9c00384c70a4216bc19c40f181e22e3c0c38ab881e3495c95b8901156625645a640a7803e2e445f48559014e2d3c99e852310520d9c4ac80171595029e0ed80a71435031600f87bd02b501a63de87cb009a031400f806901e2056a034c0c50f7a1f2c026800300d203c602382990e760b32034c01f0f961f3c3de809916aa03c45be8b9117d20b3439d8559000e32ec453834322ba2b2c99e8069169d03c65aa87cb01e216b43cd89b3059a2dea078c02301320ae407640c596c20264001804d0f7a031416682b90f36008c3b680ed140a17542fb40ed8eda378c2fb40dd8132000c7a8404d86820d345aa40038006171404c8797009a003cad99169012a378478e404d8f3203b4101831b0f7a0edc01880230f96026400185c50d3a1a5444f804d03be076c05b80eb0d1210bc4f993f1059a047406e805d16aa10740788361014e0f0452c8155084103c602e83d9171e09c426383210ec605b206ec11516aa2c446a08cf928fe0c2430740b782d6339c17b87530031013644f802301321ef4075804d003e2812026c7990f7a000c50b80dd008e0134ab193f0809b1ef450b80dd0b66011c44f879901da080c18d83b70f96000c34480b708b60134a01940106be093c40b40dd82e62d5205bc55503d501de211957a809b1f3c04c804d0f2e1db2026c04d00ee037404c800f06a21f2c3de85c501e21e7c01883b719ce056c09d815b076e0d4405b82710376005c0df8a052802500c229413b844e1904103908f211a15a41a282d519f503c604c80a881bb0264007820b03fa0e1c05485c50f3e044c018871080ef0264007804d06a21f2c3de820b03fa171406e838700ee03c417987dd050903c61db853506a2056c05b82710376005c0df8a052802500c0238af318e230047058c5e80ef01341a887bd001e07f41048783013214d42a0820b01ba0e1c1db85490f9601dc2e28227044a03c43ad870928a2243445b879f0026005442682e50276500c0d682bd06be11a41d98f01215904ee0ad81df00ba3b0c16d947f086103c61a887bd003e11fc10c8a0508a2070c0ac40dd8f7a190c3ac86370c7a0edc0ad8207016f423c84483452935013604c80eb00470e64101400f801e013401180312a35008e13f800f809a003c39783630326003c3db83b7004608a45978364804750340c9827b009a003c39782d10076078c69682050f2e11a4232846101da1edc34a85c5004650e424980f10a32304423f81a501b9008e00781930f6e) (ReplayFast.packedGroup 6 0x16fc5eb85ad033e2e6c8c78402833f170c2df8bd717561f1c0bc819f17120d1c8f6831e857f170c15f43698b7e1e6c192827902063eac798879d0a120dbc1b48fa0864b170c2e2879d1ea24d24030429b8536065a0f2ce79032e080c07541dd803207940ee42fd85fa13dc1924207840e0c7c09385ee871f12fc2598bc28607029c04b8302871319440bc42d58eaa0b521c1ca370f360ca2043c08721d901ee6f4826305e9012603d80488703155c0b684051441028e051825d1bbe376c6e8839105ae050a051ce071bae39940518e9a86fb36c412e857886f701140218e0286f3431420290cc86ef269c80c4371839232543da41cb96ba0d2c0e5436d801e4cc21b5c36b0cbe0e1a1b5c5e51b7a0e1a1b4c03d0c5608c4a52879f0f0a1e2408d81d307c50d9e081806486cb284c10242cd8d9a05fa0e6c1a51b76073202bc1fd020e015c249812e85570aac9f942958a721404211842c81b70a5406d422d845a0d2c5e8428f8f320144166828f1389026e0b9826d04e2086404d83b684933f7c124414985820522091d2ef02450036977800d03da0412174c00301d5087ea06868f13c64a7c01e89eb05460ba4056821e85d3158c0f6410fa81a189415186950212043c1fe865f00321e6442582e705261d4406b913703da0ba400687b486c70e6c10743618f320e6a1afc2bd016e03aa125c6250cf6092c9dd800b0516083a1aec79d0129077e136827103bd0d662e291470f3d0d5e0f7811886ab070c076435382361e143cf435182b604621a4c32912950cce1d1849c820b041406c817286031bc430c917c825b07fc25a812c84f703441fa95d907ce03dc13d4235814e0574079810101fa08d433182ef08ce19449cf812f02f21edc0a74057a2be015a175c40502b90256a068de1012a39e213ec4fd19b9075617581d484f7057419985252a7d09ce180827b04e6131c13e42e585ca12e41a1cbc9069609f20ffcfcf03fd096612b861b07fe101c12c8f14824b182c3804003800604920bdc00302f5073e00181ce8137000c04d41978006065a177c00305dd06c600181b08553000c154402180060082039c00300e50d06001843c8423000c108430380060c0a173c00305cd0cfe001895e8673000c1ce43338006104a196c0031ebd0cae001836c85b3000c16c42e180060b8214dc00305350c9e001895a84b7000c12d4321800615ba123c003048d0836001820c83ef000c0fb431f800617c205cc0030171060e00181828253000c094431b80060f72188c0030be50036001800c8603000c180429d80060a72152c00305490c3600188028613000c29543058006274a17bc00312a50ba600188be85cb000c78c42e3800639ca16ec0031ce90b6e0018e2685ab000c1a442d180062482162c00310010af600183548577000c48442b380060e4a153c00310b508ee001823a853f000c70042998006517214bc0032aa90a2e0018842850b000c3d841ef800607ba0f6c00303d907a600181e884ff000c6aa427d8006356a13dc0031ab109ce0018a9284c3000c5d4424d8006332a116c0031ac508a60018d68843b000c5d6421b80062e9a10cc003175d082e0018cce840f000c57b420380060e0a0ffc00318e907ee0018c7a83e7000c5a041eb80062fc20f1c0030701077e0018d6a83bb0a3c2c741db8afa1014073413b8d36075c09d85a91de63d4426e81dd253d075e00186f702763bcc272938282771a6c09d41bf80064a7c0df884308d104ee00181d7253e06fc42181db08c611742d5849f142604ea0edc7f303ae4a7c0ed866903bb0ec434741db8fe607740eb81db253e1c041178003108606fc0fe922f08a212341d88a271b7a1a3a0eec00303ae4a7c42181bf007a18ac377876d0d0252944a841db837e18ac11382230eda1b0c38041d7840a4e7c4a480031ea209e49c141d38ae224fa0e5c00318ed06fe27e802d0d1d04ce9ac8f49201e3bd4823813320a505ae001813f02d605720ddc003258906de2a792ca8347000c5cc834b1a45064e042815c82f33f0c0bc418f8976553ca5385b0812f000c04b41878f0a05bc3d98d132b0105be0018ef103a502c63dd8157067a02c20b5ce75075a103a058c7bb00063ba43dc80b10bae063c1bc8bbd030e0d2c0ae812f096a13040b78bc88163063c0c99269030e05ac0ae94c1115621ec159834b075e029c0588b528327000c0c3816b0bae063c0ae855d06961ee40c98a550ca21304a608273115622b443d88d10ed61b7cb1283d8832705740c3816b00060d2c13990ff115a2344455887b0aba3f14328833f0ed61a845378b52831f30740c3c7bb02ad05e60018c7e82e7000c793416f80060de40d3878f086a569421c83490a76140c2808a370a5a0e8c24583cc82d70d2c3db8b6482bb3eec0ae416389c616fc1c4415d800631ca0adc00303e5055e001830482ab00d47a8414b858a227a0a1c003189d04fe0018ba700ba0a9209dc2570dfe1db209ac15d026a063a088c003170e12ec2608110825f000c0974139838a4d0a096c0031dd1046e00187d8822b01140bc405b80b614a2054d39f08e1016e02d80a88157000c05540ed800607bc80940ab83da404a02dc0030f364e7c0768843280e1cec104862905461e643ca82b908e216ac2fb83d5034e1114ab8805b0155044e078825f1f5e1b3c7d640f1882a)) (q (ReplayFast.packedGroup 6 0xfac1b2859b0b561c4c11583290bee0fdc17d8199088a0e2c184829705b20504123806b024e0542071c49f0062005c8a680fd006608143a58279014e1eec03380db0c3a005c8a68205040203f4132924b0f92173c115836b065217dc1fb859b25ee236c17982c90611036e24f8429017e03d417840bf83fa4d2494f862b06d60ec2033c2790d7d00ce2b58b2504f64a048b1913b04620812018c279014e127c00b80db164a0f9c01880f701fa4b8c89185a50b4e10fc8b187e302f6046c19a86b702524d8425d82f7091a1e7c998913b15d500c6018849f0106041a018c279014e036c05f830325a605e200bc5930b8a16fc00b849f00ce00cc13c80a701b600c497191d307ce03dc07983030fc605e2069c58b082900ce2e280170b7e00cc096815c814b0284200805380a6099c14440a1814a097413490c8806700cc033879d0b8617149a48017093e16fc2c9940f014e036c9b6860b25c5019e3ce85c30b8a00cc9a48017093e16fc2ca8173008a057403083510eda15cc033823300f23aac08c842703de0dc4173406782e601140ae849f269201841a880850851018611782310851011626184b9054900ce3ce80170b7e17143cd804502e607dc244803304e611540d985dd069603241524045802e16fc2e285931ea2127c13c80a701b600c49b68b2507e500c60ae8111096e0a9200bc0450f3a005c7a883670371005e02280170062040c0dc40318f36005c11880170f3a00c411782690b8617149a482230265005e2e185c5269200c43ce80450b7e005c3cd806501fe046200bc0310f3a1e6c2e185c52692005c0338118802f097413490db21921db40308fef035e04c45d590b5067a2e6c50d83230716005a033c0670b2a165c2e285c30b7e00c4022879d0f36034c05380d1269209a412e90c900a6038c1a580a1027e0a9464881ed0a9e05c4432816c81c700c42df879d0f36097413490db0b86042c85a80450b2a165c2e280d301f23f2c04480530086019c05380d12692432430b85ad1436038c5eb8bab1aa603c2071c0a701a2185c018826904ba01142df85c50a0e038c1d6815d09aa03c410e84ed031e05e43db830c81e31c1c157833d004e1fdc3fc8811110e0a04183871a81c70a94437840502d9034e12e805304d24d240b984d3041a2f1404f80d3068e0cf40308b71172e40b47e582bb1d6d019e018879d0f3601143e386fb02f209a412e828280cb134c5e2806103060462022c79d00360dbc11785c30b8a00c41b79349000a09a4876804508520bac877404586de08c400d40318b7e0114032803103de06e47a24031806216fc0ab4065808a09ac01885bf0b8617142d6859304f2029c0328bab043608749d5868d115222b443088d108ae275c36e843302ba1a849b7826080cb011413580f1008a09e405385bf0b86171433e868d1922011413c80a70b8617142d6854f021a1e743cd811d01c638cc9a48064808b00c42df85c30b8a1e747a8879b269202640528067014e01147c3867d0d1a04fc18d821b1922142495d4045808a1e742e185c5003600c42df85ad04be05245d5821b043a06dc9d5815d11521354430851504c105263ce80450292067c08c41498f3a17142e185bf00623d449a480a500ce029c3cd80990b5a141c28481fb021b01749d5877f11a622a418d858910c229aa052cf8104be3e8a033c5bf0f8e05e42e180450f3a006c2748d8302ba00c42e285ad02d60b7416d85db012e22a4071819f104204740db94e9043501160b980310b7e170c2e2879d0f363d4400d835101324d2405284f50292097c7c0857307ea05c40428ed9266e00ac1138f7d067e04347b182b7058201147bd806705ae0cea0a4c5c30b8a1e747a893490f3602642df8f871f4609c40ef82190bba32a42a785090efd02963ce879b01321f1c37d8179014a19847c940a584be061a018c03102e609b40a48f830f363e2c05287c70df605e40c3cf850ec63df2052c5c5006216fc0a4817304da1e741a88f870eda3e0c2d685970b26164400f84f50cfa15cca308f3b014a07bcac08ef1030e057c34083db1fd60b120a4c79d006205240dc836e829300c42e285c3269208bc11881b9022b3e8476f8fa508520baa018c031022a05247a282790696170c2e284e902ba3f3c5af81b7a6be1f5c08e8713064905262d6834b006204542e280e3033e04740db83ab281e05749af8b5a822b16fc77140318b7e1714053826f006219f4078c0f10f3a3e1c0818fa68063029c2e185c5006232440cf868d01e31e747a440318a9e09bc1a585c30b8a03c408a8f451e761e743cd8347020203ec032952b063e4d241118e3302925264ac29163006104562a780f102e209bc1a585c30b8a3d1479d879d0f360d1c08080651e920c7c76a934904461a347198f431e6e0b0408a95851e8d03c61a580f10b8a2d6a0cfc5bf0b86038c08e819f0b862d7a0cfc34b0452017495d8a3281c716fc2e18369033e038c1a5805d0451038e0cf81d90b8617141b48c910b7e2f5c5d58ac501e20c442df87c702f216b42e18bd70bbe2eac0ec82cf0f722f74953834701c6084424192fb171103c62d685df115a2344346826f2bfe03c40b6419f8b8617141b48c910f3616fc2d68a33057e2f5c5d585df115a23440cf80a70d1a09bcaff86e101e31a84324879d084a040c078419f8b86) (q (ReplayFast.packedGroup 6 0xc4155403f8baa0a9c0b782130a7a30ba014c41f21dd001600b8005005204f4a574029802e284c0028029273e0604048888d0016227c33d94d703a2029c01f803b0062012c081805712a227a429e951100f60644a4c804703420672023d499008e06840bc80c5012e07ca03dd285036a552402382d1040d015e2e9828b1bee06d4182404b83020244509939f002e0bd403d82631bd639e2014d39f03020244446867b29ae0744100810101fa08bc041807f0bd208d42ea85c709c100160e88031000a0404117836e800b005c509879f03a2029c9cf803f0062015c06182230462501c0258425016a001413490e51ff23b1415a80290bee4bdc7c6404b802e284c3cf8031007e074406194070462088c02b80a7273e03ec08180ef0b9e14fc145829f0b064a7c02540ef802e4e7c2fb92f70cea09a477a8fdd206a40fc80782ad0051030e1b3836e80af00bc132403f802e521c34095010f162544017826503a2029ca808017290e1e2c3408951005e458c048803b10ea04dc05e86bf006245f4158815d0f6e05e432880c304c637b201dc0170ba20744053803b0402284c01f84cf09aa057402b868112a200bc13288ef04ee1edc0bc86511bda098c72c405783a200fc08084d502ba135c08180fb099e00ec509939f014e174400b849d0a8a14e473c85f7065225443cf87b50bea090c02b811b0e5a0f3c1988fd0807f074401d8a130062005c01f80f701e6535c091836f126a08c408a8269209900fe9cf85d1029e125c24c86b50a72254201dc1d1006200ec118819a8077074405380ef099e135407d81010206135c0ae812702fe0814328894d2b721e640bc83850f6e0bbca63812d007e00ec8b69606807f532c01f412d82ca121c22c81ba807f002401f8147047a0b2c11082ed03a9049e0e880ef09aa057408180fb099e029ca9581fd28222534312823700324c24299854527de1e64328877902f103be0e880a70ba200c412b93f303fa08bc312812707ce4a0421482390a6e03bc3cc8b8d022244944138362824f095c9f986250216057432881790f921edc08e81f9007a10e406d411d8216045412a8f00821b1eec3e48389076d042e7d28255215903d6161940481e33f840a685ee81b7038c12b89310d2a1e6408d805583a61722018c0551c26036c018815d00aa05cc25684c50986005c654869b03ae447c11640db8062057402a8173008a00c40ae805502e613143e682e480ab0154018827902ba029c25b81fe80af09e402b40af802e284c3cf405584f2127c02a817d015e036c8b180f105e203d405340f1893e01540be80db06b200c4033847281b702bc24f80550062003c117800f02ba005c12c87f300ce1e7a057c49f00aa05f401880ad04f20d6402bc77304910156018849f002e015402b85cf0462003c73c818102c6002c1e8405780aa1a7413c8031093e005c3cb812f0ba202bc02b862f0b4608c473d836c815f535c056c231001d01563cb879900a9019e347873b253d015ead284391acd015602a82790062127c05380db00ae04bcad284390a5e14f429d853904a6125a02bc01700aa09e405380db0062127c13e8a7b00ce015c01795a480cf00c40ae8279014e12ac0e54055802e168c2ce8055045e39e400740558d2a019c02a80578302003a02ac69500ce169c2ce85a30d3a038c13c8031093e005c498868f253e00f411183ed0bf6015c5c680f7025e016444887bb004602b438880550031019e2d3801704f200c40ae849f011602448978a7b020e029c00789e3095607b43dd81bd039500c624f80170062019c13c80a701c6020c22d80db015e003c11880f1022216a4085810d0f92492c95987bb1a3606ac0bc879929320a6c10180250d163e3a088c00f046210a411c80170f2e05da086c0f1006202bc00780670106127c1188429253e038c085856b0f320fb4ac6410b80ce020c24f8031015e003c118842901e2118494f823901c6042c8928b8d23a60d82085c06704f2020c24f8031015e003c118842901e2118494f8239044600bc071845b014e027ca89816703520fac1d480590fc645bc07b8179028a03a404b8799053a47b456840f1806202bc007806704f2020c24f823108524a7c07180a7002e2524b1487f31de610ec3cf848d05860fa419b9419013d02be018806704f2029c04180db01c6127c00b939f08da0f0c078852f0a7a14ec29c82b1052a094c115867b02fa02ba078c031002e4e7c0338279014e036c73c957081b7173c2e8828b01b5038e0fe8201001d036e0da80db069a0934257820a81b70984257821c813f4d8425781a3068a0cf413040678062127c0e8869b03ae11ca018c0311c26019c01880c903fe05cc00b809f094e12f411685d118ae1abc0ad8dc90b0a54aa033c03100ce1bdc064c17304e611541a582a501920d0a033c0311c2500ce25984bf071e0d2c13f4031802e09e405380310f9245340bc80fd0f7600cc03387970f32036c07183010655038e24f84290c4636e48be82cd0629036e13c95b9229a03f495985cf093e00bc3128231295e36e434f941904720b7c1f5844504060a6c34882551f321b347ce40678062005c8a680fd00661eec13c80a700ce036c1188279014e00c400b914d01fa127c3e487bb0066019c06d864902f24acc2b5924b0b9e081413282010e96038c75584270a8e) (ReplayFast.packedGroup 6 0x43203bc15d0086001434d810d012e02aa007c0610022019c00289eb00861e5c0ae8029002e04242be8407001e00f40fc81770276070c08681ec80cf057400289e300fe1a3c0ed40118086001403b80430f2e00141518029002e019c3e6801108d5019e030815d021a019a030c0430052001400b819500c2173c2f3807b007a0f4473c407b808600140ca87cd02c652ba02ed0cd00ba3c1a03bd4d71ee901860028195002e01842c18005032a010c00b828b00ee09746f68e7880ef010c002801700d73a4c73c40678052010c00b800505461e5c008823e80c3005c0148043000a0a8c3cb8195002252bc37a846a80bb10048634011889a01fc112828b03da02c40088181034a0166312867b295e024c37280c080ab001400b80e701261e5c28985ab04ba3792023c2b30236196c1c34043800a0154023804309d20494aed404380b20014023805500ae00a400b80a707ea3d44a03876d05720344041805300ba03e426a80610226097403b82691d323a547f78fcb035e010c044907d0fee1fe43fd880510ae2154194837514360e2c0ba82b5043a09841a7831301660c5c2ac8479019901863b6926f047d01763b6807d25de042202cc047000a01543b687cd09ce029c03e92ef2bb5011e02b8017000a01547a894070e26011c3b680290c9208cc029877302f201640f387bb0f9a139c2f282270036042405f85170246456450d8251075e091c12d829702ea054202cc057002e001402a87731ea2501c3b682b900b2501494f89c1281e0b9ca1a829f069101660028f510466015c00b80550f2a501c023876d057200a4145873b2692016408481230e9616ac0e181ed0ae634ea02cc0050eda3d4402b86290e5202f4145801700aa1dcca0382b9005203e4274811b00b20e0c516854908fa0c8202cc28b0bed01560028f5100ae011c3b682b9005205740fc80a100aa034c11980a50036017402c812880bb005c3c587730bce1bec14f82b31fbe0d2202cc00502ba3d440fc8233014a006c314876d0572249c00b828b0e5e1ca405e87950bce1bec1598fdf05260e0a02bc005015e1db202ac3ff080a006c07f8052809715942c64047800a1db47a88029002e011c3cf91210b4a1e1478787f3031655c400884e30d1e47cc0f64047800a1db47a88927008e1a14025962d1846016a025c029000a1174033813b253e016c394848d010617942118dbc808f00147a8801708e255c4033403ba80e3be2014c0050232001400b80292026063473c403180ba0b8c075402f8c4a52bc34f8fdf032900a60028dca804b11945c2400f885204740ae4005800a00c400780250dee095a012c6ff0009003e00286ff14264e7c0078031002e00943cf89490c5200a494f803d0e760f5a014c231005208bc030811502ba09a404340258dee0012007c0050062085a002c1d1001e00140188257001e0014081952a801f001401d800f046200bc01d81d109be011c1458005001e08bc34a869d01c600c400b823908520efc11181110b52012ca6887c90ad64acc6de83a90f32346c23f81dd07da0a6c05b8145004a3e5a025c4df0852118400782390d3a038c06d879907da073402b8081269a0fa406b875100a100be0e880050076003c0238209044601ac053805502ba0a2c117802f0d2a1a7407180170f2e1e6405680d70096119407d84e30766025c02c844500f656bc15e80b704ea09547cc8f95080a3b6a03dd36107c601ea02cc05917ce1634a4b40ad8f32001401d800f00d6029c11786950d3a038c025800500760154223846509c627340a68978812f02c4008406b800a02b401d4055800a00ec007822f0d2a1a7407181d1014e040c118804b82ba00c4085811d0ca200f4033805502f1011e002803b001e08bc0188231253e011c0ae811d012e001401d800f253e56f40da93f1002e1e64a3780f0808f001401d800f04624fc411c84df03a100ee023804b27e208c401d823900d6025e08181d080d7011c025929f002e56e44a68625070e38ec01d93f1078e06d40028799029a01aa01dc0470096005cadc894d0c4a0e1c71d929f045e04a40da8231005e1a7c002803b0062057408e84eb09de040c2e795a30f92029c37682df02f219440d38097036202e2025c0470412012a02bc1ed203a09547a2404b808e189434f802f002e0a2c16f95b9129a0e1c11780050062088c118804b00ae15ac0628b85117a3de43dd80d7016a0e842168cf30a8e45fc0d282f9032e078c85182551f2d02d602387c902f208c400280b4818b011c3e48179046208bc0028429016b139c2f380b48187070c0e28158816b54bc9f780e90f321d8c7a640578f9205e41188005007600c40ae83d3023a13bc05381030ca24fba025c0470c4a08c41178005007600c4025815d09d60f4c08e404b808e001401d8031009613c40308b8513c6056c1b9404b808e189434f802f002e0a2c16f804b0f320fb2025c0470c4a08c4111869f005e005c16f95b9129a0e1c998822f000a0734025808b22fe0a6c9b08057020601ec3db820306ed01ee0bc82a9012e2ce202bc429020e2e144f181ec809756e4023822f0c4a088c34f802f002e0b7c0e68231182236ec0258429022e33ca025c047044608bc00280fb0206224423b8cdb01d21e647758179012e2b440f54047806200ec0028047033613c49f94047800a)))) (q (q (ReplayFast.packedGroup 6 0xc2c6eb4019800a00040f7810529ae0462007c0090006000400280170f0a1eec02d879f0d2a003c07681ef002b535c082400f83fa189414980b1005a003c16a824a801f02c401681fd0c4a0a4c2e9800b02be15cc2a583e900321c4406b833e8017056c8094009800600040b98005002e002431294af0d3e27ac1dc82df00161eec007807906aa404a007c00b0f7600240028003295e27ac1dc80170c4a1a7c16f86790f2e4cc400084f10776003c0d393191a2e0ba2005c00b0012001400194af13d60ee400b86250d3e0b7c33c87972662000400781a7002a13c41dd93611a2e00c200ac009000a000ca57800d0015003e0048005000652bc00080ed001b179c809400b8012001400194af13d60ee400b86250d3e0b7c33c9331000205cc03c808b2026070c07681e90f9217944f1800b26923aac9b680c68013000c0008173000a1db4029800d25de0024007801b01c203947c38f890d920eda007c005001e00462f38118801f002400b80050eda003404691470f3e000c000811b05661cbc94f856c801300143b6800d011a1eec004400d800600040b98005002e01e406c85e7001a187c31586290ada0d4a006c001000a000c0b9807901b2179c3b6800d0b4e02448b183ba801b00040b9800500f2000c06c85e709ea007c1f385d105721db400b88bb069200040b9800500f2000c06c85e709ea07f400b811b008e13dc2b6929f0e5e0e9c0ad400b802200ba001c003000a005c15c8f510eda4e7c509879f0f9a18a4004800b0122083c14585aa801300147a880170eda284c3cf9407273e0004122835103120cfc0f781a71119000e01286f10d3600040b980050f9a1bd403c80032692278c0ad94d72025000e0b98429001e09b412e81cf0229000602180030de20002003c2330129000600380430a3e0002003c04300a20004a5784470cf61e5c0018233044e186401480d1000a005c107828b29ae0424271800708be133c00481710302227c73c812b0122015400e853d0a760df4806837b005618b494180d700c6028c3fb834b0ce20034a6a8142801b097410a8dd0801307b4006814b068100060218799000601441198029000a005c0138009000207b402e804e8003010c00282a300a21e5c0008009002a009c1dc89eb0f32000c014801703b2278c01e805f008208241bf40418c32083c03091ed0cba0b8201ec03d088a110a00ac03901ae163a004c001004e00141dc89eb000601441138233008600a402681ed02c20024335857307d625dc2a580d7050a0cba004c00300a2089c0138029000a08cc02681ed00da05844f1817100861864004820f008200043cc89f30afa0ee44f582a301a21a3c07386170056018c3fc886d002a111c34a83bd00be0614ae793f705f900561198649005e13ac3bb87711e220422000c027000601441198227014e00a400281290412000400a81ed009b02ec51581690212025caa6401580820054009800304664d8402680050afa0ee44f580430f2e1a2401480d1002e05c40ec89e300da06b404f85ab0886513407383b30056043c1ad806302ba1fec1af838110aa0b4c1378312800301440018233025208240139361000a15f411380a70c92010c344802901a2013c0f6817113c600040ae868f098253041c080e7115a097401588d103ea047c36d400182e24d84094857d0546192406883f50cd615cc0008179026a1fdc2ac8c110ce22c9404f816d249e097445681f511a2542436d404f804e00141dc89eb00861e5c001805104660a8c30c8029002e01f416f869f0766025c0df810e804f00141dc89eb008600a400b81e10f76079402180030c32014400b800504661e6401481e700ba083c027865f0bce04242f287c90f7607844f983b913d61e5c11382a300c2004c02083eb1e220a64013869f078a525c147402786320a841fa80050afa000c02180d10c0a1a54a3e895705a60a1c28285810e0e0a04422884703e21ff43f88839004e1c7c2f581f480c3111416f81dc80bb00f401c946f00be15fc167404f800a000c02882330052179c08485e50f9207841dc89eb00861864324802f2bc21244ae78639165a013c10f80cf126101460218025800a0d72007c42902ba003c01283791e0900961ff84071e05003e214805d02b9001e31184650d3d000e0028003002e02540214003800e020c0078007005a010c00282a30052005c3cb879900061a6c274823908520e8408493f126920a2c0288f790aca16ac0478cf28007010c3cc800f000e001403084df295e000c0ca89f312de01fa001c043000a137ca5789eb005a005c312869f05be19e41518029007a00942088419253e47cc190832d038e069c075823b0005018602187990f2e003c003802d0c4a00141518029002e08e421483a102124fc41458051037e374a028c28b038607b42b991bf0735003e003802d008600141518029002e173c0f084e70f9a15ac11c87970f324fc404183a908520e840848dbd001e05dc028808b0522059c0d6400fa7e2189434f839b05bd001e0ae80430c4a001415180290f32018403d800f01fe1bd4053865102f21edc0088695000e0d02008c15d03f252bc0ed400f82ba018403d80430f32189400282a30052005c00889eb077227cc033800f006a01bc03b80ab00fa0b7c34f87c700ff05e43b180dc80fb0704061407b8f9a) (q (ReplayFast.packedGroup 5 0x52b2004c797000a001c0ca83b913d6000437a801308ca0ecc0d280ed02a60022009c6f5000a503431283b913d6003c0008017154a52b433c82df011606941dd87bb03c9003e00380050546000c00080170f16009422680350c4a0a2c0078015002600641dc858f247645fc07a84fb0d3d00660d5844d0516189411282a30cf6023404985ab0a7614e4280842b005a1b9c9988f5b003213cc02d8333071a046a00cc625266214e40b9914b26aa008c04d807305fe381a00ac0250006113400282a3009206040078003004a11341458625006a001c00282a30002005c1dc819500161f3403d815d09b601d44a68060801f0094001844d000a0a8c000800f002a1f3400c80490015006600a80050002003c3cc89f30006001c0ca83b9004a11343e3828b0f1605cc00b81ab0b56023c0348178802b003c34d8003004a113414582250f16001c00282a3002e06040488058801f000c002800102e6003c00a815d010a056c00594d701a90056007800102e6001400a8ca90986006400ec24104ba093c7b8401987ea0094001844d000a0a8c0008017295e00644f18a7b009100667ad8180802b000c012844d051600140008173002e09c42628e911cf20902007c00f00060094226828b006a1e2c00282a30002005c00a802d244a021403a923b06721114608828d01390056000809b00060094226828b000e001400b800900d60652007c003004a11341458625006a001c00282a3002e52bc4a683b9032a018403a8009821a0572003c0050006005c00340038006001400b80951ea1000e0078003000205cc00283b704e200543b6857d0f2e0064013800900f2007c120801d039212cc070833501d6068c18e8f668013009c00c8005002a1db43cb83b913d6000400780030012117c1d995132026179c1a081c50382046c27980eb269600ec01040278032001400a876d0f2e002434a8625077200040b9800f00060edc13881fd2b4a0074265811b001613dc193815f0aea04e401c844907b60c3a00ec0790386007a00cc015000a1db4004800102e6003c00183b704e203b400c84cb003e09040f484c502ba483c4e18818803303b40068173019601e200ac009000205cc0028017003200542de801d0f3e004408c807908de11cc91e9169153a0b0c94f4015803200040b98005004e179c00a4027a9ae01e200fceef01be038479d401d801200143f991470bce02340824019801e00240fe80030002001400b805b0236006400e879f06a21e2478787f313c6057c2ba862b0d1e104427b855e803b00642ea800102e6003c00183b704e2002400280170f2e535c03c80d9007e117c0e285ab0ac2) (ReplayFast.packedGroup 3 0x12474592af06ad003603280988017001c0028f510c52001c02b4009813209a486d4007800e003c44f4007800a002400e80030002001c34d87cd02e601140c9800a800f1e643cb800500120074a068003089a0ee44f58001002e00341f682df0b5652b421c8007001602140974007800a001c0ca8001002500363cc8005000e0654000800d00271f244f9809b02f215a43b182550c1d00360028009003a503400180350546000400b800d1822002c06489e3010a29ea006c00500060004038800a80130014a068003006a11341dc89eb0546000400b80090f2e1e6437a801307da3044038800b000a0032009c2df0766))) (q (ReplayFast.packedGroup 2 0x1ec0ae84db08f5002e00380050eda005c0548003000a001c7a88233000205cc00b800b001a012c04283510f761f3401b83b70066004400d400d800a001c7a880030016286c0aa820f0516028411980d305721db44938001002e057403d83ff06a2006c4f1807109ea1f1c0bc8763001a1e54a0380f5058e) (q (ReplayFast.packedGroup 1 0x3c1a8800d0f9a1f2404d934902f21cec3b18008801f00140038f51001618ac001815513c60482006c005000e3d44001823301a61db4000801706a2) (ReplayFast.packedGroup 0 0x50002000c0038f510466034c005929f1436)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34518 : (runProg 6 (evenMask 217) (s34518,get4 s34518 0) p34518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h64 h70 h78 h84 h87 h92 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s34518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R (R Z7297 u16 16) u92 92),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4568,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,(R (R Z5234 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2513 113),Z6112,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z185,Z3654,Z7474,Z185⟩,⟨Z1276,Z4838,Z1276,Z1276⟩,⟨Z2021,(R (R Z5550 u23 23) u87 87),Z2021,Z2021⟩,⟨(R u113 Z2720 113),Z6442,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z398,Z3883,Z398,Z398⟩,⟨Z1416,Z4991,Z1416,Z1416⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5664,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2889,Z6812,Z2889,Z2889⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4370 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1621,(R Z5128 u78 78),Z1621,Z1621⟩,⟨(R u45 Z2306 45),Z5798,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3121 45),(R Z6975 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R Z7328 u16 16),(R u65 Z31 65)⟩,⟨(R Z988 u87 87),Z4624,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1878,Z5270,Z1878,Z1878⟩,⟨(R u113 Z2553 113),Z6226,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3722,Z7605,(R u22 Z267 22)⟩,⟨Z1307,Z4876,Z1307,Z1307⟩,⟨Z2050,(R (R Z5572 u23 23) u87 87),Z2050,Z2050⟩,⟨Z2787,Z6488,Z2787,Z2787⟩⟩,⟨⟨Z466,Z4020,Z466,Z466⟩,⟨Z1477,Z5018,Z1477,Z1477⟩,⟨(R u43 Z2213 43),Z5709,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2972 u62 62),(R Z6888 u70 70),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4388 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5145 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2323 109),Z5857,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,(R Z7016 u70 70),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3555,(R (R Z7360 u16 16) u92 92),Z88⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z4751 u78 78),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u109 Z1931 109),(R (R Z5514 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2614 113),(R Z6280 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z3794,Z7664,Z341⟩,⟨Z1341,(R Z4913 u78 78),Z1341,Z1341⟩,⟨Z2066,Z5603,Z2066,Z2066⟩,⟨(R Z2838 u87 87),Z6646,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z505,(R Z4140 u78 78),Z505,Z505⟩,⟨(R u30 (R u22 Z1524 22) 30),(R Z5063 u78 78),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u107 Z2236 107),Z5744,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2999,(R (R Z6924 u16 16) u70 70),Z2999,Z2999⟩⟩,⟨⟨Z751,Z4436,Z751,Z751⟩,⟨Z1769,(R Z5164 u78 78),Z1769,Z1769⟩,⟨(R u109 Z2360 109),Z6022,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3297 128),(R Z7064 u16 16),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨Z159,Z3613,Z7415,Z159⟩,⟨(R u22 Z1111 22),Z4781,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1975,(R (R Z5532 u23 23) u87 87),Z1975,Z1975⟩,⟨(R u84 Z2669 84),Z6340,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z366,Z3849,Z7719,Z366⟩,⟨Z1371,(R (R Z4968 u23 23) u87 87),Z1371,Z1371⟩,⟨Z2089,Z5625,Z2089,Z2089⟩,⟨(R Z2866 u64 64),(R Z6727 u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4178 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1585,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1585,Z1585⟩,⟨(R u43 Z2252 43),Z5768,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3061,(R Z6946 u70 70),Z3061,Z3061⟩⟩,⟨⟨Z812,Z4520,Z812,Z812⟩,⟨(R u43 Z1801 43),(R Z5184 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6064 u70 70) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3320,(R Z7186 u16 16),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R Z7305 u16 16),(R u65 Z19 65)⟩,⟨(R u84 Z923 84),Z4576,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1858,Z5244,Z1858,Z1858⟩,⟨(R u113 Z2517 113),Z6124,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3677,Z7489,(R u1 Z195 1)⟩,⟨Z1283,Z4846,Z1283,Z1283⟩,⟨Z2029,(R (R Z5554 u23 23) u87 87),Z2029,Z2029⟩,⟨Z2734,(R Z6456 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R Z402 u70 70),Z3934,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1423,Z4996,Z1423,Z1423⟩,⟨Z2175,Z5668,Z2175,Z2175⟩,⟨(R u113 Z2921 113),Z6825,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4374 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1625,(R Z5132 u78 78),Z1625,Z1625⟩,⟨(R u45 Z2310 45),Z5806,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z6979 u70 70),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,(R Z7335 u16 16),(R u1 Z37 1)⟩,⟨(R u84 Z1021 84),Z4676,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1886,Z5274,Z1886,Z1886⟩,⟨(R u113 Z2557 113),(R Z6246 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z304,Z3759,Z7610,Z304⟩,⟨Z1311,Z4884,Z1311,Z1311⟩,⟨Z2054,(R (R Z5577 u23 23) u87 87),Z2054,Z2054⟩,⟨Z2801,Z6526,Z2801,Z2801⟩⟩,⟨⟨Z475,Z4056,Z475,Z475⟩,⟨Z1507,Z5042,Z1507,Z1507⟩,⟨(R u43 Z2223 43),Z5713,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2979 126),(R Z6898 u70 70),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4402 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5150 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2327 109),(R Z5954 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3236 u64 64),(R Z7024 u70 70),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R Z7381 u16 16),(R u1 Z100 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z4757 u78 78),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1955,(R (R Z5518 u23 23) u87 87),Z1955,Z1955⟩,⟨Z2628,Z6298,Z2628,Z2628⟩⟩,⟨⟨(R Z349 u87 87),Z3811,Z7669,(R Z349 u87 87)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4918 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2076,Z5609,Z2076,Z2076⟩,⟨Z2843,Z6674,Z2843,Z2843⟩⟩,⟨⟨Z509,(R Z4148 u78 78),Z509,Z509⟩,⟨(R u30 Z1531 30),(R Z5068 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2240 107),Z5754,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3028 107),(R (R Z6928 u16 16) u70 70),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z758,Z4465,Z758,Z758⟩,⟨Z1774,(R Z5168 u78 78),Z1774,Z1774⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6038 u16 16) u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7112,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3620,Z7420,(R Z166 u20 20)⟩,⟨(R u30 (R u22 Z1115 22) 30),(R (R Z4816 u23 23) u87 87),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z1986,(R (R Z5536 u23 23) u87 87),Z1986,Z1986⟩,⟨(R u84 Z2673 84),Z6382,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z375 u16 16),Z3860,Z7809,(R Z375 u16 16)⟩,⟨Z1386,(R (R Z4972 u23 23) u87 87),Z1386,Z1386⟩,⟨Z2094,Z5644,Z2094,Z2094⟩,⟨Z2870,(R Z6748 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4199 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1594 u23 23),(R Z5115 u78 78),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u107 Z2272 107),Z5774,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3075 u64 64),(R Z6960 u70 70),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z824 u78 78),Z4540,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1818 107),(R Z5191 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2483,(R Z6078 u70 70),Z2483,Z2483⟩,⟨Z3324,Z7219,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R Z7318 u16 16),(R u65 Z23 65)⟩,⟨Z936,Z4587,Z936,Z936⟩,⟨Z1864,Z5253,Z1864,Z1864⟩,⟨(R u49 Z2524 49),(R Z6170 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,Z7570,(R u65 Z237 65)⟩,⟨Z1290,Z4859,Z1290,Z1290⟩,⟨Z2038,(R (R Z5560 u23 23) u87 87),Z2038,Z2038⟩,⟨(R u126 Z2762 126),Z6470,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u1 Z414 1),Z3998,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1432,Z5007,Z1432,Z1432⟩,⟨Z2196,Z5674,Z2196,Z2196⟩,⟨Z2942,Z6857,Z2942,Z2942⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4378 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u30 Z1636 30),(R Z5137 u78 78),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2314 109),Z5818,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3150 109),(R (R Z6995 u70 70) u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R Z7345 u16 16),(R u1 Z44 1)⟩,⟨(R u84 Z1028 84),Z4692,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1890,Z5302,Z1890,Z1890⟩,⟨(R u49 Z2579 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z318,Z3763,Z7623,Z318⟩,⟨Z1317,Z4897,Z1317,Z1317⟩,⟨Z2058,(R (R Z5583 u23 23) u87 87),Z2058,Z2058⟩,⟨Z2819,(R Z6554 u92 92),Z2819,Z2819⟩⟩,⟨⟨Z484,Z4088,Z484,Z484⟩,⟨(R Z1514 u94 94),Z5050,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2227 107),Z5720,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2986,(R Z6911 u70 70),Z2986,Z2986⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4417 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1744,(R Z5154 u78 78),Z1744,Z1744⟩,⟨(R u45 Z2331 45),Z5982,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3244 128),(R Z7032 u70 70),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3581,(R Z7386 u16 16),(R u65 Z126 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z4761 u78 78),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1964,(R (R Z5523 u23 23) u87 87),Z1964,Z1964⟩,⟨Z2645,Z6318,Z2645,Z2645⟩⟩,⟨⟨Z353,Z3829,Z7675,Z353⟩,⟨(R (R Z1359 u92 92) u94 94),Z4925,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2080,Z5613,Z2080,Z2080⟩,⟨Z2850,Z6694,Z2850,Z2850⟩⟩,⟨⟨(R u43 Z519 43),(R Z4156 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1572,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1572,Z1572⟩,⟨(R u43 Z2244 43),Z5758,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3037 107),(R Z6934 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z773,Z4480,Z773,Z773⟩,⟨Z1779,(R Z5173 u78 78),Z1779,Z1779⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6046 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u128 (R u126 Z3306 126) 128),Z7160,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3637,Z7430,(R u84 Z175 84)⟩,⟨(R u22 Z1217 22),(R (R Z4820 u23 23) u87 87),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R Z1994 u70 70),(R (R Z5541 u23 23) u87 87),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u49 Z2682 49),Z6404,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z384,Z3864,Z7834,Z384⟩,⟨Z1404,(R (R Z4976 u23 23) u87 87),Z1404,Z1404⟩,⟨Z2099,Z5653,Z2099,Z2099⟩,⟨(R u128 Z2877 128),(R (R Z6769 u16 16) u92 92),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z565,Z4208,Z565,Z565⟩,⟨Z1604,(R Z5119 u78 78),Z1604,Z1604⟩,⟨(R u107 Z2276 107),Z5779,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u128 Z3083 128),(R Z6965 u70 70),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z828,Z4558,Z828,Z828⟩,⟨(R u107 Z1830 107),(R (R Z5225 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2505 49),(R Z6086 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,Z7235,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R Z7324 u16 16),(R u65 Z27 65)⟩,⟨(R u84 Z970 84),Z4600,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1874,Z5265,Z1874,Z1874⟩,⟨(R u113 Z2549 113),Z6186,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z258,Z3710,Z7574,Z258⟩,⟨Z1302,Z4864,Z1302,Z1302⟩,⟨Z2046,(R (R Z5566 u23 23) u87 87),Z2046,Z2046⟩,⟨Z2772,Z6480,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1466,Z5013,Z1466,Z1466⟩,⟨Z2204,Z5693,Z2204,Z2204⟩,⟨Z2962,Z6870,Z2962,Z2962⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4382 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u128 Z1661 128),(R Z5141 u78 78),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2318 109),Z5839,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 (R u126 Z3195 126) 128),(R Z7011 u70 70),(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3503,(R (R Z7355 u16 16) u92 92),(R u65 Z69 65)⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z4733 u78 78),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u109 Z1918 109),(R (R Z5510 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),(R Z6272 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z330,Z3769,(R Z7646 u92 92),Z330⟩,⟨Z1323,(R Z4909 u78 78),Z1323,Z1323⟩,⟨Z2062,Z5589,Z2062,Z2062⟩,⟨Z2834,Z6620,Z2834,Z2834⟩⟩,⟨⟨Z495,Z4120,Z495,Z495⟩,⟨Z1518,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1518,Z1518⟩,⟨(R u107 Z2232 107),Z5729,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z2990 126),(R (R Z6919 u16 16) u70 70),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4429,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,(R Z5159 u78 78),Z1754,Z1754⟩,⟨(R u45 Z2338 45),Z6006,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u126 Z3292 126) 128),(R (R Z7058 u16 16) u92 92),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩⟩,⟨⟨⟨Z139,Z3601,(R Z7393 u16 16),Z139⟩,⟨(R u22 Z1105 22),(R Z4767 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1968,(R (R Z5527 u23 23) u87 87),Z1968,Z1968⟩,⟨(R u84 Z2661 84),Z6330,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z359,Z3843,Z7682,Z359⟩,⟨Z1365,Z4934,Z1365,Z1365⟩,⟨Z2085,Z5618,Z2085,Z2085⟩,⟨Z2859,(R Z6719 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u43 Z531 43),(R Z4168 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1578,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1578,Z1578⟩,⟨(R u43 Z2248 43),Z5763,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3045 107),(R Z6941 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z808,Z4509,Z808,Z808⟩,⟨Z1784,(R Z5179 u78 78),Z1784,Z1784⟩,⟨(R Z2456 u64 64),(R Z6056 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 Z3315 128),(R Z7182 u16 16),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3644,Z7442,(R u84 Z179 84)⟩,⟨(R u84 Z1246 84),(R (R Z4825 u23 23) u87 87),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2015,(R (R Z5545 u23 23) u87 87),Z2015,Z2015⟩,⟨(R u113 Z2713 113),Z6422,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z388,Z3875,Z388,Z388⟩,⟨(R Z1410 u92 92),Z4982,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5658,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2882,Z6800,Z2882,Z2882⟩⟩,⟨⟨(R Z587 u16 16),Z4232,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1614,(R Z5123 u78 78),Z1614,Z1614⟩,⟨(R u45 Z2298 45),Z5785,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3102 u92 92),(R Z6969 u70 70),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4563,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1841,(R (R Z5229 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2509 113),(R Z6094 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,Z7279,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R Z7301 u16 16),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4570,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1851,Z5236,Z1851,Z1851⟩,⟨(R u113 Z2514 113),Z6114,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3656,Z7475,(R u84 Z186 84)⟩,⟨Z1278,Z4839,Z1278,Z1278⟩,⟨Z2022,(R (R Z5551 u23 23) u87 87),Z2022,Z2022⟩,⟨(R u113 Z2725 113),Z6450,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z399,Z3884,Z399,Z399⟩,⟨Z1417,Z4992,Z1417,Z1417⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5665,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,Z6822,Z2893,Z2893⟩⟩,⟨⟨Z602,(R (R Z4371 u23 23) u87 87),Z602,Z602⟩,⟨(R Z1622 u87 87),(R Z5129 u78 78),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2307 45),Z5802,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3127 u62 62),(R Z6976 u70 70),(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R Z7329 u16 16),(R u65 Z32 65)⟩,⟨(R u84 Z1016 84),Z4628,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1880,Z5271,Z1880,Z1880⟩,⟨(R u113 Z2554 113),(R Z6234 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z269,Z3735,Z7606,Z269⟩,⟨(R u30 Z1308 30),Z4878,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2051,(R (R Z5573 u23 23) u87 87),Z2051,Z2051⟩,⟨Z2790,(R Z6494 u92 92),Z2790,Z2790⟩⟩,⟨⟨Z470,Z4036,Z470,Z470⟩,⟨Z1503,Z5020,Z1503,Z1503⟩,⟨(R u43 Z2214 43),Z5710,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2973 126),(R Z6889 u70 70),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4392 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5147 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2324 109),Z5859,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3232 u64 64),(R Z7018 u70 70),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3559,(R Z7373 u16 16),(R u1 Z89 1)⟩,⟨Z1088,(R (R (R Z4754 u23 23) u78 78) u87 87),Z1088,Z1088⟩,⟨(R u109 Z1936 109),(R (R Z5515 u23 23) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2616 113),(R Z6282 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z344,Z3797,Z7665,Z344⟩,⟨Z1342,(R Z4914 u78 78),Z1342,Z1342⟩,⟨Z2067,Z5605,Z2067,Z2067⟩,⟨(R Z2839 u87 87),Z6658,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4142 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1525 30),(R Z5064 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2237 107),Z5746,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3005 43),(R (R Z6925 u16 16) u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z752,Z4440,Z752,Z752⟩,⟨Z1770,(R Z5165 u78 78),Z1770,Z1770⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6030 u70 70),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨(R u128 Z3298 128),(R Z7065 u16 16),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3614,Z7417,(R Z162 u20 20)⟩,⟨(R u30 (R u22 Z1112 22) 30),(R (R Z4813 u23 23) u87 87),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1980,(R (R Z5533 u23 23) u87 87),Z1980,Z1980⟩,⟨(R u84 Z2670 84),Z6350,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z369,Z3854,(R Z7748 u92 92),Z369⟩,⟨Z1383,(R (R Z4969 u23 23) u87 87),Z1383,Z1383⟩,⟨Z2090,Z5629,Z2090,Z2090⟩,⟨Z2867,(R Z6732 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z548 107),(R Z4180 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1588,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1588,Z1588⟩,⟨(R u107 Z2269 107),Z5769,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3067,(R Z6947 u70 70),Z3067,Z3067⟩⟩,⟨⟨Z813,Z4524,Z813,Z813⟩,⟨(R u43 Z1802 43),(R Z5186 u78 78),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u128 Z2475 128),(R Z6072 u70 70),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3321,(R Z7192 u92 92),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R Z7308 u16 16),(R u65 Z20 65)⟩,⟨(R u84 Z924 84),Z4578,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1859,Z5247,Z1859,Z1859⟩,⟨(R u113 Z2518 113),(R Z6132 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3680,Z7553,(R u65 Z231 65)⟩,⟨Z1284,Z4851,Z1284,Z1284⟩,⟨Z2032,(R (R Z5555 u23 23) u87 87),Z2032,Z2032⟩,⟨Z2746,Z6464,Z2746,Z2746⟩⟩,⟨⟨(R Z403 u70 70),Z3976,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1425,Z4997,Z1425,Z1425⟩,⟨Z2176,Z5669,Z2176,Z2176⟩,⟨(R u113 Z2928 113),Z6826,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z613,(R (R Z4375 u23 23) u87 87),Z613,Z613⟩,⟨(R u30 Z1626 30),(R Z5133 u78 78),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2311 45),Z5807,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z6980 u70 70),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,(R Z7337 u16 16),(R u1 Z39 1)⟩,⟨(R u84 Z1022 84),Z4677,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1887,Z5276,Z1887,Z1887⟩,⟨(R u113 Z2558 113),(R Z6248 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z305,Z3760,Z7612,Z305⟩,⟨(R u30 Z1312 30),Z4885,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2055,(R (R Z5578 u23 23) u87 87),Z2055,Z2055⟩,⟨Z2804,(R Z6540 u92 92),Z2804,Z2804⟩⟩,⟨⟨Z477,(R (R Z4068 u23 23) u87 87),Z477,Z477⟩,⟨Z1509,Z5044,Z1509,Z1509⟩,⟨(R u43 Z2224 43),Z5714,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2982,(R (R Z6901 u16 16) u70 70),Z2982,Z2982⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4404 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1731,(R Z5151 u78 78),Z1731,Z1731⟩,⟨(R u109 Z2328 109),(R Z5956 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,(R Z7025 u70 70),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R Z7383 u16 16),(R u65 Z115 65)⟩,⟨(R Z1093 u86 86),(R Z4758 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1956,(R (R Z5520 u23 23) u87 87),Z1956,Z1956⟩,⟨Z2633,Z6302,Z2633,Z2633⟩⟩,⟨⟨(R Z350 u87 87),Z3818,Z7670,(R Z350 u87 87)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z4920 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2077,Z5610,Z2077,Z2077⟩,⟨Z2844,Z6677,Z2844,Z2844⟩⟩,⟨⟨(R Z510 u78 78),(R Z4150 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 (R u22 Z1533 22) 30),(R Z5069 u78 78),(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u107 Z2241 107),Z5755,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3031 107),(R (R Z6929 u16 16) u70 70),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z761,Z4468,Z761,Z761⟩,⟨Z1775,(R Z5169 u78 78),Z1775,Z1775⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6040 u16 16) u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u128 (R u126 Z3303 126) 128),Z7114,(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3632,(R Z7424 u92 92),(R Z167 u20 20)⟩,⟨Z1201,(R (R Z4817 u23 23) u87 87),Z1201,Z1201⟩,⟨Z1990,(R (R Z5537 u23 23) u87 87),Z1990,Z1990⟩,⟨(R u84 Z2674 84),Z6386,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z377 u16 16),Z3861,Z7812,(R Z377 u16 16)⟩,⟨Z1397,(R (R Z4973 u23 23) u87 87),Z1397,Z1397⟩,⟨Z2096,Z5646,Z2096,Z2096⟩,⟨(R u128 Z2871 128),Z6758,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4200 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1599,(R Z5116 u78 78),Z1599,Z1599⟩,⟨(R u107 Z2273 107),Z5775,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3077 u64 64),(R (R Z6961 u70 70) u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z825 u78 78),Z4552,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1819 107),(R (R Z5222 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2490 49),(R Z6080 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3325,Z7227,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R Z7320 u16 16),(R u65 Z24 65)⟩,⟨(R (R Z958 u20 20) u23 23),Z4588,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1866,Z5257,Z1866,Z1866⟩,⟨(R u49 Z2525 49),(R Z6172 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3688,Z7571,(R u65 Z239 65)⟩,⟨Z1292,Z4860,Z1292,Z1292⟩,⟨Z2041,(R (R Z5561 u23 23) u87 87),Z2041,Z2041⟩,⟨Z2763,Z6474,Z2763,Z2763⟩⟩,⟨⟨Z429,Z4000,Z429,Z429⟩,⟨(R Z1434 u20 20),Z5009,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2201,Z5676,Z2201,Z2201⟩,⟨Z2946,Z6863,Z2946,Z2946⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4379 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5138 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2315 109),Z5819,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3151 109),(R (R Z6997 u70 70) u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,(R Z7347 u16 16),(R u65 Z63 65)⟩,⟨(R u84 Z1031 84),Z4696,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1892 45),Z5306,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),(R Z6264 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3764,(R Z7633 u92 92),(R Z321 u23 23)⟩,⟨(R u30 Z1318 30),(R Z4904 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2059,(R (R Z5585 u23 23) u87 87),Z2059,Z2059⟩,⟨Z2821,(R Z6560 u92 92),Z2821,Z2821⟩⟩,⟨⟨Z485,Z4092,Z485,Z485⟩,⟨(R Z1515 u94 94),Z5051,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2228 107),Z5721,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2987,(R Z6913 u70 70),Z2987,Z2987⟩⟩,⟨⟨Z724,(R (R Z4418 u23 23) u87 87),Z724,Z724⟩,⟨Z1745,(R Z5156 u78 78),Z1745,Z1745⟩,⟨(R u45 Z2333 45),Z5984,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3246 128),(R Z7037 u16 16),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3582,(R Z7388 u16 16),(R u65 Z127 65)⟩,⟨(R u22 Z1101 22),(R Z4763 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1965,(R (R Z5524 u23 23) u87 87),Z1965,Z1965⟩,⟨(R Z2650 u20 20),Z6320,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z354,Z3830,Z7676,Z354⟩,⟨Z1360,Z4926,Z1360,Z1360⟩,⟨Z2081,Z5614,Z2081,Z2081⟩,⟨Z2852,(R Z6713 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z521 43),(R Z4158 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1573,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1573,Z1573⟩,⟨(R u43 Z2245 43),Z5760,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3041 107),(R (R Z6936 u70 70) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z774,Z4484,Z774,Z774⟩,⟨Z1780,(R Z5174 u78 78),Z1780,Z1780⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6050 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u128 Z3307 128),(R Z7173 u16 16),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨Z176,Z3639,Z7431,Z176⟩,⟨Z1221,(R (R Z4821 u23 23) u87 87),Z1221,Z1221⟩,⟨(R Z1995 u70 70),(R (R Z5542 u23 23) u87 87),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u49 Z2686 49),Z6406,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z385,Z3866,Z7837,Z385⟩,⟨(R Z1407 u92 92),(R (R Z4978 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2100,Z5654,Z2100,Z2100⟩,⟨Z2878,(R Z6773 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z573,Z4216,Z573,Z573⟩,⟨Z1608,(R Z5120 u78 78),Z1608,Z1608⟩,⟨(R u107 Z2277 107),Z5780,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3089 128),(R Z6966 u70 70),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R Z829 u78 78),Z4560,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1833,(R (R Z5226 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2506 113),(R Z6088 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3333,(R Z7255 u92 92),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R Z7325 u16 16),(R u65 Z28 65)⟩,⟨(R u84 Z971 84),Z4608,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1875,Z5267,Z1875,Z1875⟩,⟨(R u113 Z2550 113),Z6188,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3712,Z7576,(R u22 Z261 22)⟩,⟨Z1304,Z4865,Z1304,Z1304⟩,⟨Z2047,(R (R Z5567 u23 23) u87 87),Z2047,Z2047⟩,⟨(R u126 Z2774 126),Z6482,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z455,Z4010,Z455,Z455⟩,⟨(R u30 Z1467 30),Z5014,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨Z2205,Z5697,Z2205,Z2205⟩,⟨(R Z2968 u62 62),Z6871,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4383 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u128 Z1671 128),(R Z5142 u78 78),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 Z2320 109),Z5840,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u126 Z3196 126) 128),(R Z7012 u70 70),(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R (R Z7356 u16 16) u92 92),(R u65 Z70 65)⟩,⟨(R u84 Z1038 84),(R (R Z4737 u23 23) u87 87),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1924 109),(R (R Z5511 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2605 113),(R Z6273 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z3773,(R Z7648 u92 92),Z331⟩,⟨(R u30 Z1324 30),(R Z4910 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2063,Z5595,Z2063,Z2063⟩,⟨(R Z2835 u87 87),Z6630,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z499,(R Z4124 u78 78),Z499,Z499⟩,⟨(R u30 Z1520 30),(R Z5060 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2233 107),Z5733,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z2991 126),(R (R Z6920 u16 16) u70 70),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4430,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,(R Z5160 u78 78),Z1755,Z1755⟩,⟨(R u109 Z2356 109),Z6007,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7061 u16 16),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3606,(R Z7395 u16 16),Z141⟩,⟨(R u30 (R u22 Z1106 22) 30),(R (R Z4770 u23 23) u87 87),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1969,(R (R Z5528 u23 23) u87 87),Z1969,Z1969⟩,⟨Z2662,Z6332,Z2662,Z2662⟩⟩,⟨⟨Z360,Z3845,Z7683,Z360⟩,⟨Z1366,Z4936,Z1366,Z1366⟩,⟨Z2086,Z5621,Z2086,Z2086⟩,⟨(R Z2861 u64 64),(R Z6723 u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4172 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1579,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1579,Z1579⟩,⟨(R u43 Z2249 43),Z5764,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3047,(R Z6942 u70 70),Z3047,Z3047⟩⟩,⟨⟨Z809,Z4511,Z809,Z809⟩,⟨(R u43 Z1789 43),(R Z5180 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2457 u16 16),(R Z6058 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3317,(R Z7183 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3651,(R Z7449 u92 92),(R u84 Z181 84)⟩,⟨(R (R Z1251 u86 86) u87 87),Z4826,(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨Z2017,(R (R Z5546 u23 23) u87 87),Z2017,Z2017⟩,⟨(R u113 Z2714 113),Z6428,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z389,Z3880,Z389,Z389⟩,⟨(R Z1411 u92 92),Z4983,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5660,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u128 Z2883 128),Z6806,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4240,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1617,(R Z5124 u78 78),Z1617,Z1617⟩,⟨(R u45 Z2299 45),Z5787,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,(R Z6971 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4565,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1843,(R (R Z5230 u23 23) u87 87),Z1843,Z1843⟩,⟨(R u113 Z2510 113),(R Z6096 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3355,Z7280,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3382,(R Z7302 u16 16),(R u1 Z12 1)⟩,⟨Z883,Z4572,Z883,Z883⟩,⟨Z1853,Z5237,Z1853,Z1853⟩,⟨(R u113 Z2515 113),Z6120,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3672,Z7479,(R u84 Z187 84)⟩,⟨Z1279,Z4841,Z1279,Z1279⟩,⟨Z2026,(R (R Z5552 u23 23) u87 87),Z2026,Z2026⟩,⟨(R u113 Z2726 113),Z6452,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z400 u70 70),Z3885,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1419,Z4993,Z1419,Z1419⟩,⟨Z2155,Z5666,Z2155,Z2155⟩,⟨(R u49 Z2898 49),Z6823,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z604,(R (R Z4372 u23 23) u87 87),Z604,Z604⟩,⟨(R Z1623 u87 87),(R Z5130 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2308 45),Z5803,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z6977 u70 70),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R Z7330 u16 16),(R u65 Z34 65)⟩,⟨(R u84 Z1018 84),Z4636,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1884,Z5272,Z1884,Z1884⟩,⟨(R u113 Z2555 113),(R Z6236 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3756,Z7607,Z300⟩,⟨Z1309,Z4879,Z1309,Z1309⟩,⟨Z2052,(R (R Z5574 u23 23) u87 87),Z2052,Z2052⟩,⟨Z2793,Z6514,Z2793,Z2793⟩⟩,⟨⟨Z471,Z4048,Z471,Z471⟩,⟨Z1504,Z5024,Z1504,Z1504⟩,⟨(R u43 Z2221 43),Z5711,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2976,(R (R Z6891 u70 70) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4396 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5148 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2325 109),Z5861,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),(R Z7022 u70 70),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3560,(R Z7377 u16 16),(R u1 Z91 1)⟩,⟨(R (R Z1089 u86 86) u87 87),(R Z4755 u78 78),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1939,(R (R Z5516 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u113 Z2617 113),(R Z6284 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3799,Z7667,(R Z347 u87 87)⟩,⟨Z1343,(R Z4915 u78 78),Z1343,Z1343⟩,⟨Z2068,Z5607,Z2068,Z2068⟩,⟨Z2840,Z6660,Z2840,Z2840⟩⟩,⟨⟨(R Z507 u78 78),(R Z4144 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 (R u22 Z1527 22) 30),(R Z5065 u78 78),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u107 Z2238 107),Z5751,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3009 43),(R (R Z6926 u16 16) u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z753,Z4456,Z753,Z753⟩,⟨Z1771,(R Z5166 u78 78),Z1771,Z1771⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6034 u70 70),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨(R u128 Z3299 128),(R Z7066 u16 16),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3616,Z7418,(R Z164 u20 20)⟩,⟨(R u30 (R u22 Z1113 22) 30),(R (R Z4814 u23 23) u87 87),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z1981,(R (R Z5534 u23 23) u87 87),Z1981,Z1981⟩,⟨Z2671,Z6354,Z2671,Z2671⟩⟩,⟨⟨Z372,Z3858,(R Z7755 u92 92),Z372⟩,⟨Z1384,(R (R Z4970 u23 23) u87 87),Z1384,Z1384⟩,⟨Z2091,Z5639,Z2091,Z2091⟩,⟨(R u128 Z2868 128),Z6736,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4188 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1591,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1591,Z1591⟩,⟨(R u107 Z2270 107),Z5770,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3073 u64 64),(R Z6953 u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z820,Z4532,Z820,Z820⟩,⟨Z1807,(R Z5187 u78 78),Z1807,Z1807⟩,⟨(R u128 Z2480 128),(R Z6074 u70 70),(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3322,Z7200,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3403,(R (R Z7310 u16 16) u92 92),(R u65 Z21 65)⟩,⟨(R u84 Z925 84),Z4580,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1862,Z5248,Z1862,Z1862⟩,⟨(R u113 Z2521 113),Z6140,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3683,Z7567,(R u65 Z232 65)⟩,⟨Z1286,Z4854,Z1286,Z1286⟩,⟨Z2034,(R (R Z5558 u23 23) u87 87),Z2034,Z2034⟩,⟨(R u22 Z2750 22),Z6466,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z404,(R Z3980 u78 78),Z404,Z404⟩,⟨Z1426,Z4999,Z1426,Z1426⟩,⟨Z2177,Z5671,Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z6833,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4376 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u30 Z1627 30),(R Z5134 u78 78),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2312 45),Z5811,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3143 109),(R Z6986 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R Z7339 u16 16),(R u1 Z40 1)⟩,⟨(R u84 Z1025 84),Z4679,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1888,Z5284,Z1888,Z1888⟩,⟨Z2575,(R Z6249 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z309,Z3761,Z7618,Z309⟩,⟨(R u30 Z1313 30),Z4894,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2056,(R (R Z5580 u23 23) u87 87),Z2056,Z2056⟩,⟨(R Z2813 u23 23),(R Z6542 u92 92),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z478,Z4080,Z478,Z478⟩,⟨Z1510,Z5046,Z1510,Z1510⟩,⟨(R u43 Z2225 43),Z5716,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z2984 126),(R Z6904 u70 70),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4408 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1742,(R Z5152 u78 78),Z1742,Z1742⟩,⟨Z2329,(R Z5966 u16 16),Z2329,Z2329⟩,⟨(R u128 Z3239 128),(R Z7027 u70 70),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R Z7384 u16 16),(R u65 Z118 65)⟩,⟨(R Z1094 u87 87),(R Z4759 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1959,(R (R Z5521 u23 23) u87 87),Z1959,Z1959⟩,⟨Z2636,Z6304,Z2636,Z2636⟩⟩,⟨⟨(R Z351 u87 87),Z3823,Z7673,(R Z351 u87 87)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z4923 u23 23) u87 87),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2078,Z5611,Z2078,Z2078⟩,⟨Z2846,Z6682,Z2846,Z2846⟩⟩,⟨⟨(R Z511 u78 78),(R Z4152 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 (R u22 Z1536 22) 30),(R Z5070 u78 78),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨Z2242,Z5756,Z2242,Z2242⟩,⟨(R u107 Z3033 107),(R (R Z6930 u16 16) u70 70),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z764,Z4474,Z764,Z764⟩,⟨Z1776,(R Z5171 u78 78),Z1776,Z1776⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6042 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7131 u92 92),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩⟩,⟨⟨⟨Z172,Z3633,Z7428,Z172⟩,⟨(R u22 Z1215 22),(R (R Z4818 u23 23) u87 87),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R Z1991 u70 70),(R (R Z5538 u23 23) u87 87),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2675,Z6394,Z2675,Z2675⟩⟩,⟨⟨(R Z378 u16 16),Z3862,Z7819,(R Z378 u16 16)⟩,⟨Z1400,(R (R Z4974 u23 23) u87 87),Z1400,Z1400⟩,⟨Z2097,Z5647,Z2097,Z2097⟩,⟨(R u128 Z2874 128),(R Z6766 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4204,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1601,(R Z5117 u78 78),Z1601,Z1601⟩,⟨(R u107 Z2274 107),Z5776,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3078 u64 64),(R Z6963 u70 70),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z826 u78 78),Z4554,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1827 107),(R (R Z5223 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2496 49),(R Z6082 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3326,(R Z7228 u92 92),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R Z7321 u16 16),(R u65 Z25 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z4592,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1867,Z5258,Z1867,Z1867⟩,⟨(R u49 Z2528 49),Z6174,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3707,Z7572,(R Z244 u70 70)⟩,⟨Z1293,Z4861,Z1293,Z1293⟩,⟨Z2043,(R (R Z5562 u23 23) u87 87),Z2043,Z2043⟩,⟨(R u126 Z2768 126),Z6477,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4004,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1435 u20 20),Z5011,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2202,Z5679,Z2202,Z2202⟩,⟨Z2949,Z6865,Z2949,Z2949⟩⟩,⟨⟨Z618,(R (R Z4380 u23 23) u87 87),Z618,Z618⟩,⟨Z1659,(R Z5139 u78 78),Z1659,Z1659⟩,⟨(R u109 Z2316 109),Z5828,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u126 Z3185 126) 128),(R Z7009 u70 70),(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R Z7349 u16 16),(R u65 Z64 65)⟩,⟨(R u84 Z1034 84),Z4708,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 Z1898 45),Z5311,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2602 113),(R Z6266 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3765,Z7639,(R Z326 u23 23)⟩,⟨(R u30 Z1319 30),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2060,Z5587,Z2060,Z2060⟩,⟨Z2827,(R Z6562 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z488,Z4100,Z488,Z488⟩,⟨(R Z1516 u94 94),Z5053,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2229 107),Z5724,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2988,(R (R Z6917 u16 16) u70 70),Z2988,Z2988⟩⟩,⟨⟨Z741,(R (R Z4419 u23 23) u87 87),Z741,Z741⟩,⟨Z1748,(R Z5157 u78 78),Z1748,Z1748⟩,⟨(R u45 Z2334 45),(R Z5990 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3263,(R Z7054 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3585,(R Z7389 u16 16),(R u65 Z128 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),(R Z4764 u78 78),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1966,(R (R Z5525 u23 23) u87 87),Z1966,Z1966⟩,⟨(R Z2651 u20 20),Z6326,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z356,Z3831,Z7678,Z356⟩,⟨Z1361,Z4927,Z1361,Z1361⟩,⟨Z2082,Z5616,Z2082,Z2082⟩,⟨Z2853,(R (R Z6715 u16 16) u70 70),Z2853,Z2853⟩⟩,⟨⟨(R u43 Z522 43),(R Z4160 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1575,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1575,Z1575⟩,⟨(R u43 Z2246 43),Z5761,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3042 107),(R Z6938 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z775,Z4492,Z775,Z775⟩,⟨Z1781,(R Z5175 u78 78),Z1781,Z1781⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6052 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u128 Z3308 128),(R Z7175 u16 16),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3641,Z7432,(R u84 Z177 84)⟩,⟨(R u84 Z1244 84),(R (R Z4822 u23 23) u87 87),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2006,(R (R Z5543 u23 23) u87 87),Z2006,Z2006⟩,⟨(R u113 Z2708 113),(R Z6410 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,Z3868,Z7843,Z386⟩,⟨(R Z1408 u92 92),Z4979,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2101,Z5655,Z2101,Z2101⟩,⟨(R u128 Z2880 128),(R Z6775 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z579,Z4220,Z579,Z579⟩,⟨Z1610,(R Z5121 u78 78),Z1610,Z1610⟩,⟨(R u107 Z2278 107),Z5782,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u128 Z3090 128),(R Z6967 u70 70),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4561,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,(R (R Z5227 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2507 113),(R Z6090 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,Z7272,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3437,(R Z7326 u16 16),(R u65 Z29 65)⟩,⟨(R u84 Z972 84),Z4618,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1876,Z5268,Z1876,Z1876⟩,⟨(R u113 Z2551 113),Z6214,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z262,Z3716,(R Z7589 u92 92),Z262⟩,⟨Z1305,Z4868,Z1305,Z1305⟩,⟨Z2048,(R (R Z5568 u23 23) u87 87),Z2048,Z2048⟩,⟨(R u126 Z2777 126),Z6484,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,⟨(R u30 Z1468 30),Z5015,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨Z2206,Z5701,Z2206,Z2206⟩,⟨(R Z2969 u62 62),Z6872,(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4384 u23 23) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5143 u78 78),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u109 Z2321 109),Z5843,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u126 Z3198 126) 128),(R Z7013 u70 70),(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,(R (R Z7357 u16 16) u92 92),(R u65 Z71 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4743,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u109 Z1925 109),(R (R Z5512 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2612 113),(R Z6274 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z333,Z3774,Z7662,Z333⟩,⟨(R u30 Z1325 30),(R Z4911 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2064,Z5598,Z2064,Z2064⟩,⟨(R Z2836 u87 87),Z6634,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z500,(R (R (R Z4134 u23 23) u78 78) u87 87),Z500,Z500⟩,⟨(R u30 (R u22 Z1521 22) 30),(R Z5061 u78 78),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u107 Z2234 107),Z5734,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2992,(R (R Z6921 u16 16) u70 70),Z2992,Z2992⟩⟩,⟨⟨(R Z749 u16 16),Z4431,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,(R Z5161 u78 78),Z1756,Z1756⟩,⟨(R u109 Z2357 109),Z6008,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R u126 Z3294 126) 128),(R Z7062 u16 16),(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩⟩,⟨⟨⟨Z146,Z3608,Z7411,Z146⟩,⟨(R u30 (R u22 Z1109 22) 30),Z4772,(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1970,(R (R Z5529 u23 23) u87 87),Z1970,Z1970⟩,⟨(R u84 Z2663 84),Z6334,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z363,Z3847,(R Z7689 u92 92),Z363⟩,⟨Z1368,(R (R Z4966 u23 23) u87 87),Z1368,Z1368⟩,⟨Z2087,Z5622,Z2087,Z2087⟩,⟨(R Z2864 u64 64),(R Z6724 u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4174 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1582,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1582,Z1582⟩,⟨(R u43 Z2250 43),Z5765,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3052,(R Z6943 u70 70),Z3052,Z3052⟩⟩,⟨⟨Z810,Z4512,Z810,Z810⟩,⟨(R u43 Z1792 43),(R Z5182 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6061 u70 70) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3318,(R Z7184 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3652,(R Z7451 u92 92),(R u84 Z183 84)⟩,⟨Z1254,Z4828,Z1254,Z1254⟩,⟨Z2018,(R (R Z5547 u23 23) u87 87),Z2018,Z2018⟩,⟨(R u113 Z2718 113),Z6430,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z396,Z3881,Z396,Z396⟩,⟨Z1412,Z4988,Z1412,Z1412⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5662,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 Z2884 128),Z6810,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z589,Z4252,Z589,Z589⟩,⟨(R Z1619 u87 87),(R Z5126 u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2300 45),Z5791,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3117 45),(R (R Z6972 u70 70) u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4566,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,(R (R Z5231 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u113 Z2511 113),(R Z6106 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,(R Z7294 u16 16),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3384,(R Z7303 u16 16),(R u1 Z18 1)⟩,⟨(R Z907 u20 20),Z4574,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1856,Z5239,Z1856,Z1856⟩,⟨(R u113 Z2516 113),Z6122,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z189,Z3675,Z7483,Z189⟩,⟨Z1281,Z4844,Z1281,Z1281⟩,⟨Z2028,(R (R Z5553 u23 23) u87 87),Z2028,Z2028⟩,⟨Z2731,(R Z6454 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z401 u70 70),Z3886,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1420,Z4994,Z1420,Z1420⟩,⟨Z2169,Z5667,Z2169,Z2169⟩,⟨(R u49 Z2902 49),Z6824,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z606,(R (R Z4373 u23 23) u87 87),Z606,Z606⟩,⟨(R Z1624 u87 87),(R Z5131 u78 78),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2309 45),Z5804,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z6978 u70 70),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,(R (R Z7333 u16 16) u92 92),(R u1 Z36 1)⟩,⟨(R u84 Z1019 84),Z4648,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1885,Z5273,Z1885,Z1885⟩,⟨(R u113 Z2556 113),(R Z6244 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z302,Z3758,Z7608,Z302⟩,⟨Z1310,Z4880,Z1310,Z1310⟩,⟨Z2053,(R (R Z5576 u23 23) u87 87),Z2053,Z2053⟩,⟨Z2795,Z6518,Z2795,Z2795⟩⟩,⟨⟨Z472,(R Z4052 u78 78),Z472,Z472⟩,⟨Z1506,Z5028,Z1506,Z1506⟩,⟨(R u43 Z2222 43),Z5712,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z2978 126),(R Z6895 u70 70),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4400 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5149 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2326 109),Z5870,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),(R Z7023 u70 70),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3561,(R Z7379 u16 16),(R u1 Z92 1)⟩,⟨(R (R Z1090 u86 86) u87 87),(R Z4756 u78 78),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1943,(R (R Z5517 u23 23) u87 87),Z1943,Z1943⟩,⟨Z2626,(R Z6286 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z348,Z3800,Z7668,Z348⟩,⟨Z1353,(R Z4917 u78 78),Z1353,Z1353⟩,⟨Z2069,Z5608,Z2069,Z2069⟩,⟨Z2841,Z6662,Z2841,Z2841⟩⟩,⟨⟨(R Z508 u78 78),(R Z4146 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 (R u22 Z1530 22) 30),(R Z5067 u78 78),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u107 Z2239 107),Z5753,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3018 43),(R (R Z6927 u16 16) u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z755,Z4457,Z755,Z755⟩,⟨Z1772,(R Z5167 u78 78),Z1772,Z1772⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6036 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7108 u92 92),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3618,Z7419,(R Z165 u20 20)⟩,⟨(R u22 Z1114 22),(R (R Z4815 u23 23) u87 87),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1983,(R (R Z5535 u23 23) u87 87),Z1983,Z1983⟩,⟨(R u84 Z2672 84),Z6356,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R Z374 u16 16),Z3859,Z7808,(R Z374 u16 16)⟩,⟨Z1385,(R (R Z4971 u23 23) u87 87),Z1385,Z1385⟩,⟨Z2093,Z5642,Z2093,Z2093⟩,⟨Z2869,Z6742,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4197 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1593 u23 23),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u107 Z2271 107),Z5773,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3074 u64 64),(R Z6959 u70 70),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z821,Z4536,Z821,Z821⟩,⟨(R u107 Z1815 107),(R Z5189 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u128 Z2481 128),(R Z6076 u70 70),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3323,Z7215,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z7316 u16 16),(R u65 Z22 65)⟩,⟨(R Z934 u86 86),Z4585,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1863,Z5252,Z1863,Z1863⟩,⟨(R u49 Z2523 49),Z6154,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R Z7568 u92 92),(R u65 Z233 65)⟩,⟨Z1287,Z4856,Z1287,Z1287⟩,⟨Z2035,(R (R Z5559 u23 23) u87 87),Z2035,Z2035⟩,⟨(R Z2755 u62 62),Z6468,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z405 u70 70),(R (R Z3996 u23 23) u87 87),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1429,Z5001,Z1429,Z1429⟩,⟨Z2178,Z5673,Z2178,Z2178⟩,⟨(R u113 Z2937 113),(R Z6842 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4377 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1630,(R Z5135 u78 78),Z1630,Z1630⟩,⟨(R u109 Z2313 109),Z5813,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3147 109),(R (R Z6993 u70 70) u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R (R Z7343 u16 16) u92 92),(R u1 Z42 1)⟩,⟨(R u84 Z1027 84),Z4680,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1889,Z5300,Z1889,Z1889⟩,⟨(R u49 Z2578 49),(R (R Z6254 u16 16) u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z315,Z3762,Z7619,Z315⟩,⟨(R u30 Z1314 30),Z4895,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2057,(R (R Z5581 u23 23) u87 87),Z2057,Z2057⟩,⟨Z2816,(R Z6550 u92 92),Z2816,Z2816⟩⟩,⟨⟨Z480,Z4084,Z480,Z480⟩,⟨(R Z1513 u94 94),Z5048,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2226 107),Z5718,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z2985 126),(R Z6905 u70 70),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4412 u23 23) u87 87),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1743,(R Z5153 u78 78),Z1743,Z1743⟩,⟨(R u45 Z2330 45),Z5978,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3242 128),(R Z7031 u70 70),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R Z7385 u16 16),(R u65 Z125 65)⟩,⟨(R u30 (R u22 Z1097 22) 30),(R Z4760 u78 78),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z1962,(R (R Z5522 u23 23) u87 87),Z1962,Z1962⟩,⟨Z2639,(R Z6312 u92 92),Z2639,Z2639⟩⟩,⟨⟨(R Z352 u87 87),Z3826,Z7674,(R Z352 u87 87)⟩,⟨(R Z1358 u94 94),Z4924,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2079,Z5612,Z2079,Z2079⟩,⟨Z2847,Z6690,Z2847,Z2847⟩⟩,⟨⟨Z512,(R Z4154 u78 78),Z512,Z512⟩,⟨(R (R u30 Z1542 30) u62 62),(R Z5072 u78 78),(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u43 Z2243 43),Z5757,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3035 107),(R Z6933 u70 70),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z772,Z4476,Z772,Z772⟩,⟨Z1778,(R Z5172 u78 78),Z1778,Z1778⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6044 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u128 (R u126 Z3305 126) 128),Z7158,(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3635,Z7429,(R u84 Z173 84)⟩,⟨(R u22 Z1216 22),(R (R Z4819 u23 23) u87 87),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R Z1993 u70 70),(R (R Z5539 u23 23) u87 87),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2681,Z6402,Z2681,Z2681⟩⟩,⟨⟨(R Z379 u16 16),Z3863,Z7833,(R Z379 u16 16)⟩,⟨Z1403,(R (R Z4975 u23 23) u87 87),Z1403,Z1403⟩,⟨Z2098,Z5651,Z2098,Z2098⟩,⟨(R u128 Z2875 128),(R Z6767 u16 16),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z559,Z4206,Z559,Z559⟩,⟨Z1602,(R Z5118 u78 78),Z1602,Z1602⟩,⟨(R u107 Z2275 107),Z5778,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 Z3079 128),(R Z6964 u70 70),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R Z827 u78 78),Z4556,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1828 107),(R (R Z5224 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2498 49),(R Z6084 u70 70),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3327,Z7234,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R (R Z7322 u16 16) u92 92),(R u65 Z26 65)⟩,⟨(R Z960 u20 20),Z4596,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1869,Z5263,Z1869,Z1869⟩,⟨(R u49 Z2530 49),Z6182,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z256,Z3708,Z7573,Z256⟩,⟨Z1301,Z4863,Z1301,Z1301⟩,⟨Z2044,(R (R Z5565 u23 23) u87 87),Z2044,Z2044⟩,⟨(R u126 Z2771 126),Z6478,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4006,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1439 u20 20),Z5012,(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨Z2203,Z5687,Z2203,Z2203⟩,⟨Z2960,Z6869,Z2960,Z2960⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4381 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u128 Z1660 128),(R Z5140 u78 78),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2317 109),Z5829,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u126 Z3186 126) 128),(R Z7010 u70 70),(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R (R Z7354 u16 16) u92 92),(R u65 Z65 65)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4720,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u45 Z1899 45),(R (R Z5509 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2603 113),(R Z6270 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,Z3767,(R Z7644 u92 92),Z328⟩,⟨(R u30 Z1320 30),(R Z4908 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2061,Z5588,Z2061,Z2061⟩,⟨Z2830,Z6616,Z2830,Z2830⟩⟩,⟨⟨Z489,Z4108,Z489,Z489⟩,⟨(R Z1517 u94 94),Z5055,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2230 107),Z5727,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z2989 126),(R (R Z6918 u16 16) u70 70),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4420 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1749,(R Z5158 u78 78),Z1749,Z1749⟩,⟨(R u45 Z2336 45),Z6005,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7056 u16 16),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3599,(R Z7390 u16 16),(R u65 Z130 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z4765 u78 78),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1967,(R (R Z5526 u23 23) u87 87),Z1967,Z1967⟩,⟨(R Z2652 u20 20),Z6328,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z357,Z3842,Z7679,Z357⟩,⟨Z1362,Z4931,Z1362,Z1362⟩,⟨Z2084,Z5617,Z2084,Z2084⟩,⟨Z2856,(R Z6718 u70 70),Z2856,Z2856⟩⟩,⟨⟨(R u43 Z528 43),(R Z4166 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1576,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1576,Z1576⟩,⟨(R u43 Z2247 43),Z5762,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3044 107),(R Z6940 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z776,Z4500,Z776,Z776⟩,⟨Z1782,(R Z5178 u78 78),Z1782,Z1782⟩,⟨Z2435,(R Z6054 u70 70),Z2435,Z2435⟩,⟨(R u128 Z3309 128),(R (R Z7178 u16 16) u92 92),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨Z178,Z3642,(R Z7434 u92 92),Z178⟩,⟨(R u84 Z1245 84),(R (R Z4823 u23 23) u87 87),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2009,(R (R Z5544 u23 23) u87 87),Z2009,Z2009⟩,⟨(R u113 Z2712 113),Z6420,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z387,Z3869,Z387,Z387⟩,⟨(R Z1409 u92 92),Z4981,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5657,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2881 128),(R Z6777 u16 16),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4224,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1611,(R Z5122 u78 78),Z1611,Z1611⟩,⟨Z2294,Z5783,Z2294,Z2294⟩,⟨(R u128 Z3095 128),(R Z6968 u70 70),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4562,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1840,(R (R Z5228 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u113 Z2508 113),(R Z6092 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,Z7278,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3451,(R Z7327 u16 16),(R u65 Z30 65)⟩,⟨Z982,Z4620,Z982,Z982⟩,⟨Z1877,Z5269,Z1877,Z1877⟩,⟨(R u113 Z2552 113),Z6218,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3719,(R Z7591 u92 92),(R u22 Z263 22)⟩,⟨Z1306,Z4871,Z1306,Z1306⟩,⟨Z2049,(R (R Z5571 u23 23) u87 87),Z2049,Z2049⟩,⟨(R Z2783 u86 86),Z6486,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z460,Z4016,Z460,Z460⟩,⟨(R u30 Z1471 30),Z5017,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2212 43),Z5708,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2971 u62 62),(R (R Z6885 u16 16) u70 70),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4386 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1678,(R Z5144 u78 78),Z1678,Z1678⟩,⟨(R u109 Z2322 109),Z5854,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7014 u70 70),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3553,(R (R Z7358 u16 16) u92 92),(R Z87 u70 70)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4746,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u109 Z1930 109),(R (R Z5513 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2613 113),(R Z6278 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z335,Z3793,Z7663,Z335⟩,⟨(R u30 Z1326 30),(R Z4912 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2065,Z5599,Z2065,Z2065⟩,⟨(R Z2837 u87 87),Z6638,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z501,(R (R (R Z4136 u23 23) u78 78) u87 87),Z501,Z501⟩,⟨(R u30 Z1522 30),(R Z5062 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2235 107),Z5743,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2996,(R (R (R Z6922 u16 16) u70 70) u92 92),Z2996,Z2996⟩⟩,⟨⟨Z750,Z4432,Z750,Z750⟩,⟨Z1768,(R Z5162 u78 78),Z1768,Z1768⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6010,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨(R u128 Z3295 128),(R Z7063 u16 16),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨Z152,Z3609,(R Z7413 u92 92),Z152⟩,⟨(R u30 (R u22 Z1110 22) 30),Z4779,(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z1972,(R (R Z5531 u23 23) u87 87),Z1972,Z1972⟩,⟨(R u84 Z2664 84),Z6336,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z365,Z3848,(R Z7695 u92 92),Z365⟩,⟨Z1369,(R (R Z4967 u23 23) u87 87),Z1369,Z1369⟩,⟨Z2088,Z5624,Z2088,Z2088⟩,⟨(R Z2865 u64 64),(R Z6725 u70 70),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4176 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1584,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1584,Z1584⟩,⟨(R u43 Z2251 43),Z5767,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3056,(R Z6944 u70 70),Z3056,Z3056⟩⟩,⟨⟨Z811,Z4514,Z811,Z811⟩,⟨(R u43 Z1793 43),(R Z5183 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6062 u70 70) u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3319,(R Z7185 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3653,Z7464,(R u84 Z184 84)⟩,⟨Z1255,Z4830,Z1255,Z1255⟩,⟨Z2020,(R (R Z5548 u23 23) u87 87),Z2020,Z2020⟩,⟨(R u113 Z2719 113),Z6440,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z397,Z3882,Z397,Z397⟩,⟨Z1414,Z4990,Z1414,Z1414⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5663,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2886 128),Z6811,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4369 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1620 u87 87),(R Z5127 u78 78),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2301 45),Z5792,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3119 45),(R Z6974 u70 70),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4567,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1849,(R (R Z5232 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2512 113),(R Z6108 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,(R Z7295 u16 16),Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34518 ok34518)
