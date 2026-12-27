import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s37028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 127558315638888) (lf 57349)) (node (lf 1368227) (lf 12080930868) (lf 855781796473192498) (lf 1368227)) (node (lf 11585104751532957909034) (lf 524316) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827019) (lf 116560715481146) (lf 1827019) (lf 1827019))) (node (node (lf 40134926016521) (lf 3506479) (lf 6567779555349635563528) (lf 40134926016521)) (node (lf 8633913991695816810658) (lf 95660598853648) (lf 8781532975879558823974) (lf 8633913991695816810658)) (node (lf 1144019321196298398) (lf 9150485867354883948574) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852597349) (lf 950337595827666952) (lf 7852597349) (lf 7852597349))) (node (node (lf 927828394254614662) (lf 3359063) (lf 6494001588452941152268) (lf 927828394254614662)) (node (lf 97318524510375) (lf 136347495432208) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302231115) (lf 1144050653250650152) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 116011094360078) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1261021641035644936) (lf 107212584484888) (lf 9003083042754686468110) (lf 1261021641035644936)) (node (lf 1482805) (lf 8265042148516679974936) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 900818886352961588) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641074869) (lf 950363985986175012) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1335435) (lf 3375377) (lf 1098994320306765886) (lf 1335435)) (node (lf 1026915284114751620) (lf 918841538850160698) (lf 1099008062188847212) (lf 1026915284114751620)) (node (lf 138001260109995) (lf 16643981340) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241755165) (lf 13825065024) (lf 6241755165) (lf 6241755165))) (node (node (lf 2885787659) (lf 3359031) (lf 846773496096096264) (lf 2885787659)) (node (lf 103915728511147) (lf 1116979577059786768) (lf 8707718980185845383210) (lf 103915728511147)) (node (lf 55531042086981) (lf 9372062969021915398174) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 122608164077576) (lf 16443547845) (lf 16443547845))) (node (node (lf 3422773267) (lf 3539297) (lf 8560081960708442816524) (lf 3422773267)) (node (lf 105015105872015) (lf 17046683664) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832738445) (lf 109962706092076) (lf 14832738445) (lf 14832738445)) (node (lf 13503516619794991923246) (lf 950350790772703252) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 119307817394313) (lf 1008913529116033048) (lf 7231871355800711905300) (lf 119307817394313)) (node (lf 12685058197) (lf 774706000279355420) (lf 12685058197) (lf 12685058197)) (node (lf 2023641) (lf 116560312827956) (lf 2023641) (lf 2023641)) (node (lf 17114783987) (lf 950363986120392742) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 5460866824533992112136) (lf 9463472261)) (node (lf 1035927981531652258) (lf 954875282128011340) (lf 8781442902787499622436) (lf 1035927981531652258)) (node (lf 69823350956091) (lf 6715398556030482104350) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305049) (lf 123158724870216) (lf 15101305049) (lf 15101305049))) (node (node (lf 15944059559941) (lf 3547567) (lf 8781695088973470040072) (lf 15944059559941)) (node (lf 130304812884133) (lf 927836086473162768) (lf 9003083061446384140336) (lf 130304812884133)) (node (lf 5302198343) (lf 12080021544) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 122606285062156) (lf 16040911047) (lf 16040911047))) (node (node (lf 83418980840614172431630340) (lf 3162479) (lf 720657313769357326) (lf 83418980840614172431630340)) (node (lf 35737416622097) (lf 954846689523728408) (lf 35737416622097) (lf 35737416622097)) (node (lf 131405532717199) (lf 9150404811357684154414) (lf 131405532717199) (lf 131405532717199)) (node (lf 1958125) (lf 122606553661476) (lf 1958125) (lf 1958125))) (node (node (lf 51129237020685) (lf 1597468) (lf 103365100175396) (lf 51129237020685)) (node (lf 11437512784544503578662) (lf 123151745089564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288969) (lf 12214337590) (lf 6510288969) (lf 6510288969)) (node (lf 1121531563521933528) (lf 1004407181917274154) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 79187223900077411688054791) (lf 3162407) (lf 6493920521460625080328) (lf 79187223900077411688054791)) (node (lf 32438747504683) (lf 15033720928) (lf 9002776811174164250662) (lf 32438747504683)) (node (lf 69823216607263) (lf 100066161770526) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925349) (lf 123159127523406) (lf 1925349) (lf 1925349))) (node (node (lf 918828891447050372) (lf 3440973) (lf 792721504743063564) (lf 918828891447050372)) (node (lf 61026184060967) (lf 12080021520) (lf 1099008064067895404) (lf 61026184060967)) (node (lf 12101460469257547055112) (lf 136347495432232) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16712016073) (lf 1062926485121818636) (lf 16712016073) (lf 16712016073))) (node (node (lf 2080579607) (lf 3359103) (lf 8781388847497343172622) (lf 2080579607)) (node (lf 92484965266054652776169490) (lf 8264961083723387158552) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 679955) (lf 9150503890549486485550) (lf 679955) (lf 679955)) (node (lf 16846315699) (lf 127558315409512) (lf 16846315699) (lf 16846315699))) (node (node (lf 8191075032088930599054) (lf 10939269160) (lf 801734202898137130) (lf 8191075032088930599054)) (node (lf 16711606453) (lf 12080021532) (lf 16711606453) (lf 16711606453)) (node (lf 761931) (lf 9371954895824997842998) (lf 761931) (lf 761931)) (node (lf 140204578889919) (lf 1044957720908464176) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 129757338894444) (lf 548883)) (node (lf 29140078370853) (lf 900827140072210486) (lf 104466222415934) (lf 29140078370853)) (node (lf 105016045559987) (lf 13422362652) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056403) (lf 9372062984415078187066) (lf 2056403) (lf 2056403))) (node (node (lf 79791760605869319544422404) (lf 3244337) (lf 8781388844198808289288) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 112155286536208) (lf 846773498377797674) (lf 1417261)) (node (lf 4362592305) (lf 112160789856286) (lf 4362592305) (lf 4362592305)) (node (lf 7315693637) (lf 116009215262728) (lf 7315693637) (lf 7315693637))) (node (node (lf 7600842271574514024582) (lf 3359067) (lf 8560036924712169029644) (lf 7600842271574514024582)) (node (lf 105015240155303) (lf 1117002666804314128) (lf 105015240155303) (lf 105015240155303)) (node (lf 13758980235) (lf 98967589650476) (lf 13758980235) (lf 13758980235)) (node (lf 1639370194458083372) (lf 950367283044712462) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1261056275853246472) (lf 783715955561054232) (lf 792721505279934484) (lf 1261056275853246472)) (node (lf 64324987297813) (lf 112160387203096) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 12080119860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1117027414004367540) (lf 1044957720103157796) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 7158066364012550996100) (lf 3490065) (lf 1062972120760156228) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 1144021520219095098) (lf 7010510435711887654948) (lf 30239724216359)) (node (lf 9224227824150619963546) (lf 837756396002148382) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123160135106764) (lf 1144037459110920256) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 9597722763) (lf 3359035) (lf 8781442887394336833544) (lf 9597722763)) (node (lf 95119232770189) (lf 98959536488464) (lf 7231925414389403238448) (lf 95119232770189)) (node (lf 97926681115943859833552900) (lf 95661806960680) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 950367282642059272) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 3260771) (lf 8560090967907697573900) (lf 12013707411)) (node (lf 7010555477762724118670) (lf 10200776728) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 113261241024556) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 116011094409236) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269787) (lf 1144021517937393688) (lf 7231916391796985692180) (lf 1269787)) (node (lf 16443154581) (lf 900806791724777500) (lf 16443154581) (lf 16443154581)) (node (lf 1728663) (lf 139650057355316) (lf 1728663) (lf 1728663)) (node (lf 16577781943) (lf 1044951123167608870) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 6567671468958578475016) (lf 10000375941)) (node (lf 26940786663461) (lf 13691805772) (lf 882808892064038948) (lf 26940786663461)) (node (lf 35738356146207) (lf 8264925058224903012382) (lf 35738356146207) (lf 35738356146207)) (node (lf 843877) (lf 9150512914241415659596) (lf 843877) (lf 843877))) (node (node (lf 42334217707533) (lf 3260741) (lf 6567680478356856487948) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 1144008871808172048) (lf 8781695112063214223410) (lf 8707709976289488486564)) (node (lf 6912794631) (lf 900819985864507432) (lf 6912794631) (lf 6912794631)) (node (lf 9076870068535266164902) (lf 950352989259120652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235091) (lf 3342703) (lf 747685508603494414) (lf 117108257235091)) (node (lf 35737416572945) (lf 94568200896536) (lf 35737416572945) (lf 35737416572945)) (node (lf 1695949) (lf 8264979110216524578862) (lf 1695949) (lf 1695949)) (node (lf 1958065) (lf 122606956314666) (lf 1958065) (lf 1958065))) (node (node (lf 1279072873654468620) (lf 89620801388574) (lf 1062939682751217700) (lf 1279072873654468620)) (node (lf 12819292339) (lf 819749693805658140) (lf 12819292339) (lf 12819292339)) (node (lf 5973286937) (lf 9150503894947532996662) (lf 5973286937) (lf 5973286937)) (node (lf 8255266875) (lf 1044957720505810986) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 8707529810309797806088) (lf 13355786375)) (node (lf 90068884532267570048622626) (lf 16644333688) (lf 8560081975002093977638) (lf 90068884532267570048622626)) (node (lf 105015911309487) (lf 9150422816960100646942) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925351) (lf 139651802185806) (lf 1925351) (lf 1925351))) (node (node (lf 43431850270727) (lf 3359055) (lf 882793497290637324) (lf 43431850270727)) (node (lf 34637770743847) (lf 1008906378532012048) (lf 34637770743847) (lf 34637770743847)) (node (lf 15638012103) (lf 13422362664) (lf 15638012103) (lf 15638012103)) (node (lf 7315742763) (lf 950340894765252622) (lf 7315742763) (lf 7315742763))) (node (node (lf 3691175943) (lf 136352529055779) (lf 6494019603950962294798) (lf 3691175943)) (node (lf 92487031319406406267060242) (lf 7527109335172172431384) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1728659) (lf 9150512897748741242926) (lf 1728659) (lf 1728659)) (node (lf 64329148440629) (lf 130856850292846) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 8191210140077751713934) (lf 1597480) (lf 1062942981286101034) (lf 8191210140077751713934)) (node (lf 16644489396) (lf 12214255644) (lf 16644489396) (lf 16644489396)) (node (lf 680011) (lf 954865381221597242) (lf 680011) (lf 680011)) (node (lf 1148555359906676926) (lf 1004407182454145074) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 134155385405556) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 954870335600754742) (lf 130854501482606) (lf 88255274378863047984037892)) (node (lf 103916399648939) (lf 1117004865827602460) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056347) (lf 954873077803057216) (lf 2056347) (lf 2056347))) (node (node (lf 83572078723204) (lf 3195187) (lf 846767998537875464) (lf 83572078723204)) (node (lf 24741897609229) (lf 229392) (lf 846774597889441834) (lf 24741897609229)) (node (lf 581699) (lf 113260301500446) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 950350789967396872) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175837705) (lf 3539291) (lf 846770197829599244) (lf 26939175837705)) (node (lf 131404458762415) (lf 1144026463994478608) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928551710789) (lf 7379535393577343860780) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676909) (lf 1062965520066510862) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805780631) (lf 89620398735384) (lf 882793497827508244) (lf 10805780631)) (node (lf 12148170917) (lf 9150539907251877609496) (lf 12148170917) (lf 12148170917)) (node (lf 729111) (lf 109963242962996) (lf 729111) (lf 729111)) (node (lf 8523817079) (lf 1071979317867429924) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2483101701) (lf 3293461) (lf 1071984268823871592) (lf 2483101701)) (node (lf 88859811120685952419553314) (lf 1335360) (lf 6567806592340562624548) (lf 88859811120685952419553314)) (node (lf 103916332548268) (lf 927828389891735582) (lf 103916332548268) (lf 103916332548268)) (node (lf 1040479) (lf 7822338331533634011208) (lf 1040479) (lf 1040479))) (node (node (lf 11476787339) (lf 3162431) (lf 855787292420718600) (lf 11476787339)) (node (lf 130303739125901) (lf 116553870016528) (lf 882808892869345328) (lf 130303739125901)) (node (lf 125908377247941) (lf 1116988373152940072) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 1062972116733624328) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 3211625) (lf 882808890453426188) (lf 1220629)) (node (lf 8781505959783715618958) (lf 7600770210677578252312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322848423038629232654) (lf 136350985551916) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 17114718415) (lf 950367283447365652) (lf 17114718415) (lf 17114718415))) (node (node (lf 3959660571) (lf 107214866432028) (lf 882808890990297108) (lf 3959660571)) (node (lf 9002857884217955877012) (lf 1008893184392282140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023623) (lf 9150422830154240180278) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466164312) (lf 1071972720931880998) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 6124958618387998687240) (lf 13221666949)) (node (lf 57727649128487) (lf 13826023502) (lf 1098981674178215972) (lf 57727649128487)) (node (lf 34638576148511) (lf 6862999530218191224862) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 9150593979034708475980) (lf 876647) (lf 876647))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 6124985642184786214924) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 900815587817930768) (lf 1062953978281427006) (lf 8707709976289488437388)) (node (lf 13490512007) (lf 1008908577555300392) (lf 13490512007) (lf 13490512007)) (node (lf 13282196222757368004648) (lf 116011094343692) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 117110136283269) (lf 3309941) (lf 103364831592462) (lf 117110136283269)) (node (lf 11215908654132681342992) (lf 7600842268271616311320) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101173961) (lf 900815587818078254) (lf 15101173961) (lf 15101173961)) (node (lf 1908913) (lf 122607493185586) (lf 1908913) (lf 1908913))) (node (node (lf 10551960982613777399830) (lf 1008913529518686238) (lf 792724804620124198) (lf 10551960982613777399830)) (node (lf 12819292311) (lf 95661806960668) (lf 12819292311) (lf 12819292311)) (node (lf 16711885013) (lf 9150512902146787754038) (lf 16711885013) (lf 16711885013)) (node (lf 16846315707) (lf 1071979318270083114) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11208417415) (lf 3195179) (lf 765699906710355976) (lf 11208417415)) (node (lf 102816082665643) (lf 83564762955792) (lf 8781451911086266007590) (lf 102816082665643)) (node (lf 140200551866543) (lf 918821190502973470) (lf 140200551866543) (lf 140200551866543)) (node (lf 1925315) (lf 139652204838996) (lf 1925315) (lf 1925315))) (node (node (lf 43433863667727) (lf 3490127) (lf 1098966279404814348) (lf 43433863667727)) (node (lf 61027123585067) (lf 1008908577555300368) (lf 61027123585067) (lf 61027123585067)) (node (lf 13490495625) (lf 1144026463994478632) (lf 13490495625) (lf 13490495625)) (node (lf 16846266603) (lf 1004392886386851854) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282175639) (lf 107214597963792) (lf 8781442890692871716878) (lf 12282175639)) (node (lf 133603213615283) (lf 900803493190172696) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135043605) (lf 9371900848231422787630) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434528969722038816768052) (lf 1004393987374891044) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15033704606) (lf 819750800632234030) (lf 103365905481776) (lf 15033704606)) (node (lf 16644472984) (lf 12482723868) (lf 16644472984) (lf 16644472984)) (node (lf 614427) (lf 7822320309438543102010) (lf 614427) (lf 614427)) (node (lf 8523817025) (lf 1062972119552196658) (lf 8523817025) (lf 8523817025))))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 1062965523287736382) (lf 1204359)) (node (lf 125906229502117) (lf 13087719478) (lf 1062957274937262148) (lf 125906229502117)) (node (lf 105015911276715) (lf 1117009263874179100) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321741) (lf 1117004865827602496) (lf 6510321741) (lf 6510321741))) (node (node (lf 109961364447366) (lf 3326259) (lf 6494019600652427411464) (lf 109961364447366)) (node (lf 59926672416805) (lf 819741997224149008) (lf 882808892466692138) (lf 59926672416805)) (node (lf 1613893) (lf 9150593953745941037086) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1004399483054063624) (lf 15638241445) (lf 15638241445))) (node (node (lf 1225005488064806920) (lf 3440993) (lf 9002776796880513089548) (lf 1225005488064806920)) (node (lf 131403384971431) (lf 1117015860944044048) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601153036) (lf 11543248940) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826438324303) (lf 1098994317085540366) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268876937) (lf 918841536568459288) (lf 1098966279941685268) (lf 10268876937)) (node (lf 134702859460787) (lf 136349643374616) (lf 134702859460787) (lf 134702859460787)) (node (lf 103367511432038938879508502) (lf 112162266251316) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130803) (lf 1004399485067329574) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630618117) (lf 3473689) (lf 1071986468652433516) (lf 4630618117)) (node (lf 100617059360903) (lf 1008916278633300040) (lf 846773497975144484) (lf 100617059360903)) (node (lf 1564735) (lf 1144001175226744862) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 8265096218100487585864) (lf 2089183) (lf 2089183))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 1071960074534895624) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 139646432772112) (lf 1098981674983522352) (lf 103915728511117)) (node (lf 8412634141899923931268) (lf 918833285130780712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 1004380791624548364) (lf 16577798375) (lf 16577798375))) (node (node (lf 46731190542357) (lf 3195245) (lf 1098981672567603212) (lf 46731190542357)) (node (lf 35737416622125) (lf 83567179005976) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714439) (lf 98967723868206) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 1062972117538930708) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12550660251) (lf 116561319460892) (lf 747687708834709540) (lf 12550660251)) (node (lf 65425170161715) (lf 4295295004) (lf 65425170161715) (lf 65425170161715)) (node (lf 6510288981) (lf 927841584031465526) (lf 6510288981) (lf 6510288981)) (node (lf 136905641238745) (lf 950357389318963242) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 7010402333927667777544) (lf 2617319431)) (node (lf 57727112224777) (lf 1144030866671910996) (lf 6494019617145101828134) (lf 57727112224777)) (node (lf 69823216705567) (lf 6863008537417445982238) (lf 69823216705567) (lf 69823216705567)) (node (lf 876611) (lf 139651667968076) (lf 876611) (lf 876611))) (node (node (lf 94567463469188) (lf 3457353) (lf 8559955859918876213260) (lf 94567463469188)) (node (lf 26941189349391) (lf 1144009971319816208) (lf 1071964476071067716) (lf 26941189349391)) (node (lf 40136939708425) (lf 112155286831144) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 1004407179904008204) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7822230218758660702340) (lf 3449251) (lf 1098966279539032078) (lf 7822230218758660702340)) (node (lf 1466419) (lf 810731500105793560) (lf 1466419) (lf 1466419)) (node (lf 123159128408264) (lf 11677466670) (lf 123159128408264) (lf 123159128408264)) (node (lf 16577896691) (lf 116011228725310) (lf 16577896691) (lf 16577896691))) (node (node (lf 88521357582479) (lf 10940039198) (lf 1062940782262845478) (lf 88521357582479)) (node (lf 105015642841255) (lf 954858784151683100) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 116560447045686) (lf 16711885001) (lf 16711885001)) (node (lf 8523833455) (lf 116011094638640) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 40134925950983) (lf 3326251) (lf 1044923083607834632) (lf 40134925950983)) (node (lf 129205167038635) (lf 1008889885857349648) (lf 1062952877293404198) (lf 129205167038635)) (node (lf 140200551833759) (lf 1116979577060065310) (lf 140200551833759) (lf 140200551833759)) (node (lf 1597603) (lf 139654620758136) (lf 1597603) (lf 1597603))) (node (node (lf 96217938911371) (lf 3424597) (lf 846766899294666764) (lf 96217938911371)) (node (lf 61027123585039) (lf 109955995140112) (lf 61027123585039) (lf 61027123585039)) (node (lf 14564270217) (lf 1117015860944044072) (lf 14564270217) (lf 14564270217)) (node (lf 16040943819) (lf 1004396184921784334) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282224791) (lf 136352529055760) (lf 882808890587643918) (lf 12282224791)) (node (lf 8929061901273753084066) (lf 1116976278525181976) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 119311307415701) (lf 136351119769646) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905641320629) (lf 1004399484933111844) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 319523) (lf 954858784151855150) (lf 1062946279820984368) (lf 319523)) (node (lf 67624193450035) (lf 113254932676636) (lf 67624193450035) (lf 67624193450035)) (node (lf 1810643) (lf 112162668904506) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 122608298721342) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 129754989428819) (lf 90117)) (node (lf 1400995) (lf 13087703092) (lf 1044932980823097394) (lf 1400995)) (node (lf 11585104751532957909018) (lf 139646432968732) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056415) (lf 123157785346106) (lf 2056415) (lf 2056415))) (node (node (lf 40134926082057) (lf 3522863) (lf 846766899026231304) (lf 40134926082057)) (node (lf 8633859947400709554314) (lf 100059182235664) (lf 8781695105466144456742) (lf 8633859947400709554314)) (node (lf 1144019321196232862) (lf 109961766567966) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7047258181) (lf 1004380791356112904) (lf 7047258181) (lf 7047258181))) (node (node (lf 927837190347636870) (lf 3424599) (lf 6567788564747913576460) (lf 927837190347636870)) (node (lf 105015240155307) (lf 524304) (lf 105015240155307) (lf 105015240155307)) (node (lf 7181295691) (lf 17046683688) (lf 7181295691) (lf 7181295691)) (node (lf 1941613) (lf 122608164126734) (lf 1941613) (lf 1941613))) (node (node (lf 10330573011789929414664) (lf 734173610880778264) (lf 738678309751390228) (lf 10330573011789929414664)) (node (lf 29140480991253) (lf 109961363914776) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117540287063797563540) (lf 918833285130879028) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134705544077493) (lf 1004407181514620964) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1597579) (lf 3408145) (lf 1099000917376532542) (lf 1597579)) (node (lf 1026919682161262724) (lf 954870335869190202) (lf 6272640672762163413028) (lf 1026919682161262724)) (node (lf 7010609527555859234970) (lf 17046683676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101305045) (lf 1117009263874179136) (lf 15101305045) (lf 15101305045))) (node (node (lf 2885804043) (lf 3408183) (lf 7010555456314998652936) (lf 2885804043)) (node (lf 97318390292621) (lf 10603446288) (lf 8781695107665167712298) (lf 97318390292621)) (node (lf 46734412128261) (lf 139648580960286) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 855758701561626632) (lf 16443547813) (lf 16443547813))) (node (node (lf 82814444134824463330082835) (lf 3162467) (lf 8707655913298387664908) (lf 82814444134824463330082835)) (node (lf 131404458746023) (lf 83565568294936) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906480269) (lf 7822338316140471222316) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538449985582) (lf 950352989795991572) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14563942553) (lf 1116999920173121560) (lf 6494019607249497178132) (lf 14563942553)) (node (lf 16443220149) (lf 783713199668314140) (lf 16443220149) (lf 16443220149)) (node (lf 1777815) (lf 9371900851529957670964) (lf 1777815) (lf 1777815)) (node (lf 16577880247) (lf 1004407181648838694) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 3473693) (lf 720652915320127496) (lf 10000343173)) (node (lf 1035923583015338118) (lf 954875284275494988) (lf 846774597486788644) (lf 1035923583015338118)) (node (lf 35738356211759) (lf 6862972508620426952734) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101304993) (lf 136352864600136) (lf 15101304993) (lf 15101304993))) (node (node (lf 42332338626565) (lf 3178821) (lf 9003056017858387312648) (lf 42332338626565)) (node (lf 130303739076749) (lf 1008900880973791248) (lf 855787295239290930) (lf 130303739076749)) (node (lf 4899528711) (lf 1144013269854748712) (lf 4899528711) (lf 4899528711)) (node (lf 16040911015) (lf 950349690724188172) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980840616371454885892) (lf 3244399) (lf 6124985643284297842702) (lf 83418980840616371454885892)) (node (lf 35737416605737) (lf 1008889885857480728) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405532684431) (lf 100067235512366) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040960177) (lf 116009618112550) (lf 16040960177) (lf 16040960177))) (node (node (lf 1279038238836817932) (lf 89620801191966) (lf 855774099891798052) (lf 1279038238836817932)) (node (lf 11437512784544503578646) (lf 327708) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967257) (lf 1144014369366474806) (lf 8120967257) (lf 8120967257)) (node (lf 2056315) (lf 950367284923760682) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 3211559) (lf 6567707497755597504520) (lf 9597689991)) (node (lf 25841543503883) (lf 15033172035) (lf 6567833615037838524454) (lf 25841543503883)) (node (lf 96114251527134608856891438) (lf 9371765731446508404766) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1990885) (lf 9371954909019137376334) (lf 1990885) (lf 1990885))) (node (node (lf 112161729912964) (lf 3457357) (lf 801728703997820940) (lf 112161729912964)) (node (lf 34637904994319) (lf 837769590141796368) (lf 9003083092232709718120) (lf 34637904994319)) (node (lf 12101532535098123534344) (lf 524328) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1117020816129425608) (lf 1062972117002059788) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3691192343) (lf 3383707) (lf 6494001589552452780046) (lf 3691192343)) (node (lf 92487031319406406334308386) (lf 100065759117336) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1745107) (lf 112161863598126) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 129756533358700) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191210140627843104918) (lf 13086752808) (lf 103365502828586) (lf 8191210140627843104918)) (node (lf 16711606425) (lf 837769590141796380) (lf 16711606425) (lf 16711606425)) (node (lf 1007709) (lf 136351656640566) (lf 1007709) (lf 1007709)) (node (lf 140204578824383) (lf 1062972119417978928) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 130856045215854) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 918841538581725238) (lf 107764757299268) (lf 55528894308389)) (node (lf 105016045559979) (lf 1144024264971190300) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728667) (lf 139650460008506) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869320014209030) (lf 3309873) (lf 9002749773083725561864) (lf 79791760605869320014209030)) (node (lf 26941055131685) (lf 113254932381712) (lf 8560081977201117233194) (lf 26941055131685)) (node (lf 175926223028272) (lf 9371864810638310735902) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 122606285029384) (lf 7315693605) (lf 7315693605))) (node (node (lf 9346855575561) (lf 3391835) (lf 9002758782482003574796) (lf 9346855575561)) (node (lf 97318524477583) (lf 13422362640) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772278987) (lf 6863008545114027376684) (lf 15772278987) (lf 15772278987)) (node (lf 15906726093) (lf 1004410478573158414) (lf 15906726093) (lf 15906726093))) (node (node (lf 88520954929301) (lf 783709902542848024) (lf 801728704534691860) (lf 88520954929301)) (node (lf 1387172460461703188) (lf 7822347312344609701912) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 729171) (lf 1144013269854847028) (lf 729171) (lf 729171)) (node (lf 1103514964915290292) (lf 1062965521542905892) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1089541) (lf 3522833) (lf 1071972722945146948) (lf 1089541)) (node (lf 30239724199943) (lf 116559171977280) (lf 8560036937906308562980) (lf 30239724199943)) (node (lf 9224218816401005428890) (lf 86865713889310) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 16643981376) (lf 1826911) (lf 1826911))) (node (node (lf 10403029131) (lf 3391803) (lf 846774595607740424) (lf 10403029131)) (node (lf 130303739125925) (lf 100059182333968) (lf 8560090987698906873904) (lf 130303739125925)) (node (lf 117111747322053) (lf 900815587817930792) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 1044951121154342920) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013723795) (lf 3309923) (lf 8707664920497642422284) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 6420178589958019465240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197556239) (lf 9150539918246993887276) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943791) (lf 122608164175892) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080612379) (lf 107212987154460) (lf 8707655917696434176020) (lf 2080612379)) (node (lf 134702859460773) (lf 918821190502694940) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827015) (lf 837769590544482358) (lf 1827015) (lf 1827015)) (node (lf 9372063017957968363702) (lf 1044957720237375526) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 846753704886501384) (lf 11074117765)) (node (lf 22542605918217) (lf 1144026463994478627) (lf 1044938478649671716) (lf 22542605918217)) (node (lf 69823350956079) (lf 9150368773764572102686) (lf 69823350956079) (lf 69823350956079)) (node (lf 876645) (lf 113263388508236) (lf 876645) (lf 876645))) (node (node (lf 42334217805837) (lf 3293509) (lf 846754804666581004) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 810743593928343568) (lf 9003056040948131495986) (lf 8707655931444491223180)) (node (lf 98531217785703672605851654) (lf 12214255656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1004396184787566604) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283283) (lf 3482023) (lf 765699907113009166) (lf 117110136283283)) (node (lf 91880723694654925561987088) (lf 783709902341521432) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101190345) (lf 9150422825756193669166) (lf 15101190345) (lf 15101190345)) (node (lf 1941737) (lf 116010289201200) (lf 1941737) (lf 1941737))) (node (node (lf 1279072873654419468) (lf 900827138461597726) (lf 1071946882005975076) (lf 1279072873654419468)) (node (lf 12282388647) (lf 11543085084) (lf 12282388647) (lf 12282388647)) (node (lf 8120901657) (lf 112162400469046) (lf 8120901657) (lf 8120901657)) (node (lf 17114816755) (lf 1062965521945559082) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 8781316786604770230280) (lf 10134610055)) (node (lf 90068884478223274941366282) (lf 16644595832) (lf 8781442903887011250214) (lf 90068884478223274941366282)) (node (lf 105015911309471) (lf 102265185058846) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990887) (lf 9150593983432754987092) (lf 1990887) (lf 1990887))) (node (node (lf 25840603766799) (lf 3408207) (lf 1044923083876270092) (lf 25840603766799)) (node (lf 25841409253391) (lf 1116992771199516688) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490512009) (lf 1144024264971190312) (lf 13490512009) (lf 13490512009)) (node (lf 7449960523) (lf 116009215311886) (lf 7449960523) (lf 7449960523))) (node (node (lf 10268893331) (lf 107212584452112) (lf 846770197963816974) (lf 10268893331)) (node (lf 102816619602099) (lf 7822257240352062128152) (lf 102816619602099) (lf 102816619602099)) (node (lf 1744981) (lf 113261375242286) (lf 1744981) (lf 1744981)) (node (lf 66528306045013) (lf 134154579869812) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 123705863954585) (lf 810742501865848876) (lf 1071950180540858410) (lf 123705863954585)) (node (lf 136351657132184) (lf 1144014369366392860) (lf 136351657132184) (lf 136351657132184)) (node (lf 1007699) (lf 1008908577555349562) (lf 1007699) (lf 1007699)) (node (lf 1148553160883421374) (lf 1044951123972915250) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 1004410481794383934) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 1008906383028650038) (lf 134153036365940) (lf 88255274414891845003001860)) (node (lf 103916399648923) (lf 13690830876) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956932425629850) (lf 1117002666804314176) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 900803497552822404) (lf 3227955) (lf 7010510420318724866056) (lf 900803497552822404)) (node (lf 59926403964965) (lf 139646432673808) (lf 8560090984400371990570) (lf 59926403964965)) (node (lf 1614019) (lf 9371873817837565493278) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1004393985495842824) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035244958226898321416) (lf 3318163) (lf 7010528436916257636364) (lf 10035244958226898321416)) (node (lf 131403519221903) (lf 1117005965339246608) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551661581) (lf 7822257251347178405932) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 1062972117136277518) (lf 15906480301) (lf 15906480301))) (node (node (lf 10268893321) (lf 900809545872900120) (lf 1044923084413141012) (lf 10268893321)) (node (lf 12148170901) (lf 116558433779736) (lf 12148170901) (lf 12148170901)) (node (lf 680007) (lf 9371846808334429126708) (lf 680007) (lf 680007)) (node (lf 8121147447) (lf 1098994318561935396) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630585349) (lf 3375385) (lf 1099005866588143720) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 548928) (lf 846770199440212004) (lf 88859811084653856798556166)) (node (lf 12685099188) (lf 954849988058611742) (lf 12685099188) (lf 12685099188)) (node (lf 778271) (lf 9150503904843137646664) (lf 778271) (lf 778271))) (node (node (lf 13624270987) (lf 3277119) (lf 882808890184990728) (lf 13624270987)) (node (lf 103915728511141) (lf 123151745089552) (lf 1044938479454978096) (lf 103915728511141)) (node (lf 117111747289221) (lf 11677319208) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 1071972718918615048) (lf 7449927719) (lf 7449927719))) (node (node (lf 46730922074131) (lf 3309929) (lf 1044938477039058956) (lf 46730922074131)) (node (lf 8781505959233624260750) (lf 8264852997332330070040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339945998) (lf 139649520484396) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17114718383) (lf 1044951121959649300) (lf 17114718383) (lf 17114718383))) (node (node (lf 3959676955) (lf 109964249595932) (lf 1044938477575929876) (lf 3959676955)) (node (lf 1499191) (lf 1116979577059786780) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 102266795671606) (lf 1630359) (lf 1630359)) (node (lf 136905775554793) (lf 1098994318696153126) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221798021) (lf 3522847) (lf 6272532570977943535624) (lf 13221798021)) (node (lf 57727112241161) (lf 14227767331) (lf 8560145024297365651492) (lf 57727112241161)) (node (lf 69823216705591) (lf 810734798640676894) (lf 69823216705591) (lf 69823216705591)) (node (lf 942183) (lf 123158993305676) (lf 942183) (lf 942183))) (node (node (lf 81000834017453136196747268) (lf 3375433) (lf 6493920523659648335884) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 1008901980485435408) (lf 1071961177536184382) (lf 1433647)) (node (lf 15503843527) (lf 12482723880) (lf 15503843527) (lf 15503843527)) (node (lf 13282128667113555558440) (lf 122608164110348) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 810731505810817156) (lf 3342709) (lf 882793497424855054) (lf 810731505810817156)) (node (lf 11215908654132547092496) (lf 7822203197156533583896) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1679561) (lf 927837185984954414) (lf 1679561) (lf 1679561)) (node (lf 130857723297968) (lf 12617777235) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10551960982613777399822) (lf 1116979577059827742) (lf 801732003874881574) (lf 10551960982613777399822)) (node (lf 16577454263) (lf 900815587817930780) (lf 16577454263) (lf 16577454263)) (node (lf 14564368537) (lf 113261912113206) (lf 14564368537) (lf 14564368537)) (node (lf 16846250171) (lf 1098994318964588586) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13356032135) (lf 3244331) (lf 792721504474628104) (lf 13356032135)) (node (lf 96218878664843) (lf 783709901133381648) (lf 855787294433984550) (lf 96218878664843)) (node (lf 140200551866527) (lf 927828389891932190) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925283) (lf 136354475212896) (lf 1925283) (lf 1925283))) (node (node (lf 81604190059559036492267526) (lf 3539279) (lf 6272631652368769122316) (lf 81604190059559036492267526)) (node (lf 61026049810447) (lf 1116994970222805008) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906181) (lf 13825065000) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 950350790370050062) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546515) (lf 109964249595920) (lf 846774596010393614) (lf 10671546515)) (node (lf 133603213631667) (lf 918817891968090136) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 9150593962542034059310) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724904574675183108148) (lf 950352990869733412) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 123156108132504) (lf 878301994572759086) (lf 855780696961564720) (lf 123156108132504)) (node (lf 1531963) (lf 1144016568389681180) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 9150485882748046737466) (lf 1007643) (lf 1007643)) (node (lf 8523620417) (lf 1071972721737187378) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 1062972120357503038) (lf 1335431)) (node (lf 125906229436549) (lf 1144021519950659638) (lf 1071964474192019524) (lf 125906229436549)) (node (lf 105015911211163) (lf 14227767324) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321693) (lf 13690830912) (lf 6510321693) (lf 6510321693))) (node (node (lf 109961364447364) (lf 3424565) (lf 846770197561163784) (lf 109961364447364)) (node (lf 59926672416781) (lf 837756396002066448) (lf 1044938479052324906) (lf 59926672416781)) (node (lf 46734412161093) (lf 123155906297886) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1004400582565707784) (lf 16443613413) (lf 16443613413))) (node (node (lf 1225005488064790536) (lf 3473761) (lf 6567833600744187363340) (lf 1225005488064790536)) (node (lf 105015105904783) (lf 15033171984) (lf 105015105904783) (lf 105015105904783)) (node (lf 13758980237) (lf 7527172396562072010796) (lf 13758980237) (lf 13758980237)) (node (lf 69826438291535) (lf 116009215361044) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 119307280490633) (lf 927831143637172248) (lf 846766899831537684) (lf 119307280490633)) (node (lf 134702322573477) (lf 9372062965723380514840) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777875) (lf 7822347327737772490804) (lf 1777875) (lf 1777875)) (node (lf 17114800375) (lf 950357389050527782) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 2483200005) (lf 3522841) (lf 1099008065611399276) (lf 2483200005)) (node (lf 127005875364007) (lf 13423108168) (lf 7010555471708161441828) (lf 127005875364007)) (node (lf 35738356244535) (lf 6862963501421172195358) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826975) (lf 9150539933640156676168) (lf 1826975) (lf 1826975))) (node (node (lf 1155085) (lf 3440961) (lf 1098981672299167752) (lf 1155085)) (node (lf 130304812916909) (lf 783720896249823248) (lf 9002893910262034235440) (lf 130304812916909)) (node (lf 8412670170696942895236) (lf 927840484519739432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 1004384090159480844) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801155093) (lf 3244397) (lf 8707718963693170966540) (lf 46732801155093)) (node (lf 26941189365777) (lf 900803493189976088) (lf 26941189365777) (lf 26941189365777)) (node (lf 13893165199) (lf 6863008546213539004462) (lf 13893165199) (lf 13893165199)) (node (lf 140203773255855) (lf 1071972719723921428) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12550627475) (lf 286748) (lf 765702107344224292) (lf 12550627475)) (node (lf 30239992635415) (lf 109955994943516) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 954863182198341686) (lf 5973385289) (lf 5973385289)) (node (lf 16712114409) (lf 116011094589482) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1543626759) (lf 3260709) (lf 8559928836122088685576) (lf 1543626759)) (node (lf 57727649128457) (lf 1117015863829921888) (lf 6567806593440074252326) (lf 57727649128457)) (node (lf 34638307647519) (lf 819741997895434270) (lf 34638307647519) (lf 34638307647519)) (node (lf 942147) (lf 116562057658446) (lf 942147) (lf 942147))) (node (node (lf 112159649513604) (lf 3539273) (lf 738678309214519308) (lf 112159649513604)) (node (lf 61026184060971) (lf 98960341893136) (lf 1062977068025610344) (lf 61026184060971)) (node (lf 48933166948361) (lf 113254932676648) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016101) (lf 882782498349154316) (lf 16712016101) (lf 16712016101))) (node (node (lf 954862087049461892) (lf 3187075) (lf 6125057700878335901710) (lf 954862087049461892)) (node (lf 32439284441139) (lf 98966247473176) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 1144009971319963694) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 122608298491966) (lf 16846332147) (lf 16846332147))) (node (node (lf 105014166282391) (lf 13087522846) (lf 1071947981517602854) (lf 105014166282391)) (node (lf 105015642742935) (lf 1116988373152940060) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564270233) (lf 9371900852629469298742) (lf 14564270233) (lf 14564270233)) (node (lf 8523735103) (lf 122608164405296) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 13745036271621) (lf 3359023) (lf 1098966279136378888) (lf 13745036271621)) (node (lf 129204227498123) (lf 10200743952) (lf 1071960076548161574) (lf 129204227498123)) (node (lf 140200551768223) (lf 10603724830) (lf 140200551768223) (lf 140200551768223)) (node (lf 8929278100447367282850) (lf 116009483362340) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911367) (lf 3473749) (lf 7010501415318493364236) (lf 96217938911367)) (node (lf 91277957880799342247591950) (lf 112155286831120) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15638012041) (lf 15033172008) (lf 15638012041) (lf 15638012041)) (node (lf 16040943787) (lf 1004399483456716814) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159239) (lf 1335312) (lf 1044938477173276686) (lf 12282159239)) (node (lf 8929043885775664726162) (lf 10201071640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 139649654702126) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706483601589) (lf 950357388916310052) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 352291) (lf 11678277678) (lf 1071953479075741744) (lf 352291)) (node (lf 32439015923739) (lf 116553870213148) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810635) (lf 9150512904345811009594) (lf 1810635) (lf 1810635)) (node (lf 3227907) (lf 116011631607876) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3326211) (lf 129756533588076) (lf 90119)) (node (lf 1466531) (lf 1144021519816441908) (lf 1062947379332612146) (lf 1466531)) (node (lf 11585104751532957843482) (lf 918844280247222300) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826971) (lf 9371954898024021098554) (lf 1826971) (lf 1826971))) (node (node (lf 79790579942186610048679940) (lf 3178801) (lf 7010501413119470108680) (lf 79790579942186610048679940)) (node (lf 8633913990596238000266) (lf 4295196688) (lf 9003083055948826001446) (lf 8633913990596238000266)) (node (lf 1144019320927797406) (lf 9371846796239801221150) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7047258149) (lf 950340894362599432) (lf 7047258149) (lf 7047258149))) (node (node (lf 927837191354310794) (lf 3473751) (lf 846767998806310924) (lf 927837191354310794)) (node (lf 97318524510351) (lf 954873077803057168) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893214411) (lf 7600842279266732589100) (lf 13893214411) (lf 13893214411)) (node (lf 1639370194860933164) (lf 950363984509779982) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1261056275853262868) (lf 878288798956634136) (lf 747685509006147604) (lf 1261056275853262868)) (node (lf 64324987412517) (lf 7822338305145354944536) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406036) (lf 927840484519837748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1117027414004498644) (lf 950367284521107492) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1335443) (lf 3440913) (lf 1044957722250641476) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1116994973108994106) (lf 6494001601647080685604) (lf 8412526040113556504708)) (node (lf 9224227824150620029098) (lf 783713199668396062) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305037) (lf 14227767360) (lf 15101305037) (lf 15101305037))) (node (node (lf 2885902347) (lf 3424567) (lf 7231916385199915925512) (lf 2885902347)) (node (lf 130304007577771) (lf 1144001175226662928) (lf 9003056036550084984874) (lf 130304007577771)) (node (lf 97926681079912863791333380) (lf 11543085096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 950363984107126792) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 3195235) (lf 9002803818478277361676) (lf 10134659219)) (node (lf 131403384938639) (lf 83567178907672) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 9150503889449974857772) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584176538181550126) (lf 1004396185324437524) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14563877001) (lf 10939990040) (lf 846770198366470164) (lf 14563877001)) (node (lf 12148056213) (lf 819741997224149020) (lf 12148056213) (lf 12148056213)) (node (lf 1728711) (lf 123157382692916) (lf 1728711) (lf 1728711)) (node (lf 17114783975) (lf 950367284655325222) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 6124949611188743929864) (lf 11074084997)) (node (lf 1035927981061849222) (lf 1117004868713644108) (lf 8707664933691781955620) (lf 1035927981061849222)) (node (lf 35738356211743) (lf 783713200876404766) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272225) (lf 9372062992111659581512) (lf 15101272225) (lf 15101272225))) (node (node (lf 24740957921293) (lf 3195205) (lf 5460875833932270125068) (lf 24740957921293)) (node (lf 130304812884109) (lf 1116987273641295888) (lf 1071960077353467954) (lf 130304812884109)) (node (lf 6912860231) (lf 837769590141796392) (lf 6912860231) (lf 6912860231)) (node (lf 16577781927) (lf 1004392886252634124) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840616371656237060) (lf 3285391) (lf 846758103335731214) (lf 83418980840616371656237060)) (node (lf 26941055115281) (lf 10200875032) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092016033906830) (lf 9371765740242601426990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958121) (lf 122606687879206) (lf 1958121) (lf 1958121))) (node (node (lf 10478164980977407000588) (lf 819744752982736926) (lf 882795697656070180) (lf 10478164980977407000588)) (node (lf 11437512780695877238806) (lf 139646432772124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288921) (lf 109963377180726) (lf 6510288921) (lf 6510288921)) (node (lf 8523833451) (lf 1004410480452206634) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 10134560903) (lf 3227943) (lf 846758102933078024) (lf 10134560903)) (node (lf 58827831894059) (lf 15033983072) (lf 846773498109362214) (lf 58827831894059)) (node (lf 96114251527134608856825886) (lf 837756396404949022) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1876163) (lf 136353267253326) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3490125) (lf 103364831576076) (lf 1171471)) (node (lf 61027123601455) (lf 100059853537296) (lf 61027123601455) (lf 61027123601455)) (node (lf 12101532535098123517960) (lf 139646432968744) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1925227) (lf 1071979316256817164) (lf 1925227) (lf 1925227))) (node (node (lf 3691175955) (lf 3473791) (lf 846767998940528654) (lf 3691175955)) (node (lf 92487031301390908245950482) (lf 837753097870065688) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728707) (lf 9371864819434403758126) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 129757338665068) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843104910) (lf 116559171977256) (lf 882798996190953514) (lf 8191210140627843104910)) (node (lf 16711590041) (lf 100059853537308) (lf 16711590041) (lf 16711590041)) (node (lf 761883) (lf 139650191573046) (lf 761883) (lf 761883)) (node (lf 1148555360443678942) (lf 1071979318672736304) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1106053) (lf 3457287) (lf 130856850522222) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 927841589735833654) (lf 127555966599272) (lf 88253503491431971867082756)) (node (lf 105016045559963) (lf 927853678659469340) (lf 105016045559963) (lf 105016045559963)) (node (lf 2056395) (lf 918844280247222336) (lf 2056395) (lf 2056395))) (node (node (lf 79791760605869320014209028) (lf 3326257) (lf 6272640657369000624136) (lf 79791760605869320014209028)) (node (lf 26941055131661) (lf 123151744991248) (lf 8707655929791062081578) (lf 26941055131661)) (node (lf 1597507) (lf 7822347315643144585246) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 950349690455752712) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854093) (lf 3440987) (lf 6494019602851450667020) (lf 26939175854093)) (node (lf 131403519221927) (lf 1117004865827602448) (lf 131403519221927) (lf 131403519221927)) (node (lf 8634004080183119200394) (lf 7527091331768779194412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726061) (lf 1044951121556996110) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268893333) (lf 819744752580083736) (lf 103364831641620) (lf 10268893333)) (node (lf 1387172460461588500) (lf 113259898847256) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 729159) (lf 7527172400960118521908) (lf 729159) (lf 729159)) (node (lf 1117027413064843444) (lf 1062972118612672548) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 872488965) (lf 3358995) (lf 1071979320014913604) (lf 872488965)) (node (lf 56628540203047) (lf 123158389325888) (lf 8781397866791225835556) (lf 56628540203047)) (node (lf 9224227823600260169882) (lf 900806791724859422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 1144050653250650176) (lf 794719) (lf 794719))) (node (node (lf 11476770955) (lf 3440955) (lf 8560090965708674318344) (lf 11476770955)) (node (lf 103915460059277) (lf 102258474024976) (lf 8781451916583824146480) (lf 103915460059277)) (node (lf 125908377215173) (lf 927837185984806952) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 1044957718224109576) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013756563) (lf 3342691) (lf 8781451896792614846476) (lf 12013756563)) (node (lf 8781442908838841073806) (lf 6641539518842936737816) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197523471) (lf 116559775957036) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114718439) (lf 950363984912433172) (lf 17114718439) (lf 17114718439))) (node (node (lf 1946378259) (lf 100066497314844) (lf 846774596413046804) (lf 1946378259)) (node (lf 134702859460757) (lf 927828389891653660) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023647) (lf 7822257256844736544822) (lf 2023647) (lf 2023647)) (node (lf 2039929) (lf 1062965521677123622) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 8559919828922833928200) (lf 13221601413)) (node (lf 57727112241189) (lf 1144026463994478659) (lf 1062952877159186468) (lf 57727112241189)) (node (lf 69823350956063) (lf 95668115193886) (lf 69823350956063) (lf 69823350956063)) (node (lf 942181) (lf 9371873843126332932172) (lf 942181) (lf 942181))) (node (node (lf 80999653353768227677749252) (lf 3342661) (lf 720657313635139596) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 819750793317302288) (lf 882809993186279486) (lf 8707709976289488486540)) (node (lf 13893181639) (lf 1144014369366392872) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 1004399483322499084) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117108257235077) (lf 3178869) (lf 792721504877281294) (lf 117108257235077)) (node (lf 11215908654132681343016) (lf 7379481339386699038744) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1695945) (lf 102266258800686) (lf 1695945) (lf 1695945)) (node (lf 15906709681) (lf 122607358967856) (lf 15906709681) (lf 15906709681))) (node (node (lf 1302559) (lf 918841536971112478) (lf 1098968479770247204) (lf 1302559)) (node (lf 16577388723) (lf 1144008871808172060) (lf 16577388723) (lf 16577388723)) (node (lf 15101272277) (lf 9371864823832450269238) (lf 15101272277) (lf 15101272277)) (node (lf 17114816747) (lf 1062972119015325738) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11208351879) (lf 3424553) (lf 9002677715489687502856) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 1144050657881211000) (lf 9002803832771928522790) (lf 90068884532266470469812234)) (node (lf 140200551866551) (lf 9371783745845017919518) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892547) (lf 123159530176596) (lf 1892547) (lf 1892547))) (node (node (lf 43432789811215) (lf 3440975) (lf 1062937482385784844) (lf 43432789811215)) (node (lf 61026049810471) (lf 12214255632) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147913) (lf 954875276826345512) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 122606285078542) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671562903) (lf 13086457872) (lf 846773496498749454) (lf 10671562903)) (node (lf 100617462112403) (lf 8264979098121896673304) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327403610133) (lf 9150539919346505515054) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305913909) (lf 134155385176180) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10805821592) (lf 11544059948) (lf 1098971778305130538) (lf 10805821592)) (node (lf 136351657132184) (lf 102258876825628) (lf 136351657132184) (lf 136351657132184)) (node (lf 679963) (lf 12482773050) (lf 679963) (lf 679963)) (node (lf 9408965512754617893054) (lf 1044957721042681906) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1044951124778221630) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 1008913531129298998) (lf 1098982773421408318) (lf 88255274414894044026257412)) (node (lf 138001394393267) (lf 1144026463994478620) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 13422362688) (lf 1810525) (lf 1810525))) (node (node (lf 109960357789828) (lf 3277107) (lf 8560036922513145774088) (lf 109960357789828)) (node (lf 59926403964941) (lf 86864103194640) (lf 8707664936990316838954) (lf 59926403964941)) (node (lf 1630403) (lf 116558836432926) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 950352988990685192) (lf 16443580645) (lf 16443580645))) (node (node (lf 1224988445433233416) (lf 3375457) (lf 7231889365801174908940) (lf 1224988445433233416)) (node (lf 105015105904807) (lf 13825064976) (lf 105015105904807) (lf 105015105904807)) (node (lf 12249124504285601153092) (lf 102266124582956) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1067481769849749676) (lf 1071972719321268238) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 88520954912905) (lf 900827138058944536) (lf 1062937482922655764) (lf 88520954912905)) (node (lf 16443154611) (lf 9371900836136794882072) (lf 16443154611) (lf 16443154611)) (node (lf 581655) (lf 7822338320538517733428) (lf 581655) (lf 581655)) (node (lf 7986896951) (lf 950352991003951142) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 1099005867393450088) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 1597504) (lf 7010528450110397169700) (lf 88859811120682653817520134)) (node (lf 12685099180) (lf 1008893184392364062) (lf 12685099180) (lf 12685099180)) (node (lf 1843423) (lf 112163608428616) (lf 1843423) (lf 1843423))) (node (node (lf 11476885643) (lf 3350935) (lf 1044938476770623496) (lf 11476885643)) (node (lf 97318390243469) (lf 136347495235600) (lf 1062952877964492848) (lf 97318390243469)) (node (lf 8412670172896167502018) (lf 1144009971319816232) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 1098994316682887176) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190509587) (lf 3342697) (lf 1062952875548573708) (lf 46731190509587)) (node (lf 1450033) (lf 86871619387416) (lf 1450033) (lf 1450033)) (node (lf 12322920488879339913230) (lf 7822230230848925761582) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 1044957719029415956) (lf 16040714415) (lf 16040714415))) (node (node (lf 10671579283) (lf 112163272884252) (lf 1062952876085444628) (lf 10671579283)) (node (lf 34638307680295) (lf 10603446300) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023575) (lf 9371783759039157452854) (lf 2023575) (lf 2023575)) (node (lf 16712130805) (lf 950356289807319082) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1105927) (lf 3178789) (lf 6493893499862860808200) (lf 1105927)) (node (lf 26940786647049) (lf 14227767363) (lf 8707718976887310499876) (lf 26940786647049)) (node (lf 34638576082975) (lf 9150395795362336374814) (lf 34638576082975) (lf 34638576082975)) (node (lf 843843) (lf 136353133035596) (lf 843843) (lf 843843))) (node (node (lf 81000834017453136398098436) (lf 3408201) (lf 846758103201513484) (lf 81000834017453136398098436)) (node (lf 26941189349415) (lf 1116988373152940048) (lf 1098982775300456510) (lf 26941189349415)) (node (lf 8486430125394151096454) (lf 1144016568389681192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 855760900584882188) (lf 16712016103) (lf 16712016103))) (node (node (lf 954846693886673028) (lf 3252619) (lf 1044923084010487822) (lf 954846693886673028)) (node (lf 11879702701) (lf 9150368770466037219352) (lf 11879702701) (lf 11879702701)) (node (lf 1843405) (lf 954858784151830574) (lf 1843405) (lf 1843405)) (node (lf 1990771) (lf 14161510560) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777367054) (lf 1116979577060089886) (lf 103365234393126) (lf 10551960982613777367054)) (node (lf 12282290327) (lf 918829986595848220) (lf 12282290327) (lf 12282290327)) (node (lf 16711950553) (lf 8265096208204882935862) (lf 16711950553) (lf 16711950553)) (node (lf 1144052310303654074) (lf 1099000916034355242) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1122313) (lf 3260715) (lf 801728703729385480) (lf 1122313)) (node (lf 129204361732267) (lf 83567178874896) (lf 882808892198256678) (lf 129204361732267)) (node (lf 105015642808479) (lf 954849988058808350) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990851) (lf 9372063005305799114848) (lf 1990851) (lf 1990851))) (node (node (lf 81605370723237347941498886) (lf 3375445) (lf 6493992581253686394892) (lf 81605370723237347941498886)) (node (lf 61027123585063) (lf 12482723856) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595131529) (lf 14227767336) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 1004393985898496014) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159251) (lf 112163272884240) (lf 8781451897892126474254) (lf 12282159251)) (node (lf 133603213598867) (lf 927825091357048856) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762089264516544363790356) (lf 123156980039726) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724918087123332661300) (lf 1004396186398179364) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 15033704600) (lf 837765192699297838) (lf 882802294725836848) (lf 15033704600)) (node (lf 34638576115755) (lf 109955995140124) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 109963645616186) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8120967233) (lf 1098994319501459506) (lf 8120967233) (lf 8120967233))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 1071972722542493758) (lf 1597575)) (node (lf 810742502000967812) (lf 102265520652346) (lf 1062977066146562152) (lf 810742502000967812)) (node (lf 138001528610987) (lf 1144030862041055260) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820749) (lf 954876376337989696) (lf 6241820749) (lf 6241820749))) (node (node (lf 1138699) (lf 3506485) (lf 7010528434717234380808) (lf 1138699)) (node (lf 59926403915789) (lf 86865713807376) (lf 1062952877561839658) (lf 59926403915789)) (node (lf 55530505183301) (lf 9371954882630858309662) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676933) (lf 103363220496392) (lf 15906676933) (lf 15906676933))) (node (node (lf 1204243) (lf 3490145) (lf 846773496364531724) (lf 1204243)) (node (lf 131404458746027) (lf 16643981328) (lf 131404458746027) (lf 131404458746027)) (node (lf 15906480325) (lf 7822320301741961707564) (lf 15906480325) (lf 15906480325)) (node (lf 69826438094895) (lf 122606285127700) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14563877013) (lf 954870333587488792) (lf 7231862348601457147924) (lf 14563877013)) (node (lf 134702322573461) (lf 139648178307096) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827033) (lf 8265069185507607035956) (lf 1827033) (lf 1827033)) (node (lf 16712130791) (lf 116011094556710) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 1099008066416705644) (lf 4630683653)) (node (lf 127005875298439) (lf 13423370312) (lf 8560081973902582349860) (lf 127005875298439)) (node (lf 35738356244527) (lf 94568603549726) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 116561655005256) (lf 1843297) (lf 1843297))) (node (node (lf 15944059559947) (lf 3473729) (lf 8560145008904202862600) (lf 15944059559947)) (node (lf 130304007577741) (lf 819749693805658128) (lf 8781695110963702595632) (lf 130304007577741)) (node (lf 8412670172895966150788) (lf 954862082686615592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 87970326142988) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190509573) (lf 3309933) (lf 9002893890470824935436) (lf 46731190509573)) (node (lf 35737416622121) (lf 918817891967893528) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714383) (lf 819750793988456494) (lf 16040714383) (lf 16040714383)) (node (lf 9372022478413690945710) (lf 1098994317488193556) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12550627467) (lf 1335324) (lf 792723705108496420) (lf 12550627467)) (node (lf 65425170161703) (lf 112155286634524) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901717) (lf 1008906378532094006) (lf 8120901717) (lf 8120901717)) (node (lf 16712114393) (lf 122608164356138) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 6051198663690790535176) (lf 2617368583)) (node (lf 10920940892388331929636) (lf 1117015865977405536) (lf 846770199574429734) (lf 10920940892388331929636)) (node (lf 69823216672815) (lf 7822239229252087496734) (lf 69823216672815) (lf 69823216672815)) (node (lf 106994141370981130044981282) (lf 9371900865823608832078) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828891447050372) (lf 3375437) (lf 747685508469276684) (lf 918828891447050372)) (node (lf 34637904994343) (lf 1008905279020367888) (lf 1071984267280367720) (lf 34637904994343)) (node (lf 57729259970569) (lf 116553870213160) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 1004410478438940684) (lf 15638241481) (lf 15638241481))) (node (node (lf 954862087250813060) (lf 3219847) (lf 6272631653468280750094) (lf 954862087250813060)) (node (lf 32439284424723) (lf 7527091320773662916632) (lf 32439284424723) (lf 32439284424723)) (node (lf 696403) (lf 9150485876150976970798) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 116011631378500) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014166282383) (lf 95662008287272) (lf 1098969579281874982) (lf 105014166282383)) (node (lf 9076653868811560468630) (lf 11677319196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711884953) (lf 9150593966940080570422) (lf 16711884953) (lf 16711884953)) (node (lf 115457101795695841518534718) (lf 950363986791481392) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 22541666230281) (lf 3440943) (lf 6125057697579801018376) (lf 22541666230281)) (node (lf 129205167055019) (lf 86863432089616) (lf 1098981674312433702) (lf 129205167055019)) (node (lf 860289795624386718) (lf 1144001175226941470) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876069) (lf 630578720192692232) (lf 1876069) (lf 1876069))) (node (node (lf 113811198828687) (lf 3490133) (lf 7231862344203410636812) (lf 113811198828687)) (node (lf 91277957943850287122169870) (lf 113254932676624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906121) (lf 1144037459110920232) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250155) (lf 950357387439915022) (lf 16846250155) (lf 16846250155))) (node (node (lf 6715326495144419672198) (lf 1597456) (lf 1062952875682791438) (lf 6715326495144419672198)) (node (lf 8929061900174174208146) (lf 1143997876692058136) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134705007206549) (lf 100067638165556) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641205973) (lf 116011094540324) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 417827) (lf 13087653934) (lf 1098975076840013872) (lf 417827)) (node (lf 67623924949035) (lf 123151745286172) (lf 67623924949035) (lf 67623924949035)) (node (lf 2056413) (lf 113262180548666) (lf 2056413) (lf 2056413)) (node (lf 3252619) (lf 122608701374532) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 129754989428831) (lf 155655)) (node (lf 1351717) (lf 878304194132918326) (lf 1098976176351641650) (lf 1351717)) (node (lf 11585104749883086422042) (lf 954873077803057180) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728715) (lf 136351925076026) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605864921497911300) (lf 3211569) (lf 8560027915313891016712) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 109955994845200) (lf 6567833617236861780010) (lf 8633913991695749628042)) (node (lf 9371806279240076607646) (lf 9150503881753393463326) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 7852630117) (lf 1004384089891045384) (lf 7852630117) (lf 7852630117))) (node (node (lf 927837191354310790) (lf 3539287) (lf 7231871351402665394188) (lf 927837191354310790)) (node (lf 131403519221931) (lf 1008916274136809488) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772262603) (lf 95669054717996) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 1004407180038225934) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1261056275853262856) (lf 89620398538776) (lf 765699907515662356) (lf 1261056275853262856)) (node (lf 64324987412501) (lf 9150503878454858579992) (lf 64324987412501) (lf 64324987412501)) (node (lf 9002984002601856041108) (lf 954862082686713908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1117027414004498612) (lf 1044951123033391140) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 1597587) (lf 3457297) (lf 1062965523690389572) (lf 1597587)) (node (lf 1368103) (lf 13087752250) (lf 846768000416923684) (lf 1368103)) (node (lf 9224227824150620029082) (lf 810734797835272222) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 15033172032) (lf 14832804045) (lf 14832804045))) (node (node (lf 5033517067) (lf 3506487) (lf 8560081958509419560968) (lf 5033517067)) (node (lf 103915460059301) (lf 95660598951952) (lf 846774598292095024) (lf 103915460059301)) (node (lf 97926681115941660810297348) (lf 837765192095219752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 1004407179635572744) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403094675) (lf 3228003) (lf 846774595876175884) (lf 10403094675)) (node (lf 131404458745999) (lf 900803493189877784) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854107422429315212) (lf 112161729380396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 950357387842568212) (lf 17114718443) (lf 17114718443))) (node (node (lf 7969714099905612644488) (lf 13087473688) (lf 846773496901402644) (lf 7969714099905612644488)) (node (lf 16443154597) (lf 86865713807388) (lf 16443154597) (lf 16443154597)) (node (lf 2023635) (lf 136351522422836) (lf 2023635) (lf 2023635)) (node (lf 17114783927) (lf 1004410480183771174) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 6493884492663606050824) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1117004870861127756) (lf 855787294299766820) (lf 8486322024707295297670)) (node (lf 69823350956087) (lf 7822203200455068467230) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714764448) (lf 139651399532616) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 42333143965709) (lf 3227973) (lf 720654015100207116) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 11543085072) (lf 1098981675117740082) (lf 6936768500368374268044)) (node (lf 5302181895) (lf 100059853537320) (lf 5302181895) (lf 5302181895)) (node (lf 15503777959) (lf 1004393985764278284) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190675) (lf 3309935) (lf 738678309348737038) (lf 99516071190675)) (node (lf 35737416605713) (lf 7379472332187444281368) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101190349) (lf 837765192497971246) (lf 15101190349) (lf 15101190349)) (node (lf 16040927409) (lf 116009886548010) (lf 16040927409) (lf 16040927409))) (node (node (lf 1279072873654468628) (lf 878301993499017246) (lf 1044925284241702948) (lf 1279072873654468628)) (node (lf 11437512784544503480342) (lf 783720896249823260) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901705) (lf 9371846809433940754486) (lf 8120901705) (lf 8120901705)) (node (lf 8523833403) (lf 1044951123436044330) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208302727) (lf 3260711) (lf 7010429355525432049672) (lf 11208302727)) (node (lf 90067113590792198824411146) (lf 1144037463741677664) (lf 7010555472807673069606) (lf 90067113590792198824411146)) (node (lf 96114251527134608588390430) (lf 8264979101420431556638) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1876131) (lf 9372062995410194464846) (lf 1876131) (lf 1876131))) (node (node (lf 43431850270731) (lf 3539277) (lf 855771899526365196) (lf 43431850270731)) (node (lf 61026184060943) (lf 900819985864507408) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 954873077803057192) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1099000914021089292) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691241495) (lf 3506559) (lf 8781397854696597929998) (lf 3691241495)) (node (lf 92487031319405306755432466) (lf 7379535382582227583000) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1990867) (lf 8265069182209072152622) (lf 1990867) (lf 1990867)) (node (lf 66528306159701) (lf 130856044986478) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 8191210140627843072142) (lf 1335336) (lf 1044928582776586282) (lf 8191210140627843072142)) (node (lf 12215287960) (lf 1008906378532012060) (lf 12215287960) (lf 12215287960)) (node (lf 778267) (lf 918836583665762362) (lf 778267) (lf 778267)) (node (lf 1148555360443547838) (lf 116011094655026) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 134154580099188) (lf 1138821)) (node (lf 88255274414894044227608610) (lf 954863187500105782) (lf 129754989854828) (lf 88255274414894044227608610)) (node (lf 138001528627387) (lf 954875276826345500) (lf 138001528627387) (lf 138001528627387)) (node (lf 1663131) (lf 927851479636181056) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370119) (lf 3162419) (lf 6494001586253917896712) (lf 110511187370119)) (node (lf 59926672416811) (lf 136347495137296) (lf 9002803834970951778346) (lf 59926672416811)) (node (lf 565315) (lf 9150512888952648220702) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1004392885984198664) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854089) (lf 3490139) (lf 6567806579146423091212) (lf 26939175854089)) (node (lf 105015240155279) (lf 13690830864) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679437) (lf 100067101294636) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 1044957718626762766) (lf 15906676941) (lf 15906676941))) (node (node (lf 88520954929289) (lf 878304192119652376) (lf 855771900063236116) (lf 88520954929289)) (node (lf 12685058227) (lf 8265096191712208519192) (lf 12685058227) (lf 12685058227)) (node (lf 974937) (lf 7822320306140008218676) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 1071972720797663268) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 1062977070374420584) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 524323) (lf 6494019616045590200356) (lf 88858040197222780681601030)) (node (lf 103916399665325) (lf 918821190502776862) (lf 103916399665325) (lf 103916399665325)) (node (lf 778319) (lf 17046683712) (lf 778319) (lf 778319))) (node (node (lf 13624254603) (lf 3506491) (lf 9002812823478508863496) (lf 13624254603)) (node (lf 130304812884139) (lf 4295294992) (lf 855787295105073200) (lf 130304812884139)) (node (lf 117111478853765) (lf 1008901980485435432) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986864231) (lf 1062965519663857672) (lf 7986864231) (lf 7986864231))) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 855787292689154060) (lf 7748434236364146507923)) (node (lf 8781505959783715651726) (lf 711652308303462424) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879339946054) (lf 123156845821996) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040911023) (lf 1004407180440879124) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946378251) (lf 107214597963804) (lf 855787293226024980) (lf 1946378251)) (node (lf 134702322458773) (lf 954849988058529820) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826967) (lf 8264979114614571089974) (lf 1826967) (lf 1826967)) (node (lf 8121131113) (lf 1062972118746890278) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 720654014831771656) (lf 11074183301)) (node (lf 26940786663433) (lf 1144026468625399884) (lf 1071960076413943844) (lf 26940786663433)) (node (lf 34638576148527) (lf 9371729702649489375262) (lf 34638576148527) (lf 34638576148527)) (node (lf 827459) (lf 116561923440716) (lf 827459) (lf 827459))) (node (node (lf 81000833945388945089052676) (lf 3293511) (lf 6051198665889813790732) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 95661806960656) (lf 1044939579771912254) (lf 8707709974640019669132)) (node (lf 15503794375) (lf 102258876825640) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757368004680) (lf 1004400582834143244) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 117110136316053) (lf 3277173) (lf 801728704132038670) (lf 117110136316053)) (node (lf 11215841098488869093392) (lf 7527055291976643887128) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1843407) (lf 9371783754641110941742) (lf 1843407) (lf 1843407)) (node (lf 1941681) (lf 116010423418930) (lf 1941681) (lf 1941681))) (node (node (lf 10551960965571011592206) (lf 954870333990141982) (lf 765703206855852070) (lf 10551960965571011592206)) (node (lf 12819292327) (lf 819750793317302300) (lf 12819292327) (lf 12819292327)) (node (lf 14564368585) (lf 7822347328837284118582) (lf 14564368585) (lf 14564368585)) (node (lf 17114816699) (lf 1071972721200316458) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 738678308946083848) (lf 13355835527)) (node (lf 90068884532267569981440010) (lf 17047249022) (lf 846774597621006374) (lf 90068884532267569981440010)) (node (lf 105015911243935) (lf 900806791725056030) (lf 105015911243935) (lf 105015911243935)) (node (lf 1990891) (lf 136353669906516) (lf 1990891) (lf 1990891))) (node (node (lf 43433863553039) (lf 3457359) (lf 1071944681640542220) (lf 43433863553039)) (node (lf 34637770743823) (lf 1144014369366392848) (lf 34637770743823) (lf 34637770743823)) (node (lf 15638012101) (lf 13690830888) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 950349690858405902) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 107212987154448) (lf 7010555459613533536270) (lf 10268893319)) (node (lf 133602945179827) (lf 102264782405656) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045589) (lf 116559910174766) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724918087124272316468) (lf 950350791846445092) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 123156108132504) (lf 13087637548) (lf 801737501433020464) (lf 123156108132504)) (node (lf 16644489368) (lf 1008908577555300380) (lf 16644489368) (lf 16644489368)) (node (lf 1007691) (lf 1144016568389730362) (lf 1007691) (lf 1007691)) (node (lf 8523817057) (lf 1062965522482430002) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 1044957721847988286) (lf 1138823)) (node (lf 99517413499013) (lf 12215148598) (lf 1044942876427747396) (lf 99517413499013)) (node (lf 138001394393259) (lf 13825064988) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321749) (lf 927853678659469376) (lf 6510321749) (lf 6510321749))) (node (node (lf 900803497552822404) (lf 3309875) (lf 8781397851398063046664) (lf 900803497552822404)) (node (lf 26941055082509) (lf 783713199668314128) (lf 855787294702420010) (lf 26941055082509)) (node (lf 1663171) (lf 9371900839435329765406) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1004396184519131144) (lf 15638241477) (lf 15638241477))) (node (node (lf 1225005488064806924) (lf 3408225) (lf 8707628891700623392780) (lf 1225005488064806924)) (node (lf 96218744414351) (lf 14227767312) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052438445024641036) (lf 9371783753541599313964) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1957999) (lf 1071979316391034894) (lf 1957999) (lf 1957999))) (node (node (lf 10805780629) (lf 918823944382414872) (lf 1071944682177413140) (lf 10805780629)) (node (lf 103915996995749) (lf 123155503644696) (lf 103915996995749) (lf 103915996995749)) (node (lf 974871) (lf 9150503893848021368884) (lf 974871) (lf 974871)) (node (lf 8523800631) (lf 1004396186532397094) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 1071986467847127148) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 954873085252239432) (lf 8707628904894762926116) (lf 88859811120685952352403462)) (node (lf 12685050028) (lf 10603528222) (lf 12685050028) (lf 12685050028)) (node (lf 1827023) (lf 113263120072776) (lf 1827023) (lf 1827023))) (node (node (lf 13624500363) (lf 3375425) (lf 1062952875280138248) (lf 13624500363)) (node (lf 130304007577765) (lf 327696) (lf 1071960077219250224) (lf 130304007577765)) (node (lf 7822338331541218279556) (lf 900818886352863272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 1099000913752653832) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004497941) (lf 3178861) (lf 1071960074803331084) (lf 29139004497941)) (node (lf 26941189365801) (lf 783709901133512728) (lf 26941189365801) (lf 26941189365801)) (node (lf 100949364644899552838074382) (lf 9150395804158429397038) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485231) (lf 1062965520469164052) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671579275) (lf 116559171977244) (lf 1098981673104474132) (lf 10671579275)) (node (lf 34638307680279) (lf 95660598951964) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798002143725928598) (lf 918834384642506806) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130793) (lf 1004399485335765034) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 846754804398145544) (lf 1006706695)) (node (lf 57727649128485) (lf 14228676692) (lf 8781695104366632828964) (lf 57727649128485)) (node (lf 69823216705583) (lf 98966650126366) (lf 69823216705583) (lf 69823216705583)) (node (lf 942187) (lf 9372062994310682837068) (lf 942187) (lf 942187))) (node (node (lf 112711552835717) (lf 3424585) (lf 7231790286609372577804) (lf 112711552835717)) (node (lf 34637904994347) (lf 11677319184) (lf 1062957276816310340) (lf 34637904994347)) (node (lf 1646665) (lf 109955995140136) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 950363984375562252) (lf 15638257865) (lf 15638257865))) (node (node (lf 954862087250813074) (lf 3424633) (lf 1062937482520002574) (lf 954862087250813074)) (node (lf 11879694508) (lf 95667712540696) (lf 11879694508) (lf 11879694508)) (node (lf 1843401) (lf 1008901980485582894) (lf 1843401) (lf 1843401)) (node (lf 7852679219) (lf 14966816928) (lf 7852679219) (lf 7852679219))) (node (node (lf 86441664369572064459407374) (lf 1116999920575774750) (lf 882796797167697958) (lf 86441664369572064459407374)) (node (lf 16577388711) (lf 927837185984806940) (lf 16577388711) (lf 16577388711)) (node (lf 15101272217) (lf 9150539923744552026166) (lf 15101272217) (lf 15101272217)) (node (lf 2089087) (lf 1004400585250062384) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13745036271623) (lf 3309867) (lf 103364831543304) (lf 13745036271623)) (node (lf 102815948431499) (lf 954846689523597328) (lf 1044938478783889446) (lf 102815948431499)) (node (lf 140200551833775) (lf 1008893184392560670) (lf 140200551833775) (lf 140200551833775)) (node (lf 1990819) (lf 139653010145376) (lf 1990819) (lf 1990819))) (node (node (lf 81605370723245044590043146) (lf 3391829) (lf 6567779557548658819084) (lf 81605370723245044590043146)) (node (lf 61026049777679) (lf 1144016568389681168) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638143177) (lf 1144030862041055272) (lf 15638143177) (lf 15638143177)) (node (lf 16846282987) (lf 950352989393338382) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 123156241842192) (lf 855787292823371790) (lf 10671546503)) (node (lf 6863008549520194945170) (lf 954846689523925016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400632852) (lf 9371954891426951331886) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641320661) (lf 950356289404665892) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 303139) (lf 878304193596047406) (lf 1044931881311469616) (lf 303139)) (node (lf 34638576115739) (lf 112155286831132) (lf 34638576115739) (lf 34638576115739)) (node (lf 1827037) (lf 9150503897146556252218) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 116011228954686) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3293455) (lf 1071979319612260414) (lf 1204363)) (node (lf 1026919682631049378) (lf 900827140340645946) (lf 1071986464424575084) (lf 1026919682631049378)) (node (lf 102816351084699) (lf 15033171996) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 1117005965339246656) (lf 6241820701) (lf 6241820701))) (node (node (lf 1006739467) (lf 3522869) (lf 8781415865796572561416) (lf 1006739467)) (node (lf 97318390292645) (lf 1008893184392282128) (lf 1071960076816597034) (lf 97318390292645)) (node (lf 42336097181701) (lf 136350046027806) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676901) (lf 116011094310920) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422724115) (lf 3514795) (lf 7231916387398939181068) (lf 3422724115)) (node (lf 131403384971407) (lf 1144050653250650128) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758931085) (lf 9150485875051465343020) (lf 13758931085) (lf 13758931085)) (node (lf 13503584176538450182190) (lf 950349691261059092) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10805780617) (lf 1008895936929988632) (lf 846767999343181844) (lf 10805780617)) (node (lf 12685058213) (lf 86864103194652) (lf 12685058213) (lf 12685058213)) (node (lf 1777863) (lf 113261777895476) (lf 1777863) (lf 1777863)) (node (lf 16712130743) (lf 122608164323366) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 1099009165123027054) (lf 4630814725)) (node (lf 819750800901554310) (lf 1144024269602144328) (lf 8707655926492527198244) (lf 819750800901554310)) (node (lf 35738356244511) (lf 9371720695450234617886) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348696) (lf 9371900862525073948744) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42333143932939) (lf 3506497) (lf 8781505937789120135176) (lf 42333143932939)) (node (lf 103915460010125) (lf 837764092583575568) (lf 9003056039848619868208) (lf 103915460010125)) (node (lf 1630279) (lf 1008905279020367912) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 116009215295500) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801187861) (lf 3342701) (lf 9003056020057410568204) (lf 46732801187861)) (node (lf 26941189333009) (lf 927825091356852248) (lf 26941189333009) (lf 26941189333009)) (node (lf 113813078204559) (lf 8264961095818015064110) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040960233) (lf 116009483894820) (lf 16040960233) (lf 16040960233))) (node (node (lf 837756402512576650) (lf 548892) (lf 801730904363253796) (lf 837756402512576650)) (node (lf 11437260579116744491030) (lf 116553870016540) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973385241) (lf 1116992771199598646) (lf 5973385241) (lf 5973385241)) (node (lf 16712016089) (lf 950363986388828202) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 6272559592575707807752) (lf 4765048839)) (node (lf 1400875) (lf 15033172003) (lf 8560054953404329705510) (lf 1400875)) (node (lf 69823216672799) (lf 9150404802561591132190) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892581) (lf 9150593980134220103758) (lf 1892581) (lf 1892581))) (node (node (lf 112161729912970) (lf 3391821) (lf 765699906978791436) (lf 112161729912970)) (node (lf 26941189316623) (lf 1116991671687872528) (lf 1071986466303623276) (lf 26941189316623)) (node (lf 12101532535098123534404) (lf 123151745286184) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136904835899593) (lf 1044957718492545036) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1237015) (lf 3416479) (lf 846766899428884494) (lf 1237015)) (node (lf 63225610002451) (lf 7822239225953552613400) (lf 63225610002451) (lf 63225610002451)) (node (lf 942163) (lf 109962840309806) (lf 942163) (lf 942163)) (node (lf 16577880243) (lf 127557510103144) (lf 16577880243) (lf 16577880243))) (node (node (lf 105014032031887) (lf 107214866432040) (lf 792727003643379754) (lf 105014032031887)) (node (lf 12282405017) (lf 1144009971319816220) (lf 12282405017) (lf 12282405017)) (node (lf 761939) (lf 123157516910646) (lf 761939) (lf 761939)) (node (lf 140204578889967) (lf 1004407182319927344) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 40133852274697) (lf 3457327) (lf 6493992579054663139336) (lf 40133852274697)) (node (lf 6862972516324592599178) (lf 2684583952) (lf 8560145025396877279270) (lf 6862972516324592599178)) (node (lf 1144019321196298414) (lf 7822320294045380313118) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 7315726437) (lf 1004379691844468744) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206178758790) (lf 3539285) (lf 8707601870102859120652) (lf 783713206178758790)) (node (lf 91277957943850287122137102) (lf 123151745286160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262138234951729288) (lf 16643981352) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 1004400582968360974) (lf 15772246187) (lf 15772246187))) (node (node (lf 1253401) (lf 139651063988240) (lf 1071960074937548814) (lf 1253401)) (node (lf 8929061901273685835922) (lf 7822320290746845429784) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470204565) (lf 102266661453876) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205941) (lf 122608164306980) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1351843) (lf 1116999922052169780) (lf 103366039699506) (lf 1351843)) (node (lf 11584834533905444192282) (lf 136347495432220) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810587) (lf 9150539925943575281722) (lf 1810587) (lf 1810587)) (node (lf 3285391) (lf 127557510332520) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p37028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50be2b38612a85b01fc0c1542b8d32087aa14c5c10c7d4e862b193a090a7230442948a592b22292a13c919284b256441b54238f3a1e6433d5421818e172403f84c11cfa061c2cc883312c624029f7c62d036618fc48a896302c211549f753f1a7e22122a0fc5c50c5a06cca0281d0a83b1f343e5867aa837159c3e58762a83318b431f48318ac620c2a0bc2f3256d50562b186270b0916062b18584895712ac2c051fba3f6477c17691d0a82722fc9e781d2a823158c2c0491d923e2472a07c1b1038d50360c2940b838e502641f8834a80f06ac0b093c903a1501697f8184a80705849f144d18c7211ec39987ea813705dc26885b681330264006809aa7a31b6c9e847398e6e1ce433d54018ef21dfc33d53ff82724f562ae93d4a7fb1a543c553fb86b6214497e891f115d4fe61ad92c2a7ef0dac21353f58e4e4fce396867aa7e3258c48a53ef909207429f6c17903c54f662df855d27b14fae48e93e9923e22fa9f3c6f5050525864b18960a7cb11ac0bc92f2a77b08ec1ee446d88da4ef29f1c633087e06cc0e853e191ee4f7e4af88d4a7bb0d6c20148f992b223e29edc3a3086d4f662bb818527af23dc4af8834a7ab15dc47c89591082071a9e9c6b70fc94f463cd86390daa19ec3e687270fc94f3e48f8850907f257c41f53cd9092258c45b53cb83564bd49e4c1c7278f21244b1883ca78b05b497953c38b8a18fa0dbc1b703c5084601f8210a783189c2558582a77f1b1c36285b6a77b1f3c9ddc7a70fcd4e7e34087af0da12cc610086c71661254e100895307ae16dc363939e92a7080412083e90f3a254a339c6730cd2019c12153b98d161c1a9dbc2750cf54ed605680d8a76712241a653b1911e21529b9c6a126e5139e34b84e70dc54ebe42b895d110e0d3a9d6c203015a0ab4142494383ee0fd4149933c90cb21943ed895512861c7a9bec6f5015a0ac4142534da69a215a05ac0b50c25038e102937c81bf037c00780e2a74f08149d353ab8d421e1a9d4c6ed05e6028c135487186161af49a7486180ba0bac0fb886104661924328820f272e4e92430c1f710c2218c4ad895d10aa21c4107864b27494e9e094839d26414e9605182eb04d54e8e0ee847ca743188c2c2539f80e6090a9c8c0b127214e763288706a737123c28984a8a7330a2421b539790de21529cac00d01fd4e4e10283950eba0dea465c91311954e461828282a71f065c0f6538da68a21529c5c6630cde1c529c4c86f04d54e1e3ed8e2ea70b1f6c38f53838d7219ea9c0c48f0ae2129a9bcc2d901464de29bfc2050cd219bc123801906fd4df600b801f048e19ac1bf537b8dce1c12066c09f021a03329bcc1f70516099a9bbc5cf0b6d4dd6386867aa6e715fc3c64b3180e609124a9c6c70b6d201e0288b30837b201c4a941bb837a06ec014537190e61ff484f47f78fee002a9b7c10d06954db6172834c8ff31fe4005536b8dfa184a9b4c955127512f6249852509794d9e247868d0ae212a29b2c39f26a1223e4ad888e9077061c405c80b1075050e3b9814326c7200c4a8536191262554439535f8dce1aac382865d126e256c491535d80de16da9adc49309794d6603985b6a6af123c254877326ab23244a7c945129d4d4e382834d269a24e29a8c1ff00960afc10e53478dd207ec0508513268d4d3e0368242902b20549a6c95d110d4d2e11f8241002e19a414353498d4607fc1d3821ea68f42a4135493f900e24fa9a2c95b10c14d0e0508513215209b29a0c1ff00a61a9411147fd8ffa2192496c65d100e24b299fc49500de150c36084d4a67b1ba413446f18de21bcc309533b869a4ce6430895b11094cde442834ea66b02841468266a667218c998c95d10e14c9e0ff8301265e088432f8661264d4cbe006800f048619a414148958ee2223c4ad894c86c3047c1b047ff8ffe2252996c49300a61a9425c532b8926014c35284ba906317442c34803900620c2437c95b10dd4ca6431889192ba2242003c1fd000e01541b283b304894c9e1218017050520664898818a64b205c991c955118d4c863ae837ca63f07fc02986a504414c7649d885992aa216298dc68b0076085285fc6ff016e0a12493c7fd124e1972854c70710de256c49b509f83f601741758232a13b2084083c963109104160828017020d426602c86ad04654236846909921460bc4854509985b60b5c85f508da132427c172909ca0b34164846909905ba427282cd05921260b5c847505985d20b5485150558d2a1e12829d05520a6427416c9058a0a70b8c16b9052a0ab428c82a82ef21314c6605886f5050d4c5e4a588d8a62b18d42b185cd0b6d421e1288249210d422e31a85d50c8d13ce279906d0706422a279c387070a4172273c4f309ce16da76bced71db216da989c6fd05054c463e987d10cf52cc6249857f0d4212f237cc2d301d62cc237bc6f90dee184a598cb2b01de2cc2987c95f11ed4c3630f8575038a4c2e47c930992b22102983c83f12be245a478c5010a2d202640488f0a60b1f3c3f453038f9e1d841be53018df60a1a97fc84912c620ca97ec1b10805109637f8612884710943088422a5f71ba438252f982e606d40f452f7864a091a97ac63303564bb2979c1b903c54bc61ad83c2a5df0d6c1c552ed888a4bae0b381d0815f02ac0578612a5d304a41bd52e783ee0842972c04901b5) (ReplayFast.packedGroup 6 0x7e411b423183f208c2135c1fb04d5099e0fd826684db07ec136426983f609a2137c1fb04dd129624784a4894f123c25344a9891e12a2107c1f7041d08560fb82148a6318bc29845778aba15da2b9c55d0ae5075e31981d6839f18cc0e741d58c6607523eec6310fb914de31785368a6b18bc29a452f8c5e14ba299c62f0a65084e0fb8212841b07dc106489f9182227a481c91f120520a648f8828908b247c42247fb92aa1fea407c955101d241e4ae89068ff325743fc48c592ba231242bc95d10ad244e4ae893880c3252c03048e39296238a413c94b104d20364ac880c90db256443648df92b2255a44dc9591135233e4af88ce91a3257c46f48b592c62342091c963024522a64b188a890f7258c43d4805916a2012488c8b51291243e45a8934919b22d446644cb9226132a40fc913103d2046489881091672514459482f928a20ba485c95b12151fde4ad87f6921b256c4a048b192b622c240ec95b10391976494865c9217248c32e490992561972483c9250cb917d648885f4920b24342fa4903921e17d2468c9090be9233e48585f48b3324142cc482d920e1662406c9030b31132e46784ca900b23442654123905a048a030c80d00c1002e402800a8ff71fec00553898dd207ec97d9389126d53e6356823583f208d2a7bc16703a318cc0e854f58b8a5062255c5cf0c4e12aaa79c16d03c54bb631992eca7a718e49e941b78c7606da9b3c03d26cd4ea60fd93a8a723080c9c8534f84024d3a98cc20326314c861029320a627080c98953058c724c12981c20526054c061019300844b07fc112422383fe088a25ac493096912ee24984ba8ec7159c3b1412f8ad204ba10fc1ff043d08860ff8220843b07fc10e424584020912123c201048d09fe101827e8c8f18d432342438402090a120c201048108fe100823e8b13158c2c445838ac6160a2c3c5630b0d143624b850c896f124c25b54f181564b9225cc4930971135624a84d4850f080c143428184060a02142c20305090a0e10182828a8b18dc2a247ed8c721fb23f2c6390fc91fa631c87e886fb08141be437f840a0dfa1bdc20506f50dde102837686f308141bc52e9840a4ba20f3c63b03cd078631d81e0a5e718ec97941e38c76078a0f2c63b03c91f9e31c87e68fd718e43f5546188d65182a0dc7a128354df6101937c90e3080443850bf840642fa993c29f264d4be631d92f883d318ec0f454ef899e16daa76c1cf0be214c2a75c01902b1509e0b193c38b8a18b40c394272785507e0b0941ea9d31b843e054e780820242a72c163078d4f4e3d293d2a9c71ae437154e184a6489aa6fc8ab109553763cd84d0a9b70d6c93754d989da16da9b4c707118f4da446348d991b2252c41c818091ef23dc4af88350301239648f88e4a9af126c04094d5818e4f7e26088f109c24f7c46f54d3a7c2137aa68c16d2861533ea058180a99b07ac9f253c58c6a07ac9e254cb87420f9aa64c63302c20742a63c61f0272503aa15c1ff285553162758098a98704c40c054c1a84a061a46bc95911ad52fea138180a97b122ca3f8186a7d3020c858485190a24fa424554bba79a51caa5cd4990915504e19e862f2825211e4608846a96f020ca5ac61f027252ce0c09409281d21264248963069252baa58c849067a258ca57c8b70915504e0789412a8df11eca3754ad8e8a1d24934489392aa224aa55d45f026e52a642094250301529e3e38453286551de0409476a94b0cfca51c22923a113963668081093613929ddc63b08f24eeaa50c8e911a515d62ae8574a93f031c0e4540d8b925032a4ec63503da191a9ecc13927b1526e040811aa93320fc45c5477a8ee046446b89591049504ea09848a90ff252c43f82fea92f23a4410545d8c4251729eac13f27a9525609f81c6a9270e1c0e35491909a22941e348018016244c400548f8d2619eaa46c1610309522e03e8186a5d718cc22f92ea88db18e423654898c66116c9755487907e208a47ec91f11f920ae460882aa7cf5094412509780de040a844d0c12112093484b48e992c623a25a3c07d01022d1a0c4c20327cd06060c485910301521622e946aa88318d40f59440a9071f04a0d93d0a8df18e4a3754818be6178c0e3547fa84a22ea31fc61b0c5a1404a3c8821104e258c4a588e9123614c42c6863ea8fb16442c783c6a8f715742de813f0eda187c2bb44ab8ac612aaa3cc0c7022d4f062b193c0a8ef1b342e3808128eb13042715473867a51c6221848aa8df1ccc3f4546d8f3a1b543e0526b8b6e1f0437084d4a4b349648b182f324d5499e8519267049648eaa1bc5bf286d220e4608882a8d708a41e35469929621faa33c139038d16162b18584a8cb042c0e45309a812061241bc621018e20dc98481c4a8c705440a58028a8c318ec0bc81b903d1517e0d88137038d517606381c48a0b1414309545b87960ec2a2cc4eb0b6d515e09f861f0eda4f52a2ac61f027205849ec54538bfa17fc21353e58c764f92a28c3a107e1513e31a9440a89b14f408253ed8bfe17dc9f6544b836651261e194478806511645188ab92be22aaa21c55d093615ca450c963114151062eb86468e6f1cdca1e543f898224064b189010b3150f63d087a50cf550ee4b288ef929623baa1cc07f030d50de09c8184a86b1e4c978543386b64bf2a18c63b08e64bca2c2c14f0b09)) (q (ReplayFast.packedGroup 6 0x1b4ab2ac53d0ea5594e0278588aca3013c0298582ac9f199c009867702a61e1c2c043c583f207f41e2564d815e036ab25c84f11de213431980ed098220342f4c5e90a6106162e58184ac931d74b23c69b0f0d58fea08963f0b0159161bc87610ebe1f9ab21c7870d42160ab20c581282204a4b1fc05102a558f639987eb0fd216843d285fd0b061604350941cac77003406d53c18b9e4f02379c6f30a1958e6024804d0b0558dea1e87eaabd3012caf456358152040a39bc7e70e6e1fa2b19c6d32c63243c42f562f8d4219eab16c1b903c958ae2d185b309fd58a607282270659589e8ff918d07064702b12c1b502e6078ab11d597094904be0da812eac430b843ee55cf8182573ab0fc6852a0d0e2e3b6947b027e0d6c1c5561d902224cab0dc1370c364c26984945eac33010406d561791d258562808532ac03031c24d90d6abfb57f4b009556ac2709c421156118c1a1fa2aefc1632bbd54360bb950cac1f031c866489d827216fc0d5889cac1b0d6c22894472bf9582e3998752ac13235c3d784deaa4b18bc2609524ac0f4c5c2cc53d98c3e058c9ec560583565322b01c5cb00fe5462afec1672bf958069e788a6abff03c4ae3d5c703ad57f62289434913b059ca0294f689ef130427b438b913a0e2a3c8c7930f223792afbd5f72bfe57f494455ff85160a5c88855fd85224472afbd2392bee48caafdc28b05324a72afcc293256957de14690f8a9d70034a7555f5809e1a8c11255f3abe657d4230845718b157d662084591a7557ceaf8845308be310aaf8c45b089e117463655ef82c25014a64554980a24d6a9e1c07f278513de03f954889d313dc27485b6abdb1aec35c85b6abd716e42df85bb1701576eaed9212abd31a7c1618224890f18ec31c8486abcf058c0c255e5893615d2af1c76d15c15786076904eabbf058462f55dd81460b6413355dba3fe0e148e055d985620622aebc271085123f613c867a913b23f444e544582c60d6c2298797294e51141e15331a662221a827d0c7209e04448a655d58e661faaae9c1370309574641f81c8a0d71f6c83553f1a7e256d20aec07d0301055e0ae801102ad52ce04194b2aa2316eca8855cf818e02f425288cd0015573602580d8ab9703f42a24077925a01dc00555c98df60c6414155c7aa5a14d2ae2c0ad0505570e4508832ab83019ca7355bfa7ea1f92adec4970c2556ee3518784ab731ccc98255b781020462adac617283156ce35b941cab6316d40f44239847200a2ad7c45b01d60752ad6d41d0fc956ae0d995a988aa074aad3c69b2b4b1bbc33d55a380fa4f0aad0c90911961292acfc7cf084d555607695550a6556760768114ab3703b40e7559980fa509aacbc8cd10bd56363f287e70e2e10e4ac68534ab2b06ac975559383560742ac8c4d50b6d563e0769516aa1f1874478950f0ae55636479885303a5562e41e810711d25566aac81ceab13234c26f5587820e074aac2c06f09a9560e3358786ab031a8425a557f8eb61e1aabec0a901b155ee3e787ecaaf306ac0e355778a0222d2abac7990ec555ce2d085b5034d55c6353956f809a12daab6c4c10a5d55ae0f4956981f203ec01448c180da2302ab3d3f1283155963cd87e4aac70dcc3b155618d4a4d6a48dc8ef12355576aae8576aabf15d4aaed30f2ab7245ca0c55598b2a14c2aabc451036653daaaac5f1039d4d2e2e6934aaaa716c42a25551818e54aaaa7c47903c5553624c8516aa97013425c554982c203b40c19547a84a4c32a60d4c12619551624c95438262160aa8dd51b09c155063068526aa7f173c3be84ad282154f63d384790fd954ee28c953991c6210aa9bc063012554d62399530aa6700640a955318f9e1f9aa97c7e70fca10e438b81d50a6654b6477884eaa57188441f88d1038a54a62f88516aa4f012406c436f8f460dbc3b155258b324c5c27155238fa64e42a90c1b903d1547e0218092aa3b007c0a9530d909a23b4986551b8b2a061a2a0c6f70a821432a8cc163030d545e2608530aa2b011c25b417b8a0e184a0bac17b02e9544e0b081ab039d544624d85750a2a543e47188faa9a7187424d94d30ae954360b98028aa17183c2a2550983c206e423f478d8d4212e23c4c78d0cc61e22a83d2e7269a0d4aa82c5010a61540e2f88530825f05cc09753e1a7c21382a80c90111e953fe0728530a7ab188409c93d4a9fb200448454fba7620d92a76c6970971521602986a5044914be280852ea853186ca7a5407a82216040a884b8a7ff50449f7c0510971205e40b80d0a7ab126c2ba88ff101650da9d2c163286d4e6e30f94f512324e16a129436a6af1c0c3a948178ff6205a9a5c6230c8d4d1ea12891929e94d0e02180470b054cf60bd933580d216da997c4b1282105d60ba8028a63723a446e530d8c5e53b297bc6892685426630f93d4a10f18cca0349638c3e4ffa4afc68d26ad001e100800692bb157498644e58b7613924adc797290925662e293ee92af1aac9c24955852a4d1a4a5c62d285108463488210813718ec04d494984064d2a4a2c67f26f525060fc93a492731a249cd4935849e421a1b0c1fd06c124ae1299098925307ec99a492583f64cf2491c203265d247e0fb931a83a718cc0e9422f83f208ba460c20125ed0da60fe836886cb07f41b2436383fa0d8a1b3c1fd06cd08ce0fc8232846f) (q (ReplayFast.packedGroup 6 0x1562052cffd09ae129c252855d0c3a201c74b86ed275209a413580a7014a18ac28c88dd11d222d43e387230e3e1ac42984e979d2e13ec7e44eb785620e0402685250d3a12e426b8e871d6d0ac61c0820d0562083a75bc8070d3a013429284b91d6e1bb442a886f04d6027406d4eb789de3f22743c6850d5658cc10748898d561b4a403c6370c760b4c16d82e105ce15fe7cb8ef909eb01b4054810885631a3c34286910cfa00ac018803b1ffa149425c82b1100e40d48478eb685633a1c27a8f34800707dc1448889110a21644378211041a083c0018031007619f432586850d1e1a2c15e82b10afe0b6c135457f9f8a3c947ea85250afe552215ecf39205d0a96106820f0d1e3b9c3428edf0d223b74018803b1cfe5b7c75d422fadb20a241c085ab0b5a16bc2ce822f1fb640f442a885f268a24fc15e82a505463b8c76b868b06063b6476396cf26f63b9276cc303054618e431d8ed91d720174b638ee52d9a3b7cb6494f8ad8f017417b96dc9db30c0c6a2c6370c76041215ecfdb06aa0e04b6c8fdb207a217c49f822f0512351476c8fc1057a406c34592fa9a8b18e431d96db090921c64388fe506460c9c7cc88611df521c616986ed275209ac77d800506425b747cc474380ce00a2117c6050c0610e41178429084e09c41b586390e8621c46a284610892370a6a2c8710c7218ec631844b18b521c631c863b08ba116c2218c7c8e8718e431d874310e2313c2238c4490e3117c2228d5a8e8718e431d8d451882113469e422fadb20e043a18871054640f442a93452d8e5b8c1698301060a3b1c75c805d045d5b8e31c96e32dca5ba46a784491bdd5ba6b7296e3089a11846a356e5adc618e431d8c6d1886112c63256e38c7218ecb7196e508ae110462256e58c725b8c31d8c4f087a31f2b71c459087e11546ad48718e865b6414483811d9a0ac47f1868b041e21549a288712dca3e64b7396c787665b1c31c863b08a61144b7156e785a608c411786b300ba3f9418f8efaadcb0a241c082b11fc61a2c1078855268a21c442f893f06323f94144937aadc710ec63e56c78c7218ec61496c719a921c605693011fca21c47cc83c11df60be465348718c6e18ec35982f50466015402e81091df51d0e7ed96d907021d0c1aa903d10be24fcb73887105e2329a438c28910e225147e44871994e0bd417c8f9710e23be2653c6390c76329c65a8459184940f60fb828904220834107803100761a14347868b2dd23ce415e8edd1cfe3aecb6f8ee6a053333c614844d19a93ce67588f39207a40a4b6fc57f2d1d3ef6b6e8f9e8e875b641c0900d1f7a0a243a180e510c20bbcb6f830d2dc60af476356e3adc61ba47d747438c6e18ecb7287431e260c4c08256e9a05e0af476f56e7a0120af476956e585121ba4345820f10be24fc1448704adc73c0c051886104d63ebc439868b10b2083ab70d33b04615b7e6568aa6adbb1acc11956dbad82120aaf9c6390c7657cab6cd6af2daf18d431d81f11e815b5631a863b03de3d02b69c3df03dd5b4626b850f0ab15b3e31b86390df61b0c39e56cd8c6e18e437d86b70e795b2e0589300ad930ecc24256c788be3312b62c6350c765b0e0cf81eead83181430196c0ab6b16e4ada56c186d610aab5fc0ed19b532b631b863b184a03b465656afad5e5af631a863b03e15aee11996b98da65ade487886aad6b018c08056b38c6a18ec0f756b18b5616b431c85af0c7616747668ee51dae0c4424156af9d820afc7ab56ad8d864d3ab55c6ed07020a2431a863b014209ac0f8887310b25a9cb54c39f1e815a9e01b820cad4b18d431d81f11ed10f0631b863b016201b408443bf8782165c1df40978bb2177404b56a381620c5c14140cf8072129499280cead4300c497353918dea0a949c8569fa63a1c1ab4ec6ab2d354cc60509330ad371a14b199699806e4b9a998c6ed05b60d3c998826aa73b01749ce5697863e0a0a40ac34f102a03429cec6ad26730b7c1a7933904651926324939c90272334409569581420b541354a4194862904014569381fa51821edc5b50fca1f9c361832307b6091ab48c75d06f5596e020965aad1f13d434b804709755a362bb930b28b95a2e349869b0f814d7e33f935ead131e4c36687b0ad0f447491c829d256944ae1408287015a0b42847c0470d2e13d425c507f8552012c070507da0fe095c128825b20f941fe83f8259049a423a83fd12b20fd4e569ca80daad0b004406d56838df65712b40d24b22660a5c959567f8e621562901d1bf23a60934901567d8332055ab32d67d2cca444414990f8accb0a54b32567da26a4934148929cacf709341289238acf34b4494b8295225d59de29180deaceb006c00e943cace74abc923829925a159c6022966f8d3e0882b36c03b007e00dc86b555d8b725572b35c82b12414fc62dc93f0acd3031c08d56678d46087ab32c29d2465598e025821caba35744425555b906a20fc0e15295a60e0722922c83f2ab548c637d8280a44b0a4c8ca512b84a6489287bd23121ee0a4c148912aa1ef491414a90f6a4634a54918829d221d59860b1961b8b8a586aa91c01f02b5230634f821e8bcb01240ad41cb8d8623020e1c1c30bca072a0f2c1b9084e108ca9181e48bc314cc2f09418acbf44e43d79132acbb1fa43f587a52839596e05480daacb302b406d56579266) (ReplayFast.packedGroup 6 0x5b4c7ab434b97821fcc5e2427b8c7218ec81486390c7609ec615845919c909ee31c863b04f5000e1cf800284f710fc2208c388007000cb6b422f88be114c632420f8c7218ec6a38c4508b2356a052c63519f5000e107827b014a0e0414480032d4e21744088819006e18dc31a863b069602840f8822f1dd90d2e14486370c6a3be404f822f80ae042c06896d1010d083e13d80a507020a2400196a710aa21bc9a286370c76083c15d834b045e3e5c08282d30626329c7e8422f851218dc31d80a1020a0b4c189826b0dd21bb481c420f84f6000c10380bb059613d4107822e869718dc31d830b020909ee05283810512000cb53885d1022215440e9345006e10bc150827b0696250c7f28ca71f32351477d83c1862e0f026a2c6350c76015c085808502fe07bc7a64ca780b25b724a1c6390c76250c7ef831d0905250e1a58639194e0c7c18c8efb1f32027c02b810b01e65b9c22f844510e311446f7434b8c6e18e431d82d309063f7caf882bd1fca1bec39e96cf0d523ce47cc42bd85a60be417a8efb07823e6213dc0a507020a2400196a710ae221c21786390c76044413d82d309060b4c1a98edd014e407c98096cd2d9e02c480b8fa3273a3c1a053c2d305ce0b8478383c11f4502961c0828900065a9c42b8887040e10bc05d86370c760af4381887112863514165834b014e027404f80a5069e5ad474d40a58c7218ec1698483014a4c0478382e51e2d0d2e31a863b03e23a2a13dc857110e0a241a740a7800602ec10382bd0e0600dc1c082892d4e217440c842f10e2250c1658d4510ae221c31c863b1d2e02c413984831d62143c2898e9b04f60d2c80984f1014d0d2e171834a84f702c4785908f09e209ea74dc6350c763a6a758c6350c76034474dc10d03e23bb274bc3812d4e217440c80370c6e18d431d8e9701a204340f896b51dd93a5e289850f014e135c27d84f1204a5a74b4d902d0d5a4c0418c8fa69a8b000c1c082bd085e21c44a184f484f718dc31c800f04f609cc25c865f0e7a1d4a27ac6350c7613d24a1c2a1128521c614496a710aa21bc31c863b0dd20284135826d05a6120c4388edd08aa115c63e487185a63a9c6a28f0710c20bcc7d1901f00ce15fe3618242857b0af4b5e8f64857b0af431a863b05763a64b618f4c89eb07c47a642bd8c6a18ec107822f03e23d92117c2af1285083e1c0828900065a9c42b8887041e3b7c16b93b2841f000c050838105125a9c42a886f268a10bc31c86350c76120c24082d307665aac135865104625a940f883231e89000e14483810c7218ecb6c8003085e13d411782b9058a0ab41078855268a21bc15e88710afe3ac47e6901b1d6e120c789886127523ebc191903890e33edc4388fde8aff0a24162820f10be24fc42a886f055a15fc4a186e904d6028c04e868b0e0e143c06d800d00823b1c74149438c6a18ec4a142bd870218d431d8ecf1db20af44a1c1f11e910af61c0820f10aa21bc15e8eb71d62250c1c78e9a857b3a5c7898943071e3bfa107c1f704220834107803b0d0a1a3c15e4e979d2e4de437483f5071e3fc276cce991fc63edc75b868b0dd23bec10793971d2d3b3e2bf8e991f6e3adc1778efa9d8f18dc31d809d02013a5e17780a304d513d6001842f2db20a241c085ab0b5a18e42d7863b0b3a00c4106885510de3a5c27a8ecd05423b2c7638ed72d62120c9d4830f1d713b1e27a80031d2e3b3415d8ee305423b2cb6c82891d9e0bbc7638eb89d9f0e04018820d10aa21bc4a1838f1d9d3b1e16982e905e23b1cb568ee489eb3a5c1c096d9051200c4106885510de4d14001842f0c6e18ec15c82c5055a3f8c7db88711fbe3b6417782d305d23bec27a8f989db30e04018820d10aa21bc4a1838f1fad21c631c863b10e2120a74bc3812db20a24018820d10ae221c42a9345000610bc31c863b1d2e08bc162857f1db23b7c241834f0c6e18d431d810f03e23bb40548327064204047b48f4500aa5b7276fc6350c7607c47ad4ed9870200c4106885510de18d431d81f11eca3d244a1838f1ea10d2e1448489069515fe31b86390c760b4c2418ed905ae0b8c16e857e9dbb18e431d844b089210f46364ed985a618dc31d8fc105b20b5478384f51f4508be31a863b045d3a5e31a863b055a08be0f88ec080075abcb6c822f00063a5c1c082890062083442b88871db218dc31d8edd05a63b7c08781051e053b7e144822f00063a5c1c096d90062083442a934510ae221cb578ed91dba0b4c31b86390c763b7c37d96cf0e7a1aa41a98ee71ff212141d98f9f1e73016411a4f358c7218d43f88f258fea39da773c6390c76112c2248c389dbf000c8064edd869e18dc31d810f1e06041418f900c9db30cd4164874120193aee27d80949d6f18dc31d80a92d69029631b863b00c60422001d6d9045e3b4c05280031d2f18d431d8ea12d863d5a15ec68b05793a1e42f8807927e1c12001c00305a60b8417382e50c7218ec6a28ef51e0e18ae1e7848480070e0414480ad00060e04018820d10aa4d1431b863b069e043c781810502020c5c02a8fbc85631b9c9dc40a78c6e18d42ac40a587025b641178ed3066a5abc14482c90562215442e886f121a232c75b80a50c56029a358c6ed04d518ae03a85ab0b3a1d2c27f40a585123ff401f86910e06029c26b8e870149029e31b86350a46)))) (q (q (ReplayFast.packedGroup 6 0xf841f2859d04d25acc3008ff09a9f3ab47f04269925209a400186050c060e7c02583910442109c2158661015a0c54141459d84d2000c7d780a50b3a16bc7b48c7d87ca1b8404c459d8b5a16743e083a71d9d30feb1886d0925318ec31c8fc1125130ee8048fdb05323dfa5e0c04b2cdd2b0e056827e8b5f1a6413dc04b044109a656186350c7609a474d8eec84d309a400186390c7631f41ef8e8f1d2609ec2d78c3f087e345a2d7c44d088230ea13dc2691bd231f41ef8e8f1d2609ec6a786350c760d0c74b85af17813a5e1e0830b1f6e3b341488f789d2718143018f0b06d616bc1e0842c9d1f18d431d81f31eb531f680f8fab071e37a413486050c063b047a08f5b1dba31f414e8297085a3d949c88f4c9bd309a43028603073e0e4421389299f7a31f476f4269958609a41cf8f0304d20e441cf86050c0618e431d8fbd090a120418d842a84d32b0c13496bd1dd909a656182690c6e18ec152c30f020909a600183810c7218ec76989291d823ae47668ec51d2e3a4c2428481054a0b4c18d832707e621547658ee510de1bb4134492980063b4c4948de91e9a3becb628e991d1e3f841258f991de30c84771c3cf1d071af41204de9800637a47418ca49d171d5c1b34e8384ae09541248f0f1d06404c77a4de988723a3c12a8e931bd218047454e938c7218ecb628e971d260c842424e8f80063292494c6390c763d047788f791d2e121424082d306360c9c19083f31eea3e447b8892910e61ff4b628e8f1d26329a769ced320463b8c7788f7905360a347c690251ee93b8e14e829705223f8c77d90251f6d3b4e75c8ecd1d8a0a641458ed31dc63b2c812c6f50636102c1405023a0463dfa561d01f1585408e14b8fdaa03f18d431d8e9b9d3607ba80dcd2f0fe634ca809c3cf1dad3fe63f98cf8814b18e405287f31a053fa60d994c89f9b1a647abc04504413b761c086390c760e7c1d0838f07463d0478e8f511eda00dc3478215023e1d5c42a888f06ca0d9c1d983f308763b72564c28d26612b0e7608f5715863d347d785ad0b3a0e8c3a887c09587043456182972d512b0e00186390c6a2b243f98ac29a37144c68d420f8d1e3f22001c20f06aa000a7c4cea104aa3dfa756cfcd1d5a09547c44fcd84ae3f327d1c6c3048918067a0824904ae3d1476b8f6089eb154c06d42a18c06180439587008007000c15084f51f5e18e431d83e11dbb12047ad4de99bd20f3c7ad4de99e8a09247a04003854213d431c863b00063e8c7ef4003854213d410780030c0616b431c863b1bd20804b5983df033e120476e8ea70d7a09541228f83003a01b410c8391074e1d8c33d82750e560cba6f4c2a109ea18e431d8de91f473a5c2404de980063e8c12796c51d4d0a8630182a10c0a083c138842b2d82000c1c882c705925af474d8fe91e9a37a47f8ce8b04aa3d026f4ceb71bd13fa676795c11fd23f867bc8e9904b23f827f4d6d504aa095c7564fe580ce024274dc3e51f5d37a639f8b2f065a2d9635e8244965f019c031832c89eb0a8410786050c0610e4aeb82a10c6a18ec27a8c7c847309cc11c42a1841e10bc15083551d363f9463e86390bee16741d083a307be16045978b651c5d2cbe31d8ba718ea3fa45974b6588b22fb46f48b651fd304e478e4fe59d2e31f274dcc7d0c6a18ecb6984891e9931f631c863b1d363f94117887190e231f27f2ce9b0c7218ec62d8dc31faf11646d545af8b5a16bc7e8c38f07b90a86150842f0c7618e47e0cfbd09013cd69cb821492ab1a244aa4f2f8eae047c1b242a185420e7c7c142a1841e0b4c001828907020e841c783a31e5e3fa4811803b0eae047c347821510aa21bc447836507660a847ef82570492095480b8fa31d4e3b5e35e85ab80ce0912150c2890b5616b42d7859d05420ae415d8fc11dae406c0508f078dd209aa107c63b0c723eac217848300060a241c0839f07420e3c1d18f07041e3e0c8118f2f1fd21a3c01d8757042a216c4a78d591e6a1dba783c63b0c72120c78383b31fa23e0c8118f2f1fd21a3c01d8fd58eae047ca7d82149fa318ec6a78fd108c2115c6324fd18c7218ec63e84551bdd3c1e31d863909063c1caf895f31a9e370a783cf8320463cbc7f4868f00761d5c08f821510aa223c1b282291f463e9c11f8949203e01b47e082f31e0d3f3612d8e8e9f9300dc10a4fc5ad663d327dec3e11f5f18e431a8faf1e6a39e43f98e729f5f18e431a8e2f1c4e1fbc7154fabad7a3d5a7d3c6c304813e7e6bd8d750fde35e27cbc06d047d3b76753825b202d353e76e8d4e9ed33a4c7cc8e9904963de2749ce930492093c7474e939d2609547b84f179aa603b45674f138dce1c1a107c20f1a9f18e431d8f131a9e11346214f138c7218ec21f8441189d3c2e302860327ed250e35e89429dff019c1214ef980ce08fa773c6bd04853b3e7678ee71ee2095c7d54ee784a209247c44ecf9ef23f841268f98995b3b3c6564ed9821a0d4a767c6370c763b1e07780eb18610b8e9c696c6857b1a2c9bd40a785c6029c17282bc814f029c7ef42e39e2e407c1718fe480075af40014e9b8c763a6c758c44d088e110462c4e9b8c7218ec74d8db5087e318a74dc6390c7610ec2228c6c9d2f18d431d96d29ab7181430186390c7612042428d4584e210aa001c0031ead2f060f78f569287090c00e867a89eb) (q (ReplayFast.packedGroup 6 0x34eaba7c91110d55d36098940eae97160c3c685809f8b11a47e25749809e0872ba3c167088a0752ba2c20504020f72636c44d18d95c3e1b5970eae8706ac09b95eeae83093c6534423840a080c211573f89821382b9ec06d04895cee0788536ae731f947f893f4a8d7059c22d946aae6f1a7434d9410a923059c22d948904525242b9ac8f310a6073ab99c49f29f95cc62fe972f8fce1f94399847caa9b1404aa6436f8ef60dbaa6fd4df08095cb60318028ae5705840b38b62ae530bcc13757279836302424d8c12adab37d4b6a8df8ae4b2c5c585849b161d5c8e19e83431a0d5c8628f956eae3f242c4a6571d8c42032c0e4571b9ad603b456b56cfad9e074ab8cc341023134ee2248d3aae2f1e0c2588588ae2b1a1410a571386ce193410a5711818a0722b87c4692c255c36057850c979f11242228bceae1701b407f5613885e584ab77c49b2dde55b2b84d63901b554e628095390a2d5c1e2588f98ae0b11242228d42ae071c7c488885eada71cccb695587ab0e22dab80c6130dee1432a3bc34928ed5bfeb7a8534adfb14e42db53ab8b064eac2c056d989325b62b7dc0e5065d562e07685012b160722b7cc27105955bde42388f2adeb202445f56f38b7a1db4b79553b818e54ec84456f3835642627ebc45f1fad5bbeb6196eeade3126cb77c5bd0c3a15ca6b3c7310e66359ab14c2712c515bb63d494eeadcf03b428096e6add70aa4a7d56e98d3a12d25a8c0ed16a15b9e99c81d4adcb1bfc28656df8682045aac7c5012b1d5b6e2d387e4ab7311c4adc53a18b9a4e82b6cc13115815b5e2e696392bc95b5624d8e00ada71e9c23b87ecada31e9c23b95d4ad9f427408b56cd8f4e1f92b64c8cf1095378622684451bc15b1627486e2ad8723bc47d4e058a0223a445a85930a5d37aeb618deb089a3812b61c43f08b238a2b60c6670cee1e1ab5ac7110d460b2ab59c04b29f1560e32f9582ad63199433a8786ad5f4efc1224f8d8cda19d43d592f28ce319d433884971f195aae03180fe94ef2d040408a76ad5301f4839556180a65582b52c7410fc95a6e4068904ad2f04cca7e5695a7ce0462b3fc3a52cdf013c111565786364c62112c04f0449583605480feabf3198433187d4abeb04a41be55f388da380aaf8c23f048201c49df55e58b9a4e843c68ac0abb313c49a184b8aba702dc14355af8dea0a12a76c4ef29d955e6094839306f5557e34f82228cdf198433787869d3703b42984ae39d36116422f8ae2aabb018c048554f8d460ad413d535b8d4201349ad55498f4e1faaa96c5012a5d546638e80ef2c29089634f8224a9f702b406e54f98d46088aa69d4d308b211846a454d39c0a11546bb549f820e40a2668c07d19a13f16138832e899b18dc2668fc4a7ef09c419544cb8996595a7f4c4551fd14fc66e2807f15d94ee64548404866359fc3a94239866208e419753b381da56329d8c69d2a914e760338094a7231a8c3c34eb181d6074a130c261080936d69a181a698db111421f8db4938f3ac44e38c6ca6f3003400780fea6ef140407681cf267354b429853319b121db471252f3892a15942db50d3a24a15c486952d58cc219a43715041a1a2410412790d2a52b4ac495c8571234d318e8d792cd0ae24b524e3c43f18c526e60318041012926de2ae861d119d26b64db89b9005102364d789ad0051022e0458001011927164e289c70051495e4ec89db005148f60b7808f034d48ae23792f2a3171e9c3d0837aa1af110421d8beaa18305e423a81e6a14f1874af24c638876110463149438402250a84ac2512739423e0d9960ca1131884a4f507f82c6574a81ec5bb29a508be223822ea0730a34b4a502f8c2e5572816c28b2bf140a60b395aea04b172ca8c48058c3655e2091c561024512462488804899712442654faf8c723eba1edc07107b5408e056907ea03f011410e501382f2553a108c1f7042124e601c8938a02316e430b955e958317345604ffd875e57d27f8c37128353f8e98a8557267d3f863d287a1283a4fd43f44fc58ac64dda2a0c613016615027e0c1b903c13ef628095169f6f28d43fa8a6a9f5f159424a85dd0f3616da7ccc5cd0c4650427adcf5b2112094c12c922c9f23124c33a86650ba6160ca08814f0f0d3e363ea86129f13005433282209eb74304941824b24ad24d683e8f5b126a48ac12a90949eeb081cb324f718836184a7b4d12b05913d9606390d69df71e9c77d4f5ba0fa429c91e824b24d13cae30b92952b693c3e2e885829e1717742b284950f3e3bee0b885b69deb50a4983945e9ddb4fc40e84ee5827e463276fc13f0c3e4f2a76ed18b070a460a769ca4f147e126c52c4d058e2e1b2c3a94ac18c46160a200c4712a610ffe20085f307fd258e2df896295772aec68280eb15812aee07880ed15753b3605886fb2d2d3b2e7c48fda9d8b003400b80dc897b013434e84bc9d731cbc395867a9d5b3cac80885711ff93a6e57b845115dd0426006800f02113a664fd89fd0cf53a5e0778c909d2702b4aec4de9840a080c215492b8ec619ea494c7010cf5180602e933884d307e449540a5814a1804134892900060d5c6f496bd1e8a3d0412687511ec137a63028603073e0e446f44e8fa7620d9a6f4c427060610aa300c269000624a41ab86050c060c2418084290b3b0e3c2164269814a3ebc1f28fc51f5e) (ReplayFast.packedGroup 6 0x22640de876e89cf2cc412280710b6d0fb68c491bd0076474435e8f4d1e96433c8a1824507da0fbc038838102fe1bfc27386e30cfa1a548a991ef23af0e3c8f8515386b2601a8a1c6bd1e9a3d2c1d983d50796139c8f791f5228647f434a96c4a2871a4408f83830ae21d5cbfe8899037a1dca1f6d18900761af47a68f4b048a0fb400c807102fe1bfc27386e323ea198c33e869506f647f48f7838926c5433e2d085b50f6e433c1eb97ff034e0fba87bc389123d433e3a891d0902b4c7410a437f861e0c441bf46b981de08a48a446019f6e2992238cd791aea1fd46ac42e385c6084a1e9d50909090dfe27d837f07a61edc1f4838f07460e7c1c083ef033e06640bf97ff0d724b5437197ef258e198c33e86930f561f5c238860100824eb4196835501b11806169860121d2471490c91912436475c14e891f0dce1accb814601a19e1804c0490f08c03433c16986010606205487b9363244247b48ac91cd23ba0a74c0050f7a30e25548ca4815a40a43dc8f091bf23a660048a74601a19e601c300810d2282455c8a791590a26257a300d0cf300e454c30091cd21e2450c40a51538c02433cc0488152286460c9b191bea2870a5c124914323b1205640a8213052e4eba300d0e9238a454c90d91d7052e1acc1248600b01343349b190e2b00f47d48fe91ef26c64622963c017001e0252921d1f1049247528d6d1ad233649441c39242a35b4b1c8d68385236d4b1e1c48383258d601600b800f01210dfe1e987b707de0f4c3db86b9033213ec37186630d321a543d5847107d20ec41bf98038032004404a58018d16085442a886f0dd22502bffc3d71dad13f60d284fd0131050608f8140affb1d5c1b257fb8d1e0e2401d8212aff3005c007824304e60882bfbc86b10f25fd6119800504d55fce0bc97b12fe318440f441d581e2059c0ea57ef8d2e1b8aa1cc5c9287153d630c94f4ad87429cb618530afdb018cb1a48f791ee429abf5c8e9020e06acaac55398c424e847cc8131093254e40e15363823e15c43ab814126c61dca4afc5710eae257abf4c3c906ed4ba626784fe873b0e7497457e78032007c0814127824e06fab64c5012d915f9659882450d7a13fabf1c6211ca5353eaf882410d7a353abf0c2230d3213fabefc0b1050d5f762e1861b248a2012bedd66b022d204e23981b92a624c142da8ecd03d1022e34184dd0116204c252533384ce4ccc11857d9aabe0b3410e575b898a5d6a4ffcfaf13fd5f5e02297d58d32088a13fc0b104fd5f4e2b4856302b55f4628e82cc9b6b174c0a68db4af9f1d741bc566f875e59babe6c19f01215f2e0889076af93518c9d057c7a8f604fc47f884703855f1603180932f13003c0815687ad0e5e22ad8c5412b6116162e98584acfb1bf414256438ba6189cb21941485ff08a417f51678f163c3c3c351438d12144c01c91670dce1c1c49d893d10b24c8c40c893901a203542b5809f22b608541c0813f2cfa450a8b3c6890a26459c40d893f0e115f0e1d394f8acdb0e7c10e528184ae5a628b3d28122ce00e4289809f01a143f602e82df046520568de88152391433eb3697c3219e00f487e57c3806a00e48ce5687af865a1c14b9134af870a7414c911caf134934bc49686902b472c8a391c521b60b9c04f829b0a262052be0d3bf2b215efe3cb83c6af7b1bf414057bb826e421abdcc50101de14ccbdbd49728f15ed60938152af67158c2b3878aa8d71e4ca3557b18f4e1fb2bd7c79b211617f43a487e4af5b11b43d382870dfa1f92a1dc5ed03ad165e0ea81d30b2a165c2f885f30a6e50ec3ee57ab82da07ac0f357a98f9e1f92bd3c7bb0d2a560c37157a5805a19fc28997a389ba1292bd0c41926015e7e035806f0b6e0674a7585d107d55a260d89098aba704e484346df836610fc0e946d98dbe1b64a0e55b79c4a1fcc738556391d2041caaa532f869256da2f0c84f0bc223bc2c6853498db1df42e8932e938f31b44e3537f8b8e5a2291ec7a32ac5429e2dd90a68dff176c91e43d98dfe574a071c3d9062a1064071937f050d49aea36926aad1b187cb46564f804a593a9eac5bf27a94bde0fd92f6aaa7554c3f5579d8a0e1c02bcdc75d0f1535a607680eb1ad15e6622284491a815cd607697350a655e5e2368dc0af2b1f3cab2487f90fe213abc9ce150fe6391abc8ce2b0fe639e2bc7d3c11c8555ee238957aaf1b1cccab2578b859a557c1635789853643e2558cab100fe339abc3c69b0f1533ae03f8ceaaf0b15a42b3837aae3f5c7c3b74dab81e236aabc1c6d50cf55e062e89414aeff020ca13577d91d2041c076950383aa074c2ca9502adbf03acb6f4dab8892075222ac4551b555dee2248d4caef31db469c55bd8aca56f2bbbc347022d5dd61a3834919495dce11d832a8a0b18dc28244b38966160abb8c0f116295dbe4628930aaab03b4aaa85950a6956a60d995a8aedb01fc08c576b8d9a138abb4c6192832245408388e92ab15d9e30c9418a85f19ec988942eaab3140407695588bc3213c08388ef122a1782ad4c0eb2b515d9638b832caec7116c0d594f6aec3506c9fa575f826215d29dec469277915de09c8576aebb004c01281528b1316042c485cf26593f867f087e69107220c490575b898e53f2bacccdf0fde3392babc29323c55d56018868b04255d4e027815aaea30a748fc4d3b888a))) (q (ReplayFast.packedGroup 6 0x461c464987b21be144cbd288c3268a59b4008839f2cce087c8f686630ae2363411ac38723c20dec1d983cb239e01643568253046936366c78d8d0c4e594a464d31f23ca1a24025954f043a47b41c08571270223244a787730eae0e448f04f49866646ec381828930de61b4025966d23c513b619991bb05120114381901f311a0dfe1cf987a86671c0c144988505321a2c149829d1e92477c86f988720e201041ab82d307da0dfc04a8099137201540348067033206942db91cf244a00ec1999883049a1ab4119983110c61eb442b821307020e0c1f483cd23c10cce3a3833286ff0104144837f01b10fb6032819301210dfe26b91df05120d5c1698f49310a005c05498050a9a452c0c98199034a0dfcc4196bb239e5abc9df83d7303e16da1bfc74709da0fb42db822706670dfc19956bb849a1ab402e96bab127005c06c588f8082623696380d8b1171eec1f8588785121c0cbab82990526622cc46922527b6621c1c497fb10aa223cc47838f23c23a2cc48c3f30869623e38193992ead3a2e08f8e8ab11b0a24381988d2ead622ec45988d874210dac45c25904960fb48f358898512599ac3dd87b21c9621e8f68293244162167a382931ec548969129186b107479c149921caeaf5d5c90758818d5a60c2c3fc5b10f8161f63e0879f30ef1e641bd4c0f8ae261dc6074b858a2615c45c2587781922c5a608d877018a0324608587ba41e0a548f158798fca1ccc1ab5877961a032c5475875b0e661dcc3d987530f161eec3d90df0516436ac3dc297051a46eac3cd0e5051a478ac3bd87323be438414891bd23e261d6144839f086d61ce14480deb0e315c401e8143823e1d5c1c38142b0df61bc14d829523bd61be8f4828d23f161b687090ed051e437aacbd47f0915540e185970a9ff323ac42595029a033fe4680407b8d22129cacb821080ef01ec03b5853b0a6429ab29c0532ca561ae8098611277561a60fa81f102da5482c33c4451139619630f8139087e421a08ac07f0229618ea8685b6a7a74f4c3715861887e2144aab585f898214d2c2ec6092ac9520e3cd9482acd759ac997585b8bba61663cd97030f81615e23793c4ad87130428096c2b0ab0ce42454575827215d2c29c8f530a323a4ab6584f8f3654c2b6bc6230b9a1e047cc9835280d15de30f8576ad1b51fc0c05611826e52a6a5481c2aaa75844aa952d5827216fcb464183818e188c2e69089108250940c1813125aa5b5c825559d818e5fac410959cb09b1fdc46184a8af031e04bc0584b88de5482c24c01701b5611e30f81390389611631080c711e1610e3cd9534a8c7518c2c05841820e564aa4dc345293560fe098945cb07b0cf4245583ba972072284eceb1213a5b7aac5c1ab018e562ac1cd7eb107960de14d90b69d6311247584829905222fac1ac6970f814e169c28840acdf1a8cb3757a38d065e8ac19c1b90f9e11cc21457f58d661bb417697f4b06308ccb5b86d0adcf11340b096e6af6f1404bdb85308b6711ec07e87ed0c1a18442a285b303d160be9a5819727410bfe19f82feb05b01b418b823eb05704e404188f6b05310e4aea95311881609e05580dab04b111421f8db09a77006c010810298b30814101842c83af1e4c0b384510b8e03b40d9964b03ad02ce0598102988743840859072988334ec6218c59087a3102621c43b0886310a99ac43f088a3312992d32501a5033e26e80ce9df718e477d416f82de4cd2bfbc9112fed34ee21f8d3aae1b5c343095823848a064c9df5821852a48baaf1cb1d2bc62c5a998d3311c55607e275806909a95de61008203065945a617691689a8f5de46b74d3d9a8e31142288d3cb03b1cc4ab257138f36604c393872d2e25606e36587c08bbf058c83f8137106620d4480883f0bda177c0e357bd88da5ef491887e4abf71224904502db03657ec8169288b03748e4926828f246560663a39702a92b187ca4a58178a860412c0ac5dd0f3605b431d81eb289e17e42fe85ff0b6e559499f81e0b0271d14b8142a583ba0a92c08c1a3032216dac07c2b3203d254eaf883d512a56036345829d2d311c861708720b01705b40f58fc0b01313042e5882d101650e2c03c04302b560061149272abff1304aff543b8c6623b4479880d10a650ea84bc1eb0bae05e431a87a708f2404cbd581b70c1616dc29d9096afff01cc1215713a8021f029e6c44309164f340ea5703a7a21f2cab255a191420efa984c137261154262ea879b0f814eb642894f6a6e31c3c33d5355a6865d2a96ac6232686579290dc13b11ed48660bc91fd83ea078a8f7c48f2b4125069b889409d1f1e6c3f54b058fea1fcc69895651a65192e32586571d1e0852558c3170d7a4d3a494c5650ace181c30489288eeb1a343ba4a7794ee2ac4041807d160929de53b8b7ea3b313bc25a47758ae24e049aa8774a39b15c49c093550ee1454e1d98360a287168c1ea84e6a19f0e0c1c391cc9e9b21cc42c88932e2522561f0843687db1d441f646ff85660e7c10f43eda19e46248e883ed112a3d3435e86990dc6091437f83ee9e9b1a6435e88950dc63d347a583d509d1225635e8f4d1e961eb43dd87bf23fa139c1d983cb07c247bc9a08387023e1d5c8fa97fd0d1a15c444a43eda3a21af47a68f4b2312433c8de83ed0f5a1eec3df91fd0d1e0e2427383b3079647bc08f87572ffa) (q (ReplayFast.packedGroup 6 0x511aa24d26522da0bac94454478f82599c49a51c58baa41c60c9816f0aae5642218cabb07c62d2455d8d2707c210c2696c5b71a434cfc0f44431994a341c68c833d08da10c43eb8d2090ff349c3eb8abb194a21fc1f083e308da10c468c8b492e46341c690cd15087a122c45b81071fd241c41ab92ae90ff2aec43f85dd1692329443f8abb0ba217646904d2989364f7a690cd2f1a1e348469686172efd21fe55d8d27160a21fc6834b058c723e9cc2e95f090ff2aec693879b194a471421c8b052f5211cc68c8717067a1cc46878c3d1a5208a4078887f03a92c168e28abb1a4e1e6c6528d19067a34bc6878229160a1f8ca248431288d51264f689ef2e252c1668c8d0f13da27bc55d8d27160a61643e5876528920f943c08b491a5a4f645e554499a2a343c2188d0906f2536aa23d87924c947166938abb22d334643cd87e70f96613c74789ef13da4f449fa87c10efe591421891c51a11406e1918fa69a67014425b4d279a3245a455d901b194a34cc5e58d210aaa349c31094471692020c2e4982b1a5a153c5638d292eea031cb3493df104a1264a1294c31581511e65283e31a1e111c563977527f302049f5d669270320a4245522582c650e28e5c1372c1d45c603e94a8a2df060441c8827023545a62ab901aa2c7171483f514d8b8a425e0b1948a9a57511c1df4d25a79e555a55dcabb2395347e4568cbd914a0efa562d4a7036222bc422949495772f2c65e934b157632941f7944f0aaa155c2a786151a52425c6958d1f1a4a2b142dd94d6a12f34846968d27158e171ca6b4cbd9796346465e8abb07de34640f58555187a06ac6878ac71a4e4bd482cc621018e5742698c07d299d2d1eac3848a957f186ca554abb9a3232f469887a72da25ef46528d07067a2afc1e78479187a2d1c1ab854f020a2aec8b1916922e12d1e698846d157e11e461e8ca52da2341c19e87a70fc61cc469480f130f204145a383df086245b25a3c1ed22992afe6528d312da2341c19e95490e622afc61e8449020a0d5c55d916e957f1e9c3f385570c2255243988ca52da2341c19e97bd08da05e40f48357212e5f14b5683f107ba41641c88b4724ce10f455f4d319a6234ca90dc61f2ba534c63f88d30a4071884ac551ef88764fe28f6c07f243547963cb8167088a1f1c1ad944aa3c357ec8f8459d8f9e06e4409859d306547369d29409298d472e65e8d18a38b343c68a844327f1406e80d8d18a1df06acaf750e783da4d2a86fc62f301143762e3964aa13f0d049d650719a6611e461e4f4989164facada4f39a92a20f441f88a1115222e41df83ff05aa122a65ecd2f0fea34c265cc58f289125461a0890b81de232626097b690d301fca1c834101de5a52401d6f509151e364198835284a22844b0883f11765efca40962109151b3e0d595fe8ca70d042f3c71d2f710da62e484c10bbd09be175805d213e03cc40f8868801307ec13788731126249c00483688a67147ca764333839a03ca11ac6972a9502260448235052a0ccc144853323824c7c90545338a664d9498f90e88a67436c8e285118a3e037a265c4b70f1a4e84ba585590b3e1d242a244a78b6e0f5cb5742698d561b4c497934505da09a20a0c6ad04a61b4cb5b909e811308d414a828f06660a240a08089094e0e7ca15935121d5129e8de8751238d0dfe34493628113050411a829506660a2404484d709ba0dfc1cf9351043a0114821437fa1b6623c837435f8ba65042044c141046a0a541478333011246f49b290e0811305040449365046a0504044813305a61a2414a86e905120e7cc44821d301e43c40279043219a452c4619345121a09a486e8309061a439c4ab90ee84c7094c1bf4089846a0a54199828921b6022406f4237879e3e9a044c333046a0a5486d808923721a24287813305a60c2418691c3239608dc2528033007a41bc8c181992b8108de374811d823a230a099c28906ad04764868956811308d414a86e9051e07ec19986ad06be0474837825302660dfc84f826305da022208ec35f0d5a0ccc11a829521b61b2c0a086890dd20a24020835705a6048c8a380df01b2143cc02811d0332460a08ec05d0146089c24781fb23de12943aa88c3268a1fdc84f8237023a047c90183b3071e0dea1afc333046a0a5486d8289005600cc01e906f230603640cc980482671a24b5c4123808255f2044c689091e0164329892f126224cc9a2890b0fee23144088f390abe5e8c2538089010e058c1af87950a2216fc09981171042209c47481230a66179c26585988ca71a24369437f8d5a137434496b904d105063818333238261ec0258235051e47c43448289043a16bcaa78381241a484c1bf918d007a0e448ff87570282135c3d791cc82831ebc3ab803d0ae21a24329877109ba254483b8803028205fc04c4653807a1a248a591cd1196194c49986ce86ff0a2402588c8846b478c7a491e506fe0ccc8dd8289073e62248f6839f0d12135c10e9351043e0034008804f008a437c32f86630d32461c838851323ce15c48a588c3268a223c11a91ed1972094c8e7824507660f2c79791e0997332e42558cbca29700f49c04f49866646ec276c289263d0dfe19991bb0e060a2427691e7285616bc1bf44ed866646ec14484ed1b1b013c464c3a5043913b62769071066646ec144931f23ca13740198f490e06) (ReplayFast.packedGroup 6 0x1c6404989a301ce1a2403b8e7c9ffb15540d887031ff2291c4bc85010c4254ea7fcc7f114dd3ebe3f8897e92bf00f41c1895e9d7b062c3004a5995823ff47cc4a1588f25fca4ffc0e701d21274b9949d188f24eec0bc97f0939f0c9408149cd934e01fc51e49cbaf1228524e2c493026204e4bed8a589367599421848cf8c32140431781b301da3fe4bb4858b119d25beab395928ce300540138023003a495a0c5ca351366269c0c589c50c6a3c2c50c418b94a219c40c589c512de26de2aa8a4892df0ecc0d983f325da26dc3e1896f0f365cba4dbc5570a0206cc317884b109e26dc51e88ef1382563c3108b1709262b0409893cb12d927167d78a64936b0d2424546719f5e26cc528867114ca27044da81eb12de25f40d88015004626845248625289d26ae41f940e934318bc28785010c42422406380db107a3af445a4985818e43a24b7c7c714dd19c64d085550aae2af44c0896b133226544ce81b12112126c0dfc84311c661120c5ca511f5e27444d98985004e005400e80230c6a3c2c4e287ad07e6124c2b285550aae27344e5896f037e26ac31080c70362072442088431136238cc22849b139e2b047cc934b0c4604c40a78765031619c497789fe9f5f4c244ed9309295a10fc0d987f31f5e61745374faf9dda057c0b38faf07c6286ac2ecfaf02be12542b285dd1df61e6c21f83f309265cbc52b85fd1e1e2704098914ca95b26cc4d353098fe629bc4d989a7136b05b47d749b394a261b44d98a6530da26d44e0815f0fe64c24a63883f122e56d2984c63b14de1e6c97985d114ad26d64e0985d14a261b44d98a6530da17143f9861b14de4c244da8a56948320fcb8e49b58f361344249866d003a174450189fd2f121e0450c824728221f044f485fd0d960cf411494ad2ac926ce0bf8abd0baa5e242aa8557011a26cc51b91cd141126ce4da8163136526d6508897112ba282a4d9c1b1002a009c011801d187a2c5c52089ada1125024a1c408d802a009c011801d011a26b44b689b51366058c2df943900fe126c41c986fa62e5cfa4bac55512e961b60bf89db30da2af44e0986514ad61b6a018107122a10fc0b08a650b8a5d9c52489c130ca186c8a68a572f7604c4bc08a02b0bb30f44e04abd892600540138ac1157a3e62c1cc1ab28165232c07c79f2f455f6e2e887810b0d5f061a0848aab7b18ec0dc95bc9f23188c7c857bd818a4392bd1c6350baa4bcababd75723815e263cf863b02f24bcaba3c6090c0616dab9ac5f70bf257b298ec6e70d161c1498e96a0ae471bd4b514725afb65062391c7230ca21c92b8fcca11cae480c73357138106533a77ac61b1de93c9679297911ce93c967928e2e9a2b0acc68a53758e224dd2b7ac819103e034400080f2ade31a0426e914aadcf077418d96aaad9f1ba481c56bb8a0222d441e9088a0870434821563baf861f025ecc0a92c7658d25e9cbd317aa126c5ec56b982b60034bc4560780c64b1c08154a18982126c280973f294214c2655c4c12c0e5cfa4aec1b10b92126c063813912b90eae1d594f8969b2d3459b807f19552d3603e808116995ade841824f244d5a56477956caaaf592caab566da67a4d0c04856538aee15d4346971eac8b11e40bc91fd0c225b4ab10c49930894bc60b192f0ac13053cbc055ff8f024e82915c16d24554f8630f85c927c215d2ae9d64b101a17b4acd5377827652323ecc621035618c428093772b365cd42c9884b0fb2233aa2ec1ab30725172a16c5c92859574626096e6ab8f113490d55b38892486aac3c4792a91551e06394a8a9b7240447a96f0a9af03b426081612a8e50e297fd2ff2871530e0b395c6a9171e4ca459746a957188406381ab2ba24bb2a45c1672c9521a60b18868a913006c01081012ef1512e0ee810487b70f6ca23d3592f814716009975d2bc901469d08f9900a21554a765169827e40ba8a6c1ab100a4f1c0e84425884a10b2697c16f01290e763ae839c9a4f17f43804d158756599a687c16312b5343605492e49a174c741084d098c3606acab394889a0f58244764c3da70a531a5e5c7a106f12d2601997a2958f031cb674abd8f02054a55dc01d004e05f497949ef80fe13040778119292e14d24f6d5972871075622d81d4839f073c48a8591283121fe3cd8e8f2b661f9a218cca51576349c3cd8431080221fc4f696d109a25cbc3e1879b2baa10e426896d11a5e343c61e81b32aae212c42688ab284a27bc5a483e527ba34224f7d14d158d27b655d8d270f3610c42008d1490ff27b455d8d27086221fcb68879b08020cd468c98291a1e34545e58c3d03624eb24f6cabb1a4e1e6c2188401086a21fcb6889ed07ca17543cd84010c723294399972f0bfa18243e5908b30220de40cf8197092a2cc4a2397030f7607fc8d689ea93db2aec693843110fe5b443cd840103da5cc4845487f9576349c3cd84d108632aec693879b10fe10c48b483e513da54d45e58435157927b64f689ef23892af63cd9535194a341c68c833d0baa2c142aa835724ca08a46858d0d087a06c424588b9157a20fc84451c58baa1e6ca4e85fd2aca5cbc396872728021f0436d9738a2d32aec693887f0862341c2ea916907ce0d5c2ea8b050f3632948e2908b03d6067c23e94470e8a5ea28e2c3e706ae32942ea8b050f3618e42fc85fd2aca1cb439891c50e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc1c783a11f723c8cc488e04a4af159c2b286932b4948f62b1803f006e3f0c25e8ec8a46f135c26e97211f8547ae02b810f010d476e1658430a39f0124be9415582aa3d1a8a5c0410aca15a4054972c82ab158c2b4819502a9445e18d944aa1ff4ad488e8295251143ce879829705360a3491b50f3a1e643fc1459116a1e70a3c14c90f2a2870a5c14d8f8aa1d34cb4b37941081ff1a6cbd9401d803a008c07f4f258f5a3c947fc87ef1c4d0a960ee82a50a9e07c2869c5bb2885431609890a69ffb3fe4715453f8c6e169429f86129ff33c943f987f11ce53f5e6d387f11b513ebe70a849b1c493e469c097189ee31fc4611448388fa5b3424149b7842226dc96b441d883a3dc23d1c7a327053e36869911e9ecb06e4acf4f0bae3603acbb844b5896a5604c1a49cf815214f403689ce9dc30654c24951e9db70ae42884775807a1dd2769c5b5228534f66208d3c811700cc04549df807e277a75ec0b12dcd3a2e346987089ef172427b46198c32566203dc03f00f515d62df85749cfb0a5c9404a27852a289a50fc691143d26c614789b0846f0c8c11b4e05870e3a2a2bbc5bf0aed32e6346914a98db0c74bd04bc18c365f8a563c0452f8529b615a85ae94af0b0c5e040b7816e5b92528c62718d90cee1a0833b1a31293e18b934f0cd25a8a524c08d24d5290e3e7973884735de411c4a3f891e573a51bc5cb2bdd28b63178e0494531874a884a278dd24bda511c7a9277928862268fd6943f00fc2544487890e091c038935892df186c4b74a1bacd6252a50ac1311423059c8a64a0b8fa248f2504d687140f0b4421849f780824ed24f9c48926d9231e34185131272231c38449df8d22588c10849cd864a5ab24dbc68b25cd26c616c80a31e0d0e661cc8413025a4c824d7c2990536436a259c627096526a614b843093430a64218499d843e0874330800f0509266634596a0932b149c2ac498f863e5b2a4bfc97f23b60b6c8e7497f85c20b548f5473ba3aa47c417092108b6711ec39d80fd2aa5071639d816d08f603f42d981e90b62542a09ec35b08a206cc0b397bb21de178c65c40938c3e030409e81c4811b02343d68fb7012525d6078844903a5024e0468093138206ac4bf8a65134e05844ba8a571303187c09c940b286d25d63d6849312e925fe5328a51011a024c4e08a6d0bae06ac2b28495146a3fe44be95b91df61554076970513fa29244b9c341158d25b62de855d0c5e1304a6d4093812629944b6808d0f5a124c4b989758b9a2b047cc83a90ce125ce52885550aae269c4be89c114ae292451e89cd0982126c9f049718b6a54d24b6c9db0c7602343d6816d14da25b44b885d7299a3e324b8c96d012602344d08a2c92db276c536809308e64f14532496b8f26058c48043afa8220ebc2c146cfad0e3292338c493002a009c0a996b10b0d062ec34962c812702343d68fb6811b02343388a351cfa18d4535818b14a2024cc078f0b02be1b3c4b5898f1452155cb688a1f13ee277c26085c901e2020ca60496b8d9e29ac73e809314a218d4785846d1352155c51f94d712fd1b3e5358e7d0126294431a8f0b0aae15544be89a71492574451e409394d639f4046818b14a2024c5038557141225ac50d879b30525ea4adc97a30e2e27cc0af86cf135d25ae2aa8a0b0aae28244b8844d01da563c4798853135e073e0d581d2812739f452889c125ea213c477897d0aae1554524958f147902360e78a6514d6062c5288015004e1754bc48a1503d62af40aa896b012625b42ea97890316294400a8023003a15542ab80db011a25ccc2194dd144626c408189f7027203bc86249738926293c76989b71ec925b64d49843131d024e2ea978903d625ac55e8093130226742aa85570c3e26644ca80c7093616ec4e693de81272af42ea97890126155475e40938baa5e244b58015004e2af40aa84930046024c50885550aae04e406d8a0b2c022822049c5d52f1225ac0b18797157a18bc00a8023003a15542ab80db012625b45219421146d25b60b187970c5e15742df9437106624042608a3c92d72af44b88b1712d625b44ba81630aae4f544b94a15942a29aa4d8c9b1018e288250ac18b144e1754bc48a51142a28644d385550aae422c0b1934b149228f476d93d514ad3b6e312862313023af62ab808c9cfb29940e7ca6b031625f473e8ebd0e2e29440e789da9d7b289cbca89c49cfb29ac4e2984314db062c5134a6786825ee250ac16d0046007450a4a478bb213fa0e7c1cf1381285691581031f8128160fa93e493af189c78744018f3610024e2ca350fe629ba4dbc137138a28124d1c71730bd073e30d81ab01da1784ab181ce891b186ca33418b8316123451a87f50aae29924d0c7f114cd25e62ed8efa8317062c2468fb70aae2972246ca350316294475e8a3d138229ac24684c10926171c4db85010c4225e456086230b9a3e44098949d281e20f442088e9284a55b4298871701ca28544d0896b2bce25c24d0c621036225a44d34979836225f4844884311c6295c24d9844891b15547fe848d149215547d786210362124c844884311c61fc4c228ed3158204c44b48f91135125a603f94ce891b005401180db036213043178493091a00744b48a4712f229b42808621018e4224ac587c7107a275c4d088e9116a38140f585310abe15847708edb0e36) (ReplayFast.packedGroup 6 0x1aa412893f5014211fc2408327039a3c04086826e84cf043402e80f280c30a34050806104da0dfc1cf83a71e523e7480782d51c0a4d84133437f9ede3df478f82d50746099c7c9836390e6224c702426d851a02841c08207006e09b408f836280c3018414680a107020d8c01a811f04da0dfc7be88730746224c7028f9286ff099caee82d31dde5ab401d8f8e84db192c7a6826c86c70a3405083811e523c7c1d180371e7a1a3c10a885510de0d8c01d8f3a80c301841b0c39f1e51018614680a103f600d408f8061112e1ffc43a826d04ce196416982d71002015411f839f079e3fda030c11f006a0d6414680a104be07ec05d83811c0a0d9c1b0865b0cae1e5413688730ff601541bf80e504be0ecc02a8fa302d20804146860b0c1215942b485a716ca08fc19087ed085a0184ab484c300f2166466a8af7069237ba261c11109862ab22ccc22f158e4082261c11104b62a6c571901480f30e7c74f406180aa089c2ad85630b36014c10b80452fca32946898d171a2218c403c85bb098601842cc437f8402182c30385650ad202e4014821708610b06160843086c721bc447826d04ce577432b82d506c60d9c1d9811f1dd2072c7904213817617e424c86070a4e158c7578d231d09022e146843080770b6c358402f80763dcc7dd808b005e0e7cbeb402f80763dcc04580451f7600bc7da86070ace158c2b485f91f8e1bfc7e182131d922b1c7e98edb073e3c8caaf85711f96149c2898ced1b2a09441c38f951f720f2c1bd4225808a5f32045cfbb005e3ed401d8f730ac63a54499817f13423f1c112825b04260b047648fcb0222022c1bf8fc28117144c04549a180763dcc7dd839f1d2a00bc7da86070ac617e434c8f252faa3f4c9a8942b268259fc0068ec905823f0c2938f231f96144c2b88ced1b2a093c1c38f951f720f2c5b2493380763dcc7dd839f1d2a00bc7da86070ac617e449986991e4a5f547e9935128564d04b3f802b1d920a241608fc30a4e3c8c0888fcb0a2615c45c293671b2a233409b881b01a924ce01d8f731f763a540178fb51f8e096c1098ec9044a0a241608fcb0cfe1bfc7e184dd2f4a144c465893d1266192436946ff80763dcc2b1837faac2154c99542259f8e084c01d8f731f760e7c74a85a50b3652147e184ff09ba1bfc07f82251fa60dfc79146ff9f863b240178fb50c0e17e47e585270536346a1bfce9500763dcc7dd839f290a3f0c26e802f1f6a096c2b1857119cd084e01d8f7326ca3eea0aac5630ad25d4a0a2c4d7265500be01d8f73028a00ec7b993491fa600bc01d8d8d1ee500be01d8f73005e3f1c34c86ff1f7500be791803b1ee64c7c7e1857102aa3a5401785a50b361b2c26e84ff042605fc4d08ec90096295c10e8fcb07020e441bf8fb89343158c68e86070bf202ec4d08e310e9e149a4d0c0cb180d084e2d2859b02aa1b2c27f8e950ac629da0aac03b1ee6055480f839f1f75055601d8f73028b0acc7dd403b80760554791403b9e8e3efc01d8ef11f8e1a144e7819f028a026426b82131f2a09343569633246d084e4e7819f0132084c30585a906aa155c77c81f3079e07a20a2c9cf033e3efc77b81451fa600ec7788fc70426081c7da89a104ae010491b8855268a3f3c7f28f949f9f1ab487e4fbf828a3f4c01d8ef11f8e273c10982071e8e067c7df8fb504ae48dc42f890f134201048a595370402135c4178f949f7f273c0cf821300c63bc47e38289300a0264a7384d71d923efc189830b1f9e3e54126969c9f7f153408149a1858e03fc165414584260a2401d8ef11f8e1a141c4821510be243c0a28fc313423e547788fc70d5a09349cf49a1939e011c03389a1012120be342824d24d50516109828900763bc47e386850712085442e88cb10b620bc4e7857126ce32e426b850f0ac62c5c04c92c702fe051406396191d913c961d191ce82ab273c02181549de3273c27d89a10131273e4e78fb50ea23f1c4e78fb51de21d247e74ef19d2a00c43428259246e217c48786ab24ad273e74a8335139e3c947e387451d2a0cd44e78f251f8e3f3c976810f1de23bda4e7ce950062095491b885d10220cd4109820723d63bdc4e782cb1f7e1d0477849cf9d2a0954018923710ba20448f58ef7139e3f1c3a28ef19f8e3a547788fce939f0954018923710ba20448f58ef710be243c34289cea4d71ab43694fbf84260a241038ec905961d04b4e8fce9e4b084c1038f2524d60b2a4e7c6d30d5a1aac7ca89cf1f9d3bc60188255246e215c4438855268a084c144928113e63e547788fbea5db00c412a923710ae221c42a934504260a249408f950d7a0d3c16982e7269e3bda940c2e12e8149ae2b184d709ba3f0c28e96e8a4af159c2b186d30da24e7c26e87ad1fa63f0c3508784a46f084c14492e7041a1a3c34283811fa6473c7e34ffd8d6e495a792c563246d348e2b885131a453b6e2b185690742601a4afcf251ff9084e1098fbb086249ac3a78fcb053a3b2406f84371db6143c1c783a11f863ee44af8f2281ff0e8c07f526b9fa64f6c7dd523d88de10b28e7c5670ac64ff24d0c19f1e8d084e7da8fbb04263f4c1d180ff13423f2a109cfb508620a5c14c8ec91f96084c12b824904aa3f1c7ca8e9504021af476b8eff2296495c1e7832e8427084c1c08389239e3c8a109d23d0d1e3eec1098855111e)) (q (ReplayFast.packedGroup 6 0x215442e8857103a223c40c8811110e3814068850f0a263e9425b800f008e0a1c74882d3063a095402b936f1f4210fc07944b78ac653b425b8fa909ae13c412b91eb1d2105163618319028a4c021fdc2031f3a0b44361831907f60ec41e58240810f0154003802f010e130c4d48f6e89871b0c18c95c9028b005c121408780aa07ec003802f040602ec30385630bf2021c124824f04a23df47c38e8d07463ff4b478f93228605147c540878df6080c04384c313523df2261c0bb0c0e159c2b285630bf20e8c4d48f931f0e1adc7fe867b22863e2c34b81458a4e348c7c2408787021ab4043838f074605147778efd1e320a5c106811f10aa223c68c8e052ffa0fcc21d9231063a3c120a2c0610d5a43f44318857112239f47bd8f93023e38142cc83f31f020c7491840879efa3c0414b820d271a43f202ac007005e1bec10184c307220e9c1cf864b063a08dc7f3900f1e523ffc7ce81fd023e00d412886ad00aa3c0404f82df00ba43f443189dd0ff1015601a82030df6130c7ff85650ac615a40588ecd131e085c1f980291c0a0154031889700f2232c40881112de2021c0a28ffa8c970e7c1d38391000e00bc10186fb09860e043058609084e263c3268fe7201e3ca47ff8ff71e02192c7ce464d8df6080c2b385650d860c6433d82192461192e08f8599876a09447e793292ff9130e2b385650d6e0ff634c867a87770a9c218437f821a4252136cf370a263cc2132c2971ef9083eb8a82150d1e40ca0fdc037006a3c7a030c6850d023e4a003c00703f60a3412f833501761d0403041fb84be0a341cf833501761d048ed400783f6001c14680a1070200d41078391072a0e3c8058f7d201e00ec3478f3484630e6c1cb900e841f0a340508ff31fce00ec439885901eb0e041cf83a31ef603d47fa41fb800e0a3405083811e4e3cec01d8391072a21cc78f8f3d10b2083a07ac68f0429022e1e783211f2d01861668430800f0a34050838100c20fd4003803701163ca479683a31e7a1a3c10a885510de00ec79d82371e42092416a88611dd20c9c659408b800e00dc14680a103f60e0408f808b007621cc43b88591126083410a825704921934327868f06ca20041d9805504620e8c07a42319f3a2d947ff40f5a0662d947d9408b823e001c03083f507e60a341c086090b4e0994045900b203a3ec41d18249207e5a9c43088551e2a223cbfe83b31ece07741dd408b87ea0fcc136838101ea081c12f8335017608c4163808a84630a341c096a710aa21bc9a283a306fe3ecc8108f6b1e320b5481c81dd064e194423e83b304610dfe01b828d01420e04b53885f121e2154447886f023e07ecbfe83b306fe0b54b6790390cb219443fb805907fa3c147ac90191d4a067c9cf90151ffa004caae43fd99660c9c7888e8107fa4e7c78643fd8ac65a3c7fe8f090ae227921bfcfa11de60dfc7a140f5823e00dc146825704923ea47ce8fa11de63c941938fb30d1e085442a888f2ffa0ecc07a426d806e0a341c0826d04ae09247d48f9d1e4a3ecc347821510aa21bc4d8873f1f5909b608682d9051a0e042614265823e001c01b806107ea0a34050838104020ff480e8ff707464084347821510aa215c437888f110e5ff41d9826d05b226c413590191ffa099480a43fd800e018411b83fc89874ebcb5343fd823e00dc1f9828d014207ec1c0900b079e0e8c81f868f042a215442b886f110e3d9c1fe8f1505b209ac32c87f700aa2d94818826584ae04341468265069d0ff619093a287f7159c2b295a686670774a26426d9e0a072c80e40f5a7463d0a02dc6b30461001e14680a101ea016c13686ed007621cc43b80a104be07ec19a80bb0702158c1cf83a71e52403c01a811f000e3fecab097d1263d001e3ab8893091e1a3440089270d52001a136c06107ea0e7c7fb82372015016e07a806107ea0fec1fe83f3051a028405d83811efa3c7c7c083a3079e3e4c3ab805b08fe09b416d82d91f1e072c777426d9dc63e1c3eb820104be0cd42b3856503823e3c361843126ea0b2a0e0c6ed00761aac43c80f792221c7a02dcf81079e047c01a8e7b044e0a34050855b05a60c8c1908f8f1dde1bb401d810d10e621dc43c88931032207c4888365019a07041338481039a03cc07b805500b614ac5b289031f0e229c35597bf0e3d099e30496da81eb01841fa83f3051a028430485a704da3dbc7be8f1f1f020b541d1811f1f260ccc07a8f8f007621dc40f8f3f04ce0eee3f2848081eb1d5c08f803505aa0fd47c08e7b07f60ff41f9828d01420e042ad84c310e621dc4498819103e0d941dd8f3f04ce11f41938eef021a017407a80cd01a203cc0e096c92b25099e0e681dd04ce3bba261c2d5051a028478390391f16196432884c31262166439f8f868b3309449cf44c3806a02840fd87f900ba3cfc777837f864e4e8a199c2d5051a02841c083b32ffa1ffc43388751e0e00ec81c8f8b1f1e194439f823104df09447c3426d80c20fd41f9828d01420e041cf83a71e523e74807811f05aa09b41d997fd0ffe219c43a8f07007640e4802900b0ca21cfc11882511ffd09b61cf8f9d05aa3fdc14680a104be0cd41368717007621cc43b87fd103e4a0403c8f55008a067caae832d1e0211f4086805d066509b67fb81ff04be0cd405d85670aca402c0458219059a1bbc7fe867b1ffe) (q (ReplayFast.packedGroup 6 0x1d2c30383610a4e01842b18005200a3ca47fd8513177a33b409c8f55033e2cf2016c563177e126c27d8bba800b1d2c1b0806100aa401474f8f2920163fec14d8111005a1a2428980cd127624f4991880f103224e406880d5000a04e40424061800e00bc03c811f028a01820dec2af0861018608f80610e9609ba08fc07900c2093c12480550ac6047c78f826f1f1e3a347c5968f1f0a1a2428980cd12764c8c9b38f9307463df208fc06104a207e402a839f1e5240148058fff07220e9c37386b306c23f9c8078ffb0eae1a1c2b8848f1212232c49c4079853601e48a1839f200901e61a2828900c2093c124856300f23c7c1378e8d04ca0e8c7c9968f0ac63e142b88b1680f359c403c406180c2047c1cf8f9c828b0aac218411f80c23c8401a80551f620e042b18f6f052e095c12a8fa91d225a3c7d28691042a217c49f80cd0e963eb2066c6e70a261c1a030c055000e00bc0a281fd0426018435e80872286033412a811f037a3b5a107c381204e0e3c1d186911fde3f5481d41bd87be13ec04c411f87023acc757868b123e03d63738e86819b1af40439143156200d41c085631f1e3bbc08682e7019a24f442e888b112e3e2c3738351037a3e14b47838f074603d47c9811f1c0a5ff41f9843b07660a9c18a8948837b06f43448706810f080c2b38565010d0336086809f006a080c2b385651032232c0668f85037a4d9c0688f9322861a6c37a867a837b144c3a58f8a819b2064086809f0406159c2b285630d2e19ec37a914301a2143c8ec4061842607f40a28055000e00bc1c0826d019a0a2414b9143149e3e1c1c783a31ef63e4c030811f0eae083cbfe88971132232c0de82e51f0a1a7413e420f8eae169430385451dde39ec7c780670c1618242d385a907663be412283150cbe1fb47c081e9041e381444b8899119606f413e8f8505cb32e42b886cd0ee109f62b1804709e212ea107c3b70772156c2b1845107ee0fe42298c97192615b42b7852b0a5a5a6a066c1fd04da019c1098145006a001c01782030c16159c2b285a9019a3bfc1228317062a0ecc0f4820f0cf619f413e83df03da3cfa13ec38104ae085442a838f0746223c7f58f2f2065083e0fe826d019a3bfc1098007005e09f413a8434819b07f41368213028a00d402a8007005e18242d384c3041e3e3c066823b079e1fb47c082e5178e2f7c5e8842f07f711046a640cd8c1618242d385a9305a3be477782d3062a043406687ed1f0207a440c83fb111609c44e38350841f00d41c08257071e0e8c7f5820f2066047c42a885d111e2064bfe80cd076660b478644c383fa09b41098145006a0154003802f0702182c30485a70b52130c12b8f5f071e0e8c0cf8feb041e40cc08f875710aa216c347888f129e3814bfe83f3076660b477c83ef062a1eb43f6901503d21dc44e3845302722df2261c66904da3cfc0cf859904760f3c26180b1149e10bc14344c38c1616a42614599833e182c2d4982d1df20c54261c1e903d9084e0fe82130d7a12de7be82571ffd09b6136825704aa3aaa136ce8d04b63e1a109c1fd04260914033826d1ef90fee5e48bcd08be2e82153cf8104aa3a92109c1fd28b60f84109426d84aa3a7a109c5670ac63df412b90551ffd07f60a28007005e080c05d86070ac617e4136833303fa3bfc1fd82732ff24c7c3518527073e40148078ffb0536348a0fec007005e09b419983a703fa3a7c7578eb5054e0a6c98f82131d5107f61d38007005e09b4199814504b60e7c01a9005201e3ffc1c88ab106c23f9c7808ffb03fa047c04f8057091e15c43fb88c312710fee2b28569008a1d0a1b0c56309de4caa199c2030ace159437a869f0cf509b635e826d04b60e7c7ff426d80f2197c003802f008a088415382ab200a001c017865f008a08842b285690406019c01480b1054e3c04003802f0cbe011411082a70d7a3ffc003802f0cbe011411085650ad2080c033802904ee09cc4a482a705121aa40a280550cfe0ecc01a83810ac60e441d383df20163f9c80786e705ce07f408f87572ffa225c44c8819125a03344fa898b296a27e20a2c381000e00bc1b082030ace15942b181fb1e3e0a5c12b82551e663a1455886bd2d1e3ba4798809f021a1a4410a885d1032034413680878dea523a02ac007005e01540438f1f028a092412a8f211d0a1b0c18c8efe828b001c017805503f6021c78f829706663ba4101833501760e042b38565041a215c44384b71e421b0c2618145085e4dd41684333810e001c0178ecd131e10bc794408780aa001c01780871d9a263c18f842f139a0fec2448ff706663d521fdc203066a3b3405d898f085e0b447fe8f9d04de3d54766898f085e0c7c1fd8ff705ba32a21fdc31f066509be124826e876b09447e7408780aa07ec003802f0ac6021c14483fb03f20ed47778f7d071e3dec04f810d00ba0abc08f8f8b0b32093c1288e8d1f0e5a3c7c2848f0a26205a2ccc2df021a027c99b805d03f24d143fb865521f90ed614483810492083442a885b10be215c447894f127e221c25b8f01055e10bc1c783a31e223bf478c868b023e1d5cbfe83b51e0a0c74980800f0ee61c243b785710a1e1ebc78494ed1e1912de08682df069d0fee043828900aa07ec003802f066a02ec1fd82af085e1bec1c783a3028a3dbc7d98f9b1de63eb404f810d21ee) (ReplayFast.packedGroup 6 0x443e787cb2bea469c850926504a607f4bea92b286274c0c00886110b66023413f847902f207a407c87a72e8a0a9c3e784330f9607ac1f885d52e8e552499f8551131e1ce418980db2d165e2cbec968708610d4e23c861102f207a46ba81eb06a64c0c2a797e686a71e9c304863907710abe157827f08f218440bc81e90f4e0a9c10787cf08661f2c3e686090c720b4c21e97df1c0607ac5b7813706a60ee61b083dc86a757d48d282e90796467a157c27f08f218440bc81e90f4e5d14153820f0f9e10cc3e587cd0bfa0ccc157835307724c0cafa8027235e04dc09f8b971726173498a85830b025f9c269962e8773083c153827f06660abc1a9847902f21e9c304863907ba07d41b0c9530baa0fc21a9c47902f21e9c304863903d62c6c1a0835307ba068c4a943538f9e380c3e1835925fa22ac45c848a866709fc23c80cc85cb1e9c1ee83252a910abe13f847902f21e9c153820f0f9e10cc3e586090c7235d40f58b57026e46bcafa815707ba17344a9427f854e083c3e784330f961f0c1bc82af08721f8c23d82e5066609fc6a68d75286607ac4568b57284a229483f858f25e109fe13f8e0303d62dbc57a8163026e0d0424588b9117620fca1281c32872031c6fa85511bf10cce107861b0c7a1f3c15382af08721f8c23d82e503ba1f2c1bc84330f8607d41998d4d15ae06c41ad943322e622bc0cf884528ca42aa199c7cf06662bd413fc35b04fe4b12199c7f50c361f3c3e186090c720d0424588b7117e22a448e94331296381c6fa85dd0a9a334c4a98dfd045203bc8b242e58f9e36cc6a182e516c607ac6ef8aed0682186c0d8848b117222fc41f891d2112252c6e585531b890b963e78db3036204dc1728ddf15da0d0424588b9117620fca1290890302372c2a893f085cb1f3c77a8db2855f1f3c153820f08660abc1f381eb0f9e1f2c1bc91ef1bbe06c42fe81a3032e0b9421e8d4329ba378c2e1945727563762172c7cf0f960de48f785fd258646bc09f83831bb2491c9a08582855f1f3c15384330c1218e46d983e703d6380c0d187f51c0e53746a68cd312a6110cc0042a78f9e10cc3089013054e0b9415781e285cb184480987cd0f9e1f8c23d8d4d057b484415e81e1055f05b41f342a78f9e1f2c308901306f2083c21987cd054e47fc1ad82af03c2078c3f1847b2422350c15ed7df23c60bb47cb91d4855f057c0b6961b16c50a9e3e787cb0c22404c1bc84330bfa47fc1ad8ddf2116513c1f5426585ee0bb48b997df2521083e3e784330f962fc4107837917d210ec1ad92c30fc64b141328bb508f62f748ff827f88760d6c96181dd22e60b9c179848b07fe09f645488b684cb1f3c5f8835b08761f0c0d9840304633494457420f8f9e10cc2fe96d117ba083c610823104ca422c1f181ec84cb1f3c5f8843d04ca1f8c90483e303dd09963e187cf17e210f45da81b304ca03940e9884b115610141f181ef24220b6c5a34265976a1f3c5f8843d04ca1f8c1f18b2903de3fa48a89211020e0b9ca5742658f9e2fc421e81f1241108c63e78bf12da22f7421e8479086618440bc81e92026083c61087a72a9208c41f181f4846307ac7f18b2902ae306c109c13b235d083e3e78bf12da22f7421e84330c221fd460f85570a9e302460b820f020a11e480981eb16522a44be2807f2161083e3e78bf1087a18443e1820f08f21f8c5da81b301e245fc1e791652b560bb4a6f420fa2ee03c45da817903d108368508253256507f63e592392cf60e2495992b92f4e1b6434a878683f70c4caa4414584b2489a06ad273255e0924128824f248e4b3cbeb90b0819b1e9caea407986922a42030c46f2ad5015634588150e0d00b60ee81f0800f0c5c13f4005800a01e419a80bb005a281c01680550c12169c3f2838100c200140fd8079019a083442b888710aa223c003802f028a1224794900b1fee3d540fe80d51e0107f618d931903ba0fcc20c848522a63f9a0a2c38100c200140fd8079019a083442b888700aa001c0178ed920163c044f983531fee044474f8ebd1ea902160cf8098805b015403c80cd0702018400281fb041a217c49f8007005e3294157842f010a18242d387e510ae221c42a934510ba158c0fe8f37206e27cc80c82130a1e0514813802d069e0b4c23f83b3041d00b608880c7005a3aba109d037194a18242d387e51196080c1098275090611fc0e683b300b63eb45588f11013e043417396f480b70b8402d42138ace15942b1821320764d9c8138697028a19ec2aa86d512bd084e2b385650ac6084a0fec68b057a07f438442138d2a5e0c3c241fd8ac6143c289902b028b1a5c8ec411f89e2545206ac10d01a30b9c1a740cd800a015478f8061019a18242d387e50ac6340c6718cf50fe204e467f83e5168903360308bc280f300148a1874b000e00bc00291430dea015414b828900c2080c2b385650b4a169c03c867b019a1b2203cc297000a001c01780610512450c03c8f851e3e158c34d8f930ae21c3c67680cb177d03365278eef021a2ada03cc6f50d3a147438a4005873e00140308055000e00bc30586090ac616942d3859b019a0a2403c931f1e523ffc34f83331ff60884364800f008a248cad78e9f25d20c5426e842719ce15c411840cd800e00bc0308ca50556001402a8085866a1d4a03cc29b200900161cf80bb0bf2)))) (q (q (ReplayFast.packedGroup 6 0x186c4a540cd819a2b8406687cf1afe2f840d882bd054e11dc23d8d7d18ae4bd44258107107e24548448d990ade15546d2456fa112366430d894b0aa63642153c0cd17c21f3c6bf8433054e315c21f920903e215542a78d992406367a153c2bd019a53746d382a70fea3692153c557019a1f3c5f082bd29ba17f4a208b5b1afe1f2c6c8807f296a36841b082a707d50af606687cf1afe10cc69c843d0ade369415e920903ea33043fa8da707c6177458298011af90af60668be11a720d043e78d7f087a06c415e8c5701d62d1a15ec7e3019a34e43e784330f9a184423c82bd019a280c3e58a0117c215bc6d28d3908f235f43fa8da727a21f843f187cf1afe10f40d884330f8618242fe863903ea076c2ee985b090e065c0cf8cc109e209fc7ad456f819a34e41a08be10a9e155c6cf8d9101de1304bdb85551b3115b619a935684ff08a4939947323aa22dc0ee88a904fe4592243d3bf090d156e02e86ad05be60c228ed3f32c6d120e1328d1e828b051493b43fd887255221b0c5cd27550a9eaa481790c2207a43d38fe302ad083e36084d4804f174c9d54015804e005424981531e1d07f62c094112a12124c34b982f2eba21fa0fdc16d03d6078a0d2c5fd0c8d03360d296d107ce03343e7820f03f610e40fe843f088a0f8c6d9420f8f961f3c24141fb819a083c0fd87cf0f860a9c1f18ccb186e147466942a7819a17743cd81a50f9e10cc3e587cd0c1217f431c83e306c2065c0c8819f30224bcc59883fd054e49dc84882590f8213c491342a7841e03343e784330bfa156c1298251049a42848329083054e04fc9a081ab275a3c3c6ec455b8f361f2c2fe90b504961f0492584f1a6821a8c8b343fd8f7657b48d681ff07f90d863cd860924121f8c90884f123e20c248ea8543241a1eec1b095db009e5f522a1c6cb04a609343e09077158e4702278c2d30c721f5c1a184f123aa0c8418a84e722a2478c35e80a303824832278c24f04a2092483b920d2fae47020fec1fb0f9e31ac21987cb03fa0de48f78c6083fb5b440d240cd83f61f3c0d281fd019a31ac21d8c610f4e10e4aea40cd88721f3c21f8445019a36ca0fec1a503f6083c3e784330f86150c2788e0703fa11dc6f1851da7f64bd20fec7cf09e2381c107843303f61f2c90481ed03fa0de48f78de283fb1f2c2fe819703fa46bc09f8e6e89e3083c3e7843303f606942a181ab0bfa1fd4b7984f10ab614745cb455bade61fd43e587cf0f8617f42ad8e031cda423c2e993ab1bbe11dc0cb92088ab75bcc3e787c30ab6380484796d11bb1156e2ad85d70f9617f42954565a406374a2adc5fd289d150e64f87f51936150c59a85d70f961f3c2fe96d1193e31ac1bc8c6106b60e2c8ff852b1929150e0bf96d107d514b68738c948a57065c9d5451d97261734a4e44f1826e28da1dcc449087a31aa13fc2f30809069610787cf034a0cd41dc84f104fe35345b7844910a2581213fc4f107ce1e9c10783b90356069419a81fb0f9e10cc3e186090c7210fc5a3848b116e041c454940327c64bf42028b5702be0d6413f87e3079e130a278c20f077206ac0d2833503f61f3c21987c30c1218e427883e30bba11f462095f124e62d1c9d6848b1b66350c45b82eb277113c610783b90356069419a87cf09e235342248b4701d62bd2278c3e902e21e9c10783b90356069419a81fb0f9e10cc3e587c30c1217f431c843f168e122c45b88b9115220fc97e8405292a0d6413f87e3079e130c6bc8d6f0fea07f42e986471ae9130e17582f324f509fe1ee827f24110ee60d2833503f6083c3e784330f9617f46358c4d087a0a9c1dc84c307c6327c3fa944f1935130e635837918c211f48f743b98f9e31ac2fe83f1166a422c09b8c9b0916186c4d588b8854f083c0fd87cf18d606c419a87cb0f8617f424588b7117222a441f9433292a318464a81ed03fb068c0cb83e3275506960fd820f0f9e10cc3e586090c720a9c0d284c30346067c0cb851d09e227644ed8c4d186e10f419e80d5234e49941dc92a708fa07f41c383e327224ae2278c51d03621f2c3e785fd087e13c429583e306f211f48f78cca8a5733fcb7993ab19e913c63e587cf0bfa03543f1847d07c613c46bc96f3275635ba278c33d168e13c4932451d8f9e35346698c6b08920cf40d580d5168e49943f184f185ee4ada261c1a503f617f40f783f107f31754a4e41a58c7218243e78433041e07ec15385fd034a0fc484591f123aa0fe46698c37168a33ec21f8137283d0fe619e824f1aea353455f8b56834b06943e587cf0bfa47c48ea83f9033241dc1278cd3186e32cc21f873b0fc648221fcd18d027e0fe42c1858126821a84b13878709070f8c1bc43f999ea0cf46b741a5834a174c0ce91f120ee46348ea813f049e33d2153c95304fe0a9c2ee85d3033a0fa43c483cb06c347fc8c6838724250a9e13f83e7079e478213fc95303460d840f741fb854e07ec31e827f03e90cce16395f7086109fe13f84790c2205e40f48333054e1e9c3048639034660444a983dd26065f9c2a1954886a70d2465943138b82390a172c2c9055f40b421841fb84fe11e4308817903d20a9c157835303f611e40bc82e483f718443e78433054e09fc15783530b66023423c817903d21e9cba283cb062647f458d819f19f60d240fd83b887ef0c14b3243b9a606) (q (ReplayFast.packedGroup 6 0x2794adb89711c0127d606281c293cb2e4c70089e513d739bc3fa8e2493cb56dcc278439192a1f7c60d497192e250c24edc7cf13b5277623c83e10f09276e0dc863b08e654d432c9304939f0d045a347718ee22cea2c4c3af0b1126be96d924b053a44ca4d5c0b708390ebe99683ae93530f5c1ea94469343003c09e95e4931702dc3094589aca243a4a7c8588929f199cb6086509273175c0f5816d034d14fe03f916e816701bc2d286130a7e02ca0edc1ff040a0ec40ed89ea92670dec8d6492dabee0b1c652492ba9c2420a491c04b2fa9076e10281ff235903360ed80cd1649247e6718d030fe633ea484c7f31b5123964728d0092075d6467048e58fea1fc467e48c381c2179243ac875049222be12590a0915b17fc21548a7a4a24ae414b9138913b174c0cc93548d031a043d7855a91334a7c173916a912f1af4b9e4893902e0caa147c28f086122465b48b6b21a62d9a445c59f30fd2046408843090ef18748694875a4ba0a2c93248178e6a023475c4457902e534c6248457193921864308251049e4132430d04504b6442242dc251049e416a422d0472202094c890428fa1fe0a3c422828d2269211694e828f85360a3c88840e1803e0044070483785be497240ec013004a056a40cc019001a056a40bd4d318cd205604491e8902320444d791c9052e43b2408d1bd2ea24382148d0f30522204414e9820902343d4149910c901f57b437147fd803e004406c47f9801e548a3fbc49b20211fb613884308fc735e41148de28fc32d5c6a18c4d1ade22745ee47df82c217144b747cd803e5a123cac5ff28811e163cd80150fcd1dce32f86692c6d1dc659e849b16811d0e30687e30a891cee31385d128211ce630d942512325062387d0592b291c263e78fe08dff5f9cb5c46ef827220dca1b46d9818a526a148d0f3247e4a3414891228d6f031c42288e52a524222358c0eb1d2d1a86063862130751a5ea5c97108ce3609462f843b18d111566208d3d08aa113c22d8c6488ab115462d465b8cb619c491a829521f519c614e82932225196e89d925505224a8232cc5a72b61195e2ec879b29d119560bc84752ad519467cc93ef2741193e09f94950c9b4c2c853464b8b92235ca12951a8b6711cc7b2453d863e018c29e859087370e6ca7c45998d1200e425245918162040a2c7c5d907ce0e8c3e0456f8d0a096497345438dda0bb41354539879e08fa29ac20318da24aa28ec5d10b6d13c63c18580899b1f2c3e687392c6d123610082030655121e3e587cd0a39120eabe800d2c690ff641e859130810fe6006953286c304dc69842bd889e08a4695426583624f24ad44231acde13c20a2c145212107f68ea85432419078e9c2848c83b704fc09b8b76827b003ca8e413ba77e0f72092c5d10249007624a808d003a1cc42a24125830a1df43e040cd82762fea00ac0cd002a3002013c0ef17b9005615e80cd0f9e37b42198027002a1f2c3e687c32b0e0de46e0835b258a049421c847b25fa120c6ac4125857a03343e78015004e1f2c09e816d0c2217f40f18e8f03f9009e09e8015057a033463d80270f9e37b43e18e8f07c610e40928dc0804f009c06682bd027a389c2fe944f0f9e1f2c0fe4027819a009c63d41858d2e1a54a084027835604f415e80cd0f961f3c3e185fd1bda06146e083e31c56170ca2b8e25004e04c4bee413d802a0af406687cf0462076c09e861b1bda31ecb3097bb07fa370209ec1db057a08c400a80cd1c4e31ec2fe813d07f238aa09ec7cf1bda04dc09e8dc10b960ff487741db8462005415e80cd0f9e0d842198e272b0e13343e78ded0f961f34304863906f237041ad92c507d61e6c74785d508f6076c6ac8265090e49ba266c6110bfa422c80983ea8963422472943618f9e186c1b0883f28be37b21b0c83522c6561c6e04231819a2dea0c2c451024b08c4a19401586c200543ef87e30e2e0af406687cb0f9e184430485fd0c7237b47138b7b0362186c0c28c7b02da07a407284b11c56170ca2b8e250ba6009c09285b70262388425f81c72dee14d2258ca3514621f7c3e587cd0c1217f431c85dd0b6e1b0499f867b0db254fc3e08e250eca45a20c2c2bd019a1f3c00a8b7b06c2389c21987e30f9606141f187cf0f961f8c6f6818502e206c43ef86090bfa18e471585c328ae38942e980272bea0f74399895286c300543f182bd019a1f2c3e785fd08662deca20944f18f606141f181fd832e009c712813f0b1d06166f683791b820d6c22892c2802b03343e78ded0ade00540668e26824b184430484cd1a5900560bf87df057a03343e585fd0c7216642e6801506c207f432f97370b6606142a384b10249061609b87df1c361884a2f8841284a38842a585392e8e057c0c28b1d285a390a2d9c5fd0b3217340bf80150f960d840fe97370cbe1f7c38b82bd019a1f0c31c85290b664dcc3038e1b024b173430686090bfa1544293963902a6006409295908c0f06c43108a2d107a517a2d9c65f0c1217f4b1f941100320494256959083fb17f4b2786710fbe1f2c3c3941d2c7e1b040929746802b16640bf85fd0fc617340fe877d002a03343e58a3127e916663e782bd02fe055c0d88137019a28c451a8e251606163c30f89630eca533ca84807f0db238522c7c78908664cc48db456f819a0af43e78ef51bd90af60668d88854f) (ReplayFast.packedGroup 6 0x2c144c187650efe1de41d183a70f7629ec13f80210026261c4cb898d1312036c0638229220909fe2ea879b16665374582854f011a155430f856b090e4fd4adf84390bfa1f0c845855703ba026425a877106923d6c24588b9107e4c3c44881b121122d7413f8b4e8ee31dc459b8b3f01de45e24c1c3a907c217543cd873916665374582854f0cae026453d8983130e266c4c9898d1a76262411480ef010241424c1d5090e9617542a7808d29066164c0c838f07221c9c6a347398a9e02342ea879b2f2a54d4393872d293a260ca0085f90e710ea61f08b2d0baa1e6c59994dd160a04e45a1876507460e9c3dd83a927b2258c8cf919b236606c41268cc496871e6c2ea8b3329ba16fc61e4b33ae625272596c54f011a17543cd97950f9e54d4393872d293a17e42ff8b2b8e722b8e1d18de928011ce6236879b2a6a153c04685d50c7254247f893d1003600940be8a488df315ac59981f50e72055c00a87852aca10e4398873315c6073490d810516b604fc8a086f916a12b8e00a95650e661cc42b5815703ea0f9c236986b020a2cac09c8ae296572cb4595813f0df2450239cc3e1188206ac599879b194a1ce46f895d508722d0cb958eec96872d845a1884925e91ce62df813930ca619ca4687391b5d32966ca8dee98832ccc6528d6d07c231046f8cb6316de2d5c5cb843b1baf0d047a44c419ada32942df8dd70eca30f632b8c3c966715ac59981570f0a10e462081cd03de486c1f3846d16b604fc5714c4196661e142b581571be211b423c81ef18822b8a6f8cb3307cd310609f813916592cce59983e118821d94a2a8a7a9b2b1d940e6979508021c9c3968d55280251544d24c41839a1e6c6f78df108fa31043f5921b0e6236526f8c6572bd61e6caea8439243629e4b95896e9bdf195caf5879b2a6210e490d972b12de2e5a6cacb4516ae2d8c5c6833d27992cce6ca83e11665355624b801c96672ccc6528d549b2b27746b6897d194a36543b2877f0ef20e8c3de8b051bae2dbc4d28b5716c62d140d893f5087a08a4ab2927b0f8609fa6ebd3d912c606c46d94d958cae57ac12e8c3d16de2d5c5a2843d067a3d2261ecc3d199636cca5b8dc4987b04e4af38163284a30f445d8d4d28e6334a12ec25d172d35b63cd953508da2cd464d8c6102c64e6a599c5b90b7e2cca6aacb35189a318461b81392bce51fca394ca5ada25374adc8ca516690ff60d583fc9a8f44ac17243fda92a0ff484c4d3d95c23b7c57642bb857610c2698c557302934b637f89389a575074ab24d2187ca3482692c0152775348e21e94b895bb0bf4a3488bc953f2a7c56e8edf15d1348623d87849a3f0efc16a83fe8c17182c0f04d1d8bfe078268dc1390b7e058caf38c3d284a353445d94709a2f2bd48e68aec9a2752e4a4a425d9c0647346ef4215842a09722a0c6290a8126060b081ab1301344628080f12b1a1654a974d01a972503a66ad4b928bd329663591cd18c1327623d8b91a88217fc0fd49ad9cde2e4c64e8e25172226b466a8d6f194a11b464a8dd903561e4c676d49119e932966528d6e972339bc5c88e25135a327466a84730a9e4c1438b8555162e393c6b783412f72396a670d48728f12e465c98e2517223274652cb171c020d042a781b1087a122c45c88bd107e209c8448e4f0aa2396c71e80ef2ed92e464d68d6e967b25c42aa864313b525ae07785e98c5e172cb0184c1106623a42f4896a935b32746708b3d17225b446eb81632b7237fc0d885570aaa38ec58b89ad1c9d2cf664e8ce1194a2e4c2a78c950aae2cf458b4ca5ada256e423d946f09a218442da855703d2155458b80e51c9e18840638b93194a312442094251bb2580c71e4ca59b5a32946f84ce199c239ba29fc1370a7d339e0b18447297932e60d88163030e20d441f90891971249637490a9124933867128cd58fe239c265cc5551c9d3296b0193e7022932764f58e6c98db03bcc2f4c6782da612a624c1b10391301e239818a979b52640e14bc9904e59a25e3d86b08f205e43d385510c8a4eecac386111a425d1a41dc83b11b5142e2858700977f59641644bbd801a61225d0c4c101e2530a5c2c54f2406396a5becc971bb65d8c6b84b6ba12e570c6874b6782ce1e4caab4b3d9c7a535c72d4abf81da1304ac64487890e3f8213ec1c3290e046a130c27d04c1279645b835b045256823e4c9e516ce2afa263c5eb0f9253f40b484c7120127964f28abf167a3764adb89eb29ba389421d8cf51ade0f94a3982291b4222dc1ad95a08d2f0d1c34b4b3d93ca2cf455f4b699a8e35b259ecb3d16cf0f8c4f54b3dab6e0fcc4f5879b2e5e0f9400a4b3b915250ca55fcabf172656dc39989eb1d1e537421c87df19292bde3e38e70957f2afc57b89e4964b11e424393ba95ef27acadb83e117260fcc31e8157002a36849dd813703de2b8e219918c957f27946ec8b931ade2c5c22785c50c3638941a0848b117e2474a0c49e593ca306a556c3e515370054ab249e59c02279454d470b8e164dc254dc9eb2b6e610c64a49e593ca2a6c4f584012b6d2a6e4f583e3035656dcc27979508721c5c3988a9b035636ec6aa8e1d29ee178607885e0953737646b78cf5149f0cf49d64a378e2e4fda503c5450119280e0b084492b25280621782713065279631e89e503de56dc700984313d527e6409983293cb))) (q (ReplayFast.packedGroup 6 0x15060108e72872f265440880210ad610c47398397086200844c9439782da18e43e7847303725484a98827f1026316453589970b4e1e843d287310a8260cc1cb8108932f378c2218d78932b20440108e73132e28040e2808d08f629a4703873306aa1344a37848703621e942fe860d0e223cac3a980bb0dba5fbc4ca4997804210c4adc8993963a381c06281b11e551c2e260903c8cb735cc19e8cf88ab7156c6d884431a950e5e24183970e16196a4c4c98906820d24658498995aa0cf455a4811804220445cc4987802a5b4a40ec5bf1b4e327c0d5937728125252408c81d004211b44c3881d10225b44236854f004211e40bc93bb2b0e184438b855703d203944c494c7107a23a4732985f1c8526266a58af31be637ec1a08983b0be525cbb6481d80422e6401089830042207401088110a9e56e413f87170aaa35e458e8e6514ce39524c3cc9f30ca381a4c1cc9f30ce378a408c0211732260c40896d10042327cad984709023260c01088112bbe4e6a408c8111bb9260e0108b990e721064010881d9bc647347034811b0ce326239cc1f530d51be630f943727ae15d2367c2830cef003c110455b887a10ec6a0442ba31a482c2b89212883307d44b8440b8e861f92157c42f30650a068b69417251109fe239930484df1fac3f485b52fe1076ea9a84730b6a5482084c473037210b2010c56b04fe04241f2826f0cce19dc010878b2a1100862aa80130042080c0ff80152aca1d2c0ed426f84fe0f9400a879b2d4a09fc1f280152aca1d242b5827f021234c41f280150f360abc1f1972f07e654243b295650e663e9c2a7872d0e2e1e1421c85550bba18e42ab84b50832102c21b826f08565acca7c86a32cfe2b1c00697b309aa6044140813f07fa41044c391a32356289c8d44281850247448fb825320e510ae16589350837010496380da84df0054137813f07fa30c4617985318591066084827f055e155c69883e5002a559439983e31f4e1e6ca84854f0e5a177431c841929f21a8cb3f800d2f661354c088ee5002a1e6c0fe826e8833042413f82af0aae54242b58d3107ca0054ab2873307c63e9c3cd972f0a9e1cb439385550bba18e420d944f0bf217fc44f96910856106416882770bca036c02089352c4e09ba20cc0df050610649638934883709fc2ee879b0ad604242aa84b51a620f9400a95650e660f8c7d3854f020a067c0cb893504de04fc8d891b3233e469c8a286830ab50abe1f280152aca1cb42a7815f0bba0f941574281867a0d24565426f984e2aa465d8cb703562afa0edc7470e71042613f85dd0f3615ac1f280152aca04243338677103a09bc3c582030f821cfc3a3843312c6076a137c56b07ca207433b866707c6177430f878b002a55943cd87c10e8e1cfc33b820303fe199c39687330e621e1421c86f90356076c16580bb039220f408392f5039e283407889f083b7080c0ff8437205a076a084c27f07ca0054ab287310e5a17743cd810902be1f043a484330e661c9c00a96a504de22447b49301001e53e2137c2812cce0b920afc3e3011a17743cd86390dc21eec9e894830ace227c1bb410984fe0f8c1f28785087217743cd82af0f821d941378109066a0ff424588b7020e4bd46be410984fe0f943cd80152d4a09bc0d5827f07ca0054ab287310bba1e6c15787c10eca54d41f187330f0a10e41fe841b2d6653e4351967f158e04240f881a702be3bb46ce95e1153d106e13f83e5002a559439983e30bba1e6c15787c104de06ac3b295350f0a08dc21c861f03e2106c408840b059602ec367983b1e560d2454f48118f821d9416881fd01761b3e0d583fd1e5632fa20dc43708622044b41902c883310dc367426f84fe0f9400a95650e9209ba17fc0ef05fd09be13f83e50f360054b52827f07ca17743cd82af0f8210643518ac72cfe4d04a9a826f2c5607c40d3441984fe0f943cd9535002a55942ee82af186e1e1411b893504fe064c0cf83e50f3654d400a95650e62177461b872d0e6618e4c0f85b7130e3d2a137c79b2a6a09fc1f280152aca1cc42ee82af0f820fcc3c282370e5a1c9c39986390832106c205840d04de5acca7c93410d462b1c00681092f661354c088983130e47d48fc90e1144e477a4c3c33d06922a5a4c1ca95184a3b1c827426f811a005431c82cb03e20414198851b0a4250bc309867d1e863d2c7af8eeb04de156a20dc2892a6a18e4448841b05a253e43518ac7001a0424bd984d5302248348a891d523e241dc87281112129106e20d80150c7207c41988f550ee3146c2908612883310dcb33877105c90abe00a95650f0a1cc404686db0f761cfc3a39483081210644b1821f055d258e16489230599227e00c816b2b21224616496b305991dc621896832d0d1ce606d82918522476a37cc79b2f2a54d420087271aaa276433d427f8df2175413f878508721ce43b881cd293a17e41f383d107921de43b283fd16b51dc639c877113ba2cd239cc27f0f0a10e42b581570baa04e490d87390ee227741e883cf079252742fc8433233e1de43b287bb0aee258c8d988ff0362227c6288c29049a0e323bcc54f011a17543cd86391492006ca41477184fe0f9a39cc27f075311b41f3427f8a9e02342ea879b04fe0734a4e85f90bfa17fcab287270e5a0f845958b3284ff15542ea879b07520f8439c8b3329ba) (q (ReplayFast.packedGroup 6 0xf1606383c48be70d241a08cb48aef205c24b95cb011907ee14e90e480bf017c0b6856b0aee15540f594410aae153c1f185ff03f6078407283e50be62044915830f086647c43fd83491982332c5628cd2902305b40f594410bfe07842a785570dff1bfcb0389388ff70b4c9158321064e0c3c18d843323aa48448f891e330ea1acc1a486ed2fee1c7a2f9cb0f15c22c2c58a813f2d8515de02f80210be615dc3fd87f30b72187c6d48e0b027e4914a0747fb9cee380c6d28ac50d6b0f8c6ef464d8692521c11645f380be0f8c02f80210aee19343f98b1b1b4a377c09f8797088e1ad46ba8341120a344c45b88b90be6258441f87dd03861c740638e610a92394a35acddf088e1e5c6d2813f02da177431d8c6708de03ec67d8349120a344c45b88b90be6258441f87dd12e61c5c1aa93f71fba5aba326ce771642379468183490c9a35ec2218f488c9b0d2430f8c6710520394734863f1cb2286c2a98e468aef0f9402f44c986920d04657412195de110c56c41139cb21fcc729405f82421554010861f0226017c5ce8a7b17122d145b780c7036211041a4983a894715545c4861f14f62d8c5a28b6f018e111c1a48397836260ea116c0812cd1017e2aa85d500be155c3cf81390ad612d404c83e10866055c8d890652e4a01fc03e8ce880bf155c010805f02721554116800b072d08b66fc91cd1b95017e2aa855700bd044e089822d02410f1632681c2845b155c2aa8b890c3e29ec5c18b45018e16ec24d808127be153c5c641138242008411683c50aae15ac1f081570272155404c81130eca15dc47f880b108e124425186b50386031c585449199de05745874113a8c203943cf846b0aaa17543e08491099204e435a8b0b19d2031c1a4807d0386521c08946b5b05647b455b44c987c2128e660982b1b21124609c8cef1c6a2c3c1a4808120c2419c3a3906a878b0f842aa85571cb20f1459091ed1c8d0f166c9982b198508b609085550042155c02f85550aae08b21cbcdc527e223da12ec6310b7e15749ec8163274a1e5c22386f9106620d4a128901091e1a344508961261e5efc1e2894d078508b609c822d1b96097406381c31082509447c90a702ba332212ecae730562aaa116d3a5088e002ca128cef161e22ec4da405f90223792005c5bf027218c430f855d27b2058c9d28797088e0e5c37c8833106a202c416848f0d1a128c4508961107e0f0cbdf83c5038e52043ab805f0d6a06bc0d687dd001653f438c849082430084090822d09921e342b581570c3e04e412e87f30866380c220940f235e20fc23a88b919f660f46ba44c9973a39dc7058ef51b5108b60108121045a0f8412e4393889611046a4422d845a0f846f243718ff6249c0b484c9101908b61d9822d04bb1fcc12e422d9c1647345ce4121804204840bbca0503c904862b5812102ae00841b88797088e1fcc5cb813902c64e941168833106a50946ba88a112c220fc45d846f2f7e520424591af044e1f7419a8a37086d04861f0802103ca00840bb838102420dc630f8b21173a058c68195a31ced04863f98d75172e298c52f812082ef0f840bb81e5932e37920bbc46f031603f404681f504ca05cc0bb85b50b460f8431d8371088e1fcc5308b972ad204e49ec918f0eca0e841c983a500861f045b295fb2c2607949338cfa86e302342da85a90b462e7409c93d9274a1d9441a946d0f8220fc76986db164225cc1aa961327ee08141b88eb8932f1fcc6ef478d8fe62e5a059d461016616da116c13908961e5c9d281630f1904862258797274a4f640b191cd106620d4a1286f911422584987868d2f7e0f0c1168120929b1ad40904905888e122a3e2c07d19d51dbe69194c68dd716dc9df97fe82431d5c2df86310c3e1574b29876f0f8a25343ee888f0dd60d9c090890492e727d4218487d837211bcaeb482981fa319a40fc475243103ce40f80f2902339645ce8e47072f058c9ea4265837211bc8fe402190fa00841cb80150ad6099464f81ab102252543d396d3107a1f9c4148107087225ca132c397002a4eec13249739d62578c1fe4829804235e2408cedf0042378a132c829004221f41cb843304ca204470389730ab6378c4cb8d7892e707ac23d92091c0e10ec6f1487d80420e5c6d3482992e6204413289890042153cadc855508da20a476f887c90532a8462f8c8f1896321c221834101de122c414947892e720441328989072e008462a8adf0356153cadc855508da35a469b979912e6365a4cbc35b132d27c626088e92a09265e0d88f388a83503c41e88a11152347a132c397002a008430f89f10a825b4c4cb8da7027e327c238846d04ca381a4cbc397002a4eec2a0c397004229ac4f88397002a0084a378471068215044cb8f4894d7327c6d38edf1bc50e5e40883df072d28366fd92031bed27c60108b1c932b06ac97a93c72e210e5e0108de3072e00844ca8b1d193e15544cdd4ab1ca92656408802102da07ac64e94410bfe18940f080e5163a39546bc854f0aae0d0473288c91c85214697a844510a1264e31796ba931307aca68487d9ba22bac9018dc8872f150401083971bc6327c0d58167088a3bb23f1c0c71e550e5e010899510220e5c2a087e30ab635e46eb8b1c8fc705b42399521055e10bc2d9827f01ca097c1ac87171bc635e44cb898905fa33fc43e87e31979) (ReplayFast.packedGroup 6 0xf9417f41b782ee002c0a68acb036e12c41f189968d6b1f5c4be44b189622c6c7018da5294e22ac45c8725120912c61f281b78ba207d417f89cb132e1e7c0bc8475218258940db93ed2e8a03ecab49343096210cc904907708822bc46688b6c896317443c0946285ff0ecc2238b1b05fe1e045cb8e03036233ec03e834919ce122c2e488b91c8220fc25584b085ff2b9c5cb40b3837218ec0594177829a002c3f98acb02ee1ad42238b1b134e35d41a08905116e22f443d882719f60bfc73085491ca608b44c942ff8e3a0bfa4d3ca6514c22c6c63380e502921c9448288bd104e51e472993c11c824cbc67d4725869233ea0bbc7d703ea4f940f281f5159605dc39249938a9a3902392d3e507cd05de5cb8b1b0ba21e0467d807d06922e5c2238ce70916172445b8e4111421b8468787c11aea16d4132415f8876122c68088b70bc62cea0a6c14d0b82057c0bb8725162125f61f081e48e4b1c9430d814d0b82057c5908e0b036210ec681834909163404c1d88bf026224744a59793018e4f0472c41778e4a186c0a685c102be05dc59081e5173a0f847058da91a0606c41b041778e4a05342e0815f16422e7470596611b52264c0bb4725829a170473b815f8ba2158c31d879b0e4a25f40b685b707ca12fc00a815f1a422774ab287850e2e1cc421c8aed1a86374c1a080ef2dfe122a0afc79b12fa05b41f28015086617442b1863b0b6e12fc30d83b3134e55943c28b050e2e1cc421c89e5142e06c450c835b02be0d042458d01307622dc45f8131018e228448e83bf12962ad411493c119d1057e3cd83e5002a559439687270e6217444fd815f0f821ddc3be8e98943334e46608d9f045203bc8ea81dd22c9285e6698dfd1a9a51cc07796fe93cb2bd456b8ab715c22794a3949a79a4225f63cd85d103ea1ce44be94dd15da350c50c8a1716c60d041f387810cae1f0404c93f1147525f639c94dd12fa0f9c0fa861b0f3617443c086570f82026450d8b45134e26945c18349010228eec0c90729437058c9e18d5f147628f4674834130325aa24bec1f512fa0f9c3cd85d10f021f044bd8ad7156e520cc0c833d23ad1c9639289dd1bbd1c9658d94dd0e4a0f9426480150f0a559421c87170e62122c45b887b1aea33ec17f8e608e4b0ecc3cd85d103ea0f9c3c087c119f613245828a6114ca35d4c0c94a28b83002c3e48aa883175094a1c85531c7102ce3cf80b282ef286c72c414d829a610c588984302ed0536c21814d0c422cac5998b2d018e062c0728b431af60d0459b87251cd217042a69792968703944148e690c7e2cfe1a48d028317610c59986210316319c21c8d7b1a0608a4a3988b7117e228448e947d28312cde077863e9667610c5968b9d14371864681414db0862cac30d8b2d1cb215247348b33173a340c50d80e50299286e6338d7b01de053650d814c9667058c9e1814d8aa65e4a0a4c149029a55a2596d84316412caec218e7682f71e74a11931102f512be257858696230f8c0f243fb88960fea575c79f0ba21f0467d86e1067a390424580832d192b9e3eb81e51c0651146d24adf916e22e44b0883f29021f72565c7d7158b56dc7364ab59ac6372c1148cee9553002c73649b5895a161a4c9d7810f02582409884ab173a39dc30d97931c1652cc681481d8402080c19443fd8f9239b212ecc4b190e194c647405f818e4272005c00b07fa017c12e8aa9163a39546bc864f8a9e194c732425d8aaa0ff2010c7130861002e1fe854f00be002c2aa80210c3e157473c8b1d1c0e395473281b10f8e264a005c3fd00161554c2b825d00be327c58e8e550356193c9018e430a963992005c25d070204fc55483fd00be2e6440e8b1d0aaa395400580c71bc6070cb499461107a210473280e511d25094a828595286d097612e805f136a369a555c54f1cc926d602f83fd30ae327c2aa8e55163a52ac1ef8de284bb2aa402f8da71732097409c970f136a33fc8b88b1c9553017c0108e78953f16eca504a6b888e11046d8425d80be2e6412e8de29483431449c4a378c5e55da4dac431018a2c7247bc44b089a312a3c6c1ab036231a212ed1cd04b90ff60108ff900bf017c1fe878d11ee26d42aa8a3714820f8c0d59495107a23a40838edf1a7a372caac864f1ba6152c6e24a41946e29041f18d7c94831e5c97a816715c2155c6c885bb2c96153c6cf4a3798ae0f8c630813f0aaa111c6448aa3018e070c41f88b909160d2461b49b58f1a017c1fe88f70ff61fcc1f18da51dbe377a4cacdb315ea37d46fc92f5069202045e4884e929b06ac97a899510962904587478d87fa017c010878c91ef0f941fe4811962226d4678478d87c60f943c68ca28fc31d2c3a88a088f1b379476f8da88c9b06ac6668dcd15de371c326908889471e743cc937487fb017c010878d0fc2204459a81ab089a1fcc5cb85d50aaa2e241fe87f309462e5a408c02100be1e344a687e1973a2044651478d80be008447b8b9d166a06ac226878d0baa1554a4e85fd0bfe2e243f083fd8f3e0f845ad83fd0c9e1d94a748b828fc311340d5856b16c65cac76f879725ea2d6c425884d107e22945a2971d12b60f0c21887e106b210bc6a248f780be008447b894dab8e017c4a68555191230dcc1589738aae320a4a6c05f0ff523de2df81390c3e60e46514811b0ca382a3fdc7f31935)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cbc3998731087204140bb8f0b039e45448a4884b020e102441f88b7229e2014a49838322b2451c2458ac706a61eec42d8ab6814b00940d580a51bc2079458d87252759029654d87850e6610e405284c9275a2d1c0758d3e814b2ba45698a4f156500960f88c9b0fe6328c5518c6115361e1480d8c370e661cc46268c91020a1ae200dc05100160f9400d80250fe611343eb8b1b03ca4bd44248cfa804b1fec00dc36903160e4c30d801b1bca2c849e594ab02625e0472c401b8f0217442b180a50f362aec15e946d029a006c012817d14921cc4ab28e8f0bfa10e42c08131210e4f2c4c643939cee1e042e880a50f36195c55d82bd28da05344bb899f142628e40b092ff25e9062e58b87c91baa2e3c0b392f5295621340c58e4e86d3325465187810ba202943cd8abb057a51b44ec814c857b17443be86db0f8107f6380979d0bf64ffc2c041d98ba21f020dbc44d1b4a5eecba18bc10b9206162a98e4083070f8c23684330f0a10e454d87310e661e6c0f781830c3606140d581772f760f241e78b45134a520c3dd81fc830b2cd462b8c4d186e0af46354183886607bc1e78d7519f60cf40fe874723e105de6cf8d39282633020a6d41d14865cba081c7f3194501de18c873c80a30534005805103d64d2c6988b17020607ac7008e7103622bdc31885552116153c72783e50c2a396c84484330a02211c7a985f480a3002c0a6810300ee01440bb81830aaa0f842a78185036e0fec1fb81d906a60da45ab8b890bce2e321b4c1370916340445d8621284a12421a9c34106a507666a68df90ca637f20dbce0b173a39646818da9036218841b0418596422bd453d8ad7161e2b8458a87c70e3a181a0c1c5550aae153c0c181d90d6a0da43c093a11f3204c424c86f08307153c5908af503620e4a0bbc6230ac6175431d85550aae153c0db84030aaa01440ec818316de2d8c5c481b1088242240bb883d16b622a4a53418380a2100c0ec854f0aae155425881b1088205dc21988c9288a058c6c88d9900fe17240c141778c46155c2aa80510baa18ec3c096d7075e501c9d095f9030a5cdc09894cb02ee0d54172875305a20c74a788658896318c46d98df91bea37f43cb80c70b9213042ef95390f0235fa0ecc5570aaa382c5ce8de51cb2391c0d881630c4201fc2e481d90866060a201c5d50a9e188c2ab80510c762c8457a8a7b161606c422083930f3e11d41f08ab706ca10cc9f443938aaa2c3c3108557161629ec43d8781274204c4b898ab686cb158cb3642bd867a3352028c9dd00a20f9a0ecc5570f024e8409887c5299d06de3cf817908ea0f8409294470ca20f743bb93a706fa0044ba540518f020144a844077801605340818b171c0206c403b8d6f068210f42aa81b680ef38045c980770866055c6d0813703b23764a2294dd1ce107664ee84751ce211048d740779c0206c452a8a5307021554a6e8e4f0a9e39c457b8621018e422472d8441107a210c28088a911d228b451b88e30a2e146420187190e36162c2c9855f0ac21a2432e95050ffe039c1b280771971040e1c9862328820e4c15e86a103b215542ab854f06d21e7c0bc9461262a01bc4d0810286d321ec35a83f70f66111c3cb863102c604dc1b48341120a22ec56f94250e3a50e471b43699ad60da46af43f79b32367c3298d3883b31a8455e86230ac606e42ea863b08de15542ab854f238a256c3cf817928c2049498a80fb0b12194499f84d509c6076433484b10862225406f871507ed256e35083e683b31df43bb88170c46153c2ab908b0aaa11bc2b181b90baa18ec1aa827106560cbc03681d909c612c2464cd7d1b964fc4451c1372a8d21ee3188a7b15da2b8458a8b0b0f2e0da2350cabd0372610c2ea83e10f024e847cc813102a2052c24c85550aae51b4a76854f2dae194499680990b6a1984333806104821cf435086b50de31bc43d9cb571712194c5c646f182c61bc43d986532aa233cc451895a8f6738d467785c916d51bc66af8d631ad62d342e4862129a91ad66e58d430ca6374a350cad7156e2c5438e8f5a8a975f9c97c44b189621d4a271c54f0aae1ecc36a84d5262912c637894230e2a511c9fb4393857a2c5c1c998571ade15542a78e4f0ca6396a1c9cb170aaa393c0638b93072637641f08da119ea04dc8b84393857a2e4c58b85551c9e031c22381630726368409b81c3107a210441f88e9284a22e483f942d0302122c2c68e3d021e54142a58e5a87270af422387971726155472783930aae38f21c9c163162e01fca1c88331072228441383c32cd20d641a38341086235bc2379612857b610c15e81eb30ae602c072934b162e35c41a085550a9e155c7278e5d119238fa15ed843173a0af459698430aaa155c2a78e590726391c3108da9026e06ba1c9d8431cb2031c3c093a11f3204c424c952b106a060403e8d02835f01fcaa385c900fe29345258e4d09820604a678833106a20e42f881af035a23a441f93172a2e070c27084e301d20304341984c85ff39647238e690c42031c03f85c927bd0af6c218e70836f1a84727417788625dd40628bcd091505360a687f3001605340bb8acb0fae06dc15e8b1105fe10cc15e83930ba2158c31d81f5132e1e7c0bc8b971b4a35d43758cfb026e07f4c458aea85ff1ad415ec2ff1c0636946ba81b10f8e0d6c15e8cfa85ff) (ReplayFast.packedGroup 6 0x1554052417d803635e40be8183014a006c1c983f71cad0e4e0bc839287ef05e4052801b0aae153c1fb83930682006c733890b1c890fde0bc8b1f07271e9c23c93bb2b0e18447f181e882fb060c052801b02fa395c643854f0aae1e9c0d590e71c9238cc07884c1068656320bec0a50b9a158c00d90e70aae153c1898341018e05f42368efb0f1a12fc84e86b12f6e323a189c01b15422c2458981ab04bb130407889750a024ce20c1c01b1af20da400d8e55014a006c327417d80365c7c47b817d035635a40e7884b109e20fc47790891ac238cc0908e4882fb006c12e415f941a31a2090c71d18d9029600d8e730036002c4f5817d014a006c70340a580365e440528183003604840e2847b011a057c534963c82bf02940c18121029e0054a374121803604840be855b02be0da423883410362186c00d848b307622fc063891d06250da600d8b1c82bf006c090861b030604c40a784711b4e057c6f141218036060c09080a4862739544a5978e82430484bc840a582fa006c70380a503060da40a7801b02fa02943388c9f1bc62c740b394ab1caa25bc9e0831286d3006c0be81f12f2210cc00a979107265cbc5e591fe814b006c0be81f10306174c2b183df08660da43d38efb002a5b4c2388c9f0fca2c74c0b80a4879303ac4e743939b4e0d6c6f1436980365e421a1c3df002905f600d817d08da257a13ec72904f2142a0bec17d00360fa2130c01b193d05f61308183003617040a7817d0c36327c4af95b91af20f7c6f192f5109e041c4138915163a252cb6f8e43018e4f0472a4261803609843eb895e84c3006c73c82610372060c00d800b0f9e11cca9a95b904fe076c62c85a10e6203940468e6513d62c742388709029e0d043c1863f282a3952130c1830036002c7358a5d14b639d42e9814f08e62c64adc827f0e1235cc32d87170e621e0c72f94152f7239420c1c18300363fe2113c1b104c26152028c7970f8e22844548961078e101402887dc8317199433a85768307006c5cc817d044e006c0c5818308da186c64f89591c0d089e00d81832da211c20c5c7390307006c1f7417d803639ca0a5c151029655a20bbc495092e281a0afc35b087a15040af412187be3492081c4cd0e6d0146113825f2ec900763cd82bd0f021ddc0be401b8016014400d801d02060f8c2a78555024205dc0d5818b15da2adc0c1879729222b5a0c5c44d0356062c38785648317372c67783492759060ec17844d03561df43bb854f011a155c1f28555162a2bb45708b0f12f62c2c55b85010982059c97a8797275a479475c884d109e0cd41a18995114a23bc21883c72c5214c20bbc1210aae15545518c8918c2111c6418c3701020d249f54121824218d42b1982f02ee062c0d5854f0aae0f949a585550f6a065cc0895e5001a13543608a9b0c9a1114a558182824360bc0bb818b0356153c2ab83e52696158c2aa86350f6a065cc0895e5001a13543608a9b15de2b640908a4f1571062e2aa855707ca0534326844525ea041c45b881129562c820c1cdcd213e35920bbc54f011a188c2ab83e52696158c2aa85d50c6a05dc2c4982f2be21ddc3be8aa303061e6c00a95652b7e1d243a2819f126a270a0c1cc8b190a324c2f9890b189d05f63cd80152b7d05de2a7855707ca15540a68c8b154a32146498c39018e02041a4822d04fa208c09888d12c422b02081c01d07c6040c0bb8b1703561554727870f1bb105de0818c5d1866111c58b85551c9e0d242ab93f918fd040e00e8b170aaa393c0818c9707ca05dc2a780152aca311c646871714cd05de64b83e5029b0054bc64103a956480c2a78dce803b1754873817d003a0fdc00e836921ce32540d58dd91ade1e5c676401d86d2439c296801d172a35c467b84492962280a00ec5d521ce52742fe801d0f3e14b41b485f902fa155472786350a9e55943f3871707c210e40d583d10b6e12fc0818b4116a6504c5c54103ac0a5eec4278d9b1a6a23bc280973a803b439c738814d0a5a0da42ea949d0bfe17f42fd90e702fa1554727879b0a9e040c00e95652e5e1c5c393872d15c6155c0d5818316be2dfc5a98ba11715053629685d5293a17f42fc90e702fa05343cf818b0fce0f241e88778829b14b41b490e702ee05341f3417796fa35c46ed94bb19ed05362ea946d06d252742fe85fb21ce05f42aa8e4f0f36040c00e95650fce5424b97814d0e9605dc507414d8f361f04a4186db079205341f343698baa439c0be839306d20fde64a844d07c23684bdd8b9283171e7c3e083e10dc2062a1c9d0e70aaa393c1b48c95035637643878b1686d31754a4e85fd2f1a439c7384361941611a40f2ca23036f4c44212867a831706ac5ca8da31c7e058409b940c830706aca6497bb109e363cb4a8d9a82fb1854a4e417783564bd44258107107e22dcb8e81c9091610c405d8335085e0b44166821904ee09e429a4103887210fc222984f1b59006e028800b00360f840be81830ba205dc0c5810307c606ac30d87f312122e741b08d028207002c028801b07c205f40c185d102ee040a0c5c3e102fa060c2e881770049060e3e4817d87c239b42e88c9b02ee39dc0db83e3172d05deb688d55030502960759150804b1fcc590401b80a2006c0528025035607c40bb87f303ca2c842228b3f275905de30d81ab0f36005454d87852036)) (q (ReplayFast.packedGroup 6 0x2e1472740a5814a11a2248cd1d288111a600d805108d2124425883810f1212b40f584ab0866484a258c3812bc512b62348aa289572624590449180360e041f8446980161fc42aa846900160e04028801b0f12124421984ab027e1db48db8197242512ae1c08491086601447278c9500a2006c1c0878903d6484c738854f193a155c72d8b69092f254471e449180161244be380c71cb22624644449180a2325402889891ce111a62aa800b0702014400d89ad0b7a1db4be39689018e39642348df8891b5534560447f86724f32234c46d07d51126359872085ff00f417f44458cfe3c4a220c5a91da5062e24a818a82131f3c0844425806215ba211c5130b31100e30f857487f71a1473e43adade6002a1b7c04d0a650dae3fa800a80371eb400d43698e5a1c9c398808d0cf509a6129826885ff1a349b141bf8536231a028c051269506de8278c43021e410a0d7c6230b9a0b4416480bf815a5c22028c00b0fe202fc02881eb19462c842aa854f1cb2480c734417d815e5c22028c00b0fe2014405f8e0b03622e7431185cd164215542ab854f1cb2391c17f86210932550c4b44127a7820eb4255405180161fc48738127017e188c2e6800b164201443c88de502c615542ab854f1cb2391c17f8e692c0612643179809106a160c2f6883f307d014605f8b2114de049c0be80510f0611047cc8499095a153c17f4127801602fc0d740518372188c2e686350ac60dac0bc846b00a2049c3e8836e835f1fc45ce417d8aaa02fc2b5800b0f5a3f5c3f88557173a2c8472c854f1c8e04dc31081ae82bf4efc449413b86aa4fda093c1b70f5204ea05fc6230fae15542a78557024e05f40f58585029e1d94560815f09320f7c21c81bf08fa0b4c05f82611922322463598450c42031c0d888e7108e072205fc00b15462bb45878b1516162bd431981ab30c21e4c97a81670c4213042e3884b109a213c4a6880d107e22ac46f88ef0bd6312420287b10a5e02fc0e041bf87be153c2aa800b2b7206fa0bec00b21ce0e4c3d683ee824f155c2a785cd0aaa188c00587ad002a05f40f5812706d256e4b9787a10a550da600581bf837e0d84130c00b04c21e4ca5592f502ce392c86e8e3486c332446418c8912a23132130cc610aca372a0dfcaa315da2c3c58a8b0b2e0a3c2c3c981670982171ca1d8fbc824f155c2a785cd0aaa188c31a856308da3becb66872d09aa003400b95e5024e5c020bec00b0f5a439c1c983ea82bf153c04685570b9a155431184f12e96004c24340a58fe2002a037d48514b101460f284228017002c00d8e6f00de02949a5817d003601440f5878d0a9e0da46f1815f029e2b0424c8261295642240df8c8e84c3029400d844882bf006c03780a5269601440f5878d0aaa155c2a7815f06d20d840be8261002a1e84b974361803605f46f1899b0889098600d80a52696014431185cd0a55014600d806f014a4d2c31185cd02fa0da40f6855504c2378c1b08e5507f611fc0ee8621018e39e47038b99036231240b18425107a0cd40284261814a153c2ab855506d2006c0be8de304c211a420181b1003605f4037855b014a188c2e6848d084a42241a088411aba2d54a129224891b39247198b8710d23582201c01b02fa01bc2ad80a50c4617346fb84031a9511a6052854f011a15549a581ed00de188c2e6801b08f61ccc0a5848d144a291419a843b0849100e1a08424862711ec081414b88f61cccb1e814b04dd09860be801b07d501be1b4806f014a4d2c0be801b0aaa153c72a8de3062607ac13081671cf21f647324313803605f46f180a50aaa39542ab8369062618c455587971c862e642608163287217244198835120220fc2f690888627006c0be806f1bc60da405285551caa031c310854f0c46155c2e68b9b1cce39140b194390b9201fc41a93df107e100a037c313003602940be95b900de35e44c48c9f0356427406384498aaa3952212c621018e10942454313814a006cadc844913122b54052801b0aaa2c342a785570625112600d80a502fa56e4037c62300de060e4ed90e680df4d2c0f681b90c46158c3e784730a0a152c1f586350c46158c0dc87cf0c26141c284847318b256f42e681832a1a00a4a90806f262a59d4220c7832e0d046e03f811a87f710ec5358e0883cb0e840f2417d8016006c0be8e6e83070544259417d830605f2138c3552df107961d193a082fb02942e6862302fa0fec220946101f25c240dc8557003611242a7808d2da205e458e8e55018e29a40f282711fae10c41a38b990a7e390a220c0a5003605f41fd844908ea5b441b0c01b1caa006c58e80a50b9a188c2ab934b0c42031c73c8aab1c0e2e6472181b10f8e110462485c900fe20f49ef8a3709323b5475185832c723b82138c08d0c4617342b1863506aa09c42348f992c820d84b9b86a52df111a6ac1808d2d6a19bc286942e83cb518407d80f9037211d40bc86230ac618d41b597c90ef61e0c0f2444988ea153c04681790c4607acbd5962507be36d42ab894f2ad10fee13080a50a9e006c1fd4445990e274c4ea8aa1194232046478621211218c43e38501107a210c51688b511d2238c38d87190abe15847de89ff3089109645c88bf107e1adc201d5450385057e0af8af287f72c7472a92031cc905f6005801b02fa39ba1fbc84b11d655520bec17d0307) (q (ReplayFast.packedGroup 6 0x3b45eb40b5816a0a1a1e1c0c918290efe0498a74875b11642268dec85930b247b483d926d50e5e37e87d486db002c3108e1a86d7002c54e80c718e10d86044920e83f7483c0fd91c08157036405680ab08510d769018e1c85fb04a42f242eba1f20e14893426180160982157c2890016037c89c8261818a032c57d422784e60cbc7d1832882fb158c0be421599b2480c66d41d796060f1470a41d1a40638820b9d2031c3d051ebe590e4822f06c496a409381262abc0418af8812701fc03e8cd680a31e4c0b180928037484417691e280170dac08b800b2da20742005c117001605fc028801b02e607442388739087a326c5018107116e051c24541b582f211e43d38fd082e7045c028801b2be6257a0b4c173036a47f208bc00b02fe006c1f7409388860f0a005c36b00161fc40498116828f0cf467d409380a20854049814702d2380c0eb83df1bbd075e028800b2956394c2a48e610aa6075c7204093828e089c10a8093130e01446f58261069233f2130c1ab00a2122c5a388b901da20fc73190890a923962049c09300a208540d58227028e098400a87a72d9a1f9c21c82af035601442648b46855f03ac0768d6684c3115c1e48d76844f051c02880930016377c64d8e032bfa369210ac0510126326a0a3c14700a2006cadc895e828f014410a81471bbd0856028846d1ced051e02884c90126214464d409380161fc4049412f828e0db409741d3a142042c8b6409386d6024c08bc0511635024e0b48093042a074c08b83df044e09841a380c500a2377c7368e030876187c1cb426180a207140468a610295089e23d82890b39045e04981d3002a5b4c08b40618372018210ac36b012605a421881d1038a023423d805100162c6c5308e6106aa1ccc243826f0e2203943a986dd19f651dc720409386d6024c10a826102d20f7c1134261842a024c0e8828913f208ae1c78813021108560e88093002a0a2410a93bb044f014458d8051003611c46ef8e03087606c411385e30d2d085600a81b908e610dc409842881270dac049821507be05a210ac0931a4a074e0288e76830b5bbc683956c822f006c1f44093830a05a40288ddf03a6014400d84711c062c6c22181b10682122c45b88b91176228441f930f11be21b48448cfb0016014472984430f26045c1a081b114c6297c1c0822928fa0efc1ae826107fa187c0498c49017a200442e822b0f5e1dac10a422b8c3e1e4c11542618ba6053c9e094151c821d949bf422ba6fe15cc3d88683147d074e028800b003611c46d28e031636110c1ad81b10682122c45b88b9114222a4474883f286a0efca1983ff2112165417582ed0bde394c29b85491cc1061621880511bbe01440e884730f9e301c3f4953501ca1c5c398854b03a6462c1578d7504be2c6c730844306825ee417e8e5311022024c2f818483a7042412f8d751636110c1a08add09150746028801b1ff1045e115811682d3014400587f5172d045e0b483c6814b187c3108e4e80bf5454699893880a3002c3f8805f022e002c0288b210c660eb42de855d0a9e5b4458a8aed0f264bd40b3884d101a1304052411780be2b5c02881ab0a9e155458a8b0f04ba02962ab8b0a80a3029402f83ad0c3e002c2de80511546153c2aa816d03d62c54a208b0f0aae17fc2808b0b2e4a07840729517153e23ac03a930f2ebe24e2052c11703a2029402f83ad14f65b4468b41d1814a017c1d68a7b15ea2b5ca63843d107e22e4245833d156d029602f8b212b72002c02f81d103a606ac0528ae115ae0f7c576879329222ada0e8c00b075a16f42ae81d30c6606ac4c08b9d08da56e42a797052e562d8c5c681d10f26214c41684c10aae2e0a0e9c05f022e2cf455141179642017e08b805f03a607342a796d10aaa155c13041d3822e0eb44c08b9d014a36a41ef800b022e0eb42aa8e591bca4bd442688d71a061394256405f822e0eb402f81d30682153c6b585552406358a0e9c1d30c3e0d8421f977a83a711b4b8281ab0a9e3c2c0e9884f104e1554234947919dd11a6b8281ab1e16074c4278827109a229400594791ac651ac6e54361835660ec5a380c71e1603ac2a48d6280bf045c0d58d7b0aaa017c72c4117875a11a408b83610a9e56e46488c6b0362155464490891086238cc22849b12e50d8664e95b909625b441b08349096647345a24361993a5b442aa855706c22d8c9f894b486c306c430f91cd087660ec0638b88822f045c2a785550aae0d8208bc3530c3e2cf4255816d03d651042ff862529e6078421c80e5091622e445e883f104e045c08c80c700ea37e4ba6893889572cf425584cd02f21e9c23c9549277661ac308855703d24cfc322974685730ae421844cd9a8636cc3b78b628957187c68d8b5716de10f40d8983b018e12aa259cb63296a155c9f844b180a22dbcb688db30aaa058c2ab96d50df112ae2aa8b8888d3328c00583ad0c3e16f42558b9d0aaa155c2a78e591c8e39a406383c5093604c423493de89570eb430f81390956382c0d88969095b155c72344ab875a12b46f29461167e039425583ad0272031c67081c2895b002c09c85bd2bce20d441f81c3018e12ae2aa8e58892f04c4234c07512710eb60288b1700a211a4028801b135a15547278c951ce232742a785571ade125c72d40a580a202941d68b1700a202941d684698aaa) (ReplayFast.packedGroup 6 0x13450482e50ea60dbc0ef924d210649248af86e70d12043c1738059248e12241a88575110d077e5048753000e013417280ad04aa016485887db0912036c35e800d16ca090cb688c02810b001c02682e515621d4a026d6b704aa09248484007800e0134850808501eb0a2450489f705c902165048007009a428402092b5256e1b9c91c82e5015a036c345850f0a3e1c1c68592b0809b001c02690b9010a1d4a026ca09000e0b94026828901ea27dc84140f585122824172829913ee42da026ca09009a148428d851f0a1e001c17280ad086203d47bf8f7d249a420c92486e70d121c1c49b893f268a22344f99247083a077c8af96c7244e0ac6296875283bf0c6c0ef96aa81eb0134003850f1412147c1de87530aa614b44dc82dd05c61a2c15880f5126e08449a296c722f10ef685b90b31a160ac2026c00705ca2824056804d2c3242e2042c4fb010a4842026c00705ca282405683bd0512036c0158041009a420c85b89b70dce1a2c74343bd886253ec020834fa1060a6485b434d833e4702171d17d25ae5b1c9c6821085bb424427d808523a902ae1b7852d2166084442b888713e642c402cc3151dc5001e1a6850f1412147c02c9239256a4adc958868b000e4acc26e8516800f0164504834d0a36148495b850f24724ad437380d1000e45b428f92b1091e1a2c01881f70156499435996c705c6218c1c088c5120e12a43aa87690ad64ff495c40ab85ca28241a6851b0a4201647ed8fd90a1e48e495a92b70dce034414484490d7a001c055851f256202b43fe9527234e0b7442e88cb26ce4ae434a834f0779112618a841d15850ef6b3987e90fb62f1216ed7552ff60e041c192b9254e0f2cb484233a6261fa45ef40ab892a281a003c289256a1b9c7ec8fdb05ca2824056800724ca11249898ac30c26107405581b926f10346345969f133101661a68a090a42146c28f850f00b2034421882330a820b74925924909ce457a16ec2990ab64b6c27392d681a32824290851b0a3e143c14480d125ba493c96c82c989ba277a02cc34d1412148428d851f0a1e016411982dd0592457a16ec4310ab60b260878a7e8507122454242338862150461d82e5141202b41198f7d249a001c373922708920a0c2948482846710c42a08c3b05ca2824056803105324014803900325ae1a44003927925020a0c4318529118a129426c84db09064a0443388b305c203942188a09015a0c6c22496730dca140c38c8489050a545c1f988ed08ca118c0b383bd1019001e00396a30ade06e49b54059869a2824290851b0a3e143c17280ad0512034496f924f0d16266442a885f10ae4d1449f88870c921c1c372805924f60b242b28a7e80b3402c806805904660b7416992d3083a0a1a164cab105c9034614482e5141202b42bb8f7f1efa493492486e70d121c1c49b893f268a223494080d113e6489c8af82c9248d15de14482e5141202b401889b710aa217c42b9345127e221c94080d113e615dc1589005201249e496882c98ade0c5c20e81df83be0b22273c4dd09cd0d361a687528adf0c5cb85434d869a28222a0d2df0532493a1a6c541069a037a224c6b305a60c6c65388652ce50d3e10193112cf90a0e21882e5069e4b7c94082e1089221ac372891105061c8c18d87db2ce50d3e14c924f0dce11221a6c05906de0b94144834d24724adc01889b710aa4d14b6396dd22da0bd4957856f23e10d361448581069a160c8bf924f05be0d3c018934d136d160e9408863268a215c442899901a2457a2c0d2df249a4a04018938d136d0d36144834d2492493c34486e72502218c2bac9130e090d3614482e5006226dc42a8857268a221c94082dd25a615bc90842dd89120b741a645418a82037a2add16d053245f22a0c2890aea15042ad4565806226dc42f893f0aee043c95892b50aca4ada2bbd17922fe45f42b2c6911e25156e932922724f249ec8b28999269a03422a0c28906de0b942a082d3062a156c91c924d2492493c92386e70d1212249a9455b85a600c42b289b710ae221c2ad834f821e0d3a2b2d17922da45fc8bb8211269a27ca2a0c5412472493c8af82e7176d150614480311dc6160433e96a10aca217c42b893f110e15042bb45819d060f5c35e824300e201cc1448565156e043c6568fd909d216dc3df86e28aef4ad49bd92b68aeb0a241728ab124ca489c93c927b1332215c44389f324e647542b7c31b015a07749ca4565a2fe4c748be455ba56a4c7495b454181a2043c96984892a0d14fe18386fb0546571229bc6a3102d14ce03180948a5b019c271452b85aa08ca28bcb492ede2222284c19f03e91416277932c89e3095c16a86850d5a20bc4978931268a215c119800125cd139e019868323d6587444444e587ae16da253c3ed012a13ac27c84a689c7010475d4449a5025d3c22440d1821e034215bc69f056e3d5a26ac039264a1292067c67f0a26033a266c69d2a95132653f8b2300fe2eea259c7b709cd12c62a78100895b36f46ab822919bd12ae23d873304dd12462b88a7681bb0a2406e446980825572205c7310815114e22990d717e6111c5f1445397da300c2298be488b305b424844578dfa5f7a214ca7516e2020459c40f195a2020c55340eb88523c5c07580f115f910a654e8c7301de31121ffca7901022e021ecc3c9151603c454043c981d6)))) (q (q (ReplayFast.packedGroup 6 0x33e2c5872d0e62023436d941d0f361c9c17285351411027e04f810b019d0cc60018731011a15943cd872d0e4e01e495a92b30cfe162c19884b309ae195c25d916d2802599c029809f05124ac428984d48b275e4c72041d383a644721a5c6990d464acc95c87af184106861a58bb8831f06840c785b68b1707fc10182e48a6b02b43dd85348b0b0e44a0d458385ca1bec6a3458187225d8213bc2770d9d15de3998462816b02dc4d580b480f32f0c03c8c008aeb18d432185552c990d4e2ba8353152115d65e88bb9067e2a122b7c745000515966008c210fea307a2adc55b04920944925455ba44e095c93b453783fe14da2a0c46d131d12eebe1865684ef1cc404681ff0db6121c396941d0f7612ecbb0801f04ee0e44bf445218bb2139c02985d925d2011427340259606009458d451b81d6454228bc1ff28025aca282c63b30c5139ebe1946c89b7271453244d98d7e1cf225dc731011a1cb4393943d0a6a121a0fbc1f708e10a0e1418b0287b71cc4046872d0e4e18e41b4943d283a159c1ed44b3820a54d44c744a78952043425344a9a266094488244a7a2f609448b244a5a41a09448ea42d985b245ac16a916485b30b6441b4467a0ae0b6484d429985324542118d22722be492c340925080ef1bec361807683ef08c419e81f684632c0c19f846482872b1c8504113808a3f9201ec3a70461001e28985052561000e00381ff0ea6000c25285550a92023423340238046036a01ac1131c35000e003875300064ad425285550aa600f4001911d000e1a64b3f91a7006a4ad423184830bfa183400a8527074e0e4402984bb25724a9c2b586870285129600180070ea6141495892b5007a0cde88e8513182500f61b792b10d3259fc8d3803d0d12012c49197c307224ae419b92a688cb07dc67140038006001c0ff87530aaa152404684670006155423244958096014c293446588ca30041a481f689231f043cf83e680d70404035935c89074f4c4af400380061d4a23bc4772a9111662cf85a105cf1b24ad64033816215ba002c3e50131000e003803305ce0114beb8fcd0d320a3c0ff84fb0a66000c04a809900d201941f28004889307ac22c400589f6026437194e30892175c40797351da2191c0ca8004889305dc224855888cf5c0c231cc010847307c3f98c2287a346d486a851323610b9e1e886e108460f44003869900660a3c99687bb0f7e59fc2c382e7162e120c756846308ce093c55b4467a4fa49d42b8919e85cf4cb434c967f077a1efc3dd85870f6e1b542ac86352b0a0b9a211c3d1000e00cc3708699051e4cb43dd87bf0f6e59fc2c3842308ce120eb9290b288cf1eec3df85870c6e118c55b824f2e4a49d2231c7bb0f7e161c58b82e300b208cc63183e309120efa211c699265a59fc31b83bd0a760b9a1e8c0070d3200cc14781ff08c60f4426b84ef0aae10742118465951e2a143fa8a8c88470ef45588464883b412c85b90b9083a42cc21186e70a261a249b44465811a044488290e5049e445c243912f0912240a1e8c6992cfe4cb437194e30ab219ac35d8635158256ec1738b1716060b8c31a86e30d76538c2448c630856604432283ef07a2203a173c465209642dc85982e70a260d2470d446582223b4489890e521aa44e4c08849088c71a640ff854f0a9a1b8ca71866d0d7611264af84870fca102cbd4831b08ad0ef61de904b021a415a147c2cd051d1076c1b904a877b043c08890ca8473044485c40338ea600cc27d841a82df025404c85dd02dd00ce003804b2dd608e406d80a9065a02143a9836f00662eda1a6c25b049e49da035c06b020100cebea8699006642ccbe1967f072242ec8328e8b215500cebea8699049e49e493a80330d125f0cb3f839124fa467c93783378ae2050a173d065217642cc2b88cf483ef07dc67f42e3a01e3fec2b88f28856321bcbfa4239800e012c06f80db002e007c01180a90ea61af45b28243079e08e214cc10f20ed0a0e58e87f5163508ce35e87bf096507de3fa8cfa82cb1af422083d707c25b1207ad09b216e26c482b408591320b6c16c917e80634a6c16d92dc800f001c042803102ca4994b3d92b309f603d404c41658062019c5048041010a024407ac19f23e100c60038085247200c414492b705ca4284125926504b24acc02c92af0fb63f6c35e84411fb2282405680f501b100c60b2850f010a4adc1729239000e4284125926504b24acc02c92af0fb600c495a86e70d16282402a8707070224ec991851f256212940408a93002a1fa20b2c0852142021495b82e52472001c125926504b24acc02c92af0fb63f6c35e84411fb2282405680db01eb00345b283d72a9213a454980811815021604280f5010a15041728007009a077c02c96730fb61af41448337068a282405680d904662a4c00696d1048902160038a09010a0ac43a984fb01320a641a640859412021400382e5009a077c558803f2106457c08780590506491a01fcab10d96143c0fb8255216e42e474e90570dce1a2c38382e700b224dc49d893d127e147c85888b1121a4c8c44690b30fb6122450f848f007e1c8c38f8351094a03a407380ed0d5e16ec400846702ca5492042c2e5141202b4b0c808485bb019c02084a68533067c9214085800e021492782552171077e0ef908304b6492a0efc25704aa42d2042c085000e) (q (ReplayFast.packedGroup 6 0xe0495892b9234e4a9c141807d05fd17064af873303ed16c600285b124ca489c0268509248516c6002853f0b6214fc28491c08b6309242d4c50923e114fe02688af247109bec0881f4818b17442ec932a815f17f4aa0401b819a2d62002c005015e031400d829f08620d5c1818305060e09bc74781f105065ef42b2401b803613465e183d18016338a174c00b1b810316057800508c6002c174829f08622c0c1ab80c506060c1c89b9387225d0ba648f801b8ea2006a157c16d03d102be3a484d1015e0abc002814305d20d540ff89fd08e260641e844d1815e0abc1aa874905d21352215c639008a12ec0b740af800a0abc1aa814303fe02bc4fe84d508e260643a483d183fe2a6c1c88219074e1164a4140af8e9202ba157c00508620d5c06c82af123e1ccc23d861e855f0d5c002814303fe10c406c818b263e0b4c2d482af061e03f41e880452aba55a40cf962487a3050c0ff843101b2062c98f82d30b5216f41e8946f09a20c4c2fe860d0b4216c434c852709fe15621e8c95f08c6002c58180c5226a412c13180810c8e1b842c942af886203641ab8143263e16f4255842b1eae407c351838100a6257c23180350f5a0f941578d8d07a2026426b877488570d5c21880d909560b4c0a1931f0b7a118c0058b03018a44d482582630ea2191a06cc1f130f5001600280ad054614fcae680d900821d440a283570606187a002c005056a0d86025957d2a9e037c10e805388620d5c02984ab013707c41b04053a63e257c39d83e51b1a2b140fa842a800b1d24002401b828a142432040058b82014c3a885f3153655943cd97951d1e099c30880050aa615342ec865707c21e0423e83e526b6026c0fa963529ce58ac0f040059536006c0028144803732cc057802d003517ce26a85f3123d170602985c108e1014e1aa82d308621d4406f85530a3e0274c4780528c93426c85b829520951916020939c8b2301b42c8461f923e3a3c2324293a49e0a4c94f45458b3a4b748bd82f9259d03c65a680f114e5109649b893b10de2164134842524664a6c12c8210884b1514212924f2752457a2a2d2dd275245ea134c5452171014e32280530c3e09a426e90b68c3f098c30f9082813b027496b4647a5b64a6c14a91328c8b15dc96d4641a3824754126920c8c4b420c85b861f8526426a177c2f905de4a7a30ad29b05e24b3a303cca9196a1fcc65745f98c061824ae08ef91dfe019c2fac09502e213e4b7645f3828a0f6c05745e5a52e491c14992d08bc7239448145dfa26e444417990ca89cf011477f8067012e139a2e0c0af05d30ba4152801a8b7b4b5c8988295253116a692e9279220a255493a459f8bba0f9a2cec59d04b242e482b82f921611676927915f05f2491a2ccc3ff123d09e64a4823f048209e4bd4865f2ce91616058836889871ab434286d12c625a620a2c4c30289115ebca84572ac90a768be90cb053a457a2c1d24725a20a74897458188ee0c243b9824480a7014c93c4577a4960a4c94d4575a8da0f943c544c389860934129908284d34b7c96d924d253a42dc93c868504d115be3428259187e10922a2d09b2752415a1ffc3ff14f6020cbc98b0687ff020403e979307fd14d61f18f031e0257c228ed09b21720bcc82b44d59ab235d43f98d7a8987492c85a824b24ed0bd62b1851c8037006c8ea42e989860bd493d82e9253d130e94b92d305da49ca205c4b30402099c31c840b2d9a1e9c0ba87430b3e1baa205cb3104821e9420544b384ce18e4aa487eb0b4257c21edc9b90a9a5fb21b4cf972b0e540a17ac2f505e249721a5c6e70e0a2514345924a866f15145238558859f126c5624277899e134c2ac4247ab7259f43f44143859e26ca0a0cd2f013102be057927b24ba0bcc8b240af815e130c176917e815f4a7c17b916a813b4924149929880a7489c149925c8007014c03c92b5000615bc95985570aaa027439980af2a12050c9968141158e4ac488e90a10a26137460240af80060274399872700a615bc2a7808d0aaa155c03c92b50b16050c1a5932d287a4ac4057911d051e144c2598c0d17aa2a24077916c815f155c2aa932d25621cb42a7808d283a1ccc7ec8fdb0096408c06d8575015202bc9a5864117a60f6ca2441438e5a1ccc95982e51412160cb4180ad08da06bc06d956f001a01049588247214224d426e8bba813b014c2b7854f0aaa155c03c92b3256a000c1b4932d2562050c1698337256a19fc02580df2046036c1449289013a4e220a1c07900a615bc2ab85550006153c13b8369265a4ac42ea92b3256a050488e828f0a261bec602873d09ba050ca364141a65a4ac42ea92b50cfe012c81180db2512005c054916d0836139c850824309ba05049324369a5660b945048077083641f45e143318b9a162213bcc01019f3dc4610409f96062c743f88b2080a7000c2bb856500f2162c0018463019e135413b911d051e027c352805326820da4be18584813f01e4959856500061cc43cd92b525620cc4259855322da027c850804501321774b1d42778f36012c25d963b0bba174413b8c1f1786302460d8b2913ba185c041942717d1145e3b880da89ab01e42318003019e4acc2c1846d1f4e4994b3d8bc284ef07bc8f840cf8aca000c393858b0e62023436d887f019e135413b828e89ab1cb4398808d0db61c9c28b85811245) (ReplayFast.packedGroup 6 0x19c77f86730d8e1b14019958702f203cc375800f09f20a1c04c818f27c900ce0f8920e80571d2404e8053000a0c040158075008e0154019934f078202c433486c70d8a0a1c23593e5037207d4c0883cb0c12109a02ac075008e014c002830100aa5eb400b842480ab01d402380530ea200149938301094e247c1e78544808f014c3a88005264e0c045988f97047e090413c80710cbe19ac36284d512be247c2a280e307a6356c0fa81a305ea15d2015c053013a001418080c5005600cc9a785850cd25f7c9f2806903e900ae04e805305461d440628289000a4c9c180802b1dfe090c8259083217242d400b97ad01b2217c49f834a8057027402982a3018a0a240029327060219a4363823d01e200ac04a809101e6099c4bc402b801e00ac0238043050e51840f891c12422439490586e70a2601541e5962681e701a404840f1813a014c3a880c5000a4c9c18090b5084a135448f83cf0b3903660298005264e0c04c0683cf0b3a1352062c00500a60c045988f971df208fc12082791d4242e474f905700e21b1426a82f9216209bc1e9409d800a014c180835680d30f8c4af4057808a019c2fa811280a71d2402b835500d2001402981430ea2401480480d9216e03147cb80f107c6027206cc06702260114127809480af1d241ab8069253a4b7c3768431000a014c0a1875125b644d405082d306120c2c06c82c92cf245f40e690b712ae015c08580f3128d01a63a4806881a3025cb1d406980d2079c3a8800500a6050c1aa80c5269e3e5c078852107c603442cc40f186aa00144af80d1811612ca062c143000a05dc06880f104d255943cd8a9b0c1a184410b80b9081658ec25d80c5015e1562134c5df000a118c0058b03054a042c0fa81a30a6903c626a956501e2195c2fe87cb00790346002895f050618e42598267054a0f3c0fa81a32be101a60f3800500a6050c1aa806900ce044c022809509ce3bfc77c85db02e213ac3629747052501a60f3835505121d440028053216a412c1348f9701a20f8c03440d181a211c2134d0b904d2147443c82d9127e2f74063844483cf1d442188053000a050c98f85bd0c8e0b2414a84dd06ae0364184830b0c7612ac177844103ce07a40fa85ff0c1e149c4af83e316620cda177c95f0a42164a164c20100ce044c80f8f891eae197c77f83e50b02257a04ec1f5241d014e029809d0e920d5415a924d05124014804800525be1d4496d86ab023a42dcae08645049f3bfc77c817109f24efa08ec2590ade1eb4232409d894a001404e86c3061a090a04ec0530ea200141b092db01be143c21892df0a22154c04e8357253a1bb416983090c8a179408e90b680a71d2402940d1a136034485c40538ea20014029830b01520f6c7cb83690626093c253891f05924b7412c924e85930f3c30a825924660bc4923424f800a0c2c84d90b909aa0346178824e80a71d440028053056a0d5406895c11df201042fc83e305275b344af40d18512001414982ef084a2ef4287851f0aa603c406892dd249e4b6412c82c881e303c45568470884b001429c84b285df0a2414982ef177a143c28f855309c6034496e929f25b219fc37484250e0d034637384ef05e645ec068915e89df48cc94d80d184b20342271c2d90c0e2f74040800b1aa10bbe1448293047e090c35484a705de4b74927856f04b21eb42f142ef85120bbc8bd915f04b24c72177c2ef05e60f3c94b44a785b2181c5ee8f9f00fa002c1f18b4a8527426c85a82692172147437488790d56244438f87d709a9014e3a880050862037c28883570a1e154c16983090c8a014c2bb8293013a179431286e7023b04745a4405381be553c0299662894b0034c4943bd85e213520e9c3bd03a5123e05682a92b99120e06397c6883b002c57f8a75162e04e481743ed8fca5e74a1e43bf92be1ccc2384299853247c21a7c34f21410c4e15a95cc849f093c85842ff85ee620214ad04b052a426a16ccacf00162a02152d0e502164542127c2a520ed083616f933b076907de16c9448800f0114a7c4005800e00141e8800280cb1edc3df83ed29b205ba016c20d04a2093c85a4007800e00b4848850923a900b6002800724ca16c4001800b069a0bfc34c800524ca162c4af860103ee0c4c0f891d4800f16c400280030016001c0168065051e10741df87530a7a129c581441d8b5200b21dfcc7d2fad019600385b1000a00b42d480650a121292032cc7d124500b62c58003001601941df8251049e42d451a8b03077a41dc0168745302642c49c390b8877f000c00590a104a64acc17fc6e103f32c0c0408e1480cb000c005806504a2093c85a892307ca01a60fa907680cb428412992b312461b841f2809316e202041df40078b62001400382ff051e07e403287530a7a129c1414065808a1a6427d809529c6019403484fd2e8e120a17fc0050b62001c0fc82ff0b821d4a17fc0050b5e1d1427182a9165e07da0fcc5a9000f000c0fc800704a2093c74f8ea1216a1a643a2907703ea06440d1880f09ae13bc20e400780163f6c7ec92b52142447412992b30d3247c40fa81910346203c2a980071c3507e60fc804b05fe094412790b7216a16bc491874506de5f0c1c88289055242e485990bb2156426c35986e7091e1a243ab892712764bea17fc04b2142094c959869912460dbcbe1967f0722))) (q (ReplayFast.packedGroup 6 0x2adc56b802b0dea034476580050d7a1a4c7738e831286021c3d1801700e21bac14387b9141501a602c80ab005a000c03480b914ae1194002816901ea0b7205cc02d040201a414182d303a6019c300895f077e18e4b688267048a197c36284870fca0c543068611066602e4089804500524e740b585db2d5d051e1ea84e481eb12dc7ec4069815600b4001806900ce03d40bb814701e6247c0b4817129ce05920b8c06707c61774122865f28da0f94bd980d882cb000c016806900ce02ac07a817701e6051c48f8169013253142ec81650f3e0f841ea968b0f825ecc2db4165805a02ac03480670132051c2a980350122010c2ec824502ca51b20b4d0011fb6095c7bf41658eca0f9c3c08ac503ea118c005841d16f604e4b07414781ea019c31c826708ee3a3c3cd8315009a0ccc06c94e681eb019c18c8fa307c6539c089833280d302ac001806914ae03d2034c063015600b4034800506660c5430f40698156018c0bb802d0402000c34f814709565b44747978d1a562cc418a87430a42156438984d103e210c403491f0828f074c012412f83a6295c0024123859e164a08ec005196503d600284d081e319a438a406980d2096c06fc0df2095036603385dd3045034637a82ab0d3e1b3a058c00b08450276022822280d34a6c146913280c71d04001405d96062b8453d8489042500b60018741005900f62e887770f8100b601e800300ba0aac34f802d0cee01a202ec00300ba1c44016803d00c601de03b8601010b115c18d8e8e80ef1bd4101943d2cba5ea4b2b4063800601743898711007a00b402c86f5040605dca1e87e5283a018cb81827700ed0176001803d005a01a4058805c80d30624adc95ae80bb000c016805900ba5e54031405d82ee10c4001803d005a016437a8203050a4df403187ad2e0601a402e87150aa64b1c0e98ab680c70274232405dad0219f434d88a7010a018c93292b722da017417f4063852e08c2016c0590156018c01e800305561a7c1108045005a247a042d11d220a1a04865406381560164034891e809b0114068403d809a00f404280630f36099c2154063809a00f402c80850006036403184db008a03c4079c0450d3e07fc1108097094658ea078c6e1012900f602c8085009a000c055802d007903660fb832d09a900f634f81ff123e55942fe87cb1786002c4f18d2b08b200f4a36402d805a499401680d881c708e489b40df851a426a06cc34d2121031686a91310ae244e2042c059010a0132055c74b00050216001846514ae0a0c04287130aca002c70d80c7223a1d2c25440858d3e10c41108345008a49943a5802c80ef50f4173404d80b20134055892d000632cc30f891f08ca07dc04295652f2a1f0c3a58523018a1c4403b8341156d01de21c807703ba25fa062c43106760ce455740ab80b2000c04ec74b00d10216932928905da4ada026c059009a24b419584390006247c23295b908f655943e196770e261c443a58cfb0f362adc4f489e719de334c61b8d2b119e1b242698cf280ef1e6c66f89e119b2278c5578ccf185634ac46786c909a6336a034c55b24ca59ec959404d80b201a4163804d065a000c389965a809b14fc026926480d3016419684312bee048c29f8875244d01663a7800280a75f540068b64807f051c8f8402b810a0a02011c6c52e7900160ef92392142096495940038056001401186c30006002c4e6803f0e621ccc12089d103e2146a01fc0050046273401586c30006002c01f828f06323bfc029403f800a008c361803f063201dc12185491779015695884dd256500fe01582e5000a008c4e686c30006002c02a8eff04862ef401f84d508ce428202ac0bb000a008c4e686c30646015435286a312be0164033811307c6091202cc95f0056000c0058b03053207d40f8816d0bba065c0f4858703522b147958e2680ab008c0258005139a00ac001800b0402088c40b8fab0ace2c0c4af83e505ba07d414c403387c2257a011c02b0ea6008c002802b051e28245588003001600cc029c1d3160500ce27d80452739008e0198023000a00ac3a9852d04022ac40bb981305060a640f884ab13a23a0a019c02b0ea6015401180050006002c019803f00a62ef477340558db6257a029c023000a00ac001800b0ea600cc55881770a5a1af4100803f01be2ef413a8b650f4619ec2b38b03053207d40f881710c7613a41f186e2807f154c48f8055160500ce24780ad0a5a42841a7908321723a7c75080ab007e2ef406d8b65009201641e59065216242ac1c187db1b16516c34a8164804700ac3a9800505ca012cbea86990a5a1af4100802300a642dc0198069112e4d3c190818b2ad204bc0b4406980564ad4001800b22fa043c581402380d202342a4802280d31af4100941d07da5b345de8b6480a700ac3a980050a5a1af4001800b00a63b9c9a78bbd1606154c26a891f0b26020428e405380561d4c00282e500965f547d582010d7a1a64494805302ca225a029c02b0ea6001417285af0512012c296836f0006002c197805316060a640f8847516ca2ef42a9891f00ab02042c9405382ee0b4c10090a101ea42e4859887910de1a2449f88851e260d442878299177a036cc1381f116ca007c32a40478a82072a015c74900564b7c0028053264e4934802900906020d5c144875125b61aac08e90b7018a) (q (ReplayFast.packedGroup 6 0x85e0058e1a835b02ac1f281ac840306ac0058b030e1e37020f2c00b0226015c90d41ad84021554015836d001607942ab81ad14ea2dcc0638b7116e629d45bb85bb09362ce404093df0a9e2dd20d6c1e50aaa002c0d68e4f162e36ec7088cdd0b92058c3cb86310016425c4198835107e153c8448e1d0bda50fa0d6c55506da0e8c09c83810016155404c809307420e3c1cf906320ba41b43ab868f0359075e00581d6835b533c0c081ad036220d41b3883f111e070c42a82611f9108061f080aa804b16ec01241e981da5df441081e883ef16ec040802483d30324bbb402b98462a4401580d10156300459481e9176a07dc2a78c1683ef113407188b70426122a0f4c4492882155c2a780e50c460f946048c17183610cc54f985700ea34b20d4c5c910765cfa015ca9101a202ac015843303ca07a45fd8c030aba16fc318855717ea01fc24d83e117ca1e5c0b18cab035107a60f48c1d0b7e0f845f58453178a0d24acb909683d3306c2df83e117d22f0c1a4807d19cd00ae0158c008353153c5fc402b984603440158bb50aae153c60495d1182d00ae06880ab03d210dc5f0802b0c46306c8f68557181100ae5f081b90aaa18d42ab854f1812305c8f685c900fe14042608c1b0ac606a43bb877d005607dc100821386922f0a100cce709162fa445b946111d253fa0fbc9bd0872122422587db17ba260c1aa88172df507a621783e10aae10c45f48c09068e058c22389ec83cf05fc03e84c881a31554609401b8ad6002c09c801a8173237447840ab813e155405580b9019e2ffc70c80d1269607ac63c92030a9e387a068ce2d17fe386471181e718f2480c0d58e1f21121c3c4208dbf11f2153406883df2661079e5ff844901ca155c2a78e131c3e126c7de931b308902e606780b91c5d06560ca935483bf031c41e88dd03865b64c2241dd9c9e360cb798c708173033c055855501724d2c0f58c0103a3386c63d854f03a107060d5870e8173033c2aa81c10aae033c05585551802386c05c8c7b03561c3c0e5c3df1b8102e62aa8449002e153c0728075017107066008e1b1c4a120c6c441a99f324e8424c813111b25cfa078ce1917fe2de409c83c50aae384a055c0cf16f6033c2aa80ab1802386c6c480c701e258420d1c54f023902ae06785551c3602ac0c7c1e5001102ae60080c7015603c603f855701e1062626085c70c66059c3c995d3261905de2e380ed291505a64d68c1882cb3084097c00b1c55047660b800b1c41044e63d800b1769040e60b8be908fe2f7207ac9ad183503ce1d19508807f271c01f40f19c2a391c3f88e4281c7558c3ed977c81bf002c5f88c0916522a4460b8bdd00fe10f41a080ef1f21033e00580ce81a3386470988771c4502e67128e151c422a7c70d40ab96f6300409c94a8814f20741138028811731d40058bae810b2a740058a7c80d331bc0058ba880c72be40058a8680bb433c9038389237d016683991f704b246f201fc03f10e2370a02ac0551c5d015e63d845f1b8101561d68c7a807f288401f404d96f6260463d40479c2a049c70d403182c600c201fc22f18b500c609c955b286d00b63c994e48057105c4c540258c3a34a2011c1b11bd9005e1d08938801326b45fd400380b200b400b80030012008c7cb802507b60ccc023859107c6153404c4025a69e1b140368ee71f2e27340268fab12be099c02b4023801200b400b806d04020c5c190802306663adc8a584691372176c012895f2da257542da96ae804b11a41f184690402452c75b80d8804700b400b80090642000c01296d100465752012c0452abe01b44af84db01e60f8444b4009805a005c4e6806d040200249a78f971dce197c3368025000a119448f8085164a58341994025805a005c4e680091f2e00ac001802d002e01a403680091dce3e5c9a789cd09aa257c48f85210b26022c1f0908d268200c402a40098006005c01683210012295c4e6861f0e960012004c02d002e2734012847712be0f84012802d002e273423b8317066608ec4af879f09b60c8430f83b305a6080400188c12abe4d04144871326ea013c01a875507960f8c01f803d158a017494492af223a4adc95992a72562028437683f50d561284004405d8156017201fc95f0dc21eec3df859307fe161c16790b2804b000c00b802d062e0ccc34f832105a6273403682012e7a2d94336810312be187c290802507ca0ffc85090b900c6029a012c003005a005c0368b65062e0ccc34f820106425cf433681030d8a257c2908b3107ce23042ee871328da1564bd98637302200fc01240ab81c6029c088825b2265029e85a904b213642c405087db038100c612d803080ef00440248932808f5c8c388895f008e01da043c123006901a6155972280c7037c850401780061d3c00b402b879e12ca00bc01700d200b477f8ef90d861b1c031847112be00ac13397ad300a25e49634063805a005c0348eff0d8a1b1c36180671dce3be41f1804d0132539cc0285d906665eb41e7891f09aa029c07a8146802f000c3a7806300d2000c00b81d31d26295c3a5802b0239005e14180030e9e005a038c65f01e1005e031817700d200b41008003002e5c0c03881d3025e3a4c0158cb280e3018c016820102ee000c03480172e062b5c01580d1000a2ada00bc01703a63a4c3a5802b025e181a00bc1770402) (ReplayFast.packedGroup 6 0x10c42178ded0182044c600861b12b22dea060c0c1039603043d68069086210bc6f6808b1ab22c0c0688e252b6a2c0c60081b10fc6386c22787930b86245448c88a111ae338c11483c70b2a154c70a81f92ed50346600861b0b8603444a59767008d03460a78c01085e37b40d88917107e42240688e1a81831eb46008069086210bc6f681b10c36005c5bd8b0303ea61ac6e081632786078c70a80f5024e386c844930729e9022e00b808b017b0234713408b8fea170c3d6808b00d210c4089842f180237b405e96d11b8102f60b3845112dd022e00b808b0016307c3fa808b811602d600b8e2681171eb40348d19140218b42e18c011bda186c0d880b5038a04745819419122a245c48c883f261e071c0e49089026202ec70d80d11c4a0f7c6e0808b0ae61264a378713015d022e60081350aba15c43b3876b1802030405e88d711d206c45178a3305a61e4c07885ef098e1314298810b09c2022a078c8a9116a140c1b8887304d6101c20283b72eb62032068c5d30746505205ac7ad00d234645008ded180206c45188a35002e2decb228dc102c6078c0a58008811b002c60f406980d201f6005807c8117154c70a406980d2300400b8e2718f60a2421a85c32b7211b46ac8d091b8101f600b85648037053c00d4069851208ac21a40318b9e12ba015c5cf1369006e3139716802f034400d8017002a00c42a7800b0aaa18d468c808d0bae03c403e8177005603cc04585632696188c2ab819502fa01a40b9879b0f0a2a6c0a696a50e4e1d2419880b5059503ce015854f001603cc0b98785029a10e407581ab292a4f1c0e740f38a9e002c63c8c73010a2a6c0a68717188a30ac19f97b880fb005c04680f10036175c068800b0062346400a854f0aaa18d40b4817f0056022c9a586230aae06540be80690866153c005846d2b7203ac03e8afd15f22b9456785c709823ef40b3879301e501f60d5800b240642246dc8d53293e20f2034c557002a153c0058c7306d6021403481df00fa23a438b8fbd2d9a1f940758c5b0f4256e41aa837918ca0d6c824810f223505fe00a854f0016385c57d8c7101da06ac2ab8e0d157e06243d38db682d3005c04680f101a215542b58169005604fca3d88ff108e5bcc1b581c282d3002c0ee40f180362624219408d802e006c1d48432802f034400580171462023200bc16501a2005c078820101a2002c0188d19085e153c2aa8e171bce2bec2ab8e0d07be171c5b38db681e3073400590e7135a26045bd401781e2005c08940f181a2002c0c780d100162dec0bb811301a2002c0188d19085e06d4068800b1bda06c46e081ad1605005e2ab8016806300c49cc402b8a9e002c0158ada80630a2421a803101a205dc00d80f102d2262410081d682e7002c0b98b0082d303440058991011a2de2078c03101a2002c00d855502fe060c078816914560232078c17f003600c4068800b0aaa03c44c081d781a2002c4e4808d18f103c6c2180f1160100c614480310869022e0eb808a806300c40f3817683af002c0eb41e78036034400581e70403153c005811d24062c0a0f3c11313122dea018c289006210d20d6c1630ddd00c60bf87ad02ee0344005801b0aaa060c00480cb08da002c0188dc08307188c0c1408d8036153c04681ac82ef034400581198aaa386a068c11901a2006c219846d02ee079c547840105b229f45418a850a9e2a2c1a993cc83cf04640f38555003603442198177002a153cadc8201042e0f640b3822f08b640a408388b72f822ffc1138bf8845f2f6c5eb82278f3654b210bc01b0a9e034421995b903ce05dc00a8ba717662eb45d195650682110c077871710065852100cbf7175630345ea83412799079e00d80d1086606162368be882ef610c610411981a210cc548801b08da15542a795b9182604645da83c902ee2f945fc8bd10f26059c22d855717ea171c260943b2b1d05de5e7811d2efa22dc245834117b9046600d846d0f5a03444b881eb07d503ce22d943a81bf126c2dd84c10309034606f854f01e604642ab80d117e2305c5ee8c09180206cc12e40f38036153c04680df039a1ccc0bb80f32e061d44a44417781be155c00d96d10a9e05dc600411980361f3c08c80f30e8a559208cc0df0036153cadc83d908da155c08c81779842305c5488c0902ee2fa208ccbff150a2f945fa818917f1037e0f38bb50aae037c00bc01b0a9e32742249607002d037e00d897101bd00b60779025106620e445088e9104e00b4b0a82e1023106d600d81b52b0e2744b6896ac83cf079c5da81eb01bf006c0688c01138226f42a785570402037c0a58c1a84032ca46008a910a9e155c08e80df181212ac03f80e5153d079e217801b0456044a0d6c0f327a20e8c1c7941a815727c446e407db0a2077a03dc1e709920204593402b801636149018c52803700ac0058e2f00f600ac0d680ab0aaa085c00d83e300f9006e2aa82170016439c2a7801b0116075e1ae8b168037155410b8557003501f6100811280f706b4219807b08925104c2b85570a9e188c37f407b835a00ac2aa8557042e006c2aa8217086e0a24005854f00f62c0c0058b7b018e01fc00596111b1101ee0eb800b00c62dc46c08e0f018e04dc0e195392c222104421876500fa226c471838d00f661120ebc00b1b0e2ddc58b8e1100fe228a00dc01b03ad))))) (q (q (q (ReplayFast.packedGroup 6 0xa24a4242b1851250aa156d3f708610aae7e2843085530a2476642a78512407a152c28911810a8e14490be853f0b0c218429b856610c214cc2c508610a5e15f8430852b0aa42184293855a10c2146c2b50861035e06b843085170a7c218427584ea10c2139c2730861087e144821e84430a24110421d85120872143c70d08610a161aa843085070a2438a42818e2210c2093c289024d09fe9a5938f274100ae015843084c749cc85892cd259e098c96842279f46089a13ed345056109e694a80c5053646d496b857125c107961fc951e83bf07940ef402b83ca00aa053c1e5014d09de0f2850484df0794695401d83ca00720a4c1e5029109ae0f284a284d30794bb0426783ca508a030c1e500c109960f2848684bf07949ba425b83ca616a127c1e5290508ee0f2981284730794a17417583ca05d20ddc1e5037508c60f29400845f0794a1e422d83ca4c42115c1e50cf500a60f2802883bb077491682df22c1089e5b2875284334be4a309690842f1a6cbcd420d8afa18a2101c74f02850806518800b137907f637b80d083f3230410e804b051d079e00a981c83cb28d400589c083c71da49af414780e6051a0efc20311f907760ee922305e6456a0eec2f705da45720ebcc2b00162e7a0e7d687276a40b20e5c62706bd071e3bb8a0a825f04bc0e341c38ba64d04b2894f906bd04be0e18a9708ba04ba0e3caef154a116c56c41c58bb2063a0e1c45f025d06c6050933280b32e941148ba2809b0164026906f04b6471a0c5d785020201ac00c98768313090474195f10cbe1e74bd987c082fb03b40c4414f8ebe55e209dc241047e19ac00c837a825f2b342308a9881f7172c0b09513026e5012078cef91a9d013602c825704aa41e2015c2d1059a08649db401b8c7a002c0be816d01f6062c09d80f12862301ca9a827f01ca1e8438b8731003600ac70d812f0b865d9c7109617122900ae0cb9642803703c409d827f0e6203ec0c58fb70386002c0268473090e18f40be814f00361e0c0158558831703ec09d80f108da0fa4078813b04fe1c5c31e818b180e039423695b9001603ec30d8013306627ac238825f0b72119419f8dc104520bec4419418825f03ec097418b81f618f4141413b8386002c6f640fb8c7a062cc2180f1801628c407840f3827e1fda078c63d12be002c71789c50c7a07140c5817d0bba186c0058b0301e6319c41480e51c4203ec0a480f10dc2154c01a85010c7e0cd409d88dd11a223a448b85310b1a5d9a09dc501018e00f4c22851909321c0c2c387530efa205a078c1c500162c0c07980fb0c7a062c0be88291c42319c0728593054e245448b88e9107e268c07840fb801618f40c5817d1052388463380fb01ca11bc6c485dd2b6e0f8c09f95b5205e245448b876511d220fca3689f5048a10c409d871730be58542c981218aa600d2079c00b160618f426a80f3024218f42a48035054e248441581b1123d04862a6859281e7002c31e84d5160638840798553006a179c19f891e81e718f400585930242246c15340f182fa20a40058e210ac6319c072846f037203cc2ee816d0c76186c70a95171f7a17c470d97110c4e294468c80f1288e04ea0e2c3e502f9070e31e83f3031506d6c298d050e1506c619f822c824338bc70a8e21024235620d6cbbf05a1065631d8f970c1657c20c7c79d29dd05f60be818f0c7a07d49f2818a831f186c0058b7b268e17140058d8920fe37020c5c103000505f631e81f5031e61ac0c5800b0c360a0c174817d02c64f0c0bf85531c361864232418b831e002c30d82e902fa058c0c581830f02195c0bf93c31605062e0be818f0272062c3b2902e831705f409c800b0c36195c0bf818b1605063e31e895f0c7a002c5bd8b0307c2186c48f95991b81062e03f94bf1295060e0058e2482ff002c70a417d80162dea0bdc24d098505de128820c82e70a2c278411fabb2047a0b4c6230661052e3e9827c807b1e6401e413580260ec2093c013086d040e009843281eb149426640f38cf2062a059c179016503c62d3817a81a319840fe40bd8316052a05ac569113d015e43088448027005c00980bc80671c744f74013802600cc023ce2f0016308a019c0330fde0592019c3e50fe6004c00b895f16f600cc6e0816318021714023805718f607940d592eb229a38940838131122a5e04bb38e1a808f00cc06880471bda005c1328c010b6a2dec6e0861b19c65dfc05a8e14808f2dec0198dc102c6300430d81b119c6078c7128b032786186402340d1806635645bd85c516f637045818b6b19c500ce00980170065030600b895e811b36f40058be68117005c231402398ee002c5d840138026005c046802280d310e41dc95d51a99004e03483e5011601a4011800b002610d4adc979508da1cc45da81030861004e03483e10046002c034808b165210bc5f88bb50366058421f80131dda306a045c06907ca01a44ee802300162ca4034879b17d2004c60d8617016a2f0cbbf8c0880d301f4011c02307ca022a026c2050406042450e4023804601a41f08e2a8047005c7138b7b07de1e6c6e08c0102c6004c712804d03c654d401140b58dc2163a009c79b0f02174415e865729960e3cbc08587092612e40099482811738ac034c7ad00fa02d43fa8c01011603040898069039635642e18d0880d3022c3d68d5900d2) (ReplayFast.packedGroup 6 0x1eb49a2890f07d61b4c1d984d700b654dc8ba403ba4e2496c01d910281ef00dc078810900ce0a0401081bd0532004c3a080f724c2442c942803b814200ec1fd40f784ae0664021868501ee0844b4c913d22324fbc26b817281ef1ab442a885f268a243c1da86d10da61eb426b83eb2a6e0ecc02d918081e3019c01b8685037a0a6415d82f101e2048c1c2928f224a4b0407b926c82471a1493192ad22364a1c07bc24d04fa2154b4c40f180ce00dc36581090502008415d820105e2005c134895f006a09ac0ec87c127621764091826e8123004c07f80310c72024201dd3970075025e00b81488123090c1208159028d0006342892f12624d1442b82112d324b9c0489107222a0004356852a80cf019c081801301a60a0410080170662005c20782e081230844b4c911e80cf004c069810901fe00dc3658031037a0b0415d8067126a3b3c19a819907ce4cf4048406784ae0cd44a980f10c0618141e7842d2dc63f7a01bc109006206f415d801301ee1d2c01b806701fe0cbc19a895280cf0bc40098097070a3fb47f592ab12a609540ce80672159025e0099033257e40d412a89532186066c033c04300ce025ca2840378e9600c40de82bb05e20bb401b8385254a4afc3a092e305b632ca01bc2ed0e9606f414c82bb259644a495592930d1e00dc05092e710aa21bc01d87412591034e100826b01a5056600c800d0af61e242ee815885db03dc1768108866b1ef42bd878880c301842168102865f18ec31c86030c0a18ac21696e3202d0bb607f82810062004c1008017065e0bb411f83cf0663099448f432f8b4216b44a942ed850200c40098201002e0bb412f97870f0e08f42bd8b05123d0bb600b875b05c35a9448f426fa5760e1495440f7837a0a6415d874b01ee4484170910881ef00c40de82bb002e09bc934928b0e82028495e82ed0d661bb42a184d510f21f5c07b426f837a09bc170c24905c200c4659426f850200c40de8201002e497c3a080a125060b6c376803b08e2135443c826f0fae2444354871e85c30b54170874125450c5ec21810285bf002c16f410982120c5c191c3230205042618b81bd002e040c084895e862f005c19783170026591c3ac82812afe5a944af432f802e07c43a0803102065e543a5832f06621212197c74105760b040de8031062e040cbca874b01fe005c19784d502be17741f1891f01e225fc8f9432f8e820cbc08197950e9631ec00b803109aa116c2308dc306630f8c0af432f80d2044a0c3c1871529057e01082c105320aec178801708c602c401a8b7b239604dc8c191892326433401b815e862f040c1008281050e0c5c060822f04d25ea218bc32d062d01760f8805c865b1774081820104d651b4190432b867e0cf4581431782060c5c191d84306310c86140825f045a1d8a18cc01705d10c5e16082f1002e07bc02e430b879604ea17fc19f00bb017476e919885eb2e7c0348bb8830f01a455740d38eb2591a01cc03926ce15c4466881b07fa034a096c6372df900c60108030823f004c209812d06ed00c608f8031002e07c208fc2f506161d2c3a08281050e00c40de82c105320aec10082f1002e040c17f895f006a02c4231826b023e07bc5bd91cb026e461c86691892306465c8c982571591047e00b895f0e961d0400985dd07c61f0448f80ff062e17dc767811f030e16aa18bc1930bba05c42db832d0a76607c2678558862b24d448f4313802e247a186c259123d0c2e3a08031037a0aec00b81f105ea2cbc048c0430332024217ac2010e820a04143810305fe1d2c16082bb002e013448f4239818e2c0a0afc2572c3d05263f2895e81fb0f3c1f340f98ba217740ab40618372040a018c103006211bc0de82bb00c21d041974061802e03f42ac40318472173c2b18103037211bc31d81bd0576004c10082f518ce05b40a480f90bfa10b4030837306ea00c2030c28102be097a018c20100c25a4401842f5820606e40098017103e0f9a11cc1030372005c31480f9103e004c1f340f98a9a0a0414381b908de18ec0de82bb00260804633816d0bb603e428682390cd61cbc44982f5277e0c26304978508590bfe117957a85f701a45fe42f9802e30d40348cde85df3cfc78d83831e9d07567a08f1d07063d420c3c66b22cd01f6279908080d301a41f9810280d301f4081846d05f201a41f1807d80fa002c5f44069802e075417787f303aa01f40e68b6f1b66382c2e287a72da201a46a68cd302c20cf424588b71176041ca128dab030e37f4041854d1be9075603e800b002e118c005818480fb01f4045c00b011501f603e8013002a002cab2871705f6040c200981d17ba04742f081d485f7002c00b8c1e85f3005c7fc42f5850a08040de977304bd0bc600982f11b110bce2808a290e0606d2178c00b00262f82177c00b17dd0ba605882e788c60b7e00d8e2684ef15a4bf3853b04ed0a26144934885bb0a249c541f9851207e216cc2892cc5077e0ef8430839f0a240e741ad835a10c2038c28900e109c61388430814f029c21842d185123b12167c2891ead09ee144827a848f0a2412342cd85125d220a5c14b086101be144806e85975be421841af835e10c2135c26b08610b2643e8430858f258c21842c5912210c2161c2891185038614480e0857f0a2452c42bd8512267215ac2891b19097e12f84308567)) (q (ReplayFast.packedGroup 6 0x114beb810b0b4e166cb1d83f08217011404797cd054e028415b80070aae0a2c01780399d7e3d8c7ae8513007102862d2859b014229b414682a709fd028602585a50b365f842a99873052e408c01781ff22963f64af482970096088c33e90051e021ba44d8880710f100e62b18ebf1eba3dac78d80a100710426794900f070e3f9a074c0e904c2304a07fd0f121b60e1487140fd826a46b407340f99eba3c6c2b88f6a81ef1fac3f485a1034903a613080c91521039e06c8d8881c71554c3940d980162f82061c2d129cd019e025806681770f8c06c40738ec201ca059c287029502ae1e6814e80f308143ae822a80ef005c0d74067870201da019c733048d00ae24d80b30222043c05588f0804f155c3eb80cf0aaa002c0138c090a9e188c069863100ce26ec4df8c17098200ac08994411652172403f803317d2111c3cb8163035250e424e849f106620e445088e912024c5c1e3956d1f7a157c2b094750d5a1c6407480e729f900ce06985550016009c60486230b9a153c60b802b02265104594807f137a158c00b86350f3e0f8403c817906ca05a45e18125288e00cc3288bdd0eee205c23a90b12f4e1f6c7ad402b8016038c0768821265e2f0a013c00b1812155403387d7019e002c60d80f7034616ec24d80d3004e1d9443b88fb01e261ba013c5010a52002c06989bf137626f42dd849b0c3a175400b946d17860204b9f8a9f004a234c46a80e5004e03b407480e70176032406188e911a24c3c089802b2ada145443b90a708921d5438c871b0d0e5a5c59440f780162f84069800b23da2ca44dd89bf01ee153c60b80f9022611240728a9f01022f0a07cc5010b76126c30e844d1d36038c07681e911e6234c46e88f510a6137c28a887703c6165a07bc4c1034503c647d88e311ea23a424d861d11e2042c7de40d380162a42059ca9f021a0092015c25f050a00aa051c5fd115901e60058078812f4d2c7124027804e047204ac24d212501ee048800b00f5024e0bf8c088123024c214407388420e5a033c00b1825010e37680a32e5100ee22d8a10806f005c4af82f12b2a212c41f80370f2e002c0d594950262040c0008013002e389c712861b039202ec03694911ab20a14165934113ae386c0e08b02806f002c00b88051c4d00c690091c30706463a000c00100ce004c01b96910256004400c8073040259243ae825f01fe1d2c01882c1057604ec0368ecf126a071404a403780e600dc0098201050200ec00080672c9209943a5801707c607bc0af4037850e0004033875d00260804140803b2c92099401b82170ba203fc3a5803105820aec1ce81292bea15f40598013002e0f8c03681ef02a6010c0264073802e0b7c01d82810402005c132846280cf019c0098201050200ec08182650e96005c4af826b00b60f8c502406d87a20bd2033c03b00020a0401881bd0576004c100801703e21d04132830b0626135419591fa80b7167c3e0403b800210240814037882a1f52000c037000200c40de82c10076016c31d86390c061814315842d2dc63e0a01dc03b006e000408481bd05820a641008567005e3b6c7468ec304be044436186bd1f1e09b4564405b806e004c084806d0502016c100801712be0994a0d83cf04be019c1f5405b80da005c039805b12bd01ce14080132afe034c04b406d806e0424018801301f2254a033c18d033a4efa01dc7410075016e01b86c302120a04100809104d100ee15d82c100620a040848001006e06f491792411ef23ddc0098201002e254c0ce80fd04ca0ef491d4037806e0004160803b238e040c14082870402005c39f805b12be09ac36a87bb0641016e11797a8807704240cb801703e900de1008017006e016c13583e3007607bc081817908d60f7201dc03700b6004c10083e30d96042416082bb00763b3c49a8edb0086040c0ab813d03ca17440e38175031e097a01dc037000206f41608299057600ec081405b8d96042416082bb002e016c0cc893508c9016ea28810880770fcc1d991bb237a46e486d86ad05aa06c201bc01307d2004c08486cb007603e401b403b80260aec1608109007624d40cc83e6807703fc0848281004200c40098201002e0c4c31c8265062e11f4207840d303a083400e86130ff21bca01bc20104d6606a000c01300ce00041f4832d07cd000601b86cb00ce0424100806d28a209ac00085a30f81000608482c1006e1b2c15d803b00b601b4a2887ad126a1a141408021037a0a6403986a90ade1b44498800110ae4ec49f785792d32158c73f818e80e70b0401b86cb057600ec02d801700ce080412f941b062901b602d82c1006e1b2c15d803b126a005c1f1846480b70424018801700b606340ce806d047e15fc12183d707c60f3c36397472f62257a036c10900b606740cb818d0076019c01b8299057608040368073036e03c41eb823d2e8e1d8c12f40f180620aec009820107d209047d381950f5a096c3548485025e061c2b782572145016e03380370d960424009820128a209ac02d81d929d5016e009820105020424a2880fd04ca1eb401d8037006206f415d857f04861aa42b7908d002e00c426a403b8212010c0cc8fe5021206640218037037a0a64178801301e2095c07b83850e8200ec356805b225a443c37681731282135ca9b90c880b71ab412b868507f605ec1bf885510be) (q (ReplayFast.packedGroup 6 0x1ec004946103da41dc2ab80628013010c0158285057a04242aa902309da0afc01996d1056a0f841d380cf00120314130809a80f7010c1818307005e3a3c1f7404380f60a140158033000601ccb68800309da0afc2aa808307c6155c2a780890d46033c021408987be087a041c3df056101ee142803300f6155c001407b8132018c094864880c701ec04880a100c6002c04184c8805704240a780890056027c01780a307c6033a051c033011200ac07c809f0602002c2ab8099028e1d440a2402b806600ac101409fada201ca015c28501121554051826100560c0c183809f1c5d028e044855500660a145428bf70192080c1838303013e00ac601409f80660a143a785830fb644da04dca8501922fda044c74f00660a140858143021a0c14255813c80e700bc0618555050a61cc01586a300e500ae3a7803300560a12039c751005e0a142aa9873003a00cc0b44043b0e6300467182612cbe0222017c02f00e6026c0f587950085026e0398557050a05342aa98730066048c600807302920fba039c2e9005d010e0b681e1061e53ca017c1090aaa010c0618033050a1d3c3a487510aae153c03983e907de61cc017810f0b0626bc0a180cf013e0c040a5815e805f0fbc2eb865f0cc61eac1f485570ea218d4017821b02820562039c54f0ea21d3c2aa8043018600cc142809b00e6028c10e800d001e0404c398174814717541f2839103da52749049453007d01ce2ea87c10b4e1a9c2a785570aaa18d413f9873021e34cc0a180fd016e01cc20f86130c8607ea04dc0c30cce198432f82850d4608c407383e701a60824097408982a62c02021c74f01360fbc1f3804321ce1554061877f0db60c0c0198557011255c40a140898136010c1f783e70baa120418180330722028ca4e40438186026c1f783e70efe12041f98311061e0c0c019828503e602243a79757102a487c8ab9221056a0e44021919506c6481204dc0f70606030c019809b0e9a1a640a1409b861e0c0c019828502e6080c152809b0aaa153c0bac0e9023a044c86580ed007105ce240830300660f940b983910146257c14283e5006605640cf944e82e70c0c07cc0330405030e07c8285043e1d4407b80c300660e9c0b4c0030aaa03a4b2f816482b313b42ab854f057e15540678ce3019e027c0a9809301021b3485a40f98ea21d2407b874f01f2030c0198285028626bc0158303060a0c042c1813d007e257c04f85550aae153c067815f07d2052e0a5982f02b1057e0678ce282b3054c366809282a730447098e191c3e07dc711414b92be033c1ca9453289e067c6718f5b0fb6011a09ec44905d103de07b8555021103e61f780c38186042204ac09524fe092c85e409584b20252061c14919c604f40a5874f07ca00cc103828501863dd418080f9029b155c04c40f98aaa03e44d786e102463002061c55500660a1406187510aae024431290b5060203e20a5c13d0212052c14280330299053e2aa80f6829b0f940a6855701220264841414d8aaa13b413d82cf04420afc027855701224194859904b074e048c2aa8c0f2175052e0848149801600740138c22828f04d45dc412b8256494a09ec033050a039c10f83e7029a04bc104800301a700cc142855530e6034c09e8a8517ee032487c413d84c243e2069c2850aaa61cc0a680330016034c87c8027078504be0198003025e04d60058027178904be142855530e600cc6728cc7155e2ee466c81c103ae1d3c2248305028504ae9148253210904a60718002824b1554001412380160984048904a822317ec693410f807e160a086c1f103f5042e0fa81fa821300cc00140f7b0e60a12019c127050900ae3a896d12b721ccc1698143135e0c0c1828301054600cc3f495531d1e0a74255800f0bfa000c2aa855701ee4b1c1f781970996098c01580f99256096412690908057075c99a8aaf266a5afa00ec02b00160074581402b95220076084800b0f36155c2ea8555003a12d42a78017137a302408e8c1318365c9c2dd861d047600aca8492b10eca5ebc07c950f01d20a12084c5550a9e1e6c084810b029a00540898c011c42386c6ac81ab1a21042e0848557003a153c1f281131c4a3004710809316f604e427b41098aae00742aa9843302a2dec6f68e251802024c4ae8e1a81f31e6c25a874915361fac1f0944b07ca01ec04c8b05217242cc82b909105ee2f4a00ec5550f36188c092865104020072050ca75001629c201cc0d3160500be0178127053500be01c85630ad20284ba9802e81431a8cbd9403980260e941d3802f8ac600bc995803900160b8c71240398ac600bc99582e3183500be01785630aa65582017c02f074a00bc1d38038811f002c11c4039805e004c01c82e30ac6306a01cc2e30ac6060a017c109054e0284084808f077600bc0008ac7002e055407c819f002e000401c40f983ea00e2047c109158e0424022955f0142042c0aa8fd902125f5c7ff810d011e089407c410d8b360424beb85a70f820fc207ccebf1ec63d7407c81be821304242cd85a5056213fa084c59b0b4a13fc3a5859b0b4a13fc8e7810d02aa042c0508563051e043c80781090dc24cc2084c5690ace0df4084410f8ace1a6436b81de821b166c2d284ff0d3207fc158800107761d1436b89288217158c2b497530b4a166c085875109fd042608480d88217) (ReplayFast.packedGroup 6 0x3e0c1868ea6806b017403e805b02620c8c01a8065024e000408183e30bba080402486032aea51b436d81df04560a8401d404980fa016c0988323006a019402981270002040c1f185dd00261edc01d87ed0db61b84138804928da08041169575102e020a01dc01700f6016425681131b8200ec6ac407d80ba016c191803500ca014c1f185dd04020bc400b824f0dc2164c03481f10102022405181991d1208ca02dc32300ca014c02d405d80ca17741008017049e247a02dc2f1002e017201ac06500a6049c1f18013002e016c3cd8039123e118c03e8085032e06642a98035018e0bc402682b901fd0216029806505e2005c02e83e30026016c3cd831880fb0f8c009805b0f36005c48f805300ca00e417885930102021417f807c810b0f8c009805b0f36014c0328039002e247c2c9808105e2065c0cc809480cb040c1f185dd00261024c27806500b661f404380173006021417481f0810f0f8c009806500b61e742ee987d0032091405581030812613c08f805305e2005c058808729e6370406880a0810f07c428483150a9a00242a540658ea2040c2088053024e00048ed836f024e040c20880530002476c2ee8409309e004c1f19785002e0194418873b282217dc1198199123e02c46e08d0d002e0ca426a905304521d1492c825503b9019609381030822014c00091db010e143c06b81030812613c01c8013024e1044029800123b60bf437083e32f0a047c1f982f1002e247c2318593158a020409f808f13720abc0f88f1d00c9023e82e905f20c241a4833820b05ae2492043c013024e040c20880530002476c17e86e10bba51b4204984f07c6021c5de8244810f0bc400b891f08c62b14043813f23524684124919c80a700e42ee808f28da0f8c009809100a6091400c987c8123005c04883e30206023c204984f016237040f881270536247c00983bb0bba529426a82ad0e6a0ca43a2805b30fa16b400f818a8123023c0818409309e0c62047c01304021774127946d024e0eec14d934126ca000408183e3002e247c23180af0bfa17fcaba842d0166016c3a98237012218a401a88310332023c02b4091824e0a6c0008753046e005c231891f0776004c9a0936502060fcc17881cb0a92154c56280390b2604fc04080b709b211bc19381f1036e06640488097230d02de00b891f00261984395967f04461354022832b20c102ce100869904561d1408840af802608042ee824f002e02c4231946d024e0a6c000810305e2070c562813f015e1a64bea86e1045a164caba822b016602dc01a81b51c4102de2838494815f004c0e182010bba093c00b891f28da049c1dd829b26824d94000810307c6016c3a980b72cfe013c40c8197033219840dd824500ae02ec01a8549015e00e426c842d064e06da05dc017011e118a05bc12705360f8c009805b0b5a169c44582f104021774127801708c6070c562813f0162247c9a0936501a6067c05d80b7006a023c048cf8d0122094486840b780260114111866100020a6c3a983bb26824d942a4855309b214cc1699189230a02dc0bb914081a7049c000829b0ea6005c00981c3158a02c423183bb26824d940819573148e164c06980350a9202bc29381f10c1e16b42d386f7247a1362069c2f1002e03cc71340d19c5e117c63d40cf805e247a03dc05900f5028605091c28187613c081801d0005006e00d8c00816f479c90e90eb12aa485a051d1b923a60e148ee408981123d02050d18f0712485204fc01705f6008a04dcf451ec23d040bd8ec0812f46545139190812b41d4837838520f5024689490d9070e44fa044cf6d070a3d42042c0ab2ae501f603e84f3215e0e2483140838402020c1154069810a01a458140838222020c068850b016a056a041d7d32f6a07f40ab407b97ca08a45e84059801601a402c40798016084a039c017001601a42b29843176901567138c01008e044c02a8d5908c21f7a02ac0470226058460081ab00e6002402a845f1b8250a448a8921020e20acacd9513023a03942a687351c2a0aac36c8ce280e73004b02884b107e01cc3ef8e2680e730040d581191802031cc238096802b153c00e80151b12300400b811d00e638943c49331027e01e40ab91b680f300740b28c0128f623d4083930f00f2044c0d58b032efa0fdcacd84390e2e5ec40b38dc080f3175ca3d88f511d2005c4c48ded0716403c6e08efb2a7a2f1c25f87170a5e386a039c01d02ca188c03c9441003a05940398ded1b12044cafe807b1b8101ce03c854f00e6047203dc1a30ac6173403c8efb097e1e9c0898b03180206ac00a93b280f31eb46c48c0116f604dc2e583eb1a4a044cc1c807906da151c08e407981f603b45814073980226240898b030056386c2a88e1502fa5e5a030c7bb2c161d4c18f832500e61eec3a98325063e0c9c39596550e5e582c3da800d001e01ec351807900c20f9c1ee8179020101863dd8753064a0c7c19396552c160f8c039800d001e00449c9807b051214dc162875b00c2040203dc29100820c52039d4f905220c5405484f51371010ebcf959080670024099402f812a04aa015c621018e5174bf5813111ba1232004c74f0012010c142802b005e0af41ef803300e6000a017c07b2b7200ba03dc00900660f8c1ef846d00060a1401582a7056200cc0ac400980860c140198109029a)))) (q (q (ReplayFast.packedGroup 6 0x3e00b8013001e001c0058093183e2a440c2800b13122ca401d8359244a20cc45080512b722f7200bc00f0fea001a009c00f00162fc2007cb03012637b400789890023006c713400f8832003c236854f03b603945bd8dc10bd20472007d84302c9003604084d0800f002c02e8c20800b04e41e24001802600140068001000a0024003800300161b840498e1b0dc208d42ea8011001e005c00580e71c4a04fc24d8032802f1fe4972400f8c463e643a580bf0095001e02e8007034201740a34007800a001c3708c08800f00340028c01000e1b8411a805d083602c4004803901020d243a590a500ee5c9a002c0070006003c140820104d617543e097b30012153c31a8021001a017400b83e300465e1c33590710c6a001400f816d127211242ab80428047188c2ab889d2882001400f4017801e0a04100826b0baa1f04bd980090a9e18d400682d300ba0f9c1d98017007a188c1b2855704be001403189a90d5204d401196e1005d005e3b280090a9e0084bc3875b002e053400240178072007c09a814700b6337459c8cd9022e333a007c00d001201740738037006a1d4c139831d0e6a000c2aa855700ee4b94b0c80050062007a006c0030aaa175400785550c6a0034003800900ba005cbeb80450ea6153c2ab841b013205c429983e3008211243f6831d007e012400f40178aaa175431a800d001208042ab801702aa055c3fc8819009e036c014804102d6153c03285b700d21aec05a40178aaa175431a800d000e002402e80e700a6169c3c787990f3e0194025804d008201543a9854f0922609c38b872b127255cc00b87cd177a00e432180a72e1a10e43e1811d00c238bc3ee896512ce23bc9e795550225007e2aa81d7026a007a032c00d000e080413a829504ce1b6c03440538aae175400680070012039c100806704ea09cc14a80690db61b5411585670072014c032831b00632e44018406980121d4c18f80530071019e025804d0f810036003828100ce02740064067800617540038021001f188c2ab8588801b000c003829f0012557c006800f009e019c49c80390962014a033d55f009e000c2ab803101cd019631a80530a9e01aa018c0090072018c018802300f20332030c027008d017600e8002800300043f0405b80020b2202cc001039d015e00081ac80ab0004033400580020012029c00103a5013600082c680970004162404980020352020c001051d00ee00085b2806f0004504403580020b92019c001236100c60009064805f000484840238002428200fcaaf042a2ee200cc34113dd005e00080a901b62f64025831f05c9004e00081248007000400140078002004400140018002001c0608001820611b400983e700020fa2003c08b0032005c00081ef000e00e200cc01705cd0046019801101ce15542ea8017003215ac00f80e314120b7437a97870506229cb458023015603a417540238022005c0718a090aaa007c37a828300320b742b597870d3a03a4062401f803215ac0088555002e0ccc17284bd05ba5e1c011401980221554100801700320b74038801f0d3a08ac37a83330aae03d200fc5550022005c00f98730665008e01185551f320b0c2ea801701fa1d2cc3e40238aaa038200fc55500320b7400880e70baa007400b86f505061a6cb458f990f3e393c00f88a7004602ac01780cb17f6009c60e402fa1f20e2486a40238aaa393c0738017162e0324175401f802e019c056855501b90066008801701c62822008c01700de0acc15382b1059a0a9416c988900661d4c0fc82790552074c58b4007816201545bd400187c600d43dd8127000200d400980072d220064008813b0012089a008c127000200d400980072f9e008c0369691002253e400f8411082a5e141cc803105723b3c0174031802e008c0f88127006a004c0039691002253e43d6809b006a004c0038023002e07c43da969102d65e142ee839d034e00440294023806a001c1cc85dd0026080431d802307c65f3cb489785082a10442048219003e004409380010f6a00bc0048276805f145c8ed4023873600441f19392800f040c009803500461a8c10f80010756001c68a9365002e00bc0f88069036e01849bc402f806a008c3518013043e5ecc1d5800d0002001c68a93650f761ed41f185dd002e18ec0b698432d5e16dc3a98039123e118c096820f00ae031c09040238082049c000802304e2040a011c3e305e20c8c01882f9004611f422a80c3005d008e0188323024e0f8c00b8049013e023401180b1006e38a2018c32307c60bc400b803b03e2012423184d5016212146e0804d08b62854018404d816231ea024c0170646049c0f88041006a1eec1f185dd00261eb403981e7160a041407590c7229245540bd914680770c8c1f182f1002e11f422a80c3123e00be024802f033e00c2017c0350f760f8c2ee8013005e00ec0c4404983320122020c0350f76049c15c805d00b61ed41788041009a01b2020c5dd0332064c02081d500b1017602d8127057200d43dd83e30bba004c00b863b02da040cc21922b1f8206241ed831480b7040c00b81f13086049cb5e819f03220a4c15c8001006a1eec3da83e30bba1d4c02d85b716620c5202dc1b90026005c184901b062901661778053a8b205ba024c3e308aa11f401a87bb0bba004c00b803b0312033a01dc017202e) (q (ReplayFast.packedGroup 4 0x440108c1f03d6007401c811302ca153c08e817d001d008631e8002803f011c00dc027000500460018c0100c200440f64019807203b436f884f11de3ef40074017a84a192caa28180802b016402b40139802386c0028b7a8023155c003400f8aae024a006c00718f6001c00690e700721554007801d012606ac0d1802b1c3205f46db87a706862afa006c54f001e001c0498c7b023a00e42aa80a50022393c006959c802300e42aa8e1b018e5fac24d80b8801f001c049855517ee153c5fc850109822e9c00e8bff150a3a6c0be88f317ca214c23696d117da56a45e84007801e00442a78555000e00740498e2b1c3604742e3862f0982004c7128faf01be1c5cac38dc10f2600545bd81eb0892327402f8bd9130a2c0a00ac55d02c6540420140138a9e047400e8e2b002a08043118393017a51045818dc11ab225ac5bd400f9802001e00880930016001c5f480131521001e00580070126004400b8b290a9e04742aa8c13137a003c21d879302c60064548807f244a437c01688330bda17ac5ee88a927ba02f406c4019812613043178c130b8e306cb93855d12da24043d79588802f153c08e8555182607ac224934b01ca2a4460d8a9f00ea03c4520401388f2002c2a796d12b0e2e4408e8bdd0e2e006459440118022002c00387ad0ac9) (ReplayFast.packedGroup 3 0xdb40b294410aae2dec04985cb00fe00149ef8e2509322b04098801128ea236c405815d09a100462e6807f0a021b2c00b88ed104a2384ab6851902361c5c2b6400d8006001c00585570019001e00881130032011c003855700050046600801f00222fa40108c1f003a153c2ab8165023a024c0be80388033006c600401180223004236801e8023300400896d1003d0046008811317e206cc6008bdd0006153c2aa811d1826155c12e8092802300446008003004e61ac0234011980200640238011004e07c2008c0230021006600880190226008e0f58002803307340f8802317e230042a78555023a00646094023830a))) (q (ReplayFast.packedGroup 2 0x386c01c80c701de546447588f311a220acc22855701263ebc3119441022a2dea008c0110071001601c80050023001c00580211c4e15540e84005800e002c0108e27007200143118e25001e001c00580211c4e155470d854f023a031c0128013092e0f12002c0070016008471385551c36153c08e8039018e) (q (ReplayFast.packedGroup 1 0x11c2a7811d002e35640048001002a38942aa8e1b0072031c1798025092e004a00ac5550baa188caff87810aae054432883af2e6e005200bc00b0aaa) (ReplayFast.packedGroup 0 0xc007800700160014001800d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37028 : (runProg 6 (evenMask 217) (s37028,get4 s37028 0) p37028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h72 h78 h84 h92 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R Z6584 u30 30),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4462 u62 62) u126 126),(R Z7345 u16 16),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1488 u30 30),(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2319 109),(R (R Z5741 u62 62) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z160,Z3542,Z6782,Z160⟩,⟨Z1090,(R (R Z4754 u72 72) u78 78),Z7549,Z1090⟩,⟨(R Z1621 u96 96),Z5282,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2524 49),Z5958,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3716,Z6947,(R Z348 u72 72)⟩,⟨Z1175,(R (R Z4865 u72 72) u96 96),Z1175,Z1175⟩,⟨(R u45 Z1892 45),(R Z5416 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2731,(R Z6134 u30 30),Z2731,Z2731⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4052 u78 78),Z7170,(R (R Z586 u16 16) u28 28)⟩,⟨Z1307,Z5024,Z1307,Z1307⟩,⟨Z2202,(R Z5608 u96 96),Z2202,Z2202⟩,⟨Z2988,Z6318,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3392,Z6622,(R u65 Z29 65)⟩,⟨(R Z932 u84 84),Z4524,(R Z7393 u16 16),(R Z932 u84 84)⟩,⟨Z1510,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1510,Z1510⟩,⟨(R u45 Z2338 45),(R (R (R Z5772 u62 62) u96 96) u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3572,(R Z6820 u30 30),(R u1 Z200 1)⟩,⟨Z1123,(R Z4781 u72 72),Z7608,Z1123⟩,⟨Z1748,Z5311,Z1748,Z1748⟩,⟨(R u113 Z2556 113),(R Z5996 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3764,Z6977,(R u1 Z423 1)⟩,⟨Z1191,(R (R (R Z4903 u62 62) u72 72) u126 126),Z1191,Z1191⟩,⟨(R u104 Z1984 104),(R (R Z5479 u62 62) u126 126),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R Z2810 u56 56),Z6178,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z609,Z4104,Z7208,Z609⟩,⟨(R u92 Z1345 92),(R Z5058 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2229 107),(R (R Z5641 u62 62) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3037 107),Z6370,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,Z6714,(R u65 Z62 65)⟩,⟨(R Z984 u84 84),Z4626,Z7431,(R Z984 u84 84)⟩,⟨Z1576,Z5223,Z1576,Z1576⟩,⟨(R u104 Z2472 104),(R (R Z5809 u62 62) u126 126),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z258,Z3620,Z6875,Z258⟩,⟨Z1139,(R Z4806 u72 72),Z7685,Z1139⟩,⟨(R u43 Z1789 43),(R (R (R Z5350 u62 62) u84 84) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),(R Z6040 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z483,Z3818,(R Z7037 u16 16),Z483⟩,⟨Z1209,(R Z4946 u84 84),Z1209,Z1209⟩,⟨Z2038,Z5529,Z2038,Z2038⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z6236 u16 16),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z689,(R (R (R Z4184 u62 62) u78 78) u126 126),(R (R Z7298 u16 16) u30 30),Z689⟩,⟨(R Z1382 u28 28),(R (R Z5083 u78 78) u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2247 43),(R (R (R Z5670 u62 62) u96 96) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3099 u128 128),Z6420,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z113,Z3498,Z6752,Z113⟩,⟨Z1044,(R (R Z4702 u62 62) u126 126),Z7499,Z1044⟩,⟨Z1592,(R (R Z5256 u62 62) u126 126),Z1592,Z1592⟩,⟨(R u113 Z2507 113),(R (R Z5845 u62 62) u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3674,(R Z6920 u16 16),(R Z298 u78 78)⟩,⟨Z1155,(R (R (R Z4836 u62 62) u72 72) u126 126),(R Z7792 u30 30),Z1155⟩,⟨(R Z1859 u40 40),(R (R Z5379 u84 84) u96 96),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u120 Z2671 120),Z6085,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u43 Z519 43),Z3880,Z7079,(R u43 Z519 43)⟩,⟨Z1275,Z4997,Z1275,Z1275⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5563,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2937 113),(R Z6276 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z772,(R (R Z4274 u84 84) u96 96),(R Z7321 u16 16),Z772⟩,⟨(R u92 Z1443 92),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 Z2299 45),Z5701,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3250,Z6476,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,(R Z6588 u30 30),(R u1 Z16 1)⟩,⟨Z894,Z4480,(R (R Z7362 u16 16) u30 30),Z894⟩,⟨Z1493,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1493,Z1493⟩,⟨(R u109 Z2323 109),Z5751,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z165,Z3547,Z6790,Z165⟩,⟨Z1095,(R (R Z4760 u72 72) u78 78),(R Z7569 u30 30),Z1095⟩,⟨(R u64 Z1634 64),(R (R Z5290 u62 62) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2528 49),(R Z5966 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z352,Z3733,Z6954,Z352⟩,⟨Z1179,(R Z4873 u72 72),Z1179,Z1179⟩,⟨(R u109 Z1925 109),(R (R Z5441 u62 62) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2760 u56 56) u62 62),Z6142,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4066,(R Z7176 u16 16),(R (R Z591 u16 16) u28 28)⟩,⟨Z1327,(R (R Z5034 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2206,(R (R (R Z5615 u62 62) u96 96) u126 126),Z2206,Z2206⟩,⟨(R Z2995 u126 126),Z6332,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3397,Z6640,(R u65 Z34 65)⟩,⟨Z941,Z4552,Z7403,Z941⟩,⟨Z1516,(R Z5197 u84 84),Z1516,Z1516⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z5782 u96 96),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,Z6826,(R u65 Z221 65)⟩,⟨Z1127,(R (R Z4786 u72 72) u84 84),Z7636,Z1127⟩,⟨Z1756,(R (R Z5330 u84 84) u96 96),Z1756,Z1756⟩,⟨Z2575,Z6002,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z440 65),Z3771,Z6987,(R u65 Z440 65)⟩,⟨Z1195,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1195,Z1195⟩,⟨Z1996,(R (R Z5492 u62 62) u126 126),Z1996,Z1996⟩,⟨(R u120 Z2816 120),(R Z6198 u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z618,Z4120,Z7231,Z618⟩,⟨(R u92 Z1349 92),(R Z5064 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2234 107),(R (R Z5652 u62 62) u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3045 107),Z6382,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,Z6720,(R u65 Z66 65)⟩,⟨Z990,(R (R Z4644 u62 62) u126 126),(R Z7454 u30 30),Z990⟩,⟨Z1580,Z5230,Z1580,Z1580⟩,⟨(R u49 Z2490 49),Z5820,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z263,Z3637,Z6890,Z263⟩,⟨Z1143,(R Z4812 u72 72),Z7724,Z1143⟩,⟨(R u43 Z1804 43),(R Z5354 u84 84),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2626,Z6050,Z2626,Z2626⟩⟩,⟨⟨Z489,Z3825,(R Z7054 u16 16),Z489⟩,⟨Z1218,(R (R Z4964 u62 62) u126 126),Z1218,Z1218⟩,⟨(R u120 (R u104 Z2078 104) 120),Z5537,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R u120 (R u104 Z2876 104) 120),(R Z6244 u16 16),(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4214 u96 96),(R Z7303 u16 16),(R (R Z695 u16 16) u30 30)⟩,⟨(R u92 Z1387 92),(R Z5090 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2251 43),Z5684,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3125 45),Z6432,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,Z6760,(R u65 Z118 65)⟩,⟨Z1064,(R (R Z4722 u62 62) u126 126),Z7507,Z1064⟩,⟨Z1609,Z5265,Z1609,Z1609⟩,⟨(R u113 Z2511 113),(R (R Z5852 u62 62) u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z307,Z3680,(R Z6925 u16 16),Z307⟩,⟨Z1159,(R Z4844 u72 72),Z1159,Z1159⟩,⟨(R u104 Z1869 104),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u49 Z2688 49),Z6102,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z532 43),Z3962,Z7095,(R u43 Z532 43)⟩,⟨Z1280,Z5004,Z1280,Z1280⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5569,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2956,(R Z6284 u16 16),Z2956,Z2956⟩⟩,⟨⟨Z776,(R (R (R Z4308 u62 62) u84 84) u126 126),(R Z7328 u16 16),Z776⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u96 96),(R (R (R Z5136 u62 62) u78 78) u126 126),(R (R u92 (R Z1461 u84 84) 92) u96 96),(R (R u92 (R Z1461 u84 84) 92) u96 96)⟩,⟨(R u45 Z2306 45),(R Z5711 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3261 u128 128),Z6504,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R Z6596 u30 30),(R u65 Z21 65)⟩,⟨Z906,Z4492,(R (R Z7367 u16 16) u30 30),Z906⟩,⟨Z1497,(R Z5169 u78 78),Z1497,Z1497⟩,⟨(R u109 Z2327 109),(R Z5755 u96 96),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3555,(R Z6797 u30 30),(R (R Z188 u72 72) u84 84)⟩,⟨Z1101,(R (R (R (R Z4766 u62 62) u72 72) u78 78) u126 126),(R Z7579 u30 30),Z1101⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5296 u62 62) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2532 49),Z5974,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z365,Z3741,(R Z6962 u30 30),Z365⟩,⟨Z1183,(R Z4882 u72 72),Z1183,Z1183⟩,⟨Z1949,Z5455,Z1949,Z1949⟩,⟨(R u120 Z2773 120),Z6154,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4082 u96 96),(R Z7181 u16 16),(R u92 Z597 92)⟩,⟨(R u92 Z1335 92),Z5044,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2214 43),(R (R Z5623 u62 62) u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3005 43),Z6340,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3418,Z6678,(R u1 Z38 1)⟩,⟨Z958,(R (R (R Z4582 u62 62) u96 96) u126 126),Z7412,Z958⟩,⟨(R (R Z1567 u96 96) u126 126),(R Z5201 u84 84),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5790,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3606,(R Z6848 u30 30),(R u65 Z232 65)⟩,⟨Z1131,(R (R Z4793 u72 72) u84 84),(R Z7653 u30 30),Z1131⟩,⟨Z1774,(R Z5337 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2587 49),Z6016,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z3794,(R Z7002 u30 30),Z459⟩,⟨Z1199,Z4930,Z1199,Z1199⟩,⟨(R Z2018 u40 40),(R (R Z5506 u62 62) u126 126),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u120 Z2821 120),Z6206,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4148 u78 78),(R Z7258 u30 30),(R u45 Z628 45)⟩,⟨Z1358,(R Z5068 u78 78),Z1358,Z1358⟩,⟨(R u107 Z2238 107),Z5660,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3076 u28 28),Z6390,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,Z6734,(R u65 Z70 65)⟩,⟨Z996,(R (R Z4668 u62 62) u126 126),(R Z7459 u30 30),Z996⟩,⟨Z1584,Z5236,Z1584,Z1584⟩,⟨(R u49 Z2495 49),Z5829,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z270,Z3651,Z6903,Z270⟩,⟨Z1147,(R Z4817 u72 72),(R Z7772 u30 30),Z1147⟩,⟨(R u107 Z1819 107),(R Z5368 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2650 u56 56),(R Z6066 u30 30),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z505,Z3848,(R (R Z7059 u16 16) u30 30),Z505⟩,⟨(R Z1225 u56 56),Z4972,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u104 Z2086 104),(R Z5542 u96 96),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u120 (R u104 Z2885 104) 120),(R Z6252 u16 16),(R u120 (R u104 Z2885 104) 120),(R u120 (R u104 Z2885 104) 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4236,(R Z7308 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1392 92),(R (R Z5105 u78 78) u96 96),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2271 107),Z5690,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3150 109),Z6440,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,(R Z6766 u16 16),(R u65 Z128 65)⟩,⟨Z1070,(R (R Z4733 u72 72) u78 78),Z7519,Z1070⟩,⟨Z1613,(R Z5269 u96 96),Z1613,Z1613⟩,⟨(R u113 Z2516 113),(R (R Z5862 u62 62) u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z320,Z3686,(R Z6930 u16 16),Z320⟩,⟨Z1163,(R Z4854 u72 72),Z1163,Z1163⟩,⟨(R u104 Z1876 104),(R Z5396 u84 84),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u113 Z2712 113),Z6112,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4004 u72 72),Z7115,(R u107 Z548 107)⟩,⟨Z1287,(R Z5012 u96 96),Z1287,Z1287⟩,⟨Z2175,Z5576,Z2175,Z2175⟩,⟨Z2970,Z6296,Z2970,Z2970⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),Z4374,(R (R Z7334 u16 16) u30 30),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R (R Z5146 u62 62) u78 78) u126 126),(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R u92 (R Z1465 u84 84) 92) u96 96)⟩,⟨(R u45 Z2310 45),Z5719,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3271 64),Z6520,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,Z6614,(R u65 Z25 65)⟩,⟨Z927,(R (R Z4508 u62 62) u126 126),(R Z7379 u16 16),Z927⟩,⟨Z1503,(R Z5180 u78 78),Z1503,Z1503⟩,⟨(R u45 Z2331 45),(R Z5765 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3561,Z6806,(R (R Z192 u72 72) u84 84)⟩,⟨Z1108,(R Z4772 u72 72),(R Z7598 u30 30),Z1108⟩,⟨Z1731,Z5304,Z1731,Z1731⟩,⟨(R u113 Z2552 113),Z5984,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3760,Z6969,(R (R Z378 u16 16) u40 40)⟩,⟨Z1187,(R Z4895 u72 72),Z1187,Z1187⟩,⟨(R Z1967 u40 40),(R (R (R Z5471 u62 62) u96 96) u126 126),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2801,Z6162,Z2801,Z2801⟩⟩,⟨⟨(R u92 Z605 92),Z4092,(R Z7186 u16 16),(R u92 Z605 92)⟩,⟨Z1340,(R (R Z5054 u62 62) u126 126),Z1340,Z1340⟩,⟨(R u43 Z2225 43),(R (R Z5630 u62 62) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3028 107),Z6356,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3436,Z6692,(R u1 Z42 1)⟩,⟨Z979,Z4602,(R Z7425 u30 30),Z979⟩,⟨Z1572,(R Z5207 u84 84),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5802,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z244,Z3615,(R Z6853 u30 30),Z244⟩,⟨Z1135,(R (R Z4798 u72 72) u84 84),(R Z7658 u30 30),Z1135⟩,⟨Z1780,(R Z5344 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2603 113),Z6032,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z472,Z3811,(R Z7007 u30 30),Z472⟩,⟨Z1203,(R (R Z4942 u84 84) u96 96),Z1203,Z1203⟩,⟨(R u104 Z2028 104),(R (R Z5519 u62 62) u126 126),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2831,Z6220,Z2831,Z2831⟩⟩,⟨⟨(R u109 Z660 109),(R Z4168 u78 78),(R Z7293 u16 16),(R u109 Z660 109)⟩,⟨Z1373,(R (R (R Z5078 u78 78) u84 84) u96 96),Z1373,Z1373⟩,⟨(R u43 Z2243 43),(R Z5665 u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3092,Z6406,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,Z6740,(R u1 Z91 1)⟩,⟨Z1005,Z4692,Z7489,Z1005⟩,⟨Z1588,Z5247,Z1588,Z1588⟩,⟨(R u49 Z2500 49),(R (R Z5837 u62 62) u126 126),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3656,Z6912,(R (R Z294 u72 72) u78 78)⟩,⟨Z1151,(R Z4825 u72 72),(R Z7779 u30 30),Z1151⟩,⟨Z1841,(R (R Z5374 u84 84) u96 96),Z1841,Z1841⟩,⟨Z2662,Z6072,Z2662,Z2662⟩⟩,⟨⟨Z509,Z3861,(R Z7066 u16 16),Z509⟩,⟨Z1254,(R Z4981 u96 96),Z1254,Z1254⟩,⟨(R u104 (R Z2097 u72 72) 104),(R (R (R Z5549 u62 62) u96 96) u126 126),(R u104 (R Z2097 u72 72) 104),(R u104 (R Z2097 u72 72) 104)⟩,⟨(R u113 Z2921 113),(R Z6262 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z755,(R (R Z4246 u62 62) u126 126),(R Z7316 u16 16),Z755⟩,⟨Z1397,(R Z5109 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2276 107),(R (R Z5696 u62 62) u126 126),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3213 64),(R Z6458 u30 30),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨Z151,Z3525,(R Z6774 u16 16),Z151⟩,⟨Z1077,(R Z4746 u72 72),(R Z7535 u30 30),Z1077⟩,⟨Z1617,(R Z5274 u96 96),Z1617,Z1617⟩,⟨(R u113 Z2520 113),(R (R Z5872 u62 62) u126 126),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z340,Z3710,(R Z6937 u30 30),Z340⟩,⟨Z1168,(R (R Z4859 u72 72) u96 96),Z1168,Z1168⟩,⟨(R u104 Z1881 104),(R Z5409 u84 84),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u113 Z2719 113),Z6120,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4040 u72 72),(R Z7138 u30 30),(R u107 Z557 107)⟩,⟨Z1302,(R Z5018 u96 96),Z1302,Z1302⟩,⟨Z2196,(R (R Z5584 u62 62) u126 126),Z2196,Z2196⟩,⟨Z2976,Z6304,Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4399,(R Z7339 u16 16),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1479,(R (R Z5150 u78 78) u96 96),Z1479,Z1479⟩,⟨(R u109 Z2314 109),(R (R Z5730 u62 62) u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,(R Z6572 u30 30),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,(R Z6585 u30 30),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4464 u62 62) u126 126),(R Z7348 u16 16),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1489 u30 30),(R (R Z5156 u78 78) u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2320 109),(R (R Z5745 u62 62) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z161,Z3543,(R Z6784 u30 30),Z161⟩,⟨Z1091,(R (R Z4756 u72 72) u78 78),Z7558,Z1091⟩,⟨(R Z1622 u96 96),(R (R Z5283 u62 62) u126 126),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2525 49),Z5960,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3719,Z6948,(R Z349 u72 72)⟩,⟨Z1176,(R (R (R (R Z4866 u62 62) u72 72) u96 96) u126 126),Z1176,Z1176⟩,⟨(R u45 Z1904 45),(R (R (R Z5417 u62 62) u84 84) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2734,(R Z6136 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R Z587 u16 16),Z4054,(R Z7173 u16 16),(R Z587 u16 16)⟩,⟨Z1315,(R (R Z5027 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2203,(R Z5609 u96 96),Z2203,Z2203⟩,⟨Z2992,Z6320,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3393,Z6624,(R u65 Z30 65)⟩,⟨(R Z933 u84 84),Z4532,Z7398,(R Z933 u84 84)⟩,⟨Z1513,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1513,Z1513⟩,⟨(R u109 Z2356 109),(R Z5776 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3574,Z6821,(R u1 Z206 1)⟩,⟨Z1124,(R (R (R Z4782 u62 62) u72 72) u126 126),Z7624,Z1124⟩,⟨Z1749,(R (R Z5312 u62 62) u126 126),Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z5997,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z429,Z3765,Z6978,Z429⟩,⟨Z1192,(R (R Z4905 u78 78) u84 84),Z1192,Z1192⟩,⟨(R u104 Z1985 104),Z5482,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R Z2811 u56 56),Z6182,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u92 Z610 92),Z4112,Z7215,(R u92 Z610 92)⟩,⟨(R u92 Z1346 92),(R Z5059 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2230 107),Z5642,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3041 107),Z6372,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,(R Z6715 u16 16),(R u65 Z63 65)⟩,⟨(R Z985 u84 84),Z4628,(R Z7435 u30 30),(R Z985 u84 84)⟩,⟨Z1577,Z5224,Z1577,Z1577⟩,⟨(R u104 Z2476 104),(R (R Z5814 u62 62) u126 126),(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨Z260,Z3632,Z6876,Z260⟩,⟨Z1140,(R Z4808 u72 72),(R Z7697 u30 30),Z1140⟩,⟨(R u43 Z1793 43),(R Z5351 u84 84),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2614 113),Z6042,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z484,Z3821,Z7039,Z484⟩,⟨Z1212,(R Z4947 u84 84),Z1212,Z1212⟩,⟨Z2041,(R (R Z5530 u62 62) u126 126),Z2041,Z2041⟩,⟨(R u120 Z2870 120),(R Z6238 u16 16),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4190 u84 84),(R Z7299 u16 16),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1383 u28 28),(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2248 43),(R Z5671 u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3105,Z6422,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,Z6753,(R u65 Z115 65)⟩,⟨Z1045,(R (R Z4703 u62 62) u126 126),Z7501,Z1045⟩,⟨Z1594,Z5257,Z1594,Z1594⟩,⟨(R u113 Z2508 113),Z5846,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3675,(R Z6921 u16 16),(R (R Z299 u72 72) u78 78)⟩,⟨Z1156,(R Z4838 u72 72),Z7846,Z1156⟩,⟨(R Z1862 u40 40),(R (R (R (R Z5380 u62 62) u84 84) u96 96) u126 126),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z2678 u84 84),Z6088,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u43 Z522 43),Z3881,Z7083,(R u43 Z522 43)⟩,⟨Z1276,(R (R Z5000 u62 62) u126 126),Z1276,Z1276⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5564 u62 62) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,(R Z6278 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z773,(R (R Z4276 u84 84) u96 96),(R (R Z7323 u16 16) u30 30),Z773⟩,⟨(R u92 Z1449 92),(R Z5127 u78 78),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u45 Z2300 45),(R (R Z5705 u62 62) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3252,Z6480,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3339,(R Z6590 u30 30),(R u1 Z18 1)⟩,⟨Z898,Z4484,(R (R Z7363 u16 16) u30 30),Z898⟩,⟨Z1494,(R Z5164 u78 78),Z1494,Z1494⟩,⟨(R u109 Z2324 109),(R (R Z5752 u62 62) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z166,Z3550,Z6791,Z166⟩,⟨Z1096,(R (R Z4761 u72 72) u78 78),Z7573,Z1096⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5291,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2529 49),(R Z5968 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z354,Z3735,Z6957,Z354⟩,⟨Z1180,(R (R (R Z4874 u62 62) u72 72) u126 126),Z1180,Z1180⟩,⟨(R u109 Z1930 109),Z5443,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2763 120),Z6144,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z592,Z4067,(R Z7177 u16 16),Z592⟩,⟨(R (R Z1330 u28 28) u30 30),Z5036,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2210 43),(R Z5616 u96 96),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2997 u126 126),Z6334,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3399,Z6642,Z35⟩,⟨Z953,(R Z4566 u96 96),Z7406,Z953⟩,⟨Z1517,(R (R Z5198 u84 84) u96 96),Z1517,Z1517⟩,⟨Z2382,(R (R (R Z5786 u62 62) u96 96) u126 126),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z225 65),Z3591,(R Z6830 u30 30),(R u65 Z225 65)⟩,⟨Z1128,(R (R Z4787 u72 72) u84 84),Z7638,Z1128⟩,⟨Z1768,(R Z5331 u84 84),Z1768,Z1768⟩,⟨(R u49 Z2576 49),Z6010,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3773,Z6988,(R u65 Z446 65)⟩,⟨Z1196,Z4923,Z1196,Z1196⟩,⟨Z2012,Z5496,Z2012,Z2012⟩,⟨(R u120 Z2817 120),(R Z6200 u30 30),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4124 u78 78),Z7234,(R u45 Z622 45)⟩,⟨Z1351,(R Z5065 u78 78),Z1351,Z1351⟩,⟨(R u107 Z2235 107),(R Z5653 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3047,Z6384,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,(R Z6722 u30 30),(R u65 Z67 65)⟩,⟨Z992,Z4645,(R Z7456 u30 30),Z992⟩,⟨Z1581,Z5232,Z1581,Z1581⟩,⟨(R u49 Z2491 49),(R (R Z5821 u62 62) u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z267,Z3639,(R Z6892 u30 30),Z267⟩,⟨Z1144,(R Z4813 u72 72),Z7725,Z1144⟩,⟨Z1807,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1807,Z1807⟩,⟨Z2628,Z6052,Z2628,Z2628⟩⟩,⟨⟨Z495,Z3830,(R Z7055 u16 16),Z495⟩,⟨Z1222,(R Z4969 u96 96),Z1222,Z1222⟩,⟨(R u104 Z2080 104),Z5539,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z6246 u16 16),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4220,(R Z7304 u16 16),(R (R Z697 u16 16) u30 30)⟩,⟨(R u92 Z1388 92),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2252 43),(R (R Z5685 u62 62) u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3143 109),Z6434,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,Z6761,(R u65 Z125 65)⟩,⟨Z1065,(R (R Z4724 u62 62) u126 126),Z7509,Z1065⟩,⟨Z1610,(R (R Z5266 u62 62) u126 126),Z1610,Z1610⟩,⟨(R u113 Z2512 113),Z5854,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z308,Z3682,(R Z6927 u16 16),Z308⟩,⟨Z1160,(R Z4846 u72 72),Z1160,Z1160⟩,⟨(R u104 Z1870 104),(R Z5389 u84 84),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u49 Z2693 49),(R Z6106 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u107 Z542 107),(R Z3976 u72 72),(R Z7098 u30 30),(R u107 Z542 107)⟩,⟨Z1281,Z5006,Z1281,Z1281⟩,⟨Z2155,(R (R Z5570 u62 62) u126 126),Z2155,Z2155⟩,⟨Z2960,(R Z6286 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z810,Z4318,(R Z7329 u16 16),Z810⟩,⟨(R (R u92 Z1462 92) u96 96),(R Z5137 u78 78),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u45 Z2307 45),(R Z5712 u96 96),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3262 u128 128),Z6514,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z6604,(R u65 Z22 65)⟩,⟨Z907,Z4494,(R (R Z7368 u16 16) u30 30),Z907⟩,⟨Z1498,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1498,Z1498⟩,⟨(R u109 Z2328 109),(R Z5758 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3557,Z6798,(R Z189 u72 72)⟩,⟨Z1102,(R (R Z4767 u72 72) u78 78),Z7583,Z1102⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5297,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),Z5976,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3756,Z6963,(R Z374 u16 16)⟩,⟨Z1184,(R Z4886 u72 72),Z1184,Z1184⟩,⟨Z1962,Z5458,Z1962,Z1962⟩,⟨(R u120 Z2776 120),Z6156,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u92 Z599 92),Z4086,(R Z7183 u16 16),(R u92 Z599 92)⟩,⟨(R u92 Z1336 92),(R (R Z5045 u62 62) u126 126),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2216 43),Z5624,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3009 43),Z6342,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3432,Z6682,(R u1 Z39 1)⟩,⟨Z959,(R (R (R Z4583 u62 62) u96 96) u126 126),(R Z7414 u30 30),Z959⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z5202 u84 84),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5793,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3610,(R Z6849 u30 30),(R u65 Z233 65)⟩,⟨Z1132,(R (R Z4794 u72 72) u84 84),(R Z7655 u30 30),Z1132⟩,⟨Z1775,(R (R (R Z5338 u62 62) u84 84) u126 126),Z1775,Z1775⟩,⟨(R u49 Z2588 49),Z6018,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z463,Z3799,(R Z7004 u30 30),Z463⟩,⟨Z1200,Z4932,Z1200,Z1200⟩,⟨(R Z2020 u40 40),(R (R Z5508 u62 62) u126 126),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u120 Z2822 120),Z6214,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4156 u78 78),(R Z7260 u30 30),(R u45 Z634 45)⟩,⟨Z1360,(R Z5070 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2239 107),(R (R Z5661 u62 62) u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3080,Z6394,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,Z6735,(R u65 Z71 65)⟩,⟨Z999,(R (R Z4685 u62 62) u126 126),Z7463,Z999⟩,⟨Z1585,(R Z5237 u96 96),Z1585,Z1585⟩,⟨(R u49 Z2496 49),(R (R Z5830 u62 62) u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z272,Z3652,Z6905,Z272⟩,⟨Z1148,(R Z4821 u72 72),(R Z7773 u30 30),Z1148⟩,⟨(R u107 Z1827 107),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2651 u56 56),(R Z6068 u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z506 u78 78),Z3849,(R Z7061 u16 16),(R Z506 u78 78)⟩,⟨(R Z1227 u56 56),Z4973,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 (R u104 Z2087 104) 120),(R Z5544 u96 96),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z6257 u16 16) u30 30),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4241,(R Z7309 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1393 92),(R Z5106 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2272 107),(R (R Z5691 u62 62) u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3151 109),Z6442,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,(R Z6767 u16 16),(R u65 Z130 65)⟩,⟨Z1071,(R Z4737 u72 72),(R Z7531 u30 30),Z1071⟩,⟨Z1614,(R Z5270 u96 96),Z1614,Z1614⟩,⟨(R u113 Z2517 113),(R (R Z5866 u62 62) u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z321,Z3688,Z6933,Z321⟩,⟨Z1164,(R Z4856 u72 72),Z1164,Z1164⟩,⟨Z1877,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1877,Z1877⟩,⟨(R u113 Z2713 113),Z6114,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4016 u72 72),(R Z7119 u30 30),(R u107 Z551 107)⟩,⟨Z1293,(R Z5013 u96 96),Z1293,Z1293⟩,⟨Z2176,Z5578,Z2176,Z2176⟩,⟨(R Z2971 u62 62),Z6298,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),Z4376,(R Z7335 u16 16),(R (R Z828 u72 72) u96 96)⟩,⟨Z1466,(R Z5147 u78 78),Z1466,Z1466⟩,⟨(R u45 Z2311 45),Z5722,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 Z3274 64),Z6522,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,Z6616,(R u65 Z26 65)⟩,⟨Z929,Z4512,(R Z7380 u16 16),Z929⟩,⟨Z1506,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1506,Z1506⟩,⟨(R u45 Z2333 45),(R (R (R Z5766 u62 62) u96 96) u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3566,(R Z6809 u30 30),(R (R Z193 u72 72) u84 84)⟩,⟨Z1111,(R Z4773 u72 72),(R Z7600 u30 30),Z1111⟩,⟨Z1742,(R (R Z5305 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2553 113),Z5988,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3761,Z6971,(R (R Z379 u16 16) u40 40)⟩,⟨Z1188,(R (R (R Z4896 u62 62) u72 72) u126 126),Z1188,Z1188⟩,⟨(R u104 Z1973 104),Z5473,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2804,(R Z6170 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z606,Z4094,(R Z7193 u30 30),Z606⟩,⟨Z1342,Z5055,Z1342,Z1342⟩,⟨(R u107 Z2226 107),Z5632,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3031 107),Z6358,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,Z6694,(R u1 Z43 1)⟩,⟨Z980,(R (R Z4614 u62 62) u126 126),Z7426,Z980⟩,⟨Z1573,Z5211,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5804,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z247,Z3616,(R Z6854 u30 30),Z247⟩,⟨Z1136,(R Z4799 u72 72),Z7671,Z1136⟩,⟨Z1781,(R Z5345 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2604 113),Z6036,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z475,Z3813,Z7012,Z475⟩,⟨Z1204,(R Z4943 u84 84),Z1204,Z1204⟩,⟨(R u104 Z2029 104),Z5521,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2833,Z6222,Z2833,Z2833⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4181 u62 62) u78 78) u126 126),(R Z7294 u16 16),(R u109 Z663 109)⟩,⟨Z1374,(R (R Z5079 u78 78) u84 84),Z1374,Z1374⟩,⟨(R u43 Z2244 43),(R Z5666 u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u92 Z3093 92),(R Z6414 u30 30),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,Z6743,(R u1 Z99 1)⟩,⟨Z1008,Z4698,Z7490,Z1008⟩,⟨Z1589,(R Z5248 u96 96),Z1589,Z1589⟩,⟨(R u49 Z2502 49),(R (R Z5841 u62 62) u126 126),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3660,(R Z6917 u16 16),(R (R Z295 u72 72) u78 78)⟩,⟨Z1152,(R (R Z4828 u72 72) u96 96),(R Z7787 u30 30),Z1152⟩,⟨Z1852,(R (R Z5375 u84 84) u96 96),Z1852,Z1852⟩,⟨(R u120 Z2665 120),Z6073,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z510 u78 78),Z3866,Z7068,(R Z510 u78 78)⟩,⟨Z1255,(R (R Z4989 u62 62) u126 126),Z1255,Z1255⟩,⟨Z2102,(R Z5550 u96 96),Z2102,Z2102⟩,⟨(R u113 Z2924 113),(R Z6264 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z756,(R (R Z4248 u62 62) u126 126),(R Z7317 u16 16),Z756⟩,⟨Z1403,(R Z5112 u78 78),Z1403,Z1403⟩,⟨(R u107 Z2277 107),Z5697,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3220 64),(R Z6460 u30 30),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨Z152,Z3536,(R Z6777 u16 16),Z152⟩,⟨Z1078,(R (R (R Z4749 u62 62) u72 72) u126 126),(R Z7536 u30 30),Z1078⟩,⟨Z1618,(R (R (R Z5275 u62 62) u96 96) u126 126),Z1618,Z1618⟩,⟨(R u113 Z2521 113),Z5895,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z343,Z3712,Z6938,Z343⟩,⟨Z1171,(R (R Z4860 u72 72) u96 96),Z1171,Z1171⟩,⟨(R u104 Z1882 104),(R (R (R Z5410 u62 62) u84 84) u126 126),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u113 Z2720 113),Z6124,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4042 u62 62) u72 72) u126 126),(R Z7140 u30 30),(R u107 Z558 107)⟩,⟨Z1304,(R (R (R Z5019 u62 62) u96 96) u126 126),Z1304,Z1304⟩,⟨Z2197,(R (R Z5586 u62 62) u126 126),Z2197,Z2197⟩,⟨Z2982,Z6306,Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4414 u62 62) u126 126),(R Z7340 u16 16),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1483,(R (R Z5151 u78 78) u96 96),Z1483,Z1483⟩,⟨(R u109 Z2315 109),Z5735,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3321,(R Z6574 u30 30),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3327,(R Z6586 u30 30),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4468,(R Z7349 u16 16),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1490 u30 30),(R Z5157 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2321 109),Z5746,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z162,Z3545,Z6785,Z162⟩,⟨Z1093,(R (R (R Z4758 u72 72) u78 78) u96 96),Z7564,Z1093⟩,⟨(R Z1623 u96 96),Z5284,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2526 49),Z5962,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z350 u72 72),Z3721,(R Z6950 u30 30),(R Z350 u72 72)⟩,⟨Z1177,(R Z4870 u72 72),Z1177,Z1177⟩,⟨(R u109 Z1918 109),Z5424,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6138,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4056,(R Z7174 u16 16),(R (R Z588 u16 16) u28 28)⟩,⟨Z1316,Z5030,Z1316,Z1316⟩,⟨Z2204,(R Z5610 u96 96),Z2204,Z2204⟩,⟨(R Z2993 u126 126),Z6322,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3394,Z6636,(R u65 Z31 65)⟩,⟨Z934,Z4542,Z7399,Z934⟩,⟨Z1514,(R Z5194 u84 84),Z1514,Z1514⟩,⟨(R u109 Z2357 109),(R (R (R Z5777 u62 62) u96 96) u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3575,Z6822,(R u1 Z211 1)⟩,⟨Z1125,(R Z4783 u72 72),Z7625,Z1125⟩,⟨Z1754,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z5998,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3767,Z6980,(R u65 Z434 65)⟩,⟨Z1193,(R (R Z4911 u78 78) u96 96),Z1193,Z1193⟩,⟨Z1988,Z5485,Z1988,Z1988⟩,⟨(R Z2812 u56 56),Z6184,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4114 u62 62) u126 126),(R Z7218 u30 30),(R u92 Z611 92)⟩,⟨(R u92 Z1347 92),(R Z5061 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2232 107),(R (R Z5645 u62 62) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3042 107),Z6374,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,Z6717,(R u65 Z64 65)⟩,⟨(R Z986 u84 84),Z4638,Z7440,(R Z986 u84 84)⟩,⟨Z1578,(R Z5225 u96 96),Z1578,Z1578⟩,⟨(R u104 Z2479 104),Z5815,(R u104 Z2479 104),(R u104 Z2479 104)⟩⟩,⟨⟨Z261,Z3633,Z6884,Z261⟩,⟨Z1141,(R Z4810 u72 72),(R Z7702 u30 30),Z1141⟩,⟨(R u43 Z1801 43),(R Z5352 u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2616 113),Z6044,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z485,Z3823,(R Z7044 u30 30),Z485⟩,⟨Z1213,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1213,Z1213⟩,⟨Z2048,Z5531,Z2048,Z2048⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z6240 u16 16),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R Z693 u16 16),Z4206,(R Z7300 u16 16),(R Z693 u16 16)⟩,⟨(R Z1384 u28 28),(R (R Z5087 u78 78) u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2249 43),(R (R Z5678 u62 62) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3119 45),Z6424,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3501,(R Z6755 u30 30),(R u65 Z116 65)⟩,⟨Z1057,(R (R Z4704 u62 62) u126 126),(R Z7503 u30 30),Z1057⟩,⟨Z1596,(R Z5258 u96 96),Z1596,Z1596⟩,⟨(R u113 Z2509 113),(R (R Z5850 u62 62) u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3677,(R (R Z6923 u16 16) u30 30),Z300⟩,⟨Z1157,(R (R Z4839 u72 72) u96 96),Z1157,Z1157⟩,⟨(R Z1863 u40 40),(R (R Z5381 u84 84) u96 96),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2681,Z6092,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z528 43),Z3884,(R Z7086 u30 30),(R u43 Z528 43)⟩,⟨Z1278,(R Z5002 u96 96),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5565,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,(R Z6280 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z774,(R Z4290 u84 84),(R Z7325 u16 16),Z774⟩,⟨(R u92 Z1455 92),(R (R Z5128 u78 78) u96 96),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u45 Z2301 45),(R (R Z5707 u62 62) u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3258 u128 128),Z6484,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3345,(R Z6592 u30 30),(R u65 Z19 65)⟩,⟨Z904,Z4486,(R (R Z7365 u16 16) u30 30),Z904⟩,⟨Z1495,(R Z5165 u78 78),Z1495,Z1495⟩,⟨(R u109 Z2325 109),(R Z5753 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z167,Z3551,Z6793,Z167⟩,⟨Z1098,(R (R Z4763 u72 72) u78 78),Z7574,Z1098⟩,⟨Z1678,Z5292,Z1678,Z1678⟩,⟨(R u49 Z2530 49),Z5970,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z356,Z3737,Z6959,Z356⟩,⟨Z1181,(R Z4880 u72 72),Z1181,Z1181⟩,⟨Z1939,Z5446,Z1939,Z1939⟩,⟨(R u120 Z2764 120),Z6150,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u92 Z594 92),Z4074,(R (R Z7179 u16 16) u30 30),(R u92 Z594 92)⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R Z5040 u62 62) u126 126),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2212 43),Z5617,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2998 u126 126),Z6336,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3401,Z6644,(R u1 Z36 1)⟩,⟨Z954,(R Z4572 u96 96),Z7408,Z954⟩,⟨Z1518,(R Z5199 u84 84),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5787 u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3593,Z6834,(R u65 Z226 65)⟩,⟨Z1129,(R (R Z4788 u72 72) u84 84),Z7640,Z1129⟩,⟨Z1771,(R Z5333 u84 84),Z1771,Z1771⟩,⟨(R u49 Z2579 49),Z6012,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3774,Z6989,(R u65 Z449 65)⟩,⟨Z1197,Z4924,Z1197,Z1197⟩,⟨Z2015,(R (R Z5497 u62 62) u126 126),Z2015,Z2015⟩,⟨(R u120 Z2818 120),Z6202,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4142 u78 78),(R Z7239 u30 30),(R u45 Z625 45)⟩,⟨Z1352,(R Z5066 u78 78),Z1352,Z1352⟩,⟨(R u107 Z2236 107),Z5657,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3052,Z6386,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,Z6726,(R u65 Z68 65)⟩,⟨Z993,Z4647,(R Z7457 u30 30),Z993⟩,⟨Z1582,(R (R Z5233 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u49 Z2492 49),Z5822,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z268,Z3641,(R Z6901 u16 16),Z268⟩,⟨Z1145,(R Z4814 u72 72),(R Z7769 u30 30),Z1145⟩,⟨(R u107 Z1815 107),(R Z5362 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,Z6056,Z2648,Z2648⟩⟩,⟨⟨Z500,Z3842,(R Z7056 u16 16),Z500⟩,⟨(R Z1223 u56 56),Z4970,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (R Z5540 u62 62) u126 126),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R u120 Z2879 120),(R Z6248 u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z724,Z4224,(R Z7305 u16 16),Z724⟩,⟨(R u92 Z1390 92),(R Z5101 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2269 107),Z5686,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3145 109),Z6436,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3510,Z6762,(R u65 Z126 65)⟩,⟨Z1067,Z4728,Z7510,Z1067⟩,⟨Z1611,Z5267,Z1611,Z1611⟩,⟨(R u113 Z2513 113),(R (R Z5855 u62 62) u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z309,Z3683,(R Z6928 u16 16),Z309⟩,⟨Z1161,(R (R (R Z4847 u62 62) u72 72) u126 126),Z1161,Z1161⟩,⟨Z1873,(R Z5391 u84 84),Z1873,Z1873⟩,⟨(R u49 Z2694 49),(R Z6108 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z3980 u72 72) u78 78),(R Z7109 u30 30),(R u107 Z545 107)⟩,⟨Z1283,Z5007,Z1283,Z1283⟩,⟨Z2171,Z5574,Z2171,Z2171⟩,⟨Z2962,(R Z6288 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (R Z4362 u62 62) u126 126),(R Z7330 u16 16),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨(R u92 (R Z1463 u84 84) 92),(R (R Z5138 u78 78) u96 96),(R u92 (R Z1463 u84 84) 92),(R u92 (R Z1463 u84 84) 92)⟩,⟨(R u45 Z2308 45),(R (R (R Z5715 u62 62) u96 96) u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3263,Z6516,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,Z6610,(R u65 Z23 65)⟩,⟨Z908,Z4496,(R Z7375 u16 16),Z908⟩,⟨Z1499,(R Z5171 u78 78),Z1499,Z1499⟩,⟨Z2329,(R (R (R Z5759 u62 62) u96 96) u126 126),Z2329,Z2329⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3559,Z6801,(R (R Z190 u72 72) u84 84)⟩,⟨Z1105,(R (R Z4768 u72 72) u84 84),Z7584,Z1105⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5301 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),Z5978,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3758,Z6964,(R (R Z375 u16 16) u40 40)⟩,⟨Z1185,(R (R (R Z4887 u62 62) u72 72) u126 126),Z1185,Z1185⟩,⟨(R Z1964 u40 40),(R (R Z5462 u62 62) u126 126),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2785 u126 126),Z6158,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z602,Z4088,(R Z7184 u16 16),Z602⟩,⟨(R u92 Z1337 92),Z5046,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2223 43),Z5626,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3015 43),Z6350,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,Z6684,(R u1 Z40 1)⟩,⟨Z960,(R (R (R Z4584 u62 62) u96 96) u126 126),Z7415,Z960⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z5203 u84 84),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5794 u62 62) u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,(R Z6851 u30 30),(R u65 Z237 65)⟩,⟨Z1133,(R (R Z4796 u72 72) u84 84),(R Z7656 u30 30),Z1133⟩,⟨Z1778,(R Z5339 u84 84),Z1778,Z1778⟩,⟨(R u49 Z2591 49),Z6022,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z466,Z3800,(R Z7005 u30 30),Z466⟩,⟨Z1201,(R (R Z4935 u62 62) u126 126),Z1201,Z1201⟩,⟨(R Z2021 u40 40),Z5515,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u120 Z2823 120),Z6216,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4160 u78 78),(R Z7261 u30 30),(R u109 Z657 109)⟩,⟨Z1371,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1371,Z1371⟩,⟨(R u107 Z2240 107),Z5662,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u92 Z3082 92),Z6402,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩⟩,⟨⟨⟨Z88,Z3488,Z6736,Z88⟩,⟨Z1001,(R (R Z4687 u62 62) u126 126),Z7464,Z1001⟩,⟨Z1586,Z5244,Z1586,Z1586⟩,⟨(R u49 Z2497 49),(R (R Z5835 u62 62) u126 126),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z273,Z3653,(R Z6908 u30 30),Z273⟩,⟨Z1149,(R Z4823 u72 72),(R Z7774 u30 30),Z1149⟩,⟨Z1833,(R Z5372 u84 84),Z1833,Z1833⟩,⟨(R u120 Z2659 120),Z6069,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z507 u78 78),Z3854,(R Z7063 u16 16),(R Z507 u78 78)⟩,⟨(R u120 Z1231 120),Z4976,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u120 (R u104 Z2089 104) 120),(R Z5545 u96 96),(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨Z2893,(R (R Z6258 u16 16) u30 30),Z2893,Z2893⟩⟩,⟨⟨(R Z749 u16 16),Z4243,(R (R Z7311 u16 16) u30 30),(R Z749 u16 16)⟩,⟨(R u92 Z1394 92),(R Z5107 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2274 107),Z5693,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3153 u126 126),Z6444,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3522,(R Z6768 u16 16),Z141⟩,⟨Z1072,(R (R Z4741 u72 72) u96 96),(R Z7532 u30 30),Z1072⟩,⟨Z1615,(R Z5271 u96 96),Z1615,Z1615⟩,⟨(R u113 Z2518 113),Z5867,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z323,Z3707,Z6934,Z323⟩,⟨Z1166,(R (R (R Z4857 u62 62) u72 72) u126 126),Z1166,Z1166⟩,⟨Z1879,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2714 113),Z6116,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4020 u72 72),Z7125,(R u107 Z554 107)⟩,⟨Z1299,(R Z5014 u96 96),Z1299,Z1299⟩,⟨Z2177,(R (R Z5579 u62 62) u126 126),Z2177,Z2177⟩,⟨(R Z2972 u62 62),Z6300,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),Z4379,(R Z7336 u16 16),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1477,(R (R Z5148 u78 78) u96 96),Z1477,Z1477⟩,⟨(R u45 Z2312 45),(R (R Z5723 u62 62) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3283 64),Z6526,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,Z6618,(R u65 Z27 65)⟩,⟨(R Z930 u84 84),(R Z4514 u96 96),(R Z7388 u16 16),(R Z930 u84 84)⟩,⟨Z1507,(R Z5182 u78 78),Z1507,Z1507⟩,⟨(R u45 Z2334 45),(R Z5768 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z194,Z3569,Z6810,Z194⟩,⟨Z1114,(R (R Z4774 u72 72) u96 96),(R Z7601 u30 30),Z1114⟩,⟨Z1743,Z5306,Z1743,Z1743⟩,⟨(R u113 Z2554 113),(R Z5993 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z406,Z3762,(R Z6973 u30 30),Z406⟩,⟨Z1189,(R (R (R Z4901 u62 62) u72 72) u126 126),Z1189,Z1189⟩,⟨(R u104 Z1981 104),Z5475,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2807,(R Z6172 u16 16),Z2807,Z2807⟩⟩,⟨⟨(R u92 Z607 92),Z4100,Z7195,(R u92 Z607 92)⟩,⟨Z1343,(R (R Z5056 u62 62) u126 126),Z1343,Z1343⟩,⟨(R u107 Z2227 107),Z5633,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3033 107),(R Z6366 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,Z6696,(R u1 Z44 1)⟩,⟨Z982,(R (R Z4616 u62 62) u126 126),Z7429,Z982⟩,⟨Z1574,(R (R Z5220 u62 62) u126 126),Z1574,Z1574⟩,⟨Z2435,(R (R Z5805 u62 62) u126 126),Z2435,Z2435⟩⟩,⟨⟨Z249,Z3617,Z6858,Z249⟩,⟨Z1137,(R Z4801 u72 72),Z7679,Z1137⟩,⟨Z1782,(R Z5346 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R Z6037 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z477,Z3816,Z7020,Z477⟩,⟨Z1206,(R Z4944 u84 84),Z1206,Z1206⟩,⟨(R u104 Z2032 104),(R Z5522 u96 96),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2839,Z6226,Z2839,Z2839⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z7295 u16 16),(R u109 Z664 109)⟩,⟨Z1378,(R (R Z5080 u78 78) u84 84),Z1378,Z1378⟩,⟨(R u43 Z2245 43),(R Z5667 u96 96),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u92 Z3094 92),(R Z6416 u30 30),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,Z6749,(R u1 Z100 1)⟩,⟨(R Z1011 u28 28),Z4700,(R Z7492 u30 30),(R Z1011 u28 28)⟩,⟨Z1590,Z5252,Z1590,Z1590⟩,⟨(R u49 Z2505 49),Z5842,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3671,(R Z6918 u16 16),(R Z296 u72 72)⟩,⟨Z1153,(R Z4833 u72 72),(R Z7788 u30 30),Z1153⟩,⟨Z1853,(R (R Z5376 u84 84) u96 96),Z1853,Z1853⟩,⟨(R u120 Z2666 120),Z6076,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z511 u78 78),Z3868,Z7069,(R Z511 u78 78)⟩,⟨Z1266,Z4994,Z1266,Z1266⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5556,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),(R Z6266 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z758,(R Z4259 u84 84),(R Z7318 u16 16),Z758⟩,⟨Z1412,(R (R (R Z5113 u62 62) u78 78) u126 126),Z1412,Z1412⟩,⟨(R u107 Z2278 107),Z5699,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3237,Z6462,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z158,Z3539,Z6779,Z158⟩,⟨Z1083,(R (R Z4751 u72 72) u78 78),(R Z7537 u30 30),Z1083⟩,⟨(R Z1619 u96 96),(R Z5276 u96 96),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2522,Z5953,Z2522,Z2522⟩⟩,⟨⟨Z346,Z3713,Z6939,Z346⟩,⟨Z1172,(R (R Z4861 u72 72) u96 96),Z1172,Z1172⟩,⟨Z1883,(R Z5411 u84 84),Z1883,Z1883⟩,⟨(R u113 Z2725 113),Z6126,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z559,(R (R (R Z4044 u62 62) u72 72) u126 126),(R Z7141 u30 30),Z559⟩,⟨Z1305,(R Z5020 u96 96),Z1305,Z1305⟩,⟨Z2200,(R (R Z5596 u62 62) u126 126),Z2200,Z2200⟩,⟨Z2986,(R Z6314 u30 30),Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4416 u62 62) u126 126),(R Z7341 u16 16),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1484,(R (R Z5152 u78 78) u96 96),Z1484,Z1484⟩,⟨(R u109 Z2316 109),(R (R Z5736 u62 62) u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3322,(R Z6576 u30 30),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R Z6587 u30 30),(R u1 Z9 1)⟩,⟨Z883,Z4472,(R Z7351 u16 16),Z883⟩,⟨(R Z1491 u30 30),(R Z5159 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2322 109),(R (R Z5750 u62 62) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z164,Z3546,Z6788,Z164⟩,⟨Z1094,(R (R Z4759 u72 72) u78 78),Z7567,Z1094⟩,⟨Z1624,Z5289,Z1624,Z1624⟩,⟨(R u49 Z2527 49),Z5964,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z351 u72 72),Z3724,Z6952,(R Z351 u72 72)⟩,⟨Z1178,(R Z4871 u72 72),Z1178,Z1178⟩,⟨(R u109 Z1924 109),(R (R Z5429 u62 62) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2757 u56 56),Z6140,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4058 u84 84),(R Z7175 u16 16),(R (R Z590 u16 16) u28 28)⟩,⟨Z1317,Z5033,Z1317,Z1317⟩,⟨Z2205,(R Z5611 u96 96),Z2205,Z2205⟩,⟨(R Z2994 u126 126),Z6330,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3395,Z6638,(R u65 Z32 65)⟩,⟨Z936,(R (R Z4548 u62 62) u126 126),(R Z7402 u30 30),Z936⟩,⟨Z1515,(R Z5195 u84 84),Z1515,Z1515⟩,⟨(R u109 Z2360 109),(R (R (R Z5781 u62 62) u96 96) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3578,Z6824,(R u1 Z213 1)⟩,⟨Z1126,(R (R Z4785 u72 72) u84 84),(R Z7634 u30 30),Z1126⟩,⟨Z1755,(R Z5329 u84 84),Z1755,Z1755⟩,⟨Z2574,Z6000,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z437 65),Z3769,(R Z6983 u30 30),(R u65 Z437 65)⟩,⟨Z1194,(R Z4912 u78 78),Z1194,Z1194⟩,⟨Z1994,(R (R Z5486 u62 62) u126 126),Z1994,Z1994⟩,⟨(R u120 Z2815 120),Z6190,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z613,(R (R Z4116 u62 62) u126 126),(R Z7229 u30 30),Z613⟩,⟨(R u92 Z1348 92),(R (R Z5063 u78 78) u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2233 107),(R (R Z5650 u62 62) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3044 107),Z6376,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,Z6719,(R u65 Z65 65)⟩,⟨Z988,Z4640,(R Z7453 u30 30),Z988⟩,⟨Z1579,Z5229,Z1579,Z1579⟩,⟨(R Z2484 u128 128),(R (R Z5816 u62 62) u126 126),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z262,Z3635,(R Z6885 u16 16),Z262⟩,⟨Z1142,(R (R (R Z4811 u62 62) u72 72) u126 126),(R Z7703 u30 30),Z1142⟩,⟨(R u43 Z1802 43),(R (R Z5353 u84 84) u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2617 113),Z6048,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z488,Z3824,(R Z7053 u16 16),Z488⟩,⟨Z1215,Z4957,Z1215,Z1215⟩,⟨(R u104 Z2077 104),(R Z5532 u96 96),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u120 Z2873 120),(R Z6242 u16 16),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4208,(R Z7302 u16 16),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1385 u28 28),(R Z5088 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2250 43),Z5679,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3121 45),Z6430,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,Z6756,(R u65 Z117 65)⟩,⟨Z1063,Z4708,Z7504,Z1063⟩,⟨Z1597,Z5263,Z1597,Z1597⟩,⟨(R u113 Z2510 113),Z5851,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z304,Z3679,(R Z6924 u16 16),Z304⟩,⟨Z1158,(R Z4840 u72 72),Z1158,Z1158⟩,⟨Z1866,(R Z5384 u84 84),Z1866,Z1866⟩,⟨(R u49 Z2682 49),Z6096,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3885,Z7092,(R u43 Z531 43)⟩,⟨Z1279,Z5003,Z1279,Z1279⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5567,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2949,(R Z6282 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z775,(R (R (R Z4306 u62 62) u84 84) u126 126),(R Z7327 u16 16),Z775⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R Z5133 u78 78),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u45 Z2305 45),(R Z5709 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3260 u128 128),(R Z6498 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,(R Z6594 u30 30),(R u65 Z20 65)⟩,⟨Z905,Z4490,(R (R Z7366 u16 16) u30 30),Z905⟩,⟨Z1496,(R Z5166 u78 78),Z1496,Z1496⟩,⟨(R u109 Z2326 109),(R Z5754 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z176,Z3553,Z6794,Z176⟩,⟨Z1099,(R (R Z4765 u72 72) u78 78),Z7576,Z1099⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5295,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),Z5972,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z359,Z3739,Z6960,Z359⟩,⟨Z1182,(R (R (R Z4881 u62 62) u72 72) u126 126),Z1182,Z1182⟩,⟨Z1943,(R (R Z5452 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u120 Z2772 120),Z6152,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z596,Z4080,(R Z7180 u16 16),Z596⟩,⟨(R u92 Z1334 92),Z5042,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u43 Z2213 43),Z5619,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,Z6338,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,Z6676,(R u1 Z37 1)⟩,⟨Z957,(R (R (R Z4581 u62 62) u96 96) u126 126),Z7411,Z957⟩,⟨Z1550,(R Z5200 u84 84),Z1550,Z1550⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z5788 u62 62) u96 96) u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,Z6837,(R u65 Z227 65)⟩,⟨Z1130,(R (R (R Z4789 u72 72) u84 84) u96 96),(R Z7652 u30 30),Z1130⟩,⟨Z1772,(R Z5335 u84 84),Z1772,Z1772⟩,⟨(R u49 Z2586 49),Z6014,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z455,Z3793,(R Z7001 u30 30),Z455⟩,⟨Z1198,(R Z4927 u96 96),Z1198,Z1198⟩,⟨(R Z2017 u40 40),(R (R Z5501 u62 62) u126 126),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u120 Z2820 120),Z6204,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4144 u78 78),(R Z7257 u30 30),(R u45 Z627 45)⟩,⟨Z1353,(R Z5067 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2237 107),Z5658,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3063 64),Z6388,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,(R Z6732 u16 16),(R u65 Z69 65)⟩,⟨Z995,Z4648,(R Z7458 u30 30),Z995⟩,⟨Z1583,Z5234,Z1583,Z1583⟩,⟨(R u49 Z2493 49),(R (R Z5826 u62 62) u126 126),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z269,Z3649,Z6902,Z269⟩,⟨Z1146,(R (R Z4816 u72 72) u96 96),(R Z7771 u30 30),Z1146⟩,⟨(R u107 Z1818 107),(R (R Z5363 u84 84) u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2649 u56 56),Z6060,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z501,Z3847,(R Z7057 u16 16),Z501⟩,⟨(R Z1224 u56 56),Z4971,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u120 (R u104 Z2083 104) 120),Z5541,(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨(R u120 (R u104 Z2882 104) 120),(R Z6250 u16 16),(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4232,(R Z7307 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1391 92),(R Z5103 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2270 107),Z5687,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3147 109),Z6438,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R Z6764 u16 16),(R u65 Z127 65)⟩,⟨Z1068,(R (R Z4732 u62 62) u126 126),(R Z7513 u30 30),Z1068⟩,⟨Z1612,(R Z5268 u96 96),Z1612,Z1612⟩,⟨(R u113 Z2515 113),(R (R Z5860 u62 62) u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z310,Z3684,(R Z6929 u16 16),Z310⟩,⟨Z1162,(R Z4848 u72 72),Z1162,Z1162⟩,⟨(R u104 Z1875 104),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2708 113),Z6110,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z3984 u72 72),Z7110,(R u107 Z547 107)⟩,⟨Z1284,(R (R Z5010 u62 62) u126 126),Z1284,Z1284⟩,⟨Z2174,(R (R Z5575 u62 62) u126 126),Z2174,Z2174⟩,⟨(R Z2968 u62 62),Z6294,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z4364 u62 62) u126 126),(R Z7332 u16 16),(R (R Z826 u78 78) u96 96)⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u96 96),(R Z5143 u78 78),(R (R u92 (R Z1464 u84 84) 92) u96 96),(R (R u92 (R Z1464 u84 84) 92) u96 96)⟩,⟨(R u45 Z2309 45),(R Z5716 u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3270 64),Z6518,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z6612,(R u65 Z24 65)⟩,⟨Z926,(R (R Z4506 u62 62) u126 126),(R Z7378 u16 16),Z926⟩,⟨Z1501,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1501,Z1501⟩,⟨(R u45 Z2330 45),(R Z5761 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3560,Z6803,(R Z191 u84 84)⟩,⟨Z1107,(R Z4770 u72 72),(R Z7597 u30 30),Z1107⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5302,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),Z5980,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3759,Z6967,(R (R Z377 u16 16) u40 40)⟩,⟨Z1186,(R (R (R Z4892 u62 62) u72 72) u126 126),Z1186,Z1186⟩,⟨(R Z1965 u40 40),Z5463,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2787,Z6160,Z2787,Z2787⟩⟩,⟨⟨(R u92 Z603 92),Z4090,(R Z7185 u16 16),(R u92 Z603 92)⟩,⟨Z1338,(R (R Z5049 u62 62) u126 126),Z1338,Z1338⟩,⟨(R u43 Z2224 43),Z5629,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3018 43),Z6352,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,Z6690,(R u1 Z41 1)⟩,⟨Z962,Z4600,Z7419,Z962⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z5206 u62 62) u84 84) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5800 u62 62) u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3614,(R Z6852 u30 30),(R u65 Z239 65)⟩,⟨Z1134,(R (R (R (R Z4797 u62 62) u72 72) u84 84) u126 126),(R Z7657 u30 30),Z1134⟩,⟨Z1779,(R Z5343 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2602 113),Z6024,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z471,Z3810,(R Z7006 u30 30),Z471⟩,⟨Z1202,(R Z4938 u84 84),Z1202,Z1202⟩,⟨Z2022,Z5518,Z2022,Z2022⟩,⟨Z2828,Z6218,Z2828,Z2828⟩⟩,⟨⟨(R u109 Z659 109),(R Z4166 u78 78),(R Z7263 u30 30),(R u109 Z659 109)⟩,⟨Z1372,(R (R Z5074 u78 78) u84 84),Z1372,Z1372⟩,⟨(R u107 Z2241 107),(R Z5664 u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u92 Z3087 92),Z6404,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R Z6739 u30 30),(R u1 Z89 1)⟩,⟨Z1002,(R (R Z4688 u62 62) u126 126),Z7480,Z1002⟩,⟨Z1587,(R (R Z5245 u62 62) u126 126),Z1587,Z1587⟩,⟨(R u49 Z2499 49),Z5836,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z292,Z3654,Z6910,Z292⟩,⟨Z1150,(R (R (R Z4824 u62 62) u72 72) u126 126),(R Z7778 u30 30),Z1150⟩,⟨Z1837,(R (R Z5373 u84 84) u96 96),Z1837,Z1837⟩,⟨(R u120 Z2660 120),Z6070,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z508 u78 78),Z3860,(R Z7064 u16 16),(R Z508 u78 78)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R Z4977 u62 62) u126 126),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R u120 (R u104 Z2092 104) 120),(R Z5546 u96 96),(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨(R u49 Z2902 49),(R (R Z6260 u16 16) u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z750,Z4244,(R Z7313 u16 16),Z750⟩,⟨(R u92 Z1395 92),(R Z5108 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2275 107),Z5695,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3211,Z6452,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z146,Z3524,(R (R Z6770 u16 16) u30 30),Z146⟩,⟨Z1076,(R Z4745 u72 72),(R Z7534 u30 30),Z1076⟩,⟨Z1616,(R Z5272 u96 96),Z1616,Z1616⟩,⟨(R u113 Z2519 113),(R (R Z5868 u62 62) u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z324,Z3708,Z6935,Z324⟩,⟨Z1167,(R Z4858 u72 72),Z1167,Z1167⟩,⟨(R u104 Z1880 104),(R Z5407 u84 84),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u113 Z2718 113),Z6118,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4030 u72 72),(R Z7137 u30 30),(R u107 Z556 107)⟩,⟨Z1301,(R Z5015 u96 96),Z1301,Z1301⟩,⟨Z2178,Z5580,Z2178,Z2178⟩,⟨Z2975,Z6302,Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4380,(R Z7338 u16 16),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1478,(R (R Z5149 u78 78) u96 96),Z1478,Z1478⟩,⟨(R u109 Z2313 109),Z5729,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,(R Z6570 u30 30),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3388,Z6620,(R u65 Z28 65)⟩,⟨(R Z931 u84 84),Z4520,(R Z7392 u16 16),(R Z931 u84 84)⟩,⟨Z1509,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1509,Z1509⟩,⟨(R u45 Z2336 45),(R Z5771 u96 96),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3570,Z6815,(R u1 Z195 1)⟩,⟨Z1122,(R Z4779 u72 72),(R Z7602 u30 30),Z1122⟩,⟨Z1744,(R (R Z5310 u62 62) u126 126),Z1744,Z1744⟩,⟨(R u113 Z2555 113),(R Z5994 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3763,Z6975,(R u1 Z414 1)⟩,⟨Z1190,(R Z4902 u72 72),Z1190,Z1190⟩,⟨(R u104 Z1982 104),Z5478,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R Z2809 u56 56),Z6174,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u92 Z608 92),Z4102,(R Z7206 u30 30),(R u92 Z608 92)⟩,⟨(R u92 Z1344 92),(R (R Z5057 u78 78) u84 84),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2228 107),(R (R Z5636 u62 62) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3035 107),(R Z6368 u30 30),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,Z6702,(R u1 Z45 1)⟩,⟨(R Z983 u84 84),Z4620,Z7430,(R Z983 u84 84)⟩,⟨Z1575,Z5221,Z1575,Z1575⟩,⟨(R (R Z2457 u16 16) u40 40),Z5806,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z256,Z3618,Z6860,Z256⟩,⟨Z1138,(R Z4802 u72 72),Z7680,Z1138⟩,⟨Z1784,(R Z5347 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2612 113),(R Z6038 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z478,Z3817,Z7029,Z478⟩,⟨Z1207,(R Z4945 u84 84),Z1207,Z1207⟩,⟨Z2035,Z5527,Z2035,Z2035⟩,⟨(R u120 Z2867 120),(R Z6234 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4183 u62 62) u78 78) u126 126),(R Z7296 u16 16),(R Z665 u78 78)⟩,⟨(R Z1381 u28 28),(R (R Z5082 u78 78) u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2246 43),(R Z5669 u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u92 Z3098 92),Z6418,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,Z6751,(R u1 Z104 1)⟩,⟨Z1042,(R (R Z4701 u62 62) u126 126),Z7496,Z1042⟩,⟨Z1591,Z5255,Z1591,Z1591⟩,⟨(R u113 Z2506 113),Z5844,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3672,(R Z6919 u16 16),(R (R Z297 u72 72) u78 78)⟩,⟨Z1154,(R Z4835 u72 72),(R Z7791 u30 30),Z1154⟩,⟨(R Z1858 u40 40),(R (R Z5377 u84 84) u96 96),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2668,Z6084,Z2668,Z2668⟩⟩,⟨⟨Z512,Z3875,(R Z7073 u30 30),Z512⟩,⟨Z1270,Z4996,Z1270,Z1270⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5557 u62 62) u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2934 113),(R Z6274 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z764,(R Z4272 u84 84),(R Z7320 u16 16),Z764⟩,⟨(R u92 Z1442 92),(R Z5114 u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2298 45),(R (R Z5700 u62 62) u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3248,Z6464,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z159,Z3540,Z6781,Z159⟩,⟨Z1089,(R (R (R Z4752 u72 72) u78 78) u84 84),Z7541,Z1089⟩,⟨(R Z1620 u96 96),Z5279,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u49 Z2523 49),Z5956,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3715,Z6942,(R Z347 u72 72)⟩,⟨Z1173,(R (R Z4863 u72 72) u96 96),Z1173,Z1173⟩,⟨Z1887,(R (R (R Z5415 u62 62) u84 84) u126 126),Z1887,Z1887⟩,⟨(R u113 Z2726 113),Z6128,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z565,(R Z4048 u72 72),(R Z7142 u30 30),Z565⟩,⟨Z1306,Z5023,Z1306,Z1306⟩,⟨Z2201,(R (R Z5606 u62 62) u126 126),Z2201,Z2201⟩,⟨Z2987,(R Z6316 u30 30),Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4460,(R (R Z7344 u16 16) u30 30),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1487 u30 30),(R (R Z5154 u78 78) u96 96),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2317 109),Z5740,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3324,(R Z6582 u30 30),Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37028 ok37028)
