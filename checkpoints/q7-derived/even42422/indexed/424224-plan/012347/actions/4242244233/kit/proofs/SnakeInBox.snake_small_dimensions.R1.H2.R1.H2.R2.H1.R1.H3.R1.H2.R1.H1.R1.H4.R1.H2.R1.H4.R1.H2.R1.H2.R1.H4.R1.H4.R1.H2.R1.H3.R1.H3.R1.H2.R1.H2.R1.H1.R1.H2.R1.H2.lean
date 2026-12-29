import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s27738 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199957) (lf 8176268870715454) (lf 3589)) (node (lf 5263726380768838660) (lf 33860679696) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 64059) (lf 8949635720180782) (lf 64059) (lf 64059)) (node (lf 30724709) (lf 6906326220285964) (lf 30724709) (lf 30724709))) (node (node (lf 20573393541) (lf 197987) (lf 20573393541) (lf 20573393541)) (node (lf 15966585310344) (lf 8738938850148376) (lf 15966585310344) (lf 15966585310344)) (node (lf 17068593) (lf 26893914176) (lf 17068593) (lf 17068593)) (node (lf 62248164) (lf 8390117173024780) (lf 62248164) (lf 62248164))) (node (node (lf 6581132813) (lf 26218093596) (lf 6581132813) (lf 6581132813)) (node (lf 8386960926004390) (lf 17342305170460) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 16108059722890) (lf 14523475451942) (lf 16108059722890) (lf 16108059722890)) (node (lf 34021419701) (lf 8385584908751908) (lf 34021419701) (lf 34021419701))) (node (node (lf 40185479) (lf 65111672) (lf 40185479) (lf 40185479)) (node (lf 32796657812) (lf 8880226900676638) (lf 32796657812) (lf 32796657812)) (node (lf 56994457) (lf 7329637663262728) (lf 56994457) (lf 56994457)) (node (lf 34560400093) (lf 8315766725174314) (lf 34560400093) (lf 34560400093)))) (node (node (node (lf 99979) (lf 204071) (lf 8601373194116200) (lf 99979)) (node (lf 5299825683971458054) (lf 17062862796824) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740697631) (lf 8738255413472308) (lf 8740697631) (lf 8740697631)) (node (lf 64342725) (lf 6203875723856908) (lf 64342725) (lf 64342725))) (node (node (lf 37558923) (lf 219505) (lf 37558923) (lf 37558923)) (node (lf 28598827) (lf 8954168252889112) (lf 28598827) (lf 28598827)) (node (lf 104131) (lf 33875359816) (lf 104131) (lf 104131)) (node (lf 32138698415) (lf 16236883767310) (lf 32138698415) (lf 32138698415))) (node (node (lf 23794621065) (lf 34124367388) (lf 23794621065) (lf 23794621065)) (node (lf 23802237072) (lf 66649116) (lf 23802237072) (lf 23802237072)) (node (lf 21274185) (lf 15971284734000) (lf 21274185) (lf 21274185)) (node (lf 64874167) (lf 16239836557348) (lf 64874167) (lf 64874167))) (node (node (lf 14863981684872) (lf 11564209944592) (lf 14863981684872) (lf 14863981684872)) (node (lf 16930540702870) (lf 6767379195386920) (lf 16930540702870) (lf 16930540702870)) (node (lf 108235) (lf 6907837511914504) (lf 108235) (lf 108235)) (node (lf 34291445439) (lf 8388197054193706) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 43324037) (lf 210231) (lf 43324037) (lf 43324037)) (node (lf 7661178405) (lf 7259545943953432) (lf 7661178405) (lf 7661178405)) (node (lf 17062194719) (lf 34138553396) (lf 17062194719) (lf 17062194719)) (node (lf 119401) (lf 12113433092108) (lf 119401) (lf 119401))) (node (node (lf 37821060) (lf 213919) (lf 37821060) (lf 37821060)) (node (lf 55821) (lf 44060700) (lf 55821) (lf 55821)) (node (lf 54365831) (lf 14522662278152) (lf 54365831) (lf 54365831)) (node (lf 28627537) (lf 12114506833940) (lf 28627537) (lf 28627537))) (node (node (lf 7400970914441363) (lf 17065826906158) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 6556824359486610) (lf 8948396622106654) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 6128983214411523092) (lf 16799283079276) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33485089513) (lf 9023439096567844) (lf 33485089513) (lf 33485089513))) (node (node (lf 81439) (lf 8736601314180112) (lf 81439) (lf 81439)) (node (lf 16257413657) (lf 7049678807921704) (lf 16257413657) (lf 16257413657)) (node (lf 48671) (lf 16236078460936) (lf 48671) (lf 48671)) (node (lf 33880641) (lf 8177091625394224) (lf 33880641) (lf 33880641)))) (node (node (node (lf 39657095) (lf 213321) (lf 39657095) (lf 39657095)) (node (lf 14107828777) (lf 24199063576) (lf 14107828777) (lf 14107828777)) (node (lf 25684696735) (lf 33870641206) (lf 25684696735) (lf 25684696735)) (node (lf 17073762832552) (lf 16786373242892) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 23529856651) (lf 17480957361168) (lf 23529856651) (lf 23529856651)) (node (lf 23802500751) (lf 13218315528220) (lf 23802500751) (lf 23802500751)) (node (lf 31327621829) (lf 16383592160268) (lf 31327621829) (lf 31327621829)) (node (lf 8813030826419378) (lf 5992772710976548) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 28628560517) (lf 51213370) (lf 28628560517) (lf 28628560517)) (node (lf 14969381) (lf 6767927609027614) (lf 14969381) (lf 14969381)) (node (lf 108231) (lf 5780013451320328) (lf 108231) (lf 108231)) (node (lf 66451131) (lf 8317827772620838) (lf 66451131) (lf 66451131))) (node (node (lf 17055257) (lf 8878850632083472) (lf 17055257) (lf 17055257)) (node (lf 25145726619) (lf 8740315387177000) (lf 25145726619) (lf 25145726619)) (node (lf 120549) (lf 9023160460562440) (lf 120549) (lf 120549)) (node (lf 201607) (lf 8601228507404338) (lf 201607) (lf 201607))))) (node (node (node (node (lf 4650039322884967428) (lf 210207) (lf 9023992342046782) (lf 4650039322884967428)) (node (lf 30783392389) (lf 8953892301238288) (lf 30783392389) (lf 30783392389)) (node (lf 32801333) (lf 8950048037044270) (lf 32801333) (lf 32801333)) (node (lf 28625477) (lf 5851894561392652) (lf 28625477) (lf 28625477))) (node (node (lf 27022135941) (lf 199017) (lf 27022135941) (lf 27022135941)) (node (lf 5372024291182003210) (lf 27688737816) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 66113) (lf 33336389696) (lf 66113) (lf 66113)) (node (lf 122479) (lf 9023985631160332) (lf 122479) (lf 122479))) (node (node (lf 21242383) (lf 25007256604) (lf 21242383) (lf 21242383)) (node (lf 90673) (lf 14182002491420) (lf 90673) (lf 90673)) (node (lf 6020685853485732934) (lf 28364533802) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 8883537143507124) (lf 7330466055086116) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 41758343) (lf 17345813477460) (lf 41758343) (lf 41758343)) (node (lf 8470687271) (lf 34132786206) (lf 8470687271) (lf 8470687271)) (node (lf 65385161) (lf 5992768952880136) (lf 65385161) (lf 65385161)) (node (lf 17626208786652) (lf 15965762908202) (lf 17626208786652) (lf 17626208786652)))) (node (node (node (lf 68101) (lf 203051) (lf 9023586199198828) (lf 68101)) (node (lf 31050257063) (lf 6344065068055576) (lf 31050257063) (lf 31050257063)) (node (lf 17062723127) (lf 7050092735397940) (lf 17062723127) (lf 17062723127)) (node (lf 27577895) (lf 8385306809617420) (lf 27577895) (lf 27577895))) (node (node (lf 40705675) (lf 205173) (lf 40705675) (lf 40705675)) (node (lf 22029) (lf 12528165338140) (lf 22029) (lf 22029)) (node (lf 11406619796866052) (lf 28508203086) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 16455422287022) (lf 8390117441460238) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 12114126772360) (lf 17343522076702) (lf 12114126772360) (lf 12114126772360)) (node (lf 91699) (lf 17488066179100) (lf 91699) (lf 91699)) (node (lf 28105872017) (lf 16246163167282) (lf 28105872017) (lf 28105872017)) (node (lf 8953906156129462) (lf 8175853064191012) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 29031213192) (lf 12801165244432) (lf 29031213192) (lf 29031213192)) (node (lf 16257413687) (lf 6415947788740648) (lf 16257413687) (lf 16257413687)) (node (lf 104091) (lf 8596687384761352) (lf 104091) (lf 104091)) (node (lf 17626477223102) (lf 9023165023965226) (lf 17626477223102) (lf 17626477223102)))) (node (node (node (lf 51714693) (lf 201017) (lf 51714693) (lf 51714693)) (node (lf 6587436553) (lf 8948395816800280) (lf 6587436553) (lf 6587436553)) (node (lf 25954186927) (lf 8738530559816758) (lf 25954186927) (lf 25954186927)) (node (lf 16267907625) (lf 8174887770284044) (lf 16267907625) (lf 16267907625))) (node (node (lf 10615529999) (lf 211867) (lf 10615529999) (lf 10615529999)) (node (lf 14911036967) (lf 12392873352220) (lf 14911036967) (lf 14911036967)) (node (lf 9816541705) (lf 14519710525452) (lf 9816541705) (lf 9816541705)) (node (lf 33870417) (lf 8315763772384276) (lf 33870417) (lf 33870417))) (node (node (lf 11416121877) (lf 12806024623156) (lf 11416121877) (lf 11416121877)) (node (lf 8527424342803602) (lf 7048852832017438) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 7755433910044820) (lf 5216926054750216) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 17625670871256) (lf 8315216432485414) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 21381328527) (lf 6415119933788176) (lf 21381328527) (lf 21381328527)) (node (lf 5624718865320142872) (lf 7261197358891048) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 34417520848) (lf 8175849306094600) (lf 34417520848) (lf 34417520848)) (node (lf 34560932545) (lf 8389847126954032) (lf 34560932545) (lf 34560932545)))) (node (node (node (lf 6977933276680327) (lf 210255) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 22726658697) (lf 6556820569615384) (lf 22726658697) (lf 22726658697)) (node (lf 34275683999) (lf 25818595386) (lf 34275683999) (lf 34275683999)) (node (lf 62773995) (lf 8316587332369420) (lf 62773995) (lf 62773995))) (node (node (lf 27824823943) (lf 13424765463576) (lf 27824823943) (lf 27824823943)) (node (lf 32124526247) (lf 17341499861020) (lf 32124526247) (lf 32124526247)) (node (lf 29180138121) (lf 16246153730062) (lf 29180138121) (lf 29180138121)) (node (lf 16271059509) (lf 7329778860313636) (lf 16271059509) (lf 16271059509))) (node (node (lf 14588969297028) (lf 50415168) (lf 14588969297028) (lf 14588969297028)) (node (lf 15718443557) (lf 8949358694788126) (lf 15718443557) (lf 15718443557)) (node (lf 102039) (lf 8313288260590600) (lf 102039) (lf 102039)) (node (lf 65922747) (lf 8390120662685734) (lf 65922747) (lf 65922747))) (node (node (lf 17054225) (lf 8949356815739920) (lf 17054225) (lf 17054225)) (node (lf 17205419664538) (lf 6767792317556782) (lf 17205419664538) (lf 17205419664538)) (node (lf 120551) (lf 9023985094289416) (lf 120551) (lf 120551)) (node (lf 206083) (lf 16380765699128) (lf 206083) (lf 206083))))) (node (node (node (node (lf 83589) (lf 198949) (lf 8390124689217604) (lf 83589)) (node (lf 8034428933981316) (lf 11977602119704) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 27165) (lf 28499814446) (lf 27165) (lf 27165)) (node (lf 26511909) (lf 11288799365132) (lf 26511909) (lf 26511909))) (node (node (lf 27022144137) (lf 209257) (lf 27022144137) (lf 27022144137)) (node (lf 12805221467274) (lf 34131213336) (lf 12805221467274) (lf 12805221467274)) (node (lf 34410429616) (lf 8740318608402496) (lf 34410429616) (lf 34410429616)) (node (lf 33349167) (lf 11289067800590) (lf 33349167) (lf 33349167))) (node (node (lf 12853769) (lf 83484) (lf 12853769) (lf 12853769)) (node (lf 25129) (lf 17480549957660) (lf 25129) (lf 25129)) (node (lf 32132931215) (lf 15971283161130) (lf 32132931215) (lf 32132931215)) (node (lf 33354359) (lf 12254093272100) (lf 33354359) (lf 33354359))) (node (node (lf 6565385) (lf 5569595485728784) (lf 6565385) (lf 6565385)) (node (lf 25683650215) (lf 8740314044999710) (lf 25683650215) (lf 25683650215)) (node (lf 63059) (lf 6696456399899656) (lf 63059) (lf 63059)) (node (lf 17347436095) (lf 7331428933073962) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 18092549) (lf 210223) (lf 18092549) (lf 18092549)) (node (lf 31052357287) (lf 8947708622027800) (lf 31052357287) (lf 31052357287)) (node (lf 8471211567) (lf 8738942608244788) (lf 8471211567) (lf 8471211567)) (node (lf 61198023) (lf 6696731814679564) (lf 61198023) (lf 61198023))) (node (node (lf 7118946179815563) (lf 213369) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 12864013) (lf 14177439071260) (lf 12864013) (lf 12864013)) (node (lf 8036632260609156) (lf 33878505556) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 33873517) (lf 8596276678510612) (lf 33873517) (lf 33873517))) (node (node (lf 14317311563912) (lf 13770111881256) (lf 14317311563912) (lf 14317311563912)) (node (lf 5516420955310679586) (lf 6415121812836382) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 43603) (lf 15971288404030) (lf 43603) (lf 43603)) (node (lf 16271069753) (lf 8317827504185380) (lf 16271069753) (lf 16271069753))) (node (node (lf 41760395) (lf 14175560022032) (lf 41760395) (lf 41760395)) (node (lf 8739121705) (lf 8738116363905064) (lf 8739121705) (lf 8739121705)) (node (lf 32815701) (lf 8315624722817032) (lf 32815701) (lf 32815701)) (node (lf 17347443321) (lf 8315767530480688) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 69127) (lf 198973) (lf 69127) (lf 69127)) (node (lf 14103629321) (lf 23393754136) (lf 14103629321) (lf 14103629321)) (node (lf 25954184863) (lf 25817546806) (lf 25954184863) (lf 25954184863)) (node (lf 33481411241) (lf 9019312706707468) (lf 33481411241) (lf 33481411241))) (node (node (lf 21378702987) (lf 219519) (lf 21378702987) (lf 21378702987)) (node (lf 14910510631) (lf 13767268129820) (lf 14910510631) (lf 14910510631)) (node (lf 14112033289) (lf 14523468636172) (lf 14112033289) (lf 14112033289)) (node (lf 12956659814015024) (lf 16787446984724) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 4973805503337735172) (lf 17478949076020) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 7664330261) (lf 6415946446563358) (lf 7664330261) (lf 7664330261)) (node (lf 61017) (lf 6202088480577544) (lf 61017) (lf 61017)) (node (lf 128635) (lf 8315766188303398) (lf 128635) (lf 128635))) (node (node (lf 25543128214) (lf 8948394743058448) (lf 25543128214) (lf 25543128214)) (node (lf 16545331) (lf 8739490753450024) (lf 16545331) (lf 16545331)) (node (lf 67219664) (lf 8387367857063944) (lf 67219664) (lf 67219664)) (node (lf 67500793) (lf 9023440707180592) (lf 67500793) (lf 67500793)))) (node (node (node (lf 4757210232804084740) (lf 218453) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 23800924809) (lf 6768201681630232) (lf 23800924809) (lf 23800924809)) (node (lf 8950050334530718) (lf 8879680902955066) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 62772907) (lf 8316999649232908) (lf 62772907) (lf 62772907))) (node (node (lf 7258857692533894) (lf 51195928) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25681548967) (lf 47737884) (lf 25681548967) (lf 25681548967)) (node (lf 8177095005538440) (lf 16246155302932) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 6705727369733253172) (lf 9018628733160484) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 14592728181380) (lf 17343530989632) (lf 14592728181380) (lf 14592728181380)) (node (lf 30698005) (lf 8949633572697118) (lf 30698005) (lf 30698005)) (node (lf 23374409) (lf 8313700577454088) (lf 23374409) (lf 23374409)) (node (lf 33880693) (lf 12117459623978) (lf 33880693) (lf 33880693))) (node (node (lf 20003) (lf 8738937776406544) (lf 20003) (lf 20003)) (node (lf 17069621) (lf 6556823522405422) (lf 17069621) (lf 17069621)) (node (lf 124651) (lf 6202226456402956) (lf 124651) (lf 124651)) (node (lf 200969) (lf 16386402865208) (lf 200969) (lf 200969))))) (node (node (node (node (lf 83591) (lf 208165) (lf 8390126299830352) (lf 83591)) (node (lf 7394315783) (lf 13214557419544) (lf 7394315783) (lf 7394315783)) (node (lf 11126791400351772) (lf 8739903875619886) (lf 11126791400351772) (lf 11126791400351772)) (node (lf 61196965) (lf 8174063136557068) (lf 61196965) (lf 61196965))) (node (node (lf 7048439728771718) (lf 213361) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8245948290253962) (lf 8881050729097240) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 67207856) (lf 8954173621598272) (lf 67207856) (lf 67207856)) (node (lf 34288293583) (lf 8174475721856014) (lf 34288293583) (lf 34288293583))) (node (node (lf 28089589389) (lf 28505319452) (lf 28089589389) (lf 28089589389)) (node (lf 23802499729) (lf 54041628) (lf 23802499729) (lf 23802499729)) (node (lf 16383207117966) (lf 17620550615082) (lf 16383207117966) (lf 16383207117966)) (node (lf 66974455) (lf 9019453366887460) (lf 66974455) (lf 66974455))) (node (node (lf 14955017) (lf 20438855696) (lf 14955017) (lf 14955017)) (node (lf 13081309170838) (lf 8954169058195486) (lf 13081309170838) (lf 13081309170838)) (node (lf 113363) (lf 9018624975064072) (lf 113363) (lf 113363)) (node (lf 6886012573489609790) (lf 8176266186360874) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 18098693) (lf 202035) (lf 18098693) (lf 18098693)) (node (lf 8104935117636742) (lf 6555858496933912) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17062196783) (lf 8739492364062772) (lf 17062196783) (lf 17062196783)) (node (lf 62770855) (lf 8315212942824460) (lf 62770855) (lf 62770855))) (node (node (lf 19364385924) (lf 219513) (lf 19364385924) (lf 19364385924)) (node (lf 28598797) (lf 12392068042780) (lf 28598797) (lf 28598797)) (node (lf 54366919) (lf 34157427836) (lf 54366919) (lf 54366919)) (node (lf 29151825) (lf 11702189970452) (lf 29151825) (lf 29151825))) (node (node (lf 47000211) (lf 12805219316782) (lf 47000211) (lf 47000211)) (node (lf 24609384083) (lf 7259546749259806) (lf 24609384083) (lf 24609384083)) (node (lf 108179) (lf 16386402865235) (lf 108179) (lf 108179)) (node (lf 6777925770117427256) (lf 8600951750447140) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 12803069781130) (lf 5921851526102032) (lf 12803069781130) (lf 12803069781130)) (node (lf 16255314473) (lf 8738253802859560) (lf 16255314473) (lf 16255314473)) (node (lf 129757) (lf 7330599735944200) (lf 129757) (lf 129757)) (node (lf 17347441217) (lf 16378886647856) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 37556871) (lf 198981) (lf 37556871) (lf 37556871)) (node (lf 7661177353) (lf 8948808133663768) (lf 7661177353) (lf 7661177353)) (node (lf 34276212383) (lf 8950049110786102) (lf 34276212383) (lf 34276212383)) (node (lf 17073763371176) (lf 8386131443344396) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 23526186631) (lf 13425300239376) (lf 23526186631) (lf 23526186631)) (node (lf 14914706959) (lf 17340694551580) (lf 14914706959) (lf 14914706959)) (node (lf 5912387943877871624) (lf 15961736390156) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64875251) (lf 8390118246766612) (lf 64875251) (lf 64875251))) (node (node (lf 24333593235) (lf 14594749278262) (lf 24333593235) (lf 24333593235)) (node (lf 30698035) (lf 7471477617092638) (lf 30698035) (lf 30698035)) (node (lf 111315) (lf 8313150821636104) (lf 111315) (lf 111315)) (node (lf 33355323) (lf 17614499770406) (lf 33355323) (lf 33355323))) (node (node (lf 8141337) (lf 8878438315219984) (lf 8141337) (lf 8141337)) (node (lf 25684698795) (lf 33330098216) (lf 25684698795) (lf 25684698795)) (node (lf 58987) (lf 8599298724896776) (lf 58987) (lf 58987)) (node (lf 17695063011520) (lf 16791473516594) (lf 17695063011520) (lf 17695063011520)))) (node (node (node (lf 22720877191) (lf 218455) (lf 22720877191) (lf 22720877191)) (node (lf 12117354301576) (lf 8879264022688792) (lf 12117354301576) (lf 12117354301576)) (node (lf 17071673) (lf 33871689786) (lf 17071673) (lf 17071673)) (node (lf 121453) (lf 8319473550413836) (lf 121453) (lf 121453))) (node (node (lf 7259959083209862) (lf 17343520503832) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32128196267) (lf 13219120837660) (lf 32128196267) (lf 32128196267)) (node (lf 104011) (lf 15971281588260) (lf 104011) (lf 104011)) (node (lf 34022484661) (lf 6907841270010916) (lf 34022484661) (lf 34022484661))) (node (node (lf 14433815) (lf 17481641819208) (lf 14433815) (lf 14433815)) (node (lf 32930876053) (lf 8738939655454750) (lf 32930876053) (lf 32930876053)) (node (lf 31765017) (lf 6274106492733448) (lf 31765017) (lf 31765017)) (node (lf 34560407277) (lf 8315629286219818) (lf 34560407277) (lf 34560407277))) (node (node (lf 85667) (lf 8739487532224528) (lf 85667) (lf 85667)) (node (lf 30261) (lf 8878992097569838) (lf 30261) (lf 30261)) (node (lf 124579) (lf 9016976244481036) (lf 124579) (lf 124579)) (node (lf 208137) (lf 16799258171448) (lf 208137) (lf 208137)))))) (node (node (node (node (node (lf 9733) (lf 202005) (lf 8177093504442430) (lf 9733)) (node (lf 24337795717) (lf 34129116176) (lf 24337795717) (lf 24337795717)) (node (lf 32798237) (lf 25815449646) (lf 32798237) (lf 32798237)) (node (lf 27576901) (lf 8172963624921100) (lf 27576901) (lf 27576901))) (node (node (lf 22720877189) (lf 200035) (lf 22720877189) (lf 22720877189)) (node (lf 15966585309320) (lf 8879676339552280) (lf 15966585309320) (lf 15966585309320)) (node (lf 33337) (lf 8739493974675520) (lf 33337) (lf 33337)) (node (lf 66181866) (lf 8601223407130636) (lf 66181866) (lf 66181866))) (node (node (lf 4464137) (lf 24201947164) (lf 4464137) (lf 4464137)) (node (lf 8385998717799566) (lf 17479744648220) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 106063) (lf 16246160021542) (lf 106063) (lf 106063)) (node (lf 32943483573) (lf 9018903611069476) (lf 32943483573) (lf 32943483573))) (node (node (lf 48050839) (lf 66160252) (lf 48050839) (lf 48050839)) (node (lf 93751) (lf 28495620126) (lf 93751) (lf 93751)) (node (lf 111305) (lf 8174062599686152) (lf 111305) (lf 111305)) (node (lf 34021432029) (lf 8597241703982122) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 83603) (lf 207143) (lf 9023585662327912) (lf 83603)) (node (lf 5299825684776764422) (lf 17337741752344) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17062723131) (lf 8878992902876212) (lf 17062723131) (lf 17062723131)) (node (lf 64342693) (lf 11426238319628) (lf 64342693) (lf 64342693))) (node (node (lf 40704651) (lf 199029) (lf 40704651) (lf 40704651)) (node (lf 22053) (lf 11566088993820) (lf 22053) (lf 22053)) (node (lf 100933) (lf 34143796296) (lf 100933) (lf 100933)) (node (lf 34288279215) (lf 8386956345506830) (lf 34288279215) (lf 34288279215))) (node (node (lf 28089588361) (lf 34142485532) (lf 28089588361) (lf 28089588361)) (node (lf 25816292496) (lf 17344989535260) (lf 25816292496) (lf 25816292496)) (node (lf 21274129) (lf 16246162642992) (lf 21274129) (lf 21274129)) (node (lf 66973415) (lf 16377276035108) (lf 66973415) (lf 66973415))) (node (node (lf 29031214228) (lf 11976528377872) (lf 29031214228) (lf 29031214228)) (node (lf 7664855593) (lf 7048854174194728) (lf 7664855593) (lf 7664855593)) (node (lf 128723) (lf 7330049980126216) (lf 128723) (lf 128723)) (node (lf 34290392767) (lf 8319477576945706) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 51712645) (lf 214327) (lf 51712645) (lf 51712645)) (node (lf 5513169417) (lf 7470652178059288) (lf 5513169417) (lf 5513169417)) (node (lf 17062190623) (lf 8883528388374580) (lf 17062190623) (lf 17062190623)) (node (lf 31773257) (lf 6697144131543052) (lf 31773257) (lf 31773257))) (node (node (lf 73231) (lf 215421) (lf 73231) (lf 73231)) (node (lf 10562739783616524) (lf 17065010286620) (lf 10562739783616524) (lf 10562739783616524)) (node (lf 60657287) (lf 14523467587592) (lf 60657287) (lf 60657287)) (node (lf 28627505) (lf 8174888844025876) (lf 28627505) (lf 28627505))) (node (node (lf 76309) (lf 17343526271022) (lf 76309) (lf 76309)) (node (lf 8527424343074466) (lf 6415534129699870) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 29718055573) (lf 17623916806252) (lf 29718055573) (lf 29718055573)) (node (lf 34559355625) (lf 9023576535522340) (lf 34559355625) (lf 34559355625))) (node (node (lf 8138255) (lf 8877338803584016) (lf 8138255) (lf 8138255)) (node (lf 16255308313) (lf 8879266170172456) (lf 16255308313) (lf 16255308313)) (node (lf 58045137) (lf 17610473238536) (lf 58045137) (lf 58045137)) (node (lf 33878593) (lf 8317829114798128) (lf 33878593) (lf 33878593)))) (node (node (node (lf 43851399) (lf 214345) (lf 43851399) (lf 43851399)) (node (lf 14105727497) (lf 8738114216421400) (lf 14105727497) (lf 14105727497)) (node (lf 34275686063) (lf 34139077686) (lf 34275686063) (lf 34275686063)) (node (lf 120427) (lf 17611010109452) (lf 120427) (lf 120427))) (node (node (lf 27824823947) (lf 26212317208) (lf 27824823947) (lf 27824823947)) (node (lf 32124526251) (lf 47212572) (lf 32124526251) (lf 32124526251)) (node (lf 28104297097) (lf 16795909023756) (lf 28104297097) (lf 28104297097)) (node (lf 125557) (lf 6203878945082404) (lf 125557) (lf 125557))) (node (node (lf 28635902613) (lf 14594750326842) (lf 28635902613) (lf 28635902613)) (node (lf 14969365) (lf 24469072926) (lf 14969365) (lf 14969365)) (node (lf 126675) (lf 5991119685426184) (lf 126675) (lf 126675)) (node (lf 66975475) (lf 8319477040074790) (lf 66975475) (lf 66975475))) (node (node (lf 17055249) (lf 8949219376785424) (lf 17055249) (lf 17055249)) (node (lf 33737762475) (lf 8883526777761832) (lf 33737762475) (lf 33737762475)) (node (lf 124645) (lf 8390116636153864) (lf 124645) (lf 124645)) (node (lf 201987) (lf 9023440975616050) (lf 201987) (lf 201987))))) (node (node (node (node (lf 69253) (lf 215327) (lf 8317831799152708) (lf 69253)) (node (lf 12392097727620) (lf 8954167179147280) (lf 12392097727620) (lf 12392097727620)) (node (lf 33309) (lf 26889195566) (lf 33309) (lf 33309)) (node (lf 28625445) (lf 5992632050796556) (lf 28625445) (lf 28625445))) (node (node (lf 22722978441) (lf 201065) (lf 22722978441) (lf 22722978441)) (node (lf 25144678027) (lf 28494047256) (lf 25144678027) (lf 25144678027)) (node (lf 17068593) (lf 33873262656) (lf 17068593) (lf 17068593)) (node (lf 29152847) (lf 5851894829828110) (lf 29152847) (lf 29152847))) (node (node (lf 4463113) (lf 26221245468) (lf 4463113) (lf 4463113)) (node (lf 25135) (lf 14594320924700) (lf 25135) (lf 25135)) (node (lf 6020121941324106766) (lf 14525355555882) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 8742593090398388) (lf 8174890991509540) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 48053911) (lf 17483252431956) (lf 48053911) (lf 48053911)) (node (lf 8470160935) (lf 8739901728136222) (lf 8470160935) (lf 8470160935)) (node (lf 56988313) (lf 6203875186985992) (lf 56988313) (lf 56988313)) (node (lf 17419646130396) (lf 16240641863722) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 3412485) (lf 204075) (lf 9023998516062316) (lf 3412485)) (node (lf 24606232199) (lf 6766277536267288) (lf 24606232199) (lf 24606232199)) (node (lf 8740691487) (lf 25817022516) (lf 8740691487) (lf 8740691487)) (node (lf 29150759) (lf 9018625511934988) (lf 29150759) (lf 29150759))) (node (node (lf 44899979) (lf 209269) (lf 44899979) (lf 44899979)) (node (lf 55851) (lf 13215362726940) (lf 55851) (lf 55851)) (node (lf 15696547384002) (lf 33876932686) (lf 15696547384002) (lf 15696547384002)) (node (lf 17486886575278) (lf 6274108103346196) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 14313150027912) (lf 11979780283432) (lf 14313150027912) (lf 14313150027912)) (node (lf 7933291059) (lf 17488603052060) (lf 7933291059) (lf 7933291059)) (node (lf 54894225) (lf 25523158072) (lf 54894225) (lf 54894225)) (node (lf 127609) (lf 8316590553594916) (lf 127609) (lf 127609))) (node (node (lf 8141339) (lf 13213483677712) (lf 8141339) (lf 8141339)) (node (lf 7664849433) (lf 6767791512250408) (lf 7664849433) (lf 7664849433)) (node (lf 128667) (lf 12112896221192) (lf 128667) (lf 128667)) (node (lf 17626476174526) (lf 8601227433662506) (lf 17626476174526) (lf 17626476174526)))) (node (node (node (lf 43330181) (lf 205113) (lf 43330181) (lf 43330181)) (node (lf 14105727527) (lf 6415533324393496) (lf 14105727527) (lf 14105727527)) (node (lf 25954186911) (lf 8879268049220662) (lf 25954186911) (lf 25954186911)) (node (lf 6489412817325690920) (lf 8315625259687948) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 6316367371) (lf 213375) (lf 6316367371) (lf 6316367371)) (node (lf 14911036943) (lf 12530312829980) (lf 14911036943) (lf 14911036943)) (node (lf 14114132551) (lf 14521858017292) (lf 14114132551) (lf 14114132551)) (node (lf 27566641) (lf 8597238751192084) (lf 27566641) (lf 27566641))) (node (node (lf 11415071237) (lf 13425309676596) (lf 11415071237) (lf 11415071237)) (node (lf 92725) (lf 7259959066123294) (lf 92725) (lf 92725)) (node (lf 8600134121530516) (lf 5779876012365832) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17144231350488) (lf 12116922753062) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 25677346447) (lf 6766963657297936) (lf 25677346447) (lf 25677346447)) (node (lf 5624718383880622104) (lf 8738940997632040) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 57782480) (lf 8316586795498504) (lf 57782480) (lf 57782480)) (node (lf 67501817) (lf 8600953361059888) (lf 67501817) (lf 67501817)))) (node (node (node (lf 70153) (lf 215375) (lf 70153) (lf 70153)) (node (lf 31317118629) (lf 24467500056) (lf 31317118629) (lf 31317118629)) (node (lf 6768549873409182) (lf 7261199774810170) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 65919723) (lf 8386956077071372) (lf 65919723) (lf 65919723))) (node (node (lf 27829018247) (lf 13425302336536) (lf 27829018247) (lf 27829018247)) (node (lf 25682075279) (lf 17478939338780) (lf 25682075279) (lf 25682075279)) (node (lf 31327621769) (lf 14521860114452) (lf 31327621769) (lf 31327621769)) (node (lf 16807930421) (lf 8174203796737060) (lf 16807930421) (lf 16807930421))) (node (node (lf 14592728181394) (lf 51216448) (lf 14592728181394) (lf 14592728181394)) (node (lf 15718443541) (lf 6768202486936606) (lf 15718443541) (lf 15718443541)) (node (lf 126615) (lf 9016975707610120) (lf 126615) (lf 126615)) (node (lf 65918651) (lf 8601226896791590) (lf 65918651) (lf 65918651))) (node (node (lf 17052177) (lf 8738525459543056) (lf 17052177) (lf 17052177)) (node (lf 17205419660442) (lf 8738117169211438) (lf 17205419660442) (lf 17205419660442)) (node (lf 124647) (lf 5780013988191244) (lf 124647) (lf 124647)) (node (lf 207763) (lf 17618526308408) (lf 207763) (lf 207763))))) (node (node (node (node (lf 99973) (lf 199973) (lf 9023443391535172) (lf 99973)) (node (lf 15692243223684) (lf 12389920552984) (lf 15692243223684) (lf 15692243223684)) (node (lf 64053) (lf 33331671086) (lf 64053) (lf 64053)) (node (lf 62247653) (lf 6696319497816076) (lf 62247653) (lf 62247653))) (node (node (lf 5921439234722948) (lf 205711) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 16105367754402) (lf 7473263518194712) (lf 16105367754402) (lf 16105367754402)) (node (lf 67207870) (lf 8881056097806400) (lf 67207870) (lf 67207870)) (node (lf 29138479) (lf 8174063404992526) (lf 29138479) (lf 29138479))) (node (node (lf 21242377) (lf 99868) (lf 21242377) (lf 21242377)) (node (lf 25105) (lf 52465692) (lf 25105) (lf 25105)) (node (lf 32132402831) (lf 16246161070122) (lf 32132402831) (lf 32132402831)) (node (lf 31780407) (lf 8315765919867940) (lf 31780407) (lf 31780407))) (node (node (lf 6564361) (lf 5921439209238544) (lf 6564361) (lf 6564361)) (node (lf 25683650199) (lf 8881051534403614) (lf 25683650199) (lf 25683650199)) (node (lf 63051) (lf 7329775102217224) (lf 63051) (lf 63051)) (node (lf 6886012574028586078) (lf 8316591358901290) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 5511685) (lf 216367) (lf 5511685) (lf 5511685)) (node (lf 6415535501558918) (lf 6133646028722200) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8471211551) (lf 8879680097648692) (lf 8471211551) (lf 8471211551)) (node (lf 61197991) (lf 6907838048785420) (lf 61197991) (lf 61197991))) (node (node (lf 72205) (lf 214393) (lf 72205) (lf 72205)) (node (lf 28598821) (lf 17063668104220) (lf 28598821) (lf 28598821)) (node (lf 15696546595972) (lf 34146942036) (lf 15696546595972) (lf 15696546595972)) (node (lf 29153873) (lf 9018489146722324) (lf 29153873) (lf 29153873))) (node (node (lf 13380115) (lf 17343524698152) (lf 13380115) (lf 13380115)) (node (lf 5516420680164066322) (lf 6555859302240286) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 109267) (lf 16246166313022) (lf 109267) (lf 109267)) (node (lf 17345860153) (lf 8388196248887332) (lf 17345860153) (lf 17345860153))) (node (node (lf 49102491) (lf 17061789054992) (lf 49102491) (lf 49102491)) (node (lf 8739121689) (lf 8878853853308968) (lf 8739121689) (lf 8739121689)) (node (lf 24422941) (lf 8385993467518984) (lf 24422941) (lf 24422941)) (node (lf 33881725) (lf 13080339181616) (lf 33881725) (lf 33881725)))) (node (node (node (lf 3936775) (lf 203069) (lf 3936775) (lf 3936775)) (node (lf 7663276581) (lf 7471064494922776) (lf 7663276581) (lf 7663276581)) (node (lf 34276212407) (lf 7261199237939254) (lf 34276212407) (lf 34276212407)) (node (lf 31332864681) (lf 12250872046604) (lf 31332864681) (lf 31332864681))) (node (node (lf 23526186635) (lf 13420736819216) (lf 23526186635) (lf 23526186635)) (node (lf 8468057615) (lf 45636636) (lf 8468057615) (lf 8468057615)) (node (lf 14114132489) (lf 14523737072652) (lf 14114132489) (lf 14114132489)) (node (lf 12956659812966448) (lf 17612083851284) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 4974933052512019460) (lf 13425310200886) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15718443571) (lf 6556683935967262) (lf 15718443571) (lf 15718443571)) (node (lf 45591) (lf 9638995040264) (lf 45591) (lf 45591)) (node (lf 33356411) (lf 13078997004326) (lf 33356411) (lf 33356411))) (node (node (lf 25543128206) (lf 6415532250651664) (lf 25543128206) (lf 25543128206)) (node (lf 16545323) (lf 8880228242853928) (lf 16545323) (lf 16545323)) (node (lf 52837) (lf 8177086256685064) (lf 52837) (lf 52837)) (node (lf 34560406209) (lf 8601365677923376) (lf 34560406209) (lf 34560406209)))) (node (node (node (lf 4758337232222555140) (lf 210263) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 31319216805) (lf 7049676660438040) (lf 31319216805) (lf 31319216805)) (node (lf 8950050333482142) (lf 8950049647657018) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 65918635) (lf 9020687096252428) (lf 65918635) (lf 65918635))) (node (node (lf 7259957204161670) (lf 14182424550424) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 23533014671) (lf 17066889341980) (lf 23533014671) (lf 23533014671)) (node (lf 8177644761352328) (lf 14522669618212) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33484564181) (lf 6204153822991396) (lf 33484564181) (lf 33484564181))) (node (node (lf 77335) (lf 17480969944128) (lf 77335) (lf 77335)) (node (lf 24340417173) (lf 7050089782607902) (lf 24340417173) (lf 24340417173)) (node (lf 31765077) (lf 5851894024521736) (lf 31765077) (lf 31765077)) (node (lf 33880685) (lf 6697148158074922) (lf 33880685) (lf 33880685))) (node (node (lf 22051) (lf 8879675265810448) (lf 22051) (lf 22051)) (node (lf 33339) (lf 6767929756511278) (lf 33339) (lf 33339)) (node (lf 120515) (lf 8172551308057612) (lf 120515) (lf 120515)) (node (lf 201993) (lf 16798721298488) (lf 201993) (lf 201993))))) (node (node (node (node (lf 99975) (lf 197927) (lf 8390129521055848) (lf 99975)) (node (lf 5298136284355380230) (lf 13764315330584) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 97855) (lf 8880641365023790) (lf 97855) (lf 97855)) (node (lf 64346853) (lf 8314800625960972) (lf 64346853) (lf 64346853))) (node (node (lf 7048439728771716) (lf 215409) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 12867109) (lf 8951419473799192) (lf 12867109) (lf 12867109)) (node (lf 35395) (lf 27701320776) (lf 35395) (lf 35395)) (node (lf 34288293551) (lf 8315213211259918) (lf 34288293551) (lf 34288293551))) (node (node (lf 23794622089) (lf 33337176092) (lf 23794622089) (lf 23794622089)) (node (lf 25950510737) (lf 55617564) (lf 25950510737) (lf 25950510737)) (node (lf 16383207115918) (lf 14523746509872) (lf 16383207115918) (lf 16383207115918)) (node (lf 65400551) (lf 13078728568868) (lf 65400551) (lf 65400551))) (node (node (lf 5047131659050690568) (lf 8876926486720528) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16930540709030) (lf 6345166727175208) (lf 16930540709030) (lf 16930540709030)) (node (lf 113355) (lf 6204150064894984) (lf 113355) (lf 113355)) (node (lf 34560931567) (lf 8317003675764778) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 18106885) (lf 205107) (lf 18106885) (lf 18106885)) (node (lf 8104935922943110) (lf 6766964731039768) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062196767) (lf 27696077876) (lf 17062196767) (lf 17062196767)) (node (lf 64868007) (lf 8385581687526412) (lf 64868007) (lf 64868007))) (node (node (lf 19364385924) (lf 199555) (lf 19364385924) (lf 19364385924)) (node (lf 18957) (lf 12529507520540) (lf 18957) (lf 18957)) (node (lf 60658375) (lf 8954175500646478) (lf 60658375) (lf 60658375)) (node (lf 29151793) (lf 8315214016566292) (lf 29151793) (lf 29151793))) (node (node (lf 40709779) (lf 13217511014446) (lf 40709779) (lf 40709779)) (node (lf 32662973107) (lf 7470652983365662) (lf 32662973107) (lf 32662973107)) (node (lf 109141) (lf 16386429344872) (lf 109141) (lf 109141)) (node (lf 6777679273082794040) (lf 9023164218658852) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 14869) (lf 6132957760207888) (lf 14869) (lf 14869)) (node (lf 16255314457) (lf 8878991292263464) (lf 16255314457) (lf 16255314457)) (node (lf 66435797) (lf 13074970472456) (lf 66435797) (lf 66435797)) (node (lf 33881665) (lf 16791205081136) (lf 33881665) (lf 33881665)))) (node (node (node (lf 39654023) (lf 200005) (lf 39654023) (lf 39654023)) (node (lf 14107824677) (lf 6556683130660888) (lf 14107824677) (lf 14107824677)) (node (lf 25684700847) (lf 26891292726) (lf 25684700847) (lf 25684700847)) (node (lf 16042568028328) (lf 15961736376332) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 23529857679) (lf 13426105548816) (lf 23529857679) (lf 23529857679)) (node (lf 5444222897855681550) (lf 17478134029340) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 28104298181) (lf 15971275296780) (lf 28104298181) (lf 28104298181)) (node (lf 65923827) (lf 8601224480872468) (lf 65923827) (lf 65923827))) (node (node (lf 28628560531) (lf 17343528368182) (lf 28628560531) (lf 28628560531)) (node (lf 7126927893) (lf 8738115021727774) (lf 7126927893) (lf 7126927893)) (node (lf 111303) (lf 8383519566338056) (lf 111303) (lf 111303)) (node (lf 66976507) (lf 8316590822030374) (lf 66976507) (lf 66976507))) (node (node (lf 8141329) (lf 8948807059921936) (lf 8141329) (lf 8141329)) (node (lf 25684698779) (lf 33866971176) (lf 25684698779) (lf 25684698779)) (node (lf 58947) (lf 9021511193108488) (lf 58947) (lf 58947)) (node (lf 197891) (lf 17616110383154) (lf 197891) (lf 197891)))) (node (node (node (lf 22722974343) (lf 218459) (lf 22722974343) (lf 22722974343)) (node (lf 15966585310372) (lf 8949632767390744) (lf 15966585310372) (lf 15966585310372)) (node (lf 33343) (lf 8880642975636538) (lf 33343) (lf 33343)) (node (lf 64109) (lf 8389842295115788) (lf 64109) (lf 64109))) (node (node (lf 74257) (lf 17480959458328) (lf 74257) (lf 74257)) (node (lf 32123999887) (lf 48788508) (lf 32123999887) (lf 32123999887)) (node (lf 61710027) (lf 16246159497252) (lf 61710027) (lf 61710027)) (node (lf 33484556981) (lf 7330053738222628) (lf 33484556981) (lf 33484556981))) (node (node (lf 14429703) (lf 54101582) (lf 14429703) (lf 14429703)) (node (lf 24340154516) (lf 8879677144858654) (lf 24340154516) (lf 24340154516)) (node (lf 111317) (lf 11288262494216) (lf 111317) (lf 111317)) (node (lf 34023009005) (lf 8385998030921770) (lf 34023009005) (lf 34023009005))) (node (node (lf 87715) (lf 27686640656) (lf 87715) (lf 87715)) (node (lf 15493661) (lf 6768204634420270) (lf 15493661) (lf 15493661)) (node (lf 100003) (lf 5991532539160588) (lf 100003) (lf 100003)) (node (lf 203023) (lf 17623895038008) (lf 203023) (lf 203023)))))) (node (node (node (node (node (lf 5639) (lf 206101) (lf 8319480261300286) (lf 5639)) (node (lf 30783394469) (lf 8739899849088016) (lf 30783394469) (lf 30783394469)) (node (lf 33333) (lf 7261198164197422) (lf 33333) (lf 33333)) (node (lf 27576869) (lf 8313701114325004) (lf 27576869) (lf 27576869))) (node (node (lf 22722974341) (lf 204131) (lf 22722974341) (lf 22722974341)) (node (lf 87595) (lf 26883428376) (lf 87595) (lf 87595)) (node (lf 33849913) (lf 27699223616) (lf 33849913) (lf 33849913)) (node (lf 33885115620) (lf 9023435875342348) (lf 33885115620) (lf 33885115620))) (node (node (lf 6581132809) (lf 24470383644) (lf 6581132809) (lf 6581132809)) (node (lf 8386960926002318) (lf 13769684058140) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 14919441935) (lf 14523476500522) (lf 14919441935) (lf 14919441935)) (node (lf 8883537143515348) (lf 12116654317604) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 41758355) (lf 66668158) (lf 41758355) (lf 41758355)) (node (lf 8470687283) (lf 33327476766) (lf 8470687283) (lf 8470687283)) (node (lf 127705) (lf 8314800089090056) (lf 127705) (lf 127705)) (node (lf 17626208790764) (lf 13079533875242) (lf 17626208790764) (lf 17626208790764)))) (node (node (node (lf 99987) (lf 208167) (lf 9023997979191400) (lf 99987)) (node (lf 24607806119) (lf 17475181230104) (lf 24607806119) (lf 24607806119)) (node (lf 8740695599) (lf 6768205439726644) (lf 8740695599) (lf 8740695599)) (node (lf 60132005) (lf 8174200575511564) (lf 60132005) (lf 60132005))) (node (node (lf 44898955) (lf 200053) (lf 44898955) (lf 44898955)) (node (lf 11291149) (lf 11978407427100) (lf 11291149) (lf 11291149)) (node (lf 11406618186253316) (lf 8951013599386696) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 17486886587598) (lf 8177087061991438) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 28097979021) (lf 12391424747550) (lf 28097979021) (lf 28097979021)) (node (lf 13217941770384) (lf 17482429013020) (lf 13217941770384) (lf 13217941770384)) (node (lf 21271057) (lf 16383601597488) (lf 21271057) (lf 21271057)) (node (lf 66973367) (lf 16789594468388) (lf 66973367) (lf 66973367))) (node (node (lf 14863981684872) (lf 12388846811152) (lf 14863981684872) (lf 14863981684872)) (node (lf 7664855577) (lf 8878441536445480) (lf 7664855577) (lf 7664855577)) (node (lf 108187) (lf 8174474916549640) (lf 108187) (lf 108187)) (node (lf 17626477227246) (lf 8389846321647658) (lf 17626477227246) (lf 17626477227246)))) (node (node (node (lf 39131781) (lf 219447) (lf 39131781) (lf 39131781)) (node (lf 14103629349) (lf 8737289582694424) (lf 14103629349) (lf 14103629349)) (node (lf 5730834862954798110) (lf 8954172010985524) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 31773225) (lf 6908250365648908) (lf 31773225) (lf 31773225))) (node (node (lf 6316368399) (lf 219517) (lf 6316368399) (lf 6316368399)) (node (lf 89647) (lf 17339889242140) (lf 89647) (lf 89647)) (node (lf 8106588688450694) (lf 14527762571272) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33872465) (lf 8315626333429780) (lf 33872465) (lf 33872465))) (node (node (lf 11415071251) (lf 17478143769646) (lf 11415071251) (lf 11415071251)) (node (lf 8527149196461202) (lf 6556271619103774) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 32939281045) (lf 17624163474515) (lf 32939281045) (lf 32939281045)) (node (lf 9024343486091480) (lf 6204154091426854) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 16530959) (lf 8947707548285968) (lf 16530959) (lf 16530959)) (node (lf 5622748059043647512) (lf 8949634914874408) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 67484369) (lf 6909211901459464) (lf 67484369) (lf 67484369)) (node (lf 34560932601) (lf 8388197859500080) (lf 34560932601) (lf 34560932601)))) (node (node (node (lf 43855495) (lf 216393) (lf 43855495) (lf 43855495)) (node (lf 14107824649) (lf 8878851705825304) (lf 14107824649) (lf 14107824649)) (node (lf 34275686047) (lf 8883528656810038) (lf 34275686047) (lf 34275686047)) (node (lf 29153899) (lf 7331424906542092) (lf 29153899) (lf 29153899))) (node (node (lf 27829018251) (lf 13422886408216) (lf 27829018251) (lf 27829018251)) (node (lf 25682075303) (lf 14592710305820) (lf 25682075303) (lf 25682075303)) (node (lf 31325522569) (lf 14522663851022) (lf 31325522569) (lf 31325522569)) (node (lf 16808995413) (lf 11429459545124) (lf 16808995413) (lf 16808995413))) (node (node (lf 28635900549) (lf 17343529416762) (lf 28635900549) (lf 28635900549)) (node (lf 30700085) (lf 8738252460682270) (lf 30700085) (lf 30700085)) (node (lf 108183) (lf 6202225919532040) (lf 108183) (lf 108183)) (node (lf 66975467) (lf 8389845784776742) (lf 66975467) (lf 66975467))) (node (node (lf 7614993) (lf 8738250581634064) (lf 7614993) (lf 7614993)) (node (lf 13081846043802) (lf 8953895522463784) (lf 13081846043802) (lf 13081846043802)) (node (lf 117443) (lf 8601222870259720) (lf 117443) (lf 117443)) (node (lf 203659) (lf 13494536666168) (lf 203659) (lf 203659))))) (node (node (node (node (lf 71301) (lf 218399) (lf 8319481066606660) (lf 71301)) (node (lf 15692244011682) (lf 10878086297624) (lf 15692244011682) (lf 15692244011682)) (node (lf 64065) (lf 8739491558756398) (lf 64065) (lf 64065)) (node (lf 30722629) (lf 6203738284902412) (lf 30722629) (lf 30722629))) (node (node (lf 27017945737) (lf 204137) (lf 27017945737) (lf 27017945737)) (node (lf 31590276779) (lf 33325903896) (lf 31590276779) (lf 31590276779)) (node (lf 34544647857) (lf 34141699136) (lf 34544647857) (lf 34544647857)) (node (lf 29152815) (lf 5992632319232014) (lf 29152815) (lf 29152815))) (node (node (lf 6581131785) (lf 26222821404) (lf 6581131785) (lf 6581131785)) (node (lf 17064495) (lf 17068231524380) (lf 17064495) (lf 17064495)) (node (lf 28105873095) (lf 14526160865322) (lf 28105873095) (lf 28105873095)) (node (lf 8883330578753716) (lf 8315628480913444) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 6414433838244998) (lf 17488621141116) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 5588619561984091158) (lf 8880639217540126) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 65385113) (lf 6274243931687944) (lf 65385113) (lf 65385113)) (node (lf 17626207213788) (lf 16790399774762) (lf 17626207213788) (lf 17626207213788)))) (node (node (node (lf 5509637) (lf 211245) (lf 9023998784497774) (lf 5509637)) (node (lf 31052354215) (lf 8736602387921944) (lf 31052354215) (lf 31052354215)) (node (lf 17062723119) (lf 7261198969503796) (lf 17062723119) (lf 17062723119)) (node (lf 62771943) (lf 6204150601765900) (lf 62771943) (lf 62771943))) (node (node (lf 44906123) (lf 203659) (lf 44906123) (lf 44906123)) (node (lf 28595725) (lf 13765120637980) (lf 28595725) (lf 28595725)) (node (lf 14595424355460) (lf 34145369166) (lf 14595424355460) (lf 14595424355460)) (node (lf 17486885526702) (lf 11289873106964) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 14317311564940) (lf 12392097146920) (lf 14317311564940) (lf 14317311564940)) (node (lf 15450533427) (lf 6133646834028574) (lf 15450533427) (lf 15450533427)) (node (lf 54891153) (lf 31165818424) (lf 54891153) (lf 54891153)) (node (lf 17345866345) (lf 8317002870458404) (lf 17345866345) (lf 17345866345))) (node (node (lf 15482395) (lf 13763241588752) (lf 15482395) (lf 15482395)) (node (lf 16255315497) (lf 7049266491058216) (lf 16255315497) (lf 16255315497)) (node (lf 17209452237978) (lf 7330462296989704) (lf 17209452237978) (lf 17209452237978)) (node (lf 17557085609150) (lf 9023439901874218) (lf 17557085609150) (lf 17557085609150)))) (node (node (node (lf 51718789) (lf 207161) (lf 51718789) (lf 51718789)) (node (lf 7661178377) (lf 6767377047903256) (lf 7661178377) (lf 7661178377)) (node (lf 34276212411) (lf 8949636793922614) (lf 34276212411) (lf 34276212411)) (node (lf 33481412265) (lf 8385994004389900) (lf 33481412265) (lf 33481412265))) (node (node (lf 10615537167) (lf 215423) (lf 10615537167) (lf 10615537167)) (node (lf 8468059687) (lf 12805191785500) (lf 8468059687) (lf 8468059687)) (node (lf 14114132549) (lf 14522126453772) (lf 14114132549) (lf 14114132549)) (node (lf 12956659814027344) (lf 9019451219403796) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 11422413333) (lf 17066632212532) (lf 11422413333) (lf 11422413333)) (node (lf 14969395) (lf 8737702704864286) (lf 14969395) (lf 14969395)) (node (lf 8599858840176788) (lf 5850244757067784) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17625670865112) (lf 8174891259944998) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 25677344399) (lf 7048438636105744) (lf 25677344399) (lf 25677344399)) (node (lf 5624718865319612440) (lf 8950047231737896) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 67221720) (lf 7331836686534664) (lf 67221720) (lf 67221720)) (node (lf 34560930497) (lf 8390122004863024) (lf 34560930497) (lf 34560930497)))) (node (node (node (lf 9804456457) (lf 216399) (lf 9804456457) (lf 9804456457)) (node (lf 23800925833) (lf 7471614250740760) (lf 23800925833) (lf 23800925833)) (node (lf 8950050334534830) (lf 7472306008916026) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 62248651) (lf 7331837223405580) (lf 62248651) (lf 62248651))) (node (node (lf 27829026447) (lf 13426107645976) (lf 27829026447) (lf 27829026447)) (node (lf 32128197295) (lf 12806265531420) (lf 32128197295) (lf 32128197295)) (node (lf 8177645701663940) (lf 14522665423892) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6705727369736931380) (lf 8314941286140964) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 7471476828873860) (lf 14182002492992) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 13912597) (lf 7260783699850270) (lf 13912597) (lf 13912597)) (node (lf 16934037458070) (lf 5991532002289672) (lf 16934037458070) (lf 16934037458070)) (node (lf 8954181570909370) (lf 9023439365003302) (lf 8954181570909370) (lf 8954181570909370))) (node (node (lf 19799806586896) (lf 8879262948946960) (lf 19799806586896) (lf 19799806586896)) (node (lf 17205014647962) (lf 8878854658615342) (lf 17205014647962) (lf 17205014647962)) (node (lf 118467) (lf 5850382732893196) (lf 118467) (lf 118467)) (node (lf 209815) (lf 16245742149688) (lf 209815) (lf 209815))))) (node (node (node (node (lf 71303) (lf 204069) (lf 8319482677219408) (lf 71303)) (node (lf 85543) (lf 12527360030744) (lf 85543) (lf 85543)) (node (lf 32795165) (lf 33868544046) (lf 32795165) (lf 32795165)) (node (lf 64344805) (lf 6907425731921932) (lf 64344805) (lf 64344805))) (node (node (lf 7047339141565572) (lf 209263) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16103756350602) (lf 8880638412233752) (lf 16103756350602) (lf 16103756350602)) (node (lf 34410429616) (lf 8883529998987328) (lf 34410429616) (lf 34410429616)) (node (lf 17074789935) (lf 8314800894396430) (lf 17074789935) (lf 17074789935))) (node (node (lf 19499129481) (lf 27700010012) (lf 19499129481) (lf 19499129481)) (node (lf 17064465) (lf 17069305270300) (lf 17064465) (lf 17064465)) (node (lf 16383207118022) (lf 16383600024618) (lf 16383207118022) (lf 16383207118022)) (node (lf 33353271) (lf 8386134664569892) (lf 33353271) (lf 33353271))) (node (node (lf 14955029) (lf 6132545443344400) (lf 14955029) (lf 14955029)) (node (lf 33201942195) (lf 8883525435584542) (lf 33201942195) (lf 33201942195)) (node (lf 63003) (lf 8174200038640648) (lf 63003) (lf 63003)) (node (lf 6886012574028577854) (lf 8386960103603242) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 9705989) (lf 197939) (lf 9705989) (lf 9705989)) (node (lf 8104935923207842) (lf 6344752262828056) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17062196791) (lf 8950048842350644) (lf 17062196791) (lf 17062196791)) (node (lf 64872167) (lf 7330050516997132) (lf 64872167) (lf 64872167))) (node (node (lf 7610893) (lf 215971) (lf 7610893) (lf 7610893)) (node (lf 25101) (lf 17338547059740) (lf 25101) (lf 25101)) (node (lf 101959) (lf 33887942776) (lf 101959) (lf 101959)) (node (lf 29153841) (lf 6204151675507732) (lf 29153841) (lf 29153841))) (node (node (lf 39660179) (lf 12392902453294) (lf 39660179) (lf 39660179)) (node (lf 5516420955041973266) (lf 6766965536346142) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 108227) (lf 16246167885892) (lf 108227) (lf 108227)) (node (lf 6777925770117435480) (lf 8319476771639332) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 49100435) (lf 17336668010512) (lf 49100435) (lf 49100435)) (node (lf 16257413685) (lf 24471694376) (lf 16257413685) (lf 16257413685)) (node (lf 32815645) (lf 9019312169836552) (lf 32815645) (lf 32815645)) (node (lf 17347443265) (lf 15966568214576) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 10228231) (lf 203071) (lf 10228231) (lf 10228231)) (node (lf 6587435529) (lf 8737701899557912) (lf 6587435529) (lf 6587435529)) (node (lf 25954180767) (lf 8738942876680246) (lf 25954180767) (lf 25954180767)) (node (lf 33481396905) (lf 8175025209238540) (lf 33481396905) (lf 33481396905))) (node (node (lf 27821153931) (lf 26210220048) (lf 27821153931) (lf 27821153931)) (node (lf 14914706983) (lf 14179586563100) (lf 14914706983) (lf 14914706983)) (node (lf 5912387943877872708) (lf 28356669452) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12956659544530992) (lf 8389843368857620) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 4974933053048890372) (lf 13426115510326) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 13919781) (lf 6767790170073118) (lf 13919781) (lf 13919781)) (node (lf 60999) (lf 7327988395808776) (lf 60999) (lf 60999)) (node (lf 32831091) (lf 15965226037286) (lf 32831091) (lf 32831091))) (node (node (lf 25543126158) (lf 7048850952969232) (lf 25543126158) (lf 25543126158)) (node (lf 15492651) (lf 27692932136) (lf 15492651) (lf 15492651)) (node (lf 54887) (lf 8317823746088968) (lf 54887) (lf 54887)) (node (lf 67500737) (lf 16241715605554) (lf 67500737) (lf 67500737)))) (node (node (node (lf 4758337233296296964) (lf 213335) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 31317117577) (lf 25004373016) (lf 31317117577) (lf 31317117577)) (node (lf 8949980942916766) (lf 8880230658773050) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 61707947) (lf 8177086793555980) (lf 61707947) (lf 61707947))) (node (node (lf 7259959083474570) (lf 14594741413912) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32123999911) (lf 17341768297500) (lf 32123999911) (lf 32123999911)) (node (lf 8177645701663880) (lf 14523474927652) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33484564149) (lf 11704337454116) (lf 33484564149) (lf 33484564149))) (node (node (lf 8139287) (lf 52528712) (lf 8139287) (lf 8139287)) (node (lf 32930883237) (lf 25811255326) (lf 32930883237) (lf 32930883237)) (node (lf 23374361) (lf 5992631513925640) (lf 23374361) (lf 23374361)) (node (lf 32828013) (lf 6908254392180778) (lf 32828013) (lf 32828013))) (node (node (lf 26147) (lf 8950044010512400) (lf 26147) (lf 26147)) (node (lf 17069597) (lf 24473267246) (lf 17069597) (lf 17069597)) (node (lf 120483) (lf 8313288797461516) (lf 120483) (lf 120483)) (node (lf 204041) (lf 17623358165048) (lf 204041) (lf 204041))))) (node (node (node (node (lf 75403) (lf 200999) (lf 8601235755161704) (lf 75403)) (node (lf 5299825684777029154) (lf 39860248) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740697655) (lf 8883527583068206) (lf 8740697655) (lf 8740697655)) (node (lf 62245573) (lf 8385169370662924) (lf 62245573) (lf 62245573))) (node (node (lf 71179) (lf 216433) (lf 71179) (lf 71179)) (node (lf 25131) (lf 8883524630278168) (lf 25131) (lf 25131)) (node (lf 101059) (lf 28506630216) (lf 101059) (lf 101059)) (node (lf 34288291535) (lf 8315625528123406) (lf 34288291535) (lf 34288291535))) (node (node (lf 28089589385) (lf 33874049052) (lf 28089589385) (lf 28089589385)) (node (lf 25950507665) (lf 65073180) (lf 25950507665) (lf 25950507665)) (node (lf 16383071587470) (lf 28366106672) (lf 16383071587470) (lf 16383071587470)) (node (lf 65400503) (lf 14315683868708) (lf 65400503) (lf 65400503))) (node (node (lf 20574972553) (lf 8947295231422480) (lf 20574972553) (lf 20574972553)) (node (lf 16930540709014) (lf 6415535471877160) (lf 16930540709014) (lf 16930540709014)) (node (lf 128733) (lf 11700579357704) (lf 128733) (lf 128733)) (node (lf 34560931519) (lf 8177090820087850) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 37032581) (lf 207155) (lf 37032581) (lf 37032581)) (node (lf 86569) (lf 7048439709847576) (lf 86569) (lf 86569)) (node (lf 8470158879) (lf 33333243956) (lf 8470158879) (lf 8470158879)) (node (lf 60657319) (lf 9018900389843980) (lf 60657319) (lf 60657319))) (node (node (lf 37821066) (lf 201607) (lf 37821066) (lf 37821066)) (node (lf 55845) (lf 13216704909340) (lf 55845) (lf 55845)) (node (lf 52792967) (lf 8954181137791096) (lf 52792967) (lf 52792967)) (node (lf 29139505) (lf 8596688995374100) (lf 29139505) (lf 29139505))) (node (node (lf 47001235) (lf 13767291998254) (lf 47001235) (lf 47001235)) (node (lf 25146254995) (lf 8737290388000798) (lf 25146254995) (lf 25146254995)) (node (lf 15725791765) (lf 17623358165075) (lf 15725791765) (lf 15725791765)) (node (lf 6777925770114281528) (lf 8390120394250276) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 14861) (lf 6414432739015696) (lf 14861) (lf 14861)) (node (lf 8739115545) (lf 8949360036965416) (lf 8739115545) (lf 8739115545)) (node (lf 48719) (lf 14311925772296) (lf 48719) (lf 48719)) (node (lf 33880697) (lf 8316592164207664) (lf 33880697) (lf 33880697)))) (node (node (node (lf 43848327) (lf 204101) (lf 43848327) (lf 43848327)) (node (lf 14103628297) (lf 6767789364766744) (lf 14103628297) (lf 14103628297)) (node (lf 25684700831) (lf 27696602166) (lf 25684700831) (lf 25684700831)) (node (lf 8741766846058664) (lf 16236615331852) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 27824824975) (lf 51191824) (lf 27824824975) (lf 27824824975)) (node (lf 23802500775) (lf 12531118139420) (lf 23802500775) (lf 23802500775)) (node (lf 31327621831) (lf 15961736396300) (lf 31327621831) (lf 31327621831)) (node (lf 64349875) (lf 9023436949084180) (lf 64349875) (lf 64349875))) (node (node (lf 28635900563) (lf 17480967322678) (lf 28635900563) (lf 28635900563)) (node (lf 15717393957) (lf 8878852511131678) (lf 15717393957) (lf 15717393957)) (node (lf 126681) (lf 8594625800443912) (lf 126681) (lf 126681)) (node (lf 66451187) (lf 8386959566732326) (lf 66451187) (lf 66451187))) (node (node (lf 17055261) (lf 7049263269832720) (lf 17055261) (lf 17055261)) (node (lf 25684694683) (lf 34135407656) (lf 25684694683) (lf 25684694683)) (node (lf 6381115388755739682) (lf 8319473013542920) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 199555) (lf 8316592432643122) (lf 199555) (lf 199555)))) (node (node (node (lf 27017941639) (lf 207763) (lf 27017941639) (lf 27017941639)) (node (lf 8174891678910600) (lf 25809682456) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17071673) (lf 8883529193680954) (lf 17071673) (lf 17071673)) (node (lf 33885115620) (lf 8600948529221644) (lf 33885115620) (lf 33885115620))) (node (node (lf 2285640201) (lf 26213891100) (lf 2285640201) (lf 2285640201)) (node (lf 32128196239) (lf 14593515615260) (lf 32128196239) (lf 32128196239)) (node (lf 54367883) (lf 16383598451748) (lf 54367883) (lf 54367883)) (node (lf 33484548789) (lf 8174478674646052) (lf 33484548789) (lf 33484548789))) (node (node (lf 40185491) (lf 55658068) (lf 40185491) (lf 40185491)) (node (lf 32796664996) (lf 8950045889560606) (lf 32796664996) (lf 32796664996)) (node (lf 56994505) (lf 6696318960945160) (lf 56994505) (lf 56994505)) (node (lf 34560404205) (lf 9019316733239338) (lf 34560404205) (lf 34560404205))) (node (node (lf 91811) (lf 28491950096) (lf 91811) (lf 91811)) (node (lf 32798261) (lf 25010140206) (lf 32798261) (lf 32798261)) (node (lf 8530729332999330) (lf 6202638773266444) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 206095) (lf 17624968783928) (lf 206095) (lf 206095)))))) (node (node (node (node (node (lf 9735) (lf 214297) (lf 9023580025183294) (lf 9735)) (node (lf 30780246661) (lf 8883523556536336) (lf 30780246661) (lf 30780246661)) (node (lf 17066525) (lf 8879679292342318) (lf 17066525) (lf 17066525)) (node (lf 30726757) (lf 9017388561344524) (lf 30726757) (lf 30726757))) (node (node (lf 27017941637) (lf 209251) (lf 27017941637) (lf 27017941637)) (node (lf 15490603) (lf 8739488605966360) (lf 15490603) (lf 15490603)) (node (lf 33329) (lf 28504533056) (lf 33329) (lf 33329)) (node (lf 66181860) (lf 9023573314296844) (lf 66181860) (lf 66181860))) (node (node (lf 12853775) (lf 26220194844) (lf 12853775) (lf 12853775)) (node (lf 8386960790473870) (lf 50364444) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 10622897679) (lf 14523744937002) (lf 10622897679) (lf 10622897679)) (node (lf 8883537143515316) (lf 6908253586874404) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 48049811) (lf 66684542) (lf 48049811) (lf 48049811)) (node (lf 7664854567) (lf 33864349726) (lf 7664854567) (lf 7664854567)) (node (lf 111257) (lf 9018487536109576) (lf 111257) (lf 111257)) (node (lf 17626208790748) (lf 13491852308522) (lf 17626208790748) (lf 17626208790748)))) (node (node (node (lf 6836920372497540) (lf 199979) (lf 8601373730987116) (lf 6836920372497540)) (node (lf 23532490375) (lf 5921852599843864) (lf 23532490375) (lf 23532490375)) (node (lf 8740695583) (lf 8879267780785204) (lf 8740695583) (lf 8740695583)) (node (lf 29151847) (lf 8314938064915468) (lf 29151847) (lf 29151847))) (node (node (lf 53287563) (lf 202101) (lf 53287563) (lf 53287563)) (node (lf 28595749) (lf 12390725860380) (lf 28595749) (lf 28595749)) (node (lf 5840189336398889988) (lf 8883531072729160) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 17486886587566) (lf 8319473818849294) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 28097979017) (lf 51199006) (lf 28097979017) (lf 28097979017)) (node (lf 25816289424) (lf 17350626701340) (lf 25816289424) (lf 25816289424)) (node (lf 54894281) (lf 16795918460976) (lf 54894281) (lf 54894281)) (node (lf 64868023) (lf 17614231334948) (lf 64868023) (lf 64868023))) (node (node (lf 29031214216) (lf 12526286288912) (lf 29031214216) (lf 29031214216)) (node (lf 16255315509) (lf 8948810281147432) (lf 16255315509) (lf 16255315509)) (node (lf 128715) (lf 8315212405953544) (lf 128715) (lf 128715)) (node (lf 17626477227198) (lf 8600952555753514) (lf 17626477227198) (lf 17626477227198)))) (node (node (node (lf 43326085) (lf 198969) (lf 43326085) (lf 43326085)) (node (lf 7663276583) (lf 8878027072098328) (lf 7663276583) (lf 7663276583)) (node (lf 25954186935) (lf 6768205708162102) (lf 25954186935) (lf 25954186935)) (node (lf 27562537) (lf 7330462833860620) (lf 27562537) (lf 27562537))) (node (node (lf 10611335695) (lf 210303) (lf 10611335695) (lf 10611335695)) (node (lf 6589009423) (lf 17477328719900) (lf 6589009423) (lf 6589009423)) (node (lf 102985) (lf 16246152157192) (lf 102985) (lf 102985)) (node (lf 28615217) (lf 12251945788436) (lf 28615217) (lf 28615217))) (node (node (lf 7121154581) (lf 17480965225518) (lf 7121154581) (lf 7121154581)) (node (lf 8527424074368146) (lf 6767377853209630) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 8600134121530564) (lf 5005819820644360) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17625670871272) (lf 8174478943081510) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 5155429569463331854) (lf 6344751189086224) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5624718865320142888) (lf 25813876776) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 67482321) (lf 7331424369671176) (lf 67482321) (lf 67482321)) (node (lf 67501821) (lf 8319478382252080) (lf 67501821) (lf 67501821)))) (node (node (node (lf 52252295) (lf 218441) (lf 52252295) (lf 52252295)) (node (lf 23800925861) (lf 8949220450527256) (lf 23800925861) (lf 23800925861)) (node (lf 25683648159) (lf 8954172279420982) (lf 25683648159) (lf 25683648159)) (node (lf 29152811) (lf 8175849842965516) (lf 29152811) (lf 29152811))) (node (node (lf 23529856647) (lf 12391423174680) (lf 23529856647) (lf 23529856647)) (node (lf 23802498703) (lf 17066620905500) (lf 23802498703) (lf 23802498703)) (node (lf 31329723081) (lf 14523469160462) (lf 31329723081) (lf 31329723081)) (node (lf 16808995381) (lf 6696460157996068) (lf 16808995381) (lf 16808995381))) (node (node (lf 12389946041476) (lf 17480968371258) (lf 12389946041476) (lf 12389946041476)) (node (lf 7664323093) (lf 8878989950086174) (lf 7664323093) (lf 7664323093)) (node (lf 126663) (lf 7328125834763272) (lf 126663) (lf 126663)) (node (lf 66975419) (lf 9023164487094310) (lf 66975419) (lf 66975419))) (node (node (lf 17054233) (lf 8878988071037968) (lf 17054233) (lf 17054233)) (node (lf 17205419664554) (lf 8954170400372776) (lf 17205419664554) (lf 17205419664554)) (node (lf 117411) (lf 9023435338471432) (lf 117411) (lf 117411)) (node (lf 205711) (lf 16243326221368) (lf 205711) (lf 205711))))) (node (node (node (node (lf 75397) (lf 203041) (lf 8389849811308612) (lf 75397)) (node (lf 15690632610948) (lf 11565283686424) (lf 15690632610948) (lf 15690632610948)) (node (lf 32801309) (lf 8880229048160302) (lf 32801309) (lf 32801309)) (node (lf 30722597) (lf 6274107029604364) (lf 30722597) (lf 30722597))) (node (node (lf 27022140041) (lf 207209) (lf 27022140041) (lf 27022140041)) (node (lf 31590274699) (lf 33862776856) (lf 31590274699) (lf 31590274699)) (node (lf 50691248) (lf 8951012525644864) (lf 50691248) (lf 50691248)) (node (lf 33349199) (lf 6274107298039822) (lf 33349199) (lf 33349199))) (node (node (lf 12853773) (lf 26894700572) (lf 12853773) (lf 12853773)) (node (lf 12869137) (lf 17343110479900) (lf 12869137) (lf 12869137)) (node (lf 32132931271) (lf 14527771484202) (lf 32132931271) (lf 32132931271)) (node (lf 8883537139837108) (lf 9019315927932964) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 78361) (lf 10464695169040) (lf 78361) (lf 78361)) (node (lf 5588619561984085014) (lf 8951007962242078) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 42571) (lf 11425701448712) (lf 42571) (lf 42571)) (node (lf 130687) (lf 17615036641322) (lf 130687) (lf 130687)))) (node (node (node (lf 9703941) (lf 212269) (lf 9703941) (lf 9703941)) (node (lf 24607805063) (lf 8877339877325848) (lf 24607805063) (lf 24607805063)) (node (lf 17062723103) (lf 7472305203609652) (lf 17062723103) (lf 17062723103)) (node (lf 64869095) (lf 11701116228620) (lf 64869095) (lf 64869095))) (node (node (lf 53302923) (lf 211321) (lf 53302923) (lf 53302923)) (node (lf 25125) (lf 41434140) (lf 25125) (lf 25125)) (node (lf 15694935983236) (lf 33341632596) (lf 15694935983236) (lf 15694935983236)) (node (lf 29153897) (lf 8314801699702804) (lf 29153897) (lf 29153897))) (node (node (lf 14317311564936) (lf 13425306530856) (lf 14317311564936) (lf 14317311564936)) (node (lf 5514450355327091730) (lf 6344753068134430) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 28105609360) (lf 31730751544) (lf 28105609360) (lf 28105609360)) (node (lf 17345866297) (lf 8177090014781476) (lf 17345866297) (lf 17345866297))) (node (node (lf 41760403) (lf 37763088) (lf 41760403) (lf 41760403)) (node (lf 16255315481) (lf 24203257896) (lf 16255315481) (lf 16255315481)) (node (lf 113245) (lf 8174887233413128) (lf 113245) (lf 113245)) (node (lf 131713) (lf 12255703884848) (lf 131713) (lf 131713)))) (node (node (node (lf 51726981) (lf 208185) (lf 51726981) (lf 51726981)) (node (lf 14107824679) (lf 7048852026711064) (lf 14107824679) (lf 14107824679)) (node (lf 25954184879) (lf 7050093003833398) (lf 25954184879) (lf 25954184879)) (node (lf 31333388969) (lf 8597100238495756) (lf 31333388969) (lf 31333388969))) (node (node (lf 4865508142411944966) (lf 217471) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 6319525391) (lf 13217510218780) (lf 6319525391) (lf 6319525391)) (node (lf 10890807817) (lf 14522663326732) (lf 10890807817) (lf 10890807817)) (node (lf 12956659814027312) (lf 16237689073684) (lf 12956659814027312) (lf 12956659814027312))) (node (node (lf 11422415381) (lf 17341510121524) (lf 11422415381) (lf 11422415381)) (node (lf 7664330277) (lf 8878440194268190) (lf 7664330277) (lf 7664330277)) (node (lf 8600133718083732) (lf 5990982246471688) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17625670340824) (lf 8315628749348902) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 21381065870) (lf 8878025998356496) (lf 21381065870) (lf 21381065870)) (node (lf 95803) (lf 26887622696) (lf 95803) (lf 95803)) (node (lf 67221712) (lf 8316999112361992) (lf 67221712) (lf 67221712)) (node (lf 67501761) (lf 8601228238968880) (lf 67501761) (lf 67501761)))) (node (node (node (lf 9808654857) (lf 212309) (lf 9808654857) (lf 9808654857)) (node (lf 31319216807) (lf 8878989144779800) (lf 31319216807) (lf 31319216807)) (node (lf 8950050334534814) (lf 8738943413551162) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 62248619) (lf 8176262159829004) (lf 62248619) (lf 62248619))) (node (node (lf 6132957785691270) (lf 13770107686936) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32124526223) (lf 13218583964700) (lf 32124526223) (lf 32124526223)) (node (lf 7614145052117128) (lf 14523470733332) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6705586425683814452) (lf 8385310030842916) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 14592727393412) (lf 14594751899712) (lf 14592727393412) (lf 14592727393412)) (node (lf 30698021) (lf 8879264827995166) (lf 30698021) (lf 30698021)) (node (lf 111193) (lf 7328538151626760) (lf 111193) (lf 111193)) (node (lf 129661) (lf 9023576803957798) (lf 129661) (lf 129661))) (node (node (lf 18979) (lf 25807585296) (lf 18979) (lf 18979)) (node (lf 8809174868251802) (lf 8949223403317294) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 118435) (lf 5991120222297100) (lf 118435) (lf 118435)) (node (lf 198921) (lf 16248963387448) (lf 198921) (lf 198921))))) (node (node (node (node (lf 75399) (lf 207141) (lf 8389851421921360) (lf 75399)) (node (lf 7394316839) (lf 12802238986264) (lf 7394316839) (lf 7394316839)) (node (lf 64029) (lf 34136980526) (lf 64029) (lf 64029)) (node (lf 61196997) (lf 7329638200133644) (lf 61196997) (lf 61196997))) (node (node (lf 7048438653193348) (lf 211313) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 16105366963338) (lf 8740313239693336) (lf 16105366963338) (lf 16105366963338)) (node (lf 34410429616) (lf 8953898743689280) (lf 34410429616) (lf 34410429616)) (node (lf 6597710727469374510) (lf 8314938333350926) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 23794622093) (lf 28496930844) (lf 23794622093) (lf 23794622093)) (node (lf 25950510761) (lf 17344184225820) (lf 25950510761) (lf 25950510761)) (node (lf 14321487285390) (lf 16795916888106) (lf 14321487285390) (lf 14321487285390)) (node (lf 65400563) (lf 8597240898675748) (lf 65400563) (lf 65400563))) (node (node (lf 7656974857) (lf 6765864145661968) (lf 7656974857) (lf 7656974857)) (node (lf 33201942183) (lf 8953894180286494) (lf 33201942183) (lf 33201942183)) (node (lf 6237280849675981850) (lf 8314937528044552) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6886012574026480702) (lf 7331841249937450) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 9710085) (lf 199987) (lf 9710085) (lf 9710085)) (node (lf 8104385361822854) (lf 6415121007530008) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8471207455) (lf 26890768436) (lf 8471207455) (lf 8471207455)) (node (lf 62770887) (lf 8174475453420556) (lf 62770887) (lf 62770887))) (node (node (lf 19364385924) (lf 217465) (lf 19364385924) (lf 19364385924)) (node (lf 55857) (lf 17475986537500) (lf 55857) (lf 55857)) (node (lf 20746823) (lf 34156379256) (lf 20746823) (lf 20746823)) (node (lf 33873513) (lf 6274520420209684) (lf 33873513) (lf 33873513))) (node (node (lf 40708755) (lf 12530341407790) (lf 40708755) (lf 40708755)) (node (lf 25146780339) (lf 7048440515153950) (lf 25146780339) (lf 25146780339)) (node (lf 124627) (lf 16248990390376) (lf 124627) (lf 124627)) (node (lf 6777925770117435448) (lf 8389845516341284) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 49100427) (lf 17474107488272) (lf 49100427) (lf 49100427)) (node (lf 7664325145) (lf 7471616398224424) (lf 7664325145) (lf 7664325145)) (node (lf 113365) (lf 12250335175688) (lf 113365) (lf 113365)) (node (lf 33881721) (lf 16241447170096) (lf 33881721) (lf 33881721)))) (node (node (node (lf 10231303) (lf 209815) (lf 10231303) (lf 10231303)) (node (lf 14105727525) (lf 8878439388961816) (lf 14105727525) (lf 14105727525)) (node (lf 34276212399) (lf 8879680366084150) (lf 34276212399) (lf 34276212399)) (node (lf 17073763371208) (lf 8315762698642444) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 21378702983) (lf 12391421077520) (lf 21378702983) (lf 21378702983)) (node (lf 14910508559) (lf 17065815596060) (lf 14910508559) (lf 14910508559)) (node (lf 5912387943877872648) (lf 14526153000972) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 30729779) (lf 9023162071175188) (lf 30729779) (lf 30729779))) (node (node (lf 4974933053049678340) (lf 51211318) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 13919765) (lf 7049265148880926) (lf 13919765) (lf 13919765)) (node (lf 6165082517612825622) (lf 8172413332232200) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32831035) (lf 16240104992806) (lf 32831035) (lf 32831035))) (node (node (lf 13078081645710) (lf 8737700825816080) (lf 13078081645710) (lf 13078081645710)) (node (lf 8471209515) (lf 28498241576) (lf 8471209515) (lf 8471209515)) (node (lf 58983) (lf 8388192490790920) (lf 58983) (lf 58983)) (node (lf 67498689) (lf 16379155083314) (lf 67498689) (lf 67498689)))) (node (node (node (lf 20573393543) (lf 214359) (lf 20573393543) (lf 20573393543)) (node (lf 31319216777) (lf 8738526533284888) (lf 31319216777) (lf 31319216777)) (node (lf 98881) (lf 28502960186) (lf 98881) (lf 98881)) (node (lf 8812479994762410) (lf 8317824282959884) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7259959083474566) (lf 17068642594840) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25681548943) (lf 17479207775260) (lf 25681548943) (lf 25681548943)) (node (lf 8177645701662856) (lf 28362960932) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 34021435061) (lf 6696735035905060) (lf 34021435061) (lf 34021435061))) (node (node (lf 14430743) (lf 17344202864712) (lf 14430743) (lf 14430743)) (node (lf 32930883221) (lf 7261196016713758) (lf 32930883221) (lf 32930883221)) (node (lf 31765065) (lf 6203737748031496) (lf 31765065) (lf 31765065)) (node (lf 6849983639570143324) (lf 8174891796815914) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 84643) (lf 26881331216) (lf 84643) (lf 84643)) (node (lf 32801339) (lf 8738254608165934) (lf 32801339) (lf 32801339)) (node (lf 124611) (lf 8383657542163468) (lf 124611) (lf 124611)) (node (lf 206089) (lf 16386939738168) (lf 206089) (lf 206089))))) (node (node (node (node (lf 83595) (lf 202023) (lf 9023448223373416) (lf 83595)) (node (lf 5299825134215644166) (lf 14176633763864) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740697647) (lf 8954171205679150) (lf 8740697647) (lf 8740697647)) (node (lf 62245541) (lf 9018488072980492) (lf 62245541) (lf 62245541))) (node (node (lf 11279883) (lf 218023) (lf 11279883) (lf 11279883)) (node (lf 12867085) (lf 8953893374980120) (lf 12867085) (lf 12867085)) (node (lf 102083) (lf 33338486856) (lf 102083) (lf 102083)) (node (lf 34288291503) (lf 9019312975142926) (lf 34288291503) (lf 34288291503))) (node (node (lf 28097979023) (lf 34124351004) (lf 28097979023) (lf 28097979023)) (node (lf 25816292520) (lf 66123804) (lf 25816292520) (lf 25816292520)) (node (lf 107089) (lf 14526162438192) (lf 107089) (lf 107089)) (node (lf 66973427) (lf 15964957601828) (lf 66973427) (lf 66973427))) (node (node (lf 20574709896) (lf 10877012555792) (lf 20574709896) (lf 20574709896)) (node (lf 16929599868054) (lf 6556272961281064) (lf 16929599868054) (lf 16929599868054)) (node (lf 113307) (lf 6696731277808648) (lf 113307) (lf 113307)) (node (lf 34560925375) (lf 8317828309491754) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 39129733) (lf 208179) (lf 39129733) (lf 39129733)) (node (lf 6587436581) (lf 22588444696) (lf 6587436581) (lf 6587436581)) (node (lf 17062194735) (lf 33870116916) (lf 17062194735) (lf 17062194735)) (node (lf 8671741968485542) (lf 6274931663331340) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 37033092) (lf 212349) (lf 37033092) (lf 37033092)) (node (lf 28592653) (lf 13766462820380) (lf 28592653) (lf 28592653)) (node (lf 60661447) (lf 14518635730952) (lf 60661447) (lf 60661447)) (node (lf 33872489) (lf 6274932737073172) (lf 33872489) (lf 33872489))) (node (node (lf 47003283) (lf 51207214) (lf 47003283) (lf 47003283)) (node (lf 32664021683) (lf 8878027877404702) (lf 32664021683) (lf 32664021683)) (node (lf 6128983214411523140) (lf 16386966215788) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6777925769845846072) (lf 8601226628356132) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 7612941) (lf 6766276462525456) (lf 7612941) (lf 7612941)) (node (lf 16257413673) (lf 6768203829113896) (lf 16257413673) (lf 16257413673)) (node (lf 65119) (lf 15961199505416) (lf 65119) (lf 65119)) (node (lf 17346916929) (lf 8317004481071152) (lf 17346916929) (lf 17346916929)))) (node (node (node (lf 52236935) (lf 209221) (lf 52236935) (lf 52236935)) (node (lf 7663276553) (lf 7049264343574552) (lf 7663276553) (lf 7663276553)) (node (lf 34275686071) (lf 28501911606) (lf 34275686071) (lf 34275686071)) (node (lf 17073763356840) (lf 16374054809612) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 27829019279) (lf 17343518406672) (lf 27829019279) (lf 27829019279)) (node (lf 25682075307) (lf 12805997094940) (lf 25682075307) (lf 25682075307)) (node (lf 28104298121) (lf 16246153205772) (lf 28104298121) (lf 28104298121)) (node (lf 65922739) (lf 9023574388038676) (lf 65922739) (lf 65922739))) (node (node (lf 24333593221) (lf 13426116558906) (lf 24333593221) (lf 24333593221)) (node (lf 15717393941) (lf 6556821374921758) (lf 15717393941) (lf 15717393941)) (node (lf 111255) (lf 9016838268655624) (lf 111255) (lf 111255)) (node (lf 66451179) (lf 8177090283216934) (lf 66451179) (lf 66451179))) (node (node (lf 8139281) (lf 8738113142679568) (lf 8139281) (lf 8139281)) (node (lf 33738815147) (lf 8951009304419368) (lf 33738815147) (lf 33738815147)) (node (lf 118501) (lf 8389841758244872) (lf 118501) (lf 118501)) (node (lf 199939) (lf 8386961177345074) (lf 199939) (lf 199939)))) (node (node (node (lf 27022135943) (lf 220075) (lf 27022135943) (lf 27022135943)) (node (lf 15965644998792) (lf 7472301445513240) (lf 15965644998792) (lf 15965644998792)) (node (lf 17071665) (lf 8954172816291898) (lf 17071665) (lf 17071665)) (node (lf 33885115620) (lf 9023160997433356) (lf 33885115620) (lf 33885115620))) (node (node (lf 4464141) (lf 26216517660) (lf 4464141) (lf 4464141)) (node (lf 6697148857535630) (lf 17067426214940) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 61707915) (lf 14522670142502) (lf 61707915) (lf 61707915)) (node (lf 34021427893) (lf 8315216164049956) (lf 34021427893) (lf 34021427893))) (node (node (lf 41759383) (lf 55674452) (lf 41759383) (lf 41759383)) (node (lf 32796664980) (lf 8739489411272734) (lf 32796664980) (lf 32796664980)) (node (lf 65385173) (lf 6907425195051016) (lf 65385173) (lf 65385173)) (node (lf 34560404189) (lf 12254898578474) (lf 34560404189) (lf 34560404189))) (node (node (lf 84517) (lf 33323806736) (lf 84517) (lf 84517)) (node (lf 30237) (lf 8879266975478830) (lf 30237) (lf 30237)) (node (lf 117349) (lf 10189287729164) (lf 117349) (lf 117349)) (node (lf 198933) (lf 7331843934292030) (lf 198933) (lf 198933)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfb808e052841e109847a13986ea6e99b723148266197906e3f0903a10e858a16a852a3389bad2eddb7a0199b8e6c987120a99bb231183e23039ade0fb859a1e985526aa808e107842611e84e61ba9ba66dc8c52099843a1e5e0fa19740671e59baa019813b1559b45019c2a66ec87963119b260f88c0e6b79b7a0fb85be3c1841e109847a13986ea6e99b72099870e413813a055814a6b39aaa02b806627b903a3f08fbe41b80122ed8665413dade6dc826631483e2662852a1488be633a8ce21e787ba6eb865e41b8fc240e843a27b85ae0289ace01382822b4839a28a81f13c1dbaa02385826aa47970a99bb23119b260f88c0e6b79b7a0fb998a1e59b461549aaa023841e10984e61ba9ba66dc8c52099870e1ea865e41b8fc240e847a64d8f066b388ee42c4f070a99bb20fb8c461549aaa02384261ba9b721ea9b260f89b7a1c38c0e6b78266197906e3f0903a10784e66e98c523c18e666ed891a42ca0cd3c1c2a66ec8c466c983e23039ade6de83ee1549aaa02384261ba9b72099870e1ea865e1e3906a45d908d1e5ccde16f8cfe149852a3c18ef61ee966d0a9db260fb82a61e59ba61398c3284047976de87126e383e2314849e1e58ede3ba8ee26ea9bb630f891a33f8cc63348cde6eb9b4616890b26b3813e64d903a3f0904e200851142cc5d6191822e254c5526aa47976de8e623008c0e6b7849e3148796325898e4028de24548fce42e909a2549b99426c93a0278c4a257495324d8072254500b29d8a7a6e68fd724e809e31289611e5db7a3988c023039ade4458fc24528de229d8a7a6e682ab24e809e31289650a9db263039ade6de82a611e84e66e98c023988c520aa8a7629e9b9a24e809e31289622638c964468fce42587950aadb260a984e66e98c526de8e62300847a3039ade3f59b9a24e809e312a0ee3988c020f89112445911a3ee8fc23f39036400914a42589ee378878e000800e20782a93f5cc0e6b7807225189360a984e66e98c526de8e62300847a0f88fd63ee903610e87964248fc242d914a253900a37847971e59b79402cede4028eea6ea500b30f8cfe3348cde59e4fd724d8c023f542a73039ade6dea0de6e68936306807229ea1066e98e620a990363ee8fd742c89510a9db7a1278c520f8843a27b858a0039ade6de863e23b878e81b909a0a98fd64024d0f30f8ede343610b8199aa9841cc320fba103107808e6aa85821549baa6d1a0ff3378d01819c5826ea479781b8795303db7a0fb80963039baa30f841e109847a13384e61a586e61bc9b266e99b726ec83e2314870e3008dae8198ede33f8cd23379bae6d185a21ea843a198a0fb40e97d345e906d303c0966de83ee1609aaa5f486961b986f26dc9bb23ba83ea36b8c0e819841e2ef8bc230c9ba63988dda4518fba40d906a83e9b2683f86621e787aa6d1814a14b60ff1c1870a11a85ca6e360fb0fa849e1c3a0f9819cdae0faa0fe6de57d31609aaa0259b7a0fb84261058bc62ff8c3231184ce6e99bb26c9a0666d197d21a99b7209ca0620b782ce0c18b020d357d33149bb2398847a840a10611e816e07d863a08b9ace04f859e02b993656497d240f83ba3f28ff60676107314803a0509ace64d90363ee91460b78cf629d8de1840c63206060670fb80961098c326e9a0661609aaa052852a1718d5e6eb60ff11e84ce1399b266e9870e3988dda4518fba40d906a83ec9ee003866583dc46e00a852983ccabe1d060ef325898e25760eb2db8a95839cdba1a360e316f8521332c0966b7808e6aa8052007801a24d83ee2f08bc62ff8c3230f8c461049ba66ea9bb229e895242c8fba40d9102332855a6d14ccb14a858a17185c216e9bae6b39b263328c4e02b83e22ee844636b87061a29b71837c3ee0278c4a10760db33a815e14b60d7311a0d336e868e0078425833d9366b360cb6b39bae0558ce214a60c71a086860078bc610960432db8af62e54d073418bc234359370f980ae167843d404d19240441ef3168cad07ac1ea00a81ed5bfcdba1ba8e154fbd6fe29293ed5bfd3ee29199354fdd3f65bfa03a358a0494fdd6fe81053ef4fd8a424fb605b02a8c5210f56ff5bf8d7e357a0595bfe04e35ba05559bc15e2d6516f36e8c2a3824cc3330966e32296fd432d16e44f90c96e8cb062968b9559ed67a1689bae2669ba159edb462669b41330cc8e321967932fccc22ef8cbd830cce235460bf339852982ec7da82dced63b48bf9820e0820eba0b30d8804d27bcc5211049e327b8ab627860af24e8a8a310896582acb160d260a72c5834d828d182437609f0d88161826c9fa28e6097293a09325c8a35823c9722938a2d822cece3d460873b08f15356db166d5849e6d74d5733885311f3cd5a2f48d550d4cb1a0d3433f0d48abe0cf47cb1f38b561f260830c2835e0eb607f30a8cad81ec3660e84657195871981dc12227960732bc875e39c606f6b7832a6de606b051814e2d660672fa8bc20258425818c2721a2605f0228171) (ReplayFast.packedGroup 6 0x38c8f9a2268f4d41bcb0a41b50772c28f4e2ce8b9941cc3060d1501b43f901941bcb723e88b9941ac3063928739415c2fe81e49ff0db89fe2d650532bf8e9140fc3620e8503727ea08d31ec0e640d91763f74c7731e8c762b64bb33388d4d2eacece222ce4a3d347af0fc8c7a42c40070199b020019b591aec08a05f4513052816d060cc2632c400b3098d01001e0d66e3858a0609b720199b020f7888a6ec86ba3078dae00287ae6d185c216e85c66b39b266eb80ae1c58c56111903640e917645e902241b86660019152100400b0609b722229bb236b80666c086ba8359b8e16283de2ea9b460029b26173903e6b3813e14490524569072446400b2ea9b460609b722229bb236b80666c086ba8359b8e16283de1c5866241d912641090562ec9ace1779bae3338c560024bb304f80ae83485112eac1826dc888a6ec8dae0199b021aea0d66e3858a0f785c216e85c66b39b266eb871602b8c56198a0fa111488b0199b022ea888a2ff8c166eaa0fe41a4bab2ea9bae17190692eac1826dca0d66e387a216280666c083de40f9b262ea81826dca0d66e387163339b461709ace02b844640e917a41b8bb242a503f16e85d24289b45222e0d66e381826dc888a443a0d66e3858a0609b720199b020f790ba6eb85c617485de6d19b266b387ae02b813e1449052456903e454843542ecbae8359b8e16281826dc80666c083de3159b2616e85ce6d19ace1eb813e1449052456907242ad0ba198488b2229baa019857a6c0496708b816d222c9668359b8e16281826dc80666c083de1e886aa15185766d19aaa17085ba6b39b2602b8716111903640f9176456902242a8402832888a11e864d002c4460028511835d06a0199b0216f9b5b1579b59060c1826d680661579b0182bcc363425b9b0568b596dec5be3378525060c3fa0609b995cfc14a83851570fe9155060c1821ec906b8359b45060c3fa0199b0282b9aaa060858a15e85466ea9b46337814a14a418382b9aaa6e39b7a0fe80666c086c223c857a1519baa6d18cde052852a16e817e6c9808a12087125cf906905ec17a0068181222c8ee22260f70b4831e1e660e709c82cd6e6c0666e69b015cfc3de423909645d912640d902a10e84362e98002100573b0fea0e531bcc6e28b4c0f1738c661378c0d5cdd73a5cd866e5cf60ef0ed9431839c2721bba0e581bc15681b60d701985466c060d32ea8445833cc6227760cb08b9ace23d888b0e28889831e06a05f60af01985766c0606f1708529819c8324085bb71229b256e6c576151857a6aa9b466ea9adf0528cde14b598b25e804d59ec93629e894d2a1ca860b7566f0fe8bd22f8847600b8691455c02a00e84762f58691259cc360199b02014807601b9b9a6b7893a2a28965454c4826de514f2be8ad9446c662443c70a6de50bb1a79b7942cc0ce11c4fdb026a0ad3a7cfda4554e8f3a38aba3a750a70db836a01350a33339bad41ae06e1e2504f0da87d1402c3e21c386613f2cc3e33f439b0e681dd019c0666d6853a6d1856a3ee9aa93f0cce62d64fbf2be8a953eec08e3edc14a05f4f1b45d90693c2cf0a2ce8f193c1c0ce2b64ddf3168cb5343c93a2594c0f031846d2edc3ee83549530fba0c520cd17640d47932ee8fda44342a73358cda2d6413b0fb8c4636e84260078689028cdba38340676de8c0e6b786c60198cca6d184ce04e9b8e17283ee028841e023895104ec06620c8139028cc0e6b78c466ec8066133a0de30c89e24029b7a6e98e622ff8bbe3329b461e49b9a01c89360fb846a11b80a20319ace04f82a61e99b8e1c89b720998dae0048dde2ed8fb50a9c7063039ade3119bb201984ce8378c32278900a6de9ba63988bfe1e4813a6e387220a94ccb13383ee16e8cca1078bbe2f0a0f51e4c4ce1e483ee0f983ea6d19b7216e8cca1078bbe2f0846a19b8795332c016006846e2f4852920cc4ce0fb879e1e99b4616e87961488bc2006841d1e5c5ba14947938379b9a0fb841a332841504ecc0e01984ce8379b9a1e59bb26de83ee20c808e1078c3230f9ba66ea8e6204e87910a9db7236b82a6377906a2edd17645147936b78a7a3069b7a23c8eea378914a3f0909281b879104ecc3e6ea8bbe01984ce0fb870611a85ba04e48336aa8c0e6b78066133a0de6e687966ec8a7a3069b7a23ca10a0df8c3e34388324298fca4538de23958e626e98c6632c479701984ce0fb8c46107801a0239aaa16085526ea9b4633785ba14a42a7099865d019c0666e382a66ec8c460fb87961e787a26dc86ea83447970fb9b260199b8e2ed9b463ef9b7a23c87120a99bb231183e23039ade3c19aaa0df879641385c61709bae6b38c5602b844640d8fba42888321608ede6ea89ef3378cfd1e5db266de80666e387120a99bb231183e23039ade0fb801a055841e1099ace11e84e61ba80ae6e99b7227b82661e54fcf3f39075413c3ee14a8cde8194fbf16285aa169a0c93c1db266de80666e387120a99bb231183e23039ade)) (q (ReplayFast.packedGroup 6 0x1f18b593f1ca6227a89e225a89463f1a0a229f628700e82cd8a0cc2a81fa27f2f58e0989ec07a05d802a04a61e71d7a1e589dcad228b503706a903589ccb0a3e88b9189bc3266e0626b09b839d899c30a01362633888ea63ca625f0ea88db0e783662364e1f310895d384ce1e2f18e11896ca9e4268701895ceb63d462533ac8f29885cc2e25761bf112874185dc09e312842583bceb63d2605b1b984d61cf5b7b19b8731464c09a2575183348887e3cc517b112873145dccaa278516b38e8e95459c07e0218a91456c0be2b6514b0258a9944acb0288551273dba1bd40fc31640f51233dba175442c3be83b51070fd9b7943fc4a281647970fc879510dc3e210d46670fa8665198c3ea198466b0fa8669197c3ea197443f0f8843d111c3e2111443b0f88439252c936252494f24d894d285cb7a2854a832988a8129fca6229f4f2b2df8f290e3cb820e34f2f2df8f2d3c9cb7e3c94a132de8a11100c3de1004b2f43f8b2d43ad0fe43a50cf43f90cd004d15a004500745690053f9d15a3f950ef45e90ed440d17a45250b745e90b5400d17a400502745e90252abd16a2ab50fb45a9165417d1824175063464906142bd0ae44a50f742b912142fd0ae42f4ffb43e8ff93fbd0fa3fb5097449909543cd17643c4bbb4428bb943cd1022ee50ef4418bb92cbd0f62cb4aaf43b8aad43ad0f22ab4fc743a8aad004cfc6004624f31484430f88441892c7b21498be2148803a1a361fb0bf83a13cccb7e3cc6073389a07182fcb1a87e41370fe813581bc3f681b56ff31196fd2edc6ea2ed413b1ba81396c0c3f682f4d570fd8d55109c3ee10944230fb8421255c93a255496324e8961370ca6e370428329c8281106c3ee106441f0fb841d105c3ee10544730fc847111dc3f211d45230fd852111bc3f211b446b0fc8469119c3f21194a9f2998a9d2a4ca662a44a9b2998a99280c942280495b24e8959257c93a257498b24f898914cc3f614c45270fd852514bc3f614b452b0fd8529019c0666c0468f0fe868d1a4c3fa1a4468b0fe86891a1c3fa1a160630fea061891c3060d4619b229a199843ce3e8435adf0fd9add303c3f230360db0fda0d9890cb062e6623f2c28b9988edb5a013623706da2330d988c20e9622f8598e7188ac07a049622730a8e0a888cbd632c621f0bb871d886cad60d162170d1834e0ada16d884ca7a69361872cd8b95462c11a0bfa0a5438d0e246261570c183492dacaf23728b6a85c8e75068c1a206b804d2dacaf22daa185458cad227a50df3888f622b98dca39c916246090de85561970b1a19584cc3ee84c620f2dc9ba1882cebe3ae8bf9881cb3e2d58f15431d16a431518f39e915e4648b7e4638f29880cdf23a461ff3ac8b7e21a8e2a3ca61fb38e8e9987dcdf23a361f3097839e03b81020d7a0b187bcf8e87861eb1d6a1e73898e792a5cb022a5488b2348889878cb7287261df25b89ad876c3ee1be61d338c8e9141ac6fa87486fd3f4c01243e8fd122fc8be41a4a973808a95875c4ca6c361d3025841d873cad20d050e343f90e1872cb0e2e650d346490d1871cec237c8f0d870cc5a35261bf2df8e2286f5b270fd9b2586fcd223698f3286edace44b4aa72a98aa21c7513f2988ae60a78dd22d98a8144ed13e44e506b19b906986dce323d34fbf2998b763808fbd86cc8ca4154a972998b762a561af0bf839e0d38346068a1ad356de9a1328d5986bc2b285b61ab10b871d419d19e44f906545fca662a547371cd917d869caf22da8a620a48dca2a0a1a385c8e71861ca620a4a185867cb763c561772d8a1751cdd18245847331cc8ad61cd61773a98e222988ae6372a175866ce4a86361970c1a1932c08345863cf92857618b298a1873728a81860cc863694bab22f8ba985fca2207a5baf2cf9bad85ec11a82961772a090de438918243f9162465918a39a8f263578eed85ce0a2458616f04080ee013511b3a9911985ac07a05d5083464908134dcd3639161676b3915d439d1924398aad391ce3e3918bf9858cb062e450db467913e436615f3ad8f4d856ce022dd8f0d195ce261d38655855cb6a2988dca0dd8a81854cad60e8614f3eaa141852c8ca81e61473e3a1432dc8b992a5c2c62a5613f2bb8c8639e613b81a804d84dce3a3a4613330c841940fc8a240f80b20ea503f2289bb240f835e013612f2b5a12b225a07983aca6683a61270d8839d848c71a421d16a421500f45a900d847cec23c3611b22c8f4e2d583a1845ceca3b18bf9844c03a05f610f29b8ec6370610b3b388ca3d661072998a952a3ca662a34683334800904dc2721a0413304c801604d61032dc8f0d83ecc2632d60e334d8d3e2fe60d737a8df62fe60d319b87c9832cb1a0d15bb32289baf0c583a16dccb1a41c5b5b0d881a20e750ab42a90dd6c9ccde14a5acf464918d454c66e1ce511b2df8e2a2208f2942ecafe2db90b9443c97227a50c3460917d42ecfae2e650b3437918243048bb22e831681e50ab4609195428cece) (ReplayFast.packedGroup 6 0x40b8fee03865772f48d0195cc4ee193656f0ec925195ac89e2476567319847194ee53a5be656321d988d957c0ba11c58373479835956c0c6119655722198e5954c0ba11b654f02e8465952c0ba319846d94bc0a60396067819a52d951c85e21488465af579b21d9799950c8465a0653f220886a5b5652302aa52194ec866639653731c846d94cc0aa11041f302c81f194bc0ae16ba52194ac85e5e265270cc80e1948cc5610f537f5be83b6588532f4cb937e0ec9355947cb1a3a65afb6be84b612c9b916bede521329af98f1c4ae12e9b550cec33a8f1651b05585e614a6517337a06d944c5f614a650f42f8ff1763e50e76386da788650f1ab86aa756640722aa405880cfa6880650b3eb8ba20938931941d2fe4be804d940ce223db8f2593fc636247633f2f9a4568cf8d4993ecc2a3168ce281f8de62fe5e2793e86ce1a89e2593ede421ad9fa993dccd233e62633d8a261272c9ca30b808625864f33098c363a264ef09b8152013629b3aca29993ac31622883a9939cdae40264e3337a4df30f8d01936cc864874e733888e71935c5c614a64d39339e3e775849a6c164cf933848212c9b29933db7e1219ea9932cb76343646f30e8c423c2557f322957d5d6cc865d65b176c584ae12584c66b95b1791b84ba1229b1591be46e6bb64c7787857672864c3930853a1579df9930de161519eed92fcce28da64bb92e9c921579c3192ec57615a9e1592dc5521519c2d92cdc6a15d9df592bc70292ac2721a464a70e28cc1928e4a2154857677f64a371c854670d649f08b824a28b649b006803a0b46497005802e0b464937d4854679d648f010802605f648b9229f261549cd1922c5561609c61921cc3e10758436108c8a5d46483311841991fc08e1055f0f29e9f0d91ec5c691dcce2149647304280f6013646f1289dc591ac4e2105618f8638aba853646700e82dd918cc3e106645f02282dd8a2cb6e2bd8b99894c3661f487ca8a283a5074ce2289441c707481c6013645b025809e2a464572f68be635464532f08d51913ccf661f644b0fe83f61f292918a4cd1e25ba291284cb26284644743ea13d910cc36383643f2bd8b6e2a3a10602682cd90ecb3a2cf87d5114c45231f64373d88ea639cce728598f2590cc9fa013642f2f48cad90ac08a0248a91068c65606864270c99d69068c1a282cc6560ea83a60c4a0b1908ce463d541b306981b201340f304180f2013641f023a3a134dcf4e34d8f51906c3660e964172af8ad2279508b2f88e15195c35e0c283a10d6c8660bc86560d6908a406838d904c8960e9640f3fb911d804cf7a804640b36f8689899c312899640706d83a5900ca562e7611b3e7a1198ffc2ee0ba95518fece2638895ed846e1522e68aba2afa11945cd17239e63f72c18a5a27a63f33dba3f5854cb3e2ce88b2854a3f18fdcf7a50563f322c8f4d8fbc8aa0ea4b6b3898b698faca5a0478b0627a61a73dea1a58f9cb062968ba18f8c1da0e946570bc86558f7cbe234063db2808b59195c86619563d7389a3658f4ce2638898cd8f3cabe2e663cb8f2855e151857671663cb8f29c1a1549de58f2c53a15a9c158f1c26a0c663c32f58e158efc0968eecc4610963b78ed888621c96bd8edd68621d97e18ebe3ae21a88825a263b332191258ebc87a218887e5b863ab3ae8f115abc09a34349cf0bc82ee51649bb27389ba2b654bf3188c5e2b645fb28b85fa28a53bb4ee94be0ef96ad8dccc2a8dc63a7151855e7be63a330f84258e5d4c68e596b58e7c3be500622f3a9a22e3ca639b1f49b021f263970ef93bd8e4d72a0ef940d8d9cae63728b62868612338aa12246642e38d989d90b5c2e200782d58e3cdca39c638b31984758e1c01a04a63832c2a1358dfcd223cc637b055804d8ddc0fe01363733098f093f2ccde3f2636f36e8e158dac14a14a622b02ea2298d9c08634363632508b598d7cc46382635b2ad8a298d5c8ae3518f558d4cc5a845629b21ca2998d3e1163d251532af8aba22391518d2c08e109634711284f5327cc9e3298bf98d0ccd22fe633f22b8f4d874cf9a874633b32a8e998cdcd3a34c8bf98cccc3a257632f459833d262c98a2b6632b2c3834529fca7e85c8e698c9d0d6466a2918c0d0c62ab89ae0b9a30145cd0ea45c632338a8aae466631f30aa07e8c6cbd638363173e5a1d18c4cdb6383630f1d38e718c2cece3d663072b389e98c0c0d60d362ff318a07d8bec97228a62f70c1834d8bcc09225662ef0eba2eb07081ce01362e7324a1e98b8c1160cf62df38c8f498b6c1160d361cf2ada1cd8b5cca22fe516f1bd916e1c062d32b5834d8b3c2fe0d362cb3348d018b1c0ba13d62c32518dc62a361a38688a818afc09225750e34388eed8aecb7e0bb8e2a43a91a23c950db28490da3c962b745985058acc14205d62af2c18b958aac08604a62a739288d23d662973de8ea6388a2958a8c8ca8a7cece3d3629b3488f2d8a5cd1e3c962932848b263c9628f14587d58a2ced681b60a3))) (q (q (ReplayFast.packedGroup 6 0x2f08be2382670b3ab8ea65e26707311a5899c0dfde79084ba6e05ae30ca83326b866ff1cc87420c3868d9bec45e1d05e277db9fde35d9fed757cc420248d0d1cade267679d5e1a79d911c9c72a1c98ad9470d1c289866f72f18be233e626f89b9d9d9bcccde14966ef31184219bacc3638266e71d78e2643e908681c871a37186521bf66e37be855e78166df2608a399b6ceb63c466d706f8a31115c45601366d3075804d822c89a822412b04a85058b1ce1276860f32aea0f104ae2c604a66cf22689259a7e69e7d1629f226a29d5abcc3a5ab630f389a30d9b2cc46383625b8418afa896508b2f090899b1c3ee1bd66c3227a4fd9afc8ae86366bb10287019adcc868c0539b3218c8a4e66547213884262656d395196d25b866b3005801a07766af2c18a4e44363772c18a4e25c89da27a80868dd615f3e3a15d9aace6a1cdc7363bb66a7052804d9a8cb962ad8a35649de1a1519ef1617d9263738dca61759276198dd26495fbb6919a6e35d9a7d74ddd2a1519d357c0df027c987aa7ee5f031e987a27c0669f7c58e627d5669b24f8a6a2b666970608c2695d669317485ca3d6668b19ea6899a3cab22b28341727dc9e29e9bf99a2c2fa0a06687783857a7df66832ac8aca0d1621b2aea2197f5c3020345f670fe83f21cf490f24188f62439f65769dffa7698a7a7f5667f25e80d15b4c8425b4667b27a89de30b8d0d99dc07a04b522f48b9232013520b483920a013557f321957d0e1ce2243483869954e6f0b1a2e12eecfce2ee4aa339b8aa239f66730c1a2d92a0cae62a0666f1c086f636e86918f3c8c281e4a170e983aa2cfa3cd0e1c386285666b2c18a4e2e566670ea83a62af8b3e2e56663211883a57b665f0c588ce0ea665b06f8d4628d50cb841a5da371894639f90ca26a66572df9ace4398b223ca65732958b962ad8abe28b8b520e746032f783f20fd8bea352860151ecc8a32194795b4c83a21196d190dce2290d653f093a571939c85294f63c712da3c58edc6a6939518338a91810c2c30a0e763af8ed8f1e8eb61e72bca1e5442c3c6442664b3dca6492a2cc422a2622b136a2290cec0b60ce64d7338a4d591ac08291a63833eba3818c5cb0a8c5573f0fd973d448cb7e44866530bfa129976caf6976664f2c3a14d8efc6f28ef62732dca271992ceb22118f29991c3068ca66433478a123cb4f2b3888f2990cca3628c898290c65df19b840a101a5dd453ca66453663f1c086f636e8e0998ec3660e766370bf834e6d6a16d98ccfaa8a262973e9a1df37c8f0980be02e1b286de790604b33d930580bdff21b09e7d69cc11632d51c346590c23bb43230c8a631182c89e182432347091ca8128f9e2f68be69878d4a2f2a33e32b8b824c193024ba930e4bd8c863888aee2908d1e25ba29669ca02e4668b8e431a3022aba1de0c891e1988caf62db8a8d987c9422f9893e2f68a569878a2d8cfc93a24f8bda2f28b0629689da277811e32c604b2fb8bda2f2a28a8f98e0a32b9306009804a01080364c0a5064ba8f7a3218dca81251c33eb8b0a2e88b9a2ce91c2344a2de98c8a564c38d1e4bd51c33eb8b0a2e68b3a2e891c28cf8a5698c633f2f98bda8cf8d49470cfae2f68bca470a6328f9a62232d663348983b646e51c33eb8b0a2e68b3a8b7a63698c91ca00980429478ad60d3a50a470817298fa63a743837a489663b35f8f6698e9d0198fe0368119cf63b9a63b0de923998dd1e20ec922598cd1ca2f98bca33e662f24e8bee2f28b022a48a8e0b18e0d470d2460ed91c198aceda2d64a833728a818cfcbda38c8f9a8cf662780a9f8235aa02d987c1be3538a29985cd4e28e522b138841d479cb563c451cb3ea8b728728b9e48a8a56479a14e2c18aba41b80262f98bda2f2803632ba6169898d4a24c863a18d824e472841e11ba61d989cbda3ada33f8cf8f49988c63a24c661747783b298551df47b8c8647751cb47283b247f661f987928f3498d1e4a3661f6ef9eca1219e6d48ad22a47183be46a522b0ec83b646951e748a83b2479661b1859125985e4da48d66136c1849a78f660f2c589e592de41682964b392da4b1982c5466a766070ff857a92866031ee8b5997fcec23c465fb3b08b5997dc4e641a65f3139a58d97bcafe2a465eb0c58741979cb128ce5faf1398e8d78ade2a1a686aa7915e2b78a86c27eb65e3052852d977c732115845a429a0b61f441ab06a89fa28b50e393d8cfa3358f492a0cb624388a816c5db16933a5de78f84be6c165df9339e15976cb6e2a44a8b2a289618b5cc9a8b565d733d8da1944c156338a511974c14a6c988926b765cf005802a05d65cb024a5c730e8d0d970cc661338c32107801611b65bf139841d96ec522149801a96565b70529b2543fc3e243f622b090a22996cc0ba04965af2f4852996ac24605b65a70fd852e2f9804d968c02205f659f30c841d966c08e92165972f0841d964c14a148658f30ca58b023841d961cc6611a658330c84ea95fc082107657b) (ReplayFast.packedGroup 6 0x8a4c3fa9b16173374a30d81dcb1681d54d31e094d1113c44e7f55ebf7fd85567c745b7187818a2218d2216d41cb072a6d16e9d0b64455a571898da944fc50e7b84b8339288a63d54aa3374913e85c8aa122fdba679784867af4387695838622f8b828a4a52a2bb990e2dc8b0e87b8b96298991a28f8a56388990a25b8d1e9ada32594ac38622f8b72995613b2b2830284e6293695838622f8b762c0a52a8a4a65a628a1ee810874e6468a3e295888226a990a435919a25ba6418a4c8be0e19a5694a8b022dda672996978e87ba0421dc991a28f8a5638889aa64290d6466a291996c8be0e18b76995dba2640652b2a5985539ecc921dc8e798b4c33e0d38ad299e809a277628f3ac918d87ad0a68a3804d862cc8a87a5fcb3479611695c38653e83b20e1960d2bee1062a78afa426547769594761dc94b9695c7761e197550e1c3ba0e158d303585010e1c3868628aee22f9d3e87b9a561da8b722c3a6722e598d229595e20bc8e2684f915e590963225ba655695c38674f8b0e99c95c69f088be2dc9d3e2c3a18a0e1a1ee99c98d232181162638e560e08a968b8a7b60ac834e25682e62b2830269588de2398ec218c81a69db92260135a572bb8b826959b767f296422648e2245c61972c3a6712a2c09a2a2484f213a7ad2c9caba8b443870ee83851dfc84294a438756083ba996a18a86588be2dc8b0e2e58a3e295877e3248aee5908e22217918e39e8b2645796322bb896e0e1518f388918d996e19687b88bd951c09610561970ee83c250783c20eea18a22f8b728658aee324877e5128e222178e7a4579ace3cc8d123488d1e508943e29581be9a8619786288be0ee8f8e2638e5632fa5468659fe9951c98e55f619f1da877e1e09469865c77e1e0941d862c8be2dc9ba20ee9625069c1a681a82510dac2b20da58d3213885e57b50cb217a54542cce0283a5013231a1462aea15d3f1c4929484e6f0fe83f61f24a7f380a19d22fe7a2645a7e29e88b8239b94fa6438b0e2988dca2b98a7e6408c8622f98a20bc8e2639a915e4049ace439911a25a896e646990a295a65a2e598062cd887a28b960e06183560e348bf3218dca2c38e560c1a6725e38fc62e88fb258388be615913e85ca18922fc8be20198d13f1cb0e28f8a5642c990929fcdca2d88a7e9fb98a129fc11a2968ae62988b0e2e082f23898fc64328c8229f50cb0468e6a320a17a2b4a3f539be7e29e894fa39b985620a960d39be0422969902295990a25b8aee3218a3e2db8af639ba1960b1978e628875a432632f2db8af60b1a32e38767ef0c1a17929fca7e4578946439896a27761ab0bc887a86a67eb30e8c362a367e702282d19f8c3b29f866ab3a98e229aa67e39e8960d9f7caf21d78e2645c67db21b98119f5c2f20e367d3466a7a743e8e69862c7729e950ab89890aa86267cf18e891d9e8c81a9e867cb02c804d8e3cae68e367c7040833d9f0c75257862e72bba2e59efc2ea0bc94dd9a2c05e100436b0daa6899eec61a18a93b19edc10a9ecc2be0cf6597023814a96585299ebc8565f867ab2b4834d031c0c6077618b2d8a1899e9cc922a850b32d8896e2bb83460d38286035a18a42c89ad9e8c3ba58f65632bb8c8625b8a6245c5d3f0f094395e7cc8a321979d6daca5a8104aab2c38b95098c142098480f2039601287ca1e2b649ab3218aee43e89aa2aaa13d5e0c88295850673229781407dca26da81fa74f4fe73f9901d37fcdfe37b8bf939fd06616d42e325c8a4e2c182e22768c4239f8f1529fcae629f679f1f58a0333a8a019e6cc8687966af2ef8d5183acaf683a661b2c1897229389dd662c93e66262c3221a6190b8ca4e25c8b060b8a6ad39fcc3a30989d926ad0fa4318e7e8b089a99e5ce4a3d250ff3098cad31ed0fe02a8c799e4c70230da63d9e3cac61cf678b2f38bf2383631b2efa3199e1c6da79267832f28bee383677f90583417d9cbbe7d9677b2f68bee394a69998acbee2f9894298a67772f28bda32b677352f8cad985cbda24f8be6250a6159dbcbce2f783f20fb8cae13d61a32b9a1a19dac4e29c1646f02c81dd390c7421cc8e421a3495791b8955611c7761d798459d9ce223ac887646367632f08bd232c675f02584219d6cc3683f67572758cbd9d4c11e140674f025a3a192be4ae1be674b2f08bc63b6674709c868d9d0cbce2fa8d01885cc86885673f426a6219cecdb23838bbe3946737119846a0328c7504ac9c24268129387caf683a8e1e976516727191662575fe77fc9f763619fe59ccd15e6b391818f7cbc68f7672f1579e819caccde14b4c9f1418c9e5db626f6b8a26d9c9cf929b65f5f1ab9f5d9c8caba2af873d5dbc50613c8c6681f54db53687861d7976d9b3cf9e9b3621718791255d6cc8a5d649c3270a2159c7c2721f4670b9c28a819c6c62e247618b2b9a1899c5d3a20ef94917d9cbd233e54db521875a53644572af8aba1cf9f66115497b25e80fe27967132f08be238364439bda441470cea6470670f)) (q (ReplayFast.packedGroup 6 0xa46e39a14a8be21a261f32c3834d0d7c35e89aa1f18e2c4f28e28505940c37a0dd9c0506cc1b21814a1325b8a423478a1294068233eaa821a45c4827da48cf233a7fda0dc85aa0d69130068425a43c2c62a6690b177864545fcdc645f62d36da8b0e296811a8b46907076a231844c08a84482d1a40c29244866af334a6ae8b24f07916a3b9262cf0626268ff170a82996fc3020d364ab92a86921c0801e96f65f797d86f99fdc0629fd675318ea751a3ec036012831a9a66867229874112bdeaa12b9e958d4ce32a19a3523d368f72cea7e164dc04201283728d75047918a4823c24ffb3d7a1c9167c59e02b99360678ffa411681ba0681e9a3cc24a05e62bf30ba2bd94dc5d294d68ef01e82428ac567b01c9679943c26694368eb20c9145259c14225968e742f8ff203a494b25280e9a37c5da83b522b02092294ccd43a05a9331903cbe23865407325a40e03a53ff4ff816a58e530b590930a0ee97114c2e8de5909406a3999722dc8b0e2e5930e4c2835da39d6423b7881e65c68e38378a99a37d5220f39641501c3d250168db17380c5a35cf860e168d306da65d2a9d0862a9622f3728e2288b68cf68e9a361c39a0169ddfbaa338d6a3619a75a33ceea69350572309055828c7c282861c72dca1c58a8ce328a868cb3ea8b9da31cb0a3eb8ba1a30ce323e5a2a188fcfae88f68bf2dd8b598fbc2fe8fb68bb30a94be32d68b72ef8c5a3868e89a2cca221f3578b5e2886e21c96815e2d66622197899ffc2fe9ff675f311a75da2bc6e604d507738c90759fdcc069fd68ab0d98ece23287d57cbcbae1105dd37cb9dd212888bd7cbc3fe12e88bd3cccf723888f316d1df2e2689b45a29cb0a2e84dbf990a06236f8b59a28c12282960cb0be82b2832688319b888e6dea8821f2689f8368cde6e6852da26cfaa24956b321296b11f7c3fa0fd87dda25ca6e1a35b6732f84ee0cf580f0bf839d5c9c61e603572321296b55acd6b25ae56bf72682166d9484b212972a3759721212cdce3749725210cbe21a4483b210883a5af883e5a1483b20e884a5a2678708181fe6a856b337296b14fccc8e4fc593f0c09159213d79e5ec8c8e64f4843210884d156c55a77959239c3a0ad617d85e64a992237598619a2cc1e9a25acb6b282166f848675fd968e21997e584ec2fa84e66372eaa80291d8f4989ac2fe0d3a63608da269788c01e1a45d5b1eca6f11b8dd5a1b8a7851b7c6de78846b31ac9fb1a24c4e684c688f09ca062223868d6e9c89a863494f0168c022688a7a2539ba6325688b0bfa639a21c3061ce68831bea87f332891da1ec88e19b87ca6de85ba24761f73e9a1f5a1dc75e84f61d30c5889e87e891e0eaa4ee1738aba1d04d3f3e68f568748f4e3a68d3e30aa115a1ccb3a8726837186a3b19ffcb0ea0da7fd033c0ce11b4c5f3c38e8e3a48c5e88240fb0c080fa829686f3098e8d3c9cea63d98f258a3c8728a3686b14a889214b686738c8f55258cc2e25868632c38ba1819c9ba32f47af2f48cb5032c7ae11c80ca2b648e78198401236c8da2395e2f28e8a5d765c02a006812d1abc6ae1b686de1aa9d951abe8621ab86e278b686375586b2758685f00a801a04964a392885821559c15a16cc0a100650f1c3a50da15c4821006163296a1618f8c8aa8f8685322ca18d0d7c2fe0d3a63608e835e0e741bb29581b9a13c30206b839da12c33e459a041766c2660a85d677669d661ab9e31766c6da1aa9d99a11c0420098175310cc428af684327d8a39a0fd7b65ec97ae44897b9a0ec3ee0fc84f194cc50613d80ba11d650f20c8f1a94c8bae199494b9438949a0dc3a293bc34e0d180b201fa4eda0cc082a0bcc32108682b0558521a04ca7229982dd87cc2fe87c675f1bca75da03e812a034e773728e7545fcb0245f6827339852d7ece82678b86c27ec68271a686aa79268232288925a07cf9e8a2681b28a8a3226081dd97bce1a97b8e0d10fc0ae163843da05de0a78f84967726813157857a15d9c95a03e80e15b8582706680f786856a70d498b31d8989a02ceb62dc8f8e3c3680738a871da00cce6149657309b82cd86ace261d6a1a906ec1ba95c8b362cf8a2e2b4839d9ffc2fe0ea67fb3b38f499fdc9a225267f31ec8d55952cbd611d5d5b76886de7565b732c683068919b7238ea0be84d973a13ba54a1cf61af86b835e98d67e32c28f962e64ceb33a85299f0d19a3ca67af1ce8e4e9eb630f8c386fd9ebc34e24780ba136846d639cf9e24956d34368b1e8c0566f34798e5455c03200f81dd432d0ca5b4430b0d7830914cc72217887b2455966e14c63032bba301977c3ee97764fb0fda4f99e8c6ea9dfcdba38666d3063818a60c4d433508a39231c8c68c266c73118e1938dce363a666b78b585059a8cc32996c09610966578efa74e3c54ed73b48ed68b5a0b638d8e95990ca7229b86895e4cd1e60c57435d0819a5e4652b31a8e51144c08e14463632c5a77d623c86e623635f29aa3618c9c5527be630f8d786f5) (ReplayFast.packedGroup 6 0x477e64e60951b33528f6e477488b222924e0c894b24b551a72508a6a2dca5f9222d1f647b91a608a888a0f49215222d1a622283d252551a708a91b222291a60f391a947dd1ee4c091ba47ea11a08a925249192ce0f2a65247d525308a92f634792c22c2a14e2f28be633ea8c6297802601081722f6a11a3528fae00da65284ba5e6049a04a74082166f151fb48691b608a92be22283ca47651ef4c091ee47e930e84692d547ecb0a49b906e08a92f62f98bda3c78d4a4b593064b092ae2258fae3478f6688da00e21f927d47bd30241b93062079225415c4c212d9aed3abc3669044e7334a887e751488b0108036a229056079422b5199302222946608a8e721e78f7a3db8eae48e97da4914eaf3db879e3ab97da4c34eaf3db8f7a47c931a846a56d39ccf5e2c3a64e87292ea3de925108ad2264bd888a08a946647e80262f9804a2f688064a28d4a39c93120b493163ea8d1e0dd9dbd39cd28a20192f6222822a51991fa47b8af21e7893a29a804a0108036976a6222db98265ce8dc698a931a3ab83723478e721d787864ad92664bcc8a20c583aa1cc891e9f385ce079528b201888a08a946647e91ee1e7a11a5f6a56d47ee64e4a292fd47bd1ea471982620191f108ac22a201922508ad2264c1802629d804a47e82d222294661e792f62f98bda3ea97da352822a477e7764bc829247d91de47b52f376b9dbe3218d1e4bc57db2dc97f947ec88a99391fa4c152530c8925147ec88a20197da49191220a183228ca82fe47e57db84697d95fee8525fe581322ca1f94bacb3e8549bb260552633218c8a498488b519888a8cf92264b583d246e51ef347a045222d4664b592f64ba981222291ee0f391e147bc7ee48e488b47b8f869dd879e2de8026012804200d8b723ad8f8e64d888a60b921e93691c6482896e69e82ee9f7582f3e38f860f391de47487527fa582724e8026012a5da9888e020b351ef47b9235604c7ee87b87ea48e52eb51993024b592f64c3a64a3888d1e466919e43e913a60492e9607c3ce47d58170bfa779604cf8684f8916290a181525d49647151ef0f391ed5fad7ea46d57fb3ad993545cda5a45c57f33db83855fbe5da8efa6215fad1da0f292195f7c8ae2485793981a4a1528deba1c39fd11b7dfb21b786ca7ec546752892d65198b0a3eba1caa188b3e5e497db0c8924d5e4c04200da1fa0bfa2ce22a839e08e81e5519d1e24bd979252892d64ec946648983ca46e54673eb8b0a2de8026012804200da23e853a3e62cf9306493a5064ba9bb28468a622ba896e4ab930e3d994655e4d4a20c891da0ec92195d2c3c646a54b30ee92253abceb23ab9319528d06e1fb9305525c3d646a54670bba32287f52330f392314ecc93a009804a976a62237e82cd4cacec20d9a35d4a2cb6e98b527b2c0a90d13ac4eaa0c526f38e83169a651e72cf91e545fd91e3499811458c7721dd9491431cb762a34f2b7308e6673e4e6b39a8e5a3979f6a78f856272d4e6b39a8f2a3999e4a1589cc13cade721589cf939adf963999f752e4cb722e446d31b4a68934be0a62c59161333cc469e84ae33338d2d26cc09610749473e9893104ac8aa04a8b06853926e60a412b04a88aa605422b2c1a14d04ac8aa22c982e04a88aa3d9982a3ca812b22888aa5fa94a287f919a43e8e2a22a812aa1d822a20195a508ac22a22a894641b9825251c31e49e93b104ad4a287f919e44e919a43e8e2a2518ae204a822a22a88b220d926e26c8e563218e6a37190c60bfa64e8ca82864a250c732194ae4ca8faa3c28a4a33c9a5526cc9b252a906e52b49b39939829251c12a22a982104ad4a208a88aa22c8af6853812a4ed983e25194b20f295b5251c8aa22c82fe8ca82c61fe97dd04ae28a3d78af685390ba2db94a222888aa20d8eb204a97f260e8e2a87f8aee321919a46390fa1d3875e39a97da45f94ad04ad4a23aca28a24690ba08a88a222a883604a88aa25194aa0bfa32a0b195ae1fd97d5251c8aa08a93ae0f295ad04ae28a3d7a04228f8af6263a2622bb8e22321919a46390fa4318e6a371a62283a894602689b2035a2ce04a949603693a504ac75a1d7812a51954a322588aa5fe528b60b982660890aa60a52833d8875e88b527b56c83ca52b52730b1a19108ac22a49bc89622a882e200959908ac8aa22c982e08a88aa60a8f2b22a906e3db982508ac89622a97fa22a822a41b982908ac1ba3ac822a22888aa3ca88b222a87ce22897ee60e98325e4a14e3ea9a8a2b78b068ae896e6064f2b20d8e222bc8f2a46690fa421926e3ea97f20bb875e862a1e6a01a13e5d28c8210aa752607526f8f997ea9e6981508ac8aa08a94a141ae1da41a52570ca90a908ad25689a82fe22888b22c3a77a08a525789a82fe85e889622888aa22c928a49b927249e92823dba1fe46690fa2c3a2e68b6925589ac2fe2c6a50a0d3435f3d8a22d08ac2fe8ca8b0e89a82fe2c3834e040a2da8caa64e0d7a1ae08a8d06105a80d0f8c3e23158791)))) (q (q (q (ReplayFast.packedGroup 6 0x676831e9f945632418915026c07ea04408740c90f640b8fee1208a6629c8566667806a021809a66080aa085856203885a6676409b29b8a662729a22314809a687865e2638c963648d823958e6268c9a2668b8efa9ba465f2998959026ca662718959021c086026998267680aa0858561159d03243d902e3fb848229980921979a1e1599a222728962660898e01780aa0cc80e9197c09229989c26889d5e2568c5268b898e3988c95159ca669728d82689406f2998b322ac806ea15807601a9a1a667a5ca6898566682a8f22e5406f299806d003ca66003806f3088c166869a26972805315d999d003c00e410909640e90262b18aca10a87421979a161c484822998a72a15805201b99da23e878a169c31e0b4400f2b18aca10a87421979a161c48482299800e3c69022169a24e1109a222e9a85601d805e68689ca66045a71208a6600080aaa15a85a6608c2268889ca686443702b85a610d465f1a5869e9909a0d003da161c48ac62b2842a1d084822d28b4629b8a721b087d61a49a0e1e8865e198800e7cb52bb01e8a6a29c81429f252b73999a314acc57a1519a251b3d9de0cb998515ccab22d64563121805e1b3832e95ea855150e50e3f7453f14f85821559c5914fdc961549ef114dc536158857214f9dfd14dc54270d853671c4543150856670552af426a75e2a352ab4c299191dec77a5d852a72ef8bc2353529700d8042077528f3dd8f8265e528b05581dd1b7c02e00e81dd1acc6b21b7528730a8e151b8c6e21b186c21b29d614a0cb7293d526f1efa601472c4da472526709c82d1498dc9e7224e772689ba9219c83a21945972b98e75089c226165525f6e997f9113c0f6113525323ba8d548ece4a98d52333e8a1c51b4c4b21b450773e5907548bcc1a59e520f17ca7f1482e61608a52039878229280c15e2804ceb0578ce9327e6b632751ff0bba6e50b8cb720b84e7b2bb8e79470cf6247051fb2c2a50947dcae685c51f3867947547bc85e5e051eb1188741475c07a052a5a9474c32e03a51cb02ea535356d53a0f2964d12bdfaa1c59fcd124c49212b8d5a13084be6ca44af1249b1e7a584c67aa449312b91ca12484966df51cb12b9b561289f6912bc48e127849a6d7447f12b847ea05848e1279e1512bd1ca12b84a612d9e99472ddca77184c2775447f11f848aa4551bf2d68aca0e851b32f0a40d469c3f60068042055a0b144ac41a1058bc2006852d0e9e82a14883620e946b77d89e1a1ad9d893fec08289b45970888216723458f1639ed21659d2d163c5921639d513ccc5723cc85921639bed3ccdc521659bd9390dc4272685ae6f84dc77a79f9a16b9d3934ac31639049170ca878923fcbc6888488b0b7804e0c091290c8cffa0e1422b08a888a0c883ba4b5488b0c8921a222881a48e488b08a88fe245888a4729219222c22a22291ca0ed92e65fc91b5245c22a22283ba23ba8d65d248ff49b8be62f690128518f8e35488cb2aea0ed0c8c32208ac88a395822a4bd80262f9804a2f6924e47e88ca48589164b38d2a2dc98264b182d223fa24246c48ff47e822a23291d64858d2a3ea88fd34ac8ca08a888a49391fa24592ce48591d64b28d2aa4092c534ac22a23292f6222924e47e89164b39216475882a4a58af224ea6223718d2a24e822a232a5da98886ee47e91d6493888a01080361e0875e1e192be4a992f24974d2b347a435245d216475a11a23fc3ce4af48cb49388ba4bd888a49391fa34a8abe0d991a6395804200d88fe232a11a225a41207989163cc91f246f83ca48e4f334788026012804200d8f324ae920aa4092b13cccaf2009804a01080361d78f32491922e3478dca90d4f331d78e2686992fd245c93a988926649448cb23f88ca47e97e923fc8ca4bd888a49391fa34a8ad6395a33e88da456842928e4b5a2363958026012889647d82d200d8bda11d8e569dda7ce23f926247f920e480842e7b248ff395a7769f392620dd9da9232c88a47e8f32493836646988ca47488ee3958fb224e80262fb804a2f2a28a0b488fe3829da523fd23247a48cb4938d2a2b583664698be62f68bca232a30a0e98d5233e85de81288fe23e89167de48ff7db88fe7f351d33df8f724c64d2b493a14a34a4f331e087524744d2b493836646991fa2228e569de8ade2bd8d2a84aa07a47692e24aa92de4b988364a04d2b2228e56493a77a2bd8b062b7836646991fa4bda3ce81e883634a8f7e3cc92b247492ba1e0a22d3ccc83623b91ee1d48f7e009804a010803688b91ea0f3922d34acb7a47c93124ad92868f492ee4c68a620bb8d2a25b8aae4668f3147ed24e2228e560bf926e4a28b0e47e528b493a1b249bc22a4b050d7435919a2844a932a386f22a451f70d9a40684a8abe225893a2f9804247d92524a292ae49b8a914abc6ee8e6528b24e8be60108a8e49bc52a90e526724e926e2a486ee49987c949be43a499c5c2247525324e802601282ce9e08a9947ec8ba9de51f72dd932947bd2e66079245) (ReplayFast.packedGroup 6 0x970889e95940bb01a998200399e601ba3be676805a11e84ce13999fe6849a2202a8c5202e9a1a26891d23f7883211087061c3813a68340bb02a800e679a3be676805a2998fd685d898e1a586ea4748542683406f01a800e6798a662b18ab268b80ba01b847a13384e667f9a126888e963008e620aa9a22314998202a800e6798ac22ac9a1a27980622688c96444911e20c8fee11080ea1d2870e61c86e6683406f00399e60259a2e6608ac22b18ab2837841e6869a1230c9a223a589e639884ca01b40bb684806a66099da016800e6798a662b28ab20cb834a02e847a13384e667f9a2202a8c523008e622539a1a3f5898e50140bb01a99820cb800e6798b462d08a662b08ac68379a1a29e948612684ca67f9a229708c0e174a69268a8a3a54d8d1e549406b684800e67984e22d28b462b18b322ac806a9d79a2e48aa46a9608bbe30f86e66888e963c59a2668387da3988eea5f198fa12787e61e899fe64a9a1602ea552227847101ad9da684800e67980821388a662b18ab248aa5828378c466889a1a68b8e9629e8e625f0849e67fa68201a4383314843d050c5923f140533168051003c00e68440e30938b9501dca6601d406b29a8a720fc80ba0138b4a2d0a22a0498236058400f0038661014ca6e29a8c268d0400f1b0800e67f83f229b8a6a0149a2a31c91ca660805e12c806a23b92b23348bfa2ff8c2630d84026889a2e40a8e6242583321e6406b241800e67f805268a91ca6608c720fc8a6e29a8ac22b18ab24ac8cd22fe8c2630d8c3a6889a2e3a59a1a2798e622689905014c0e200399fe050806a0148c0e688838235c9a1d0e0c23e192405301a81420148d12038800e67f8b422b099ca28e83de6888c66954998212c83810f7cac22d08d1228e99ca01a814201480e212d8383241974101ac14203886c200399fe11e84da1379982688805ea16902e35c8fee687838267280a60cc80690e0c23e19141430f780520e08d1203886c200399fe2d28b462b18aca2ac891a6858f5a1f5838a6728c0e68884b611884da18e99820d3a8da0cc8142667837a085931d118c3822b18aca956978a1c1873a5d388765cd43df1189a31014cd1200399fe2d08ac20f78a3a3039a221698ac22d08d120f78a3a28a823e01480e22d18ac61588f5a2468645158c00e67f80e22b08b4228e8a2a3039a2212d8562136823e19199822d28b462d08aca2cc8ab2246834e46f8332518456308f8b4a2d18ac6956864a2469bb23d696810f7c05203885661a7998212c865a1a7998212c8052159865e34480e200399fe2d18ac63d6891a0f79a22961a2a65968d2659c43df1a7998212c805e01480e21b083de302a85a4088906158469f01485661978d12038800e67f8b462b1a5529538c6668884b61968f5a8a9891a2419669197cd12038800e67f8b462b18ab268c8f4a197a5523199a223a684b639997c9197cd122d18ac63d280e266084b2196d7be349974d159c00e67f84de6888566169cd6e68c456700399fe1379a2211e86c21369982017a85a4088c0a0148d1203883de2d28b462d08ac62b28b322ac834e2418332158891a3d691be51845633138d122d18a6e29c8ac645f8f5a159980a49d968e34590f2234a8aa5f9869215897f5159cd122b18b463d68a6e29c8d1a34992da5bb90f2234a8aa629869263585631969a0d014c05234480e200399fe2d08ac22b28ab21588a3a28a823e192890613699820d383323489499158c0523488d1e038890660244633d7845f2cc8ab22e640530149a162ac8b322468b99014cd120388b4a2d18aca20d87d60e8845e21c80523479695014c00e67f8b422b08a3a28a823ea368142014445f3489689038c00e67f8b4a2d18b422b08ac62b285d29a485ce1728a3a6729a160eb87d6038838a5b685625b840e300399fe17285ce68599ca0e2800e67f8a6e2d28b4617287d629c9a161e89a0e1a4846211780e218b8aca17383ae2b08b421748a3a68a8ac69a4856659c971e12d92b22008f2268881825c68fa668c4567038863618b8aca00399fe1738b4a17283ae67285d268a8ac62d1a6922829a1e158968212d84b215d9a22660999e275a675158c00e67f85d23479a29038c00e67f85ca68588f22d28b462b285ce0eb99ca2b08b421748a3a68a8ac69a4838a5bb8d1e5be4087091817901dc98e268a2f2686406f26897a101ac206038400f1b08482299806e40b8fee0038c223058c1e3029a1a6899a2e688a5ca272999e660806a02a821603980e2263832e2a299d9003c06e40b8fee00384822ac8086686807615d999e158870e68383fa19792ba66080aa15985a617592b21918d06246a141169c06e40b8fee0219a1a01d857666785621c39a0e0fe865e4ae998202a85a60889a09197c48201b8086686807667288e668a800e158870619786631579a09197caca2cc8ab22e685da2468f3e23645a7120a525159c1f608c80e62679a1d158c576667806e40a90961208a6629c8906158878a)) (q (ReplayFast.packedGroup 6 0x3e795ce0c88eb656e875ea0787e35728dca3848f7a7fe46630c78eb63b386620b58e121f895fe0d695f91f8c7fa0c84663a078322118865f3b387fa57c45a70a696150d6c7760a68dd276843230c88eb60d68462639961d0d6ceb60c8865e5118ece580846258785a62ce8f3a22988ae22c95ea56c956aa3d964e0d683be0668b9e4da8a56591465f2cea1ca3ad83221188f9e58743232d586620c8981216984623ad8ece1f843231988b3a87286623ad84621fa865e2ce8f9664a83220ed93e51faceb62ce96f61d2cf9e872469f30b8c2a2a346631fb86623e78b821fa869e1698eb62cea7e2a0782d6384880e1dd874a632480f0a383b22129da11fbc7ea1a784623ad83b25bd47eb16984623ad8ece84687e31fd98e11a7c5a63ad8ece1fd94f1198cb3a3ad8f36198a1ca54746631188eb63b38662638a11a199c3b25b746631fd85a71188eb661985a684696b9169ceb657485a63ad8462619865f3e7a871169c3b2532446311885a63ad8ece196d84e1fa95d1169cece1188401164ce322c2a31630a8e99159e16e0d044632048461158cf968a244633b38eb610fc7e2203440320787ee56f43df29ca8950e0c11618c85050d2c8c28bb42db17ba8290a8c5e6a0a41430509a6d06cd9e26a08a7a69a41436a08e6269740bb0fd8a6e29a8cde30f8bf901dc78e01bd096410406b2b18aca17a85f21d0400f134a551000c00e679806e00086f268b86e66838dae68480ba1a5806a68283ee29981b211e82a20b6a5ca6868c1a20080764aea58213499ca68899fe0e08e6240e910237640770d281b20a887fe00399e601b800268486f268b80ba6608142688843e398807658a414300399e601b80021bc9a2e02e8a660b6a5ca6868c1a24d81b21b99a0e36b83ea01a9a0a0fb84d601499fe68a8c56050903a43b8cc6937434b06c82a2200800e679806e00086f268b80ba29982da9729a1a30689361b99a0e36b83ea1a583ee29b8a6a2b18ab23958e968b58dda1358052331914667f9a2a31590f10b6c06a1189a090a8c2a200399e601b80021bc9a2e1b99a0e36b9a122d18b4a1f6869601a9a0a0fb8ac62b28b320b6a582135a05a66099fe1c3900a6258fce3c59042014814268a42db11e806a682800e679806e0009a1224086f268b86e66838dae02e808e1a58a6629c9a223008e623768e9e427a0f50a8c00e679806e0009a121bc9a2e2b18ab220b82a26888e96398800e679806e0008b462d286e61f695fd0a8c00e679806e00086f268b80ba2998eea689a5ca6868c1a24d8c3e9668ede1b99a0e36b83ea68486960fb84d601499fe68a8cfe4028c563318bb9000c06a682856e68983de00041b300399e602e806a682a59a118400301a9a0a11880ba00399e6966800201b806a6828ac62b29a1224081b21ba9a0e0a8a5821349a2267f873e1c398ae37c8efa4ad98a90a8d9da00399e601b81b21ba9a0e0998b462d287da00080ba01a9a0a6848902299a5ca6868072966847a1a58aca2ac99820d2832e53895061ff8df23be82a25409a323ff8e669439a2213599fd06cc06a6829a1224080ba299a5ca686800e679a59a00099da2b28ab268b82da29e8c1a53f85920d24003676800e67980ba023806e01a9a0a0fb8a6a2998a722b18aca2ac9a1200086ea68b84020b685626868a7a306856696685920d29532880952e3989a221858626135805252981b24fe459311e80ba01b869601a9a0a00399e60fb92ba96084d26729a2267f8e620e0a8ea3784567676800e679806e00086ea68b84020b685626868a7a2d18a662cc8f169a09531158c00e679854329982a9100da2e3ba9a260f7cede341400367680020b6c32a68440030f7847a0b699da683826668488ee01b869610099fe1c3878a423909220c8f1a40086667668bae0008441100c3de0b680ba00399e62b28ab213484d6660834a10f9a2201d94350f7c06e00399e61bf8c4696280b90b6c37667640bb01a9a0a15a999d01bc00e6798a6629c8aca2ac806e02e8a6629c80820b7406f29c8a6e2d18b4a01b87da1a287d622382da667806a6829a1224099da1b1837e57042db01a9a0a00399e69079a26100800e679808e01a9a0a68489022998a72660809a0b699da0cb86c652e409b2b28ab20d3406f29b8a721a3806e0269a126679a0e00399e62b18aca1a6873e0f7998202084d2105409b00399e62b18aca023873e02684d6a0b406f01b999e01a9a0a00399e6907846315b9a25026c06a682800e679a41e0269a2510fca662b08ab20aa89e5100c4ea026cd86688406f29b8a721a39a0e00399e601b9982020841613499fe684870e1a6809a676837e56e406f29b8a721a39a0e01b83df035800e6798aca2ac9a120f799da0d2837e0cb94250f7ca6629c8aca2ac80bb025834e0b6406f1a69a1101ac06a660800e6798b4a2d18aca2ac806e8ef8c4667680ba107a706920801666786ea0df9a0e1f69a120d2832e507942e12684ca1f987a267f9a2250c9a16) (ReplayFast.packedGroup 6 0x2958a6619884f611889aa09a82cd26ac98a31d8e51118caf62db88123878a662f18be2253a31211846638109b6a2bd8b6e18e90ba98c92de2048e1e0e08a56299909a4ab86610e0e63242e8af66daa32e4b783826da90ba98ca81e8a28f5e8108a56032a32e2bd98822df8a3e61e987e5e7986e61d8e223a990d6347896e5b4482b2c790d90e0c63a99ca2da04583820c08506140a54a19843836da90ba98c92de0e0909a5fb4813916a2b5032c9aa8108a5628fa28a3d79b6a0328e7a458882a2048772388979e5ea8d1e2a348136da8b6e1a5882a4588e7a42ea6324b788125e79fdd20ad16239e89aa3739b6a42ea6322db86964b788128108a56a07863a45c916226a80ca39e8dce8108a5628fa28a3d78af66da87761d392be321882a99c98b54afce222a38d1e20aa67262e516333d89a920ace22544950a2bb8c869e990d5032c9aa33d80ca26a92e23739b6a42ea6322db86964b788128108a56a078af6458882a99c91721dd952120adb6a2bd8b6e81090baa07a6321a588124b792e2032916226a8dce29591721dc882a56351737f99e269c4a31a35251631a5863a093824a2bea2f645881a7790857672e40cb26a92e23739b6a42ea6322db86964b78812810a81e2bd8a660698afa45c80ca0938cf69c097b9032d1720329fe545cc7721d39779032c6968c6a73a032847e5ee41a74b89b6a42ea6322db86964b792bea0792028108a568a28f5e2bd8a6618e9172548a2da04592c20c08506140909a198a6222f58db606951732bc877665698c66518b7a38982ee321896e45c41a706984754b8d0baa07996d4b7cb6e2bda31e1a7894d39ed0ba26a882a58e49ab98c90ba65aa0422958a3e8a28f5ea07a6322db8af66da9972650995638890d643e89aa39e87761d397b6547a67263052db59592cf5cc83b255052cb4b19976349983d4b1cd2260d52af9888be236d84612bee45a4aba6ee2be52c38b6a2e20be82c222252bf2f3a78a25348132bda4429fa894d196c89624743432c38341169c3f60fe88921f2443f204843d100c402196428f0a385a650c47631d887794adc25e01e82591d8d1f21d98762522477b47c94c61de98614ace55a953825149de3a28ee8f09499c01600a817d47ddbfa6a8832e72051d32cd8b3e05851cb72285527ba519314e856a71e51539b8a3a614e9e1d451c93e2508a2a08a5123448914614e856e77f514778685567795123157857a649511f4479c8215b9cb9447c58215a9f6d413c67a41351130529adea098f1140cc14a40c5103055825943dc14aa1a50f39bca8023c450ef931855e15a9c3d431c02201182d28a4509f00fa5a1424d09e4249d81427df5e424c6c61a69d7d14fc53e14e856e15a9c713ffc03a3ff503301e817d40bca66a2f50233489f29402e2ea82c5003025a7c51afcb021af4f072dc8572853454b15283260ca9b39152dada0cc9d7114dc5361524a9f148a82a056839d1afcb7685d8f06431457f2dd8a9d156c55a75c9f1a1af9efd156c55a75e86a27c1455b1b586a675b454f14985222f0a911152c54a153857e156454f706854e7164fff007817d12fc4be7904fef006a4653f1cc468d24f5b02084153cfcb1a84d4f3b2efa27d118c46295ca3d93cdcc669548f35232c8ca850466f45483066de866e9eb4f370c1a2468298cbd3c9c2c60cf4f2332197a53c6d68259f912259d4e9f52391225214de39cc91f5376e28a0b74dc31f2a40a1f54423025a7462f18421366d38e55c83b65974d1b5a083b25244d179c5968131ed4920f293a130bd39e0ed9589308cc2230b944d308cc2230b9325308c3be3084c4f4e4946e0ef966130bcc2e0ef83b24d04c2f4dc83ca5514c230ed941d307c67e3704c1730584b212f9e15305df6a12a9e3d303c95e2a64c0b18e8bfd300cb0e8b34bff3e789312eec01618e84068e24baf3ad8f8a3c44ba791c833d0d0c2fe0d04a8f3c9a1ba366454b14d9e1a7bc854a7254a8b0b592661be4a6b14a8cea149836e2d64a0b9af9ba614949cb748849e74548677759ec615f9c4920ec83a21989ca218887a5b549cb62396c1258df1a7c78e5a7c4495b8b58e8d253e622464a0e9245c6ea9bb41e705581e5240ca2229748f32efa575239cada2cc823e2e548db0158c7922ccb7299a486f30c84e632d439b2b680c20e6484b30c84e632c480f8d68b95201ce0684147fb295a6d51fbc5e609447eb3b18eca838a4211abce1a1ab47e31b8a7461ac429f8a282d50a3c29e0a394fd118c01a8a1444b4cb83ca0ed94550c8c44a0c8880611846639b2a73d197c2fea13a239118c32211284623b3865e20a9849197c65e3b3844a2cea11a1d296a60ec94b5197c32220a844b1978f9e2cea1ca11294260c88ece1fe942d197c462570865e0c8444ba3d83221188ec63ad8ece19895be57095ce3e7a11a55387ea39288a61f887869bf9572112959221ba28a38495ca372a0111f8c46219895c23e783223ada81e1f895cd1fac66211895c2))) (q (ReplayFast.packedGroup 5 0x58d82ca20b99610b2c3d25c183ba6438faa0b295160ba83ce6598b7e2dc83824fea40288fa162654a142657993a3478a4225b8ade3888f6e4358aae1a7cb2220a43d30f4869e0b295161e0875e643a82262f469f0f399663db8e222dc83821a793f90e0c2ca54583ca58d42cb993990e0b283ce659a64e643838262f83ba5c1a1e23e8995e1d48f5e38a8b721a7c1ba6e8995264ea44643543cf87b95161a7990e0f396351a7e1ee545a11a5c183b258d43831a795160e083d341b995d0e0c3824fe8f722dc8af21e083c25c1a8d26e888ba608993a63b8c868a343830e083c65c143830e083d11a7c69e0e0d2fa4bf88126438b0e0c1a7fe2338836234982265983826588b7241b8b966578a3ea0d861a449993a322a8a25eb48132c3a2f640f807e991469f5c183bb0ee96350f4c3d654542cb0b293f90e0c81e58d42cb0f4963503ccb72a3240cb6da8af62db80f203286622be40cb6da90ba03c8cbea079202810a28a98c869e18d891a08f824e0928d060b280ca0fca0b20ce83825e797b11bbcf225f1453733d97b50cec33a15e858270c438332f8cc20e0857a14d9d220e29e3514dc4ca6be838a6b043839c084ca12d9b090cedcf215d9e69032db6a42ea632a0780ca03c869e18da28a810824e09282ca341823e24692025e483f682c88125d7a0421a7824a2dba63234197926da90ba18d82ca3878a660ce86ee2538bc214987c629a433b6da90ba03ca28a1a7891a810823e093824a98c8d06a07920218d82ca5e483f682c881229587ce0e087320ce8535204ccbe2048cc221984b612e848a6c74867272838a6be9e35204c866933a6110b2cd068108a562db9b6a299801a5e48a02148852a6c08b5a2f08be21f0894e38382ca1bd469f2db8af61a7a42a98c872d1a7e63234191223eda80d14dcd1a56344f7280926d118d122964a80d0cec0f242e97b26da8cbe0e0a0422959b6a5ea8d1e5e7947e5da875e7f840f32dba81e480a04229590ba2bd9b6a299863a9db84621988812262a0ea25382ba2ef8bc22f1869e141824603c833aa20a34698c8d0614985350cec63a13da53226a833a0d8a405262c66238191665db48136da8af62db846219890ba18ea04298ca6225db82461cbcd06a0346634268a91118c4626da8af618e90ba98c92de8108a56299866213d8812262872e24748131189b6a42ea6322db92de2bd863a2048e1e0e0830e0b344636da8af62db863a42ea6324b788123878382a07a042) (ReplayFast.packedGroup 0 0xf3c11a69c43bb30c8c463a5438328e82290bac89293f42cb))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,14317174956040),(2,62248169),(3,15828877396617),(4,7154040715702963204),(20,16455825729186),(25,14311925762056),(26,16452322942635),(27,160551),(29,5318474090658949160),(33,54860425),(38,55390856),(40,8883537139820723),(46,16317441463973),(49,6133578140294794),(50,55935633),(51,15832234676391),(56,15147322385033),(60,66429121),(62,52769415),(74,25954172462),(76,13766483845257),(77,12806297577109),(78,32931145381),(80,8601235780072044),(94,73869),(96,17074301029544),(104,6838846670840452),(105,16239844972600),(106,14321486209675),(108,4403831274281687125),(110,54345361),(113,3735817413582200452),(114,3735818307338051204),(116,13449243308358715),(121,7259960828305030),(122,14179607584911),(123,17074569464008),(124,7259959083209865),(137,14317310190089),(138,105667),(152,7330463521511048),(160,12252775786643),(163,7472301440264725),(167,34407002261),(168,25009409679),(169,16318114931866),(170,55675557),(178,108628),(181,28501422229),(182,25684432527),(184,8918857201852105),(186,25953132177),(194,41756302),(200,66975412),(206,16248978085992),(207,40183944),(208,21380802696),(210,917867026478157557998724),(212,33460399240),(214,8595173534886425),(215,2292234984105475128),(218,25146241683),(224,16382399448718),(225,13213634720287),(227,10066995192540174),(230,1163698193149234830712458),(233,13081710778015),(238,17144227410085),(243,8213794818171529),(247,28368791731),(248,7335878853892539431),(256,17342319854132),(261,24203315844),(262,30648914085),(263,30645766788),(264,6556686783433365),(265,30648912516),(269,10348541979414031),(270,10351222040580135),(271,33871659573),(272,10351222039006726),(273,10351222040579590),(274,6766277557256221),(275,6978554304994439),(276,4439931887864602281),(277,2004972976303206110340),(279,131283),(280,16242807233700),(281,12530342776454),(282,15829952975015),(283,15828877659782),(284,15829951401606),(285,15829952974470),(287,15966584522793),(292,15966584508457),(299,4258095325511708199),(303,4257175713551239177),(314,31320001161),(317,7755020648674987),(324,22994559117),(328,25010198154),(329,31455796395),(330,31452649098),(331,31455794826),(332,25682597543),(333,33866963496),(335,31721608332),(336,55413413),(338,11702210941977),(339,12806027564709),(342,8597241712372266),(344,66974421),(345,1021823418201088482419338),(348,17209454072986),(351,17418832677012),(355,4295741783590068783),(356,34426712805),(357,6777820216998013496),(359,941559976954068737546),(361,25953132195),(365,10634414063631889),(382,7332601490144943),(384,8951012270366371),(386,4294230028402379918),(405,49888915),(406,25953132703),(407,1792258112626897789572),(408,7755433907415717),(409,4546183591933524505),(410,10774259677816338),(411,3483476818178432153),(416,62773993),(417,16655125670067),(418,16654588274322),(419,16655125145234),(420,16655125669522),(423,1182883608654325521990),(427,1192272524470409933957173),(428,32795871285),(429,2179928567371789265456),(430,39131786),(431,17414663260825),(435,3807240723739467801),(436,20081805642249),(439,11978433962127),(440,32792193077),(443,4548367915143975464),(457,7614282086575795),(458,8315765930383413),(459,33869088908),(460,25549431974),(461,6795940444041697372),(466,34283291289),(472,4474338621886857785),(478,4474338621886853684),(479,4582213068229726239),(484,7335878509758284834),(485,16105368540839),(491,16180409634984),(498,25550480554),(499,34154060974),(503,17205419656858),(504,8601641914812469),(506,2365785760026263641762),(507,3176703176267339912),(510,16383071575697),(513,8072368540183188),(515,16384817995466),(524,199463),(526,6768205737049151),(528,16174089332370),(530,17073763345061),(531,33338511465),(539,16042560676517),(546,917802228369371332678788),(556,66428617),(558,49114783),(559,2143575159334322085929),(561,17556546614959),(562,34426714862),(566,969752721797568010761),(569,4439155487956083343),(572,121575),(575,33349817000),(576,16452058947727),(579,49897537),(581,16860340898436),(593,34022458032),(594,923636670851837070340),(596,12806297577125),(597,17626198806725),(598,2365677428312044556962),(599,30654171780),(600,4620286970984427562),(601,23794096772),(606,8177644760814215),(620,30645766805),(622,8671395412546198),(624,31327619716),(627,8736602387934743),(632,15970888681608),(635,33885112491),(639,8812271682287243),(640,54105771),(642,17557485093547),(644,13463399520575049),(645,34409627278),(647,4439965969909390998),(666,8812202962803883),(671,17419644021429),(672,2310249455769659924),(673,7789308166874244),(674,8599577370372740),(677,34013014681),(678,16796599290004),(679,12805221465750),(680,2310107476485237277),(681,14818745019035174),(682,57778329),(683,7588219999861902358),(696,6597710726926195755),(713,64828040),(715,7732475925962986522),(730,1155104911849877682713),(736,17626474054327),(740,34426171600),(745,3500750622851933322),(746,34426681015),(747,17557489047772),(748,17486885510315),(749,32932193957),(750,1783395803992955359365),(767,66945712),(768,41759368),(770,34276201105),(771,4403550145197713540),(773,8174890991505929),(775,8813030826407605),(776,11566118412328),(779,8878025998356511),(784,32935873165),(787,3284542381352840232),(791,1211263826925866708993186),(795,8424967100011662),(797,15903245291158),(798,4581578660640215069),(807,1159216066543118690894984),(815,33347178664),(816,8739490763428382),(818,23801450149),(819,17350247147173),(826,53304491),(833,129261),(835,30657317508),(837,4581579074035579944),(842,3429292609877130898),(843,15970888659592),(845,2365785724841891552930),(847,1206504511924151604829858),(848,8141842048179854),(853,16448965138058),(854,8883524630278161),(870,6344753092257832),(879,3970287446398940309),(880,3429327725530789010),(881,2199420146695682416687),(886,17616384369796),(887,16455287541928),(888,2310319750948612655),(895,4566279105339288226),(900,17350658468020),(909,17625667194584),(912,2198338929291841003020),(913,8989020060222626),(922,4403688127314592377),(923,49903267),(924,2198590285407066021390),(925,2180467588098120782405),(927,6903389177123722254),(931,34425137384),(935,1191994740330681581187092),(939,25953123982),(949,1187615010387600431993506),(961,17419635098266),(962,34426185964),(966,1201809201376509737057300),(969,28635902600),(970,4403685648710821900),(971,13449243308645438),(972,4293277228008235567),(973,8210557758951065),(974,17350658477780),(975,17625670315673),(982,24203315849),(1005,44898948),(1006,44911245),(1007,17414668774036),(1008,8283473964521114),(1009,32930613901),(1010,33885083301),(1011,204595),(1012,7298155903778819076),(1013,28506688165),(1014,64326293),(1017,148233),(1019,28501420683),(1022,8314870425770009),(1023,75405),(1024,22186107525),(1025,203541),(1026,3501490389229839492),(1027,215833),(1028,34291938991),(1030,219935),(1031,2364358781392341983249),(1032,4294123575326563882),(1033,201509),(1035,17419637986458),(1036,44898953),(1037,27835835019),(1041,17626190401701),(1043,17205419666067),(1044,17625670871253),(1045,3176313734648058376),(1047,213805),(1048,211759),(1049,3609435556244918330),(1050,16798201504936),(1051,129785),(1052,29039080084),(1053,66974398),(1056,211767),(1057,215863),(1058,17075375286452),(1060,12255728003632),(1061,204601),(1062,52529829),(1063,83597),(1064,34290893499),(1065,6838640511356036),(1066,4477021452532756),(1067,208751),(1068,34013014676),(1069,201541),(1071,208709),(1072,213885),(1073,28501690008),(1074,8949636802314815),(1075,219977),(1076,211791),(1077,28879257640521),(1079,4477021452529693),(1080,9024756608785124),(1081,7444104811786046486),(1082,7732335187937758230),(1083,17615851427968),(1084,9024614859103403),(1085,16106311734925),(1086,215929),(1087,17074301029576),(1088,7330467011696779),(1089,16312200422059),(1090,25809665553),(1091,8177645703238280),(1092,9024614859101837),(1094,13449243309403679),(1095,31721592888),(1096,31721608356),(1098,12806026776741),(1102,217969),(1103,6204139732230191),(1105,62496963),(1106,8599858836490885),(1107,16933632445590),(1108,17615853013120),(1109,11979107934351),(1110,8670227165942407),(1114,17143959761079),(1115,4548370188807260308),(1117,8775229330510472),(1118,13081309175465),(1119,4582918419585228352),(1120,26268053302831),(1122,27019522705),(1123,1182883750150548782136),(1124,17615039823921),(1129,25546276491),(1132,17350253193396),(1135,8811238468959898),(1136,2292234987869616190),(1138,6908254411065392),(1140,15209858668683),(1141,28096404105),(1143,34013021889),(1145,34426181787),(1146,8671255282409110),(1147,6768205724679711),(1148,6767791535354425),(1149,3175751063730926092),(1150,33470882441),(1151,3886305449745495649817),(1152,66684561),(1154,34142510222),(1155,16449637537418),(1162,30648126089),(1163,22280832846357),(1164,34022454965),(1166,17626459626667),(1172,19493323295),(1173,2292234983696790041),(1175,17557481424577),(1176,2254039801739206746124),(1177,72327),(1179,7755020111804075),(1180,28635902614),(1181,17626190400132),(1182,16796192172697),(1184,32140282077),(1185,8742593091709108),(1186,6133853018201734),(1187,8954181138575425),(1189,13423693340815),(1193,34154072750),(1194,66683006),(1196,3284824957994738316),(1197,14317311564933),(1198,14521590422153),(1201,8880641365833839),(1202,8954175513229423),(1203,4584534561286322205),(1206,8954169065012348),(1226,17415606728351),(1228,20438855693),(1247,8950045889560593),(1254,7048438648984080),(1260,33476150936),(1262,3609223766988591156),(1275,27701354577),(1276,4474617616507621904),(1277,9023998812868724),(1279,33323806733),(1310,7048439722725912),(1320,4294123298166959667),(1327,16042699105430),(1332,1718831175732067594806),(1334,3825467605035296825),(1375,13766475698716),(1435,4582425417591062586),(1451,31865277077),(1452,2328764795595381860894),(1455,4293628933753561105),(1471,17075369240229),(1480,2328764795595381598750),(1481,4546395797679268369),(1487,13150431041165),(1494,7049266503930420),(1508,31720032396),(1510,2346201177255962234911),(1524,201523),(1527,17626462249135),(1531,55937189),(1532,13213634458143),(1539,21381067406),(1552,4473986778153643060),(1553,4546044366290186777),(1559,4548368743013608000),(1588,15966585310217),(1593,66945726),(1608,17350658480852),(1615,8670227166728839),(1634,7085755747341444),(1693,4403903365861171325),(1714,3175539957498389006),(1715,211839),(1720,8313700577473049),(1726,4186036773160776233),(1728,33734350474),(1733,8174891275718697),(1737,31855302282),(1745,1921998196476869644842),(1750,21380014731),(1753,8741762806133396),(1756,4620459733508512921),(1758,13081847360166),(1766,8811239545853579),(1768,57774737),(1771,29712019103),(1772,25952075418),(1773,1921456566119264700936),(1869,8315216172996622),(1871,20418149916),(1878,16312198585515),(1879,32939018893),(1881,9019453372170293),(1891,12254117392437),(1893,13766481745545),(1908,2143575159334315774473),(1928,16655125669509),(1930,16379169266741),(1931,4294794287253102734),(1967,17623906058296),(1984,8316592448919611),(1987,3536811502715556885),(2009,66181863),(2027,9024343200060069),(2030,8390129547567212),(2034,7261191864614940),(2037,6977933679333511),(2059,16799270754357),(2064,109264),(2066,66160237),(2070,2273153327120027823253),(2071,20036262538),(2072,16654588274325),(2073,4476242225764061334),(2074,17209452206731),(2075,31453435535),(2076,13238136269205017),(2077,8176613566010009),(2078,25550470806),(2079,17075374771400),(2080,1792762621681473227908),(2081,17418838718651),(2082,17626474054331),(2083,27836125838),(2084,16383207117454),(2085,31998186126),(2086,16383070510219),(2087,7118946850904203),(2088,7755020110751403),(2090,13833189533832),(2091,33887214314),(2092,6838846670838916),(2093,8847113526539938),(2094,2125489689979423114394),(2095,17625667169945),(2096,16454879108267),(2097,17209452206724),(2098,33467740819),(2099,4205497314038876296),(2100,13081847360170),(2101,4494221511301360290),(2102,53310635),(2103,51728549),(2104,4602202692570930850),(2105,12393570708100),(2107,17626478013678),(2108,29175148198),(2110,16317849112744),(2111,62245035),(2112,34426189044),(2115,34289608370),(2116,28494080653),(2117,8989294401258658),(2118,66945695),(2119,17626207205563),(2120,6903987312525075478),(2121,21380013195),(2124,31320002725),(2125,17625670332599),(2126,2309813013807095421572),(2128,67238616),(2131,66433217),(2133,14868009003144),(2134,17626208774837),(2135,34291969214),(2136,34417513105),(2137,196473),(2138,19364385929),(2139,3500503712831706249),(2141,51734693),(2142,27017948305),(2143,8423450695245967),(2145,56729803),(2146,13238136261865001),(2147,34291942078),(2149,24606225041),(2150,34291942071),(2152,1182775522676794748948),(2154,10915477798539807),(2155,3897948306243662481),(2157,17626477228734),(2159,8668436842238614),(2160,17486886589134),(2162,67221657),(2163,26749511816),(2164,3501596493847543449),(2165,2364142396675182580260),(2166,32796664995),(2167,17626208524469),(2168,67238553),(2169,13238136266059289),(2170,1182384384219803202161796),(2171,66976409),(2172,40184968),(2173,17419508744885),(2174,25543128217),(2175,26268053304887),(2177,34021169307),(2178,8918925657080994),(2179,66425489),(2180,4402949244878872597),(2181,2292091427099270673),(2182,64828052),(2183,5588619561984085017),(2185,8883537141147816),(2188,25144671886),(2189,25144671889),(2191,65386689),(2192,67221705),(2193,33468265096),(2194,13149626260651),(2195,10351428197436934),(2196,13081846047391),(2197,17626478009534),(2198,16797136153236),(2199,4582425151189888142),(2200,26267918594622),(2201,6836922120737924),(2203,16237696440345),(2204,66450128),(2205,14321487261326),(2206,13764334262921),(2208,8883537141147848),(2210,131285),(2213,17419509793461),(2214,26268053304879),(2215,17626476151483),(2216,17626476934815),(2218,7050432593597062),(2219,57778377),(2220,19364911748),(2223,31325260429),(2224,4476744291606047),(2225,2328764795594038341652),(2226,62773988),(2228,52769425),(2229,4494115958587740834),(2230,14866129955985),(2231,17626477228782),(2232,22722979985),(2234,3500961729889246852),(2237,29039080072),(2238,16383207118025),(2239,17075374756039),(2240,521695736133447875720623723078),(2241,8706511870202504),(2243,4548370807282558100),(2245,66974452),(2247,8883537141141684),(2249,9019316733239309),(2250,40184980),(2252,31862131332),(2253,4602202692574348450),(2254,9024343478735529),(2258,30648912525),(2259,2365785584796439774370),(2260,2365785690005681306786),(2261,9024755793232559),(2264,8176613286291592),(2265,2310249386641485844),(2266,31452649101),(2267,8742591207139507),(2268,34426180325),(2269,2143558378454864438410),(2270,3500820990655270020),(2271,13449243307572271),(2272,33484276407),(2273,7047339142091398),(2274,3284824958128164998),(2275,6777926045398510136),(2276,4548365025704734745),(2277,4473914895443750964),(2279,17336668012057),(2280,31856872068),(2282,17626206951644),(2283,6556823548657215),(2284,2292091427099271215),(2285,10774465837557287),(2286,32930613892),(2287,64309909),(2288,8742591614003380),(2289,12112909062693),(2290,23666968716),(2291,25144671894),(2293,2310249382204698132),(2295,124653),(2296,14250881662618),(2297,67211921),(2298,15969948357265),(2299,13286388871822),(2300,8954167179932176),(2301,15969948344968),(2302,17479206497820),(2303,12528158519831),(2304,34417516177),(2305,13286388872337),(2309,15969947823752),(2310,25550470798),(2313,3176525657859961353),(2315,17074032593096),(2316,2198916836179791387780),(2318,29712021162),(2319,16796187963538),(2322,13080902530100),(2323,33870109236),(2324,16454885153966),(2327,14592727393421),(2328,31856873637),(2330,24205675145),(2331,6132957785691273),(2333,32126885035),(2334,32126886571),(2335,24203315853),(2336,32930615461),(2337,31853726340),(2338,16243342514238),(2339,99981),(2340,9023165033414760),(2341,28494080647),(2342,28494080651),(2343,7297072978272909),(2345,4474619270875348495),(2346,1154493683242808131282609),(2347,8601641915345572),(2348,14316511238224),(2349,15969947824776),(2350,15966583986280),(2351,32123737741),(2352,15966585571432),(2354,17416687291012),(2356,8174203805159465),(2357,32124524170),(2359,62248101),(2360,62215845),(2361,6768202503454263),(2362,25952075406),(2363,3897946999632505999),(2364,9024343484254936),(2366,4421952740031300779),(2368,15962819579933),(2371,3588920376148969138697),(2372,62740111),(2373,31856088719),(2374,31451860623),(2375,17625670865049),(2376,10351839440555529),(2378,8953906156134070),(2379,4758337232224129540),(2382,2346201817042747686455),(2383,16039740007049),(2384,2345768479916733255710),(2385,24203315861),(2388,15828877659785),(2389,2346201810574659575327),(2391,15829951401609),(2392,605581066835980888338454),(2394,25952084143),(2396,12390349482628),(2399,30645766793),(2400,61164169),(2401,16036111405223),(2402,30645766797),(2403,31316855437),(2404,25010198157),(2405,11980184308365),(2406,31853726349),(2407,31316855428),(2409,6556063871077508),(2411,31049995914),(2412,5922471102452356),(2413,31855302285),(2414,12805221470373),(2415,29031207047),(2417,31865277060),(2419,37821063),(2420,16312470165133),(2421,12956661827805232),(2422,55937172),(2423,3501491216687911589),(2424,31455794829),(2426,16930540702879),(2427,2328711811237892155540),(2428,31319214733),(2429,4403726887391158946),(2431,17626205108411),(2434,5990982245160968),(2435,8176613566001800),(2438,27835861128),(2440,64072388),(2441,4295746327951757392),(2444,66431681),(2446,25140472974),(2447,4548369845209876628),(2449,48050836),(2451,66421401),(2452,25953123993),(2453,8918855582829205),(2454,30648912533),(2455,24607800974),(2456,8949346196026908),(2457,27967176334),(2458,57777865),(2459,6556824489765010),(2462,3898583485611839620),(2463,7083486392946823),(2464,55390868),(2465,8317004495751216),(2466,10281883818543625),(2467,28360124552),(2469,33348244136),(2471,4403832713893959722),(2472,31320001173),(2473,3500820990654745732),(2474,605636534121103834003544),(2475,32140270766),(2476,11978433175173),(2478,16798335718036),(2480,25952083601),(2481,8883330574543013),(2483,66945723),(2484,4474830784305046031),(2486,17626478008540),(2487,16383071558791),(2492,31858449579),(2493,66184941),(2494,8668436842228871),(2496,4259572110838493225),(2498,615014228366796951662120980),(2499,17350658479828),(2502,25953918633),(2503,8809174861949587),(2504,29173310630),(2505,17557485631681),(2506,31858448010),(2507,9023439096567857),(2509,7614279934628007),(2512,121507),(2513,16655125145237),(2514,17488635873978),(2515,31856872085),(2517,17073757835401),(2518,64346795),(2519,32927468181),(2520,33347719848),(2521,1182883713795790499871),(2522,16860071664265),(2524,4475784486135107734),(2526,8953901983034518),(2527,8883328695494835),(2529,6202088480580111),(2531,14524418182294),(2532,4548370463685167252),(2533,17626477223095),(2535,4510861583625041034),(2538,29043274376),(2540,24333586565),(2541,24337789573),(2542,8878438315229745),(2543,8878989144768023),(2544,14786249448026686),(2548,6904026559683809368),(2549,10066998415078414),(2550,2346201392622937601567),(2552,66974428),(2553,14588969297037),(2555,27025814161),(2557,43514104329),(2558,17626476174523),(2559,13357122403993),(2560,33737497771),(2562,66976500),(2563,31721605260),(2564,28367202948),(2566,2198916658883004014218),(2567,66955969),(2569,33737496202),(2570,25010198159),(2574,23666706056),(2575,4584540754103259156),(2576,16386830994574),(2577,51191949),(2578,4115038294068507284),(2580,34291942047),(2583,11565311006345),(2584,67215513),(2585,8988945826008214),(2586,16106311734922),(2587,17625670343397),(2590,13288005790383),(2591,13288405290661),(2593,16930540709017),(2595,8527906587371157),(2596,31320007333),(2598,66421438),(2599,8812409121240235),(2600,27022144150),(2601,67236560),(2603,12806297307797),(2604,17486880005263),(2605,620162357056083571276622004),(2606,4421740465164996758),(2608,34290890399),(2609,65380545),(2611,7436158243466800),(2612,24607800977),(2615,4620675452405375663),(2616,8599858829150868),(2617,5857215542374697988),(2619,23794096777),(2620,54878861),(2621,66975481),(2622,8670225161075864),(2623,25010984591),(2624,4477021452515865),(2625,27832180383),(2626,16449771217039),(2630,898977687281820316017802)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27738,get4 s27738 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27738 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5b9963d5c7cf6e4aa550320593dd1fdc7f6540571b5839d3e55756db3e196d95c5c3ca54f5707993963d5bdd92e3d999295b6cf7a3db993154fd6da54e8f6654f56df5b7972947bcf763e09415432d0ca47b56e73e08f6658856df3d9972d5b6cf7a3db95415b4c5d619156c30ec94f95acc81659bc3c655750d343496f94e5c3b64e5563759b9911556c81658d52e74b592d32059225488d2d2205922126ec9ba55748075b98816556474f611874d0d6d5d60d694490b1cb0e2db82c620192e55a9cb620b2474f532874e537554f0ec96cd1ddd6f21dd96a94bbc3be553510b4d9910a5594a7729d964d21dd65257f88765594223593940e0ed9729087d2ee540420f083a7866b2420f088820e0879a8d5a5c87621c968d45fcbc290b4da7369917d5a0d66a5e6977d59eccf689b5677092864547bd1ee94e98b147bd1ee59e545b59d94590d6c2d60d64a77574835a511429b573964e510829a29d4b7b2dea561402c656402567b93996c159dd53e21d94ed59cc2920b2566f2059639597ce2688755df20595de4d9565b2c3a2f5592cd1e50f564720593620f1956158dd63655b532f4cb955d58dc3c64db5617205935d57ec81658f55ab28495a9577c3c655955cb28d8a322ada1853efd62a0379441033cad20334edb16e8eda83f406f01b87890aec2ba3ef55bb33795469bc559f00aa385564c88e227852555ac14a85a55473b08a6954dc3b25234c7330da86d17acc7217a8bb13b6cbbe2f08eda11b55332c9a51d456c0b6456405702a805554bd22a960952d31bccea1f38bb29448c6d3d3ce328b785da3d3552f3118e8d549c5be24955233198849546cc323a3551738c94d13d4d466822973e3d4551391b84fd3d4e08a3d4468792b8685542d1f210f876e540550711a84662ef801610754ff119846a00aa5ad534cf4a9fea80152ccacea104f53a098f513dfcce23168c3252c8d513dcd63a5908f6258f4f6b3dc8f7e3da96513dcd64e3dc965552ccd4608a83f617ca351414cc5a2ec4de73799051529cf6e56d549b8a28e15525cc5a31a8e99521c9c68aa54832f5a8b54fad3ea3d993e50ebe2660eb4edb00a852932ecc5a30c8cb936dcdb61ef8ed951dc08296c427b552818e4d140e709e8691015c0560394fc32ad8aba31fa34d0a8cb0a3a640c303081e1031c2a294680c60d98fc1031c5e60314ecf33485c69bc8a6a3b08ece4a98cfd519c5c692f54630aaa15a85d545730f92294d5ccf665048535699632066955d1dac71289343431da834120fdfca588462b18aa6625818852576462b57c962221a95dd187c61e20f885a581461f566884656d461b186959e18a9345186c61e1869355285cb06285538f4e38d1e34895a92c7c2fe2c754530e19441513c18e4d8819a4d1418f062818e56a54075598c86556538f56d8d26592537337282c94cbd60e0f1935d442c3be51043c30f095564cf83d650643c344293560f0931d4c6d36e34893454c5ccf658f531354783b25c3530b54683b25c252ff05a94014bed6de87f96cd3b6cce63b652f7469a7294bce8d20c58a9d4bbc38651552eb63698de37298e14b9e5da2bd8b6ea1252e30b3a5729c750db0ec90d94b7c91a6dc51eb3d68416025833d393ce4e47a52c30ed94014afccf654752af336a2f94a3c272917528333d9915435c81605a93dd434d6f25bb869e5b94da73488d1e602496f59b98d51a7ce223478da625b869d369ce222df8c86435896e8c04caf205991126ec8165ba4433388a37e859a1890bdc4320bd471f26e8cad0bdc2f61c74a132908c8628447531d494d10f8c3e241241af19581ad2c7cb1e8724a133478da644b90d26b38a11436d0da5c84763451a43110fc8ee1d8440310f840145cce4aa19514b1a891490d7cae60d749ab3e689a9232cf8e23244231b98421307ced23075167177823e85f516392a8685327e83a3274e6f39ba1e934fce3234f514b126a50d2dac75e2da459f04f859d449e3de3c250e30359dd1436ce565ac476b1da878251450bb66289e9080c2026b54d3785d97ed24fe6d25a681925c5434b8998349159c2fe6d685650e0c93e25083811fac7ea34d47df3e58e322c2a4f24a0434b0d988c21f7834940fc09e27844af12b9ead3c8e17645247f73dd8f5e54fa1e24a347671fd93d50d0d6b61d9945906bc1ae0bf9b5a06e822a85b804e0af834131dc5e213c40ef0c080ee0d340cf31d80cd39ecd1e5204e1f2e28b59386ccf665a4a7729d8ede375a2c5381cc3a27848d339288d297a43130c4a67d2becbd62be45933e58591373cd4608aa0e1346e1168b74b238cd81e92c7cb3e0e74afb2f88d512bccdf28c54adf2dc8b95098c1ae034425f098825d2a4c24ea184103040a7b12a3ca56a29492f3e7892d285ca4e2e8492f226892d272c8aa0768a1526ace328d5498b38c894f93c90e1233cb4e2d487d1228cb362d38f0d219c12a285482b3a38e2e386466fa1e888e19b481f228891d204ca4a88543d33eb8931) (ReplayFast.packedGroup 6 0x5d391453e6d1aa20591b5113c3ca00d83d6486438315e9e1d00dca164ec803628580260128bca0b48382109844e2f280260e08a1601282d200d8be6010852a05b8cfe14f922a812a26e47843832f98042009816e2f2906e33f968900dc026010822a01280360e081da22a8f9a906a5a53e6cbe62f28f9a41b8cfd3e6c026010816e2f2853e26ac62e3e6438326a8026010816e2f28382482853e4648f99482cbe62f28d010e0c0422f98bcaa1a838254c920a33f8fa624a553301080262f9a86a2f2a71a107520b009804205b96893e6c41e5a249ab38c8a1626aa8528668b0aa3e49ab01090a208a89aa1488f9a38c802605b8be62f28cfe14f968a19084e60a8519318b92092f6d1928c99ca1285e8464b9822a2f98bda2f28fae0f4906e3428a165a2952e21b95315a2cbe60109792a03838214a485f6079efa1559fa1216c61649f459f0e2859d215c8565a2980221797f5215c85a215a555216d6e221696d5597c37a73951ff092a86110ae70e92685290cdd1fe597a1e60a1842a32098d20cd582322b98e50d2c5160d248bf18488be365581f14e856e7d658176059e821559e05605c54615e9f5959ac81658c53974e59669201d85261a985a1a798610f1c3c6201578320887f220295f1438d0e27e09f8e3599f91438d0e23608d727e650e35e09f85365e62635e8d8e80d48bf35d8d9680c406743888be6ed8065604dabe70f84ba73f445b116a721602c55674657ff5ff9bd61609d295ffc57a15d9be95fedbf629e9c655f6dc1671784b671b4e7f1858d22143a29a21c8e7d5ebc5827e8573317086415b2c5527b956a3152855689b4dd73728dd657355db209880256f55371ba97ad07bcc3207b438317185c20e0528715d9cfd218d28621895d94dec3569f5442f54d83b210b52975f6963d165e3fa42aa3661d795ed09ecae61659731064dd8e1b086c61a69d55063c27a063819255851572dc80f2407e242297487f4de944121ec87e21e4b2345592962c8421b323994d082c2aa92d42034078202082821a6fc54f77ac9b3212c9de10d7d2560d7474753d87721d196c953dd6a21d696b54edc32a50e538b57695fe1d7959904dc6b204d86e138dcc9a38d482b20a8e994ddcdca470435b0d696513d8c0f696f487f53d937621f8f6121ed3d24e2887a4ed43af0eb8ad2260a0810ebe09a28e8b520eb57eb5fa849a12c9ece2129de15fadb326f084822129b0d10bc42e53757e721e888260f57d721e87465f557c31209b0d5d8de767fa84b26f054135d89445460c8a66394aa78fc97c2504442f54e94ae550875a10b918221f84322a991995f6d0aa59057cb0ed8f7a50057c75a784325b35733552955210c956d165cae63dc85965cc8e2657a843256c4e272b98c8a389459759585961d695ed5f0cf6650354f72208f61437cab69ea4e273888dca9f4a261324cf6e9d94b7b5238f665244b6b5f28c9243797c638982ee2da98fe63a8f6e2de97c206e98f5437d4f643794f15f2cae68f99ba23d78b3e53a82925f1a3d65f098fe90184325ff57c7626a90262557c30a4a3d61994c9311e8c91533cf6653357bf0ed96b95d8cf66512559b57f96020d796054a1c862565887257b4ee73b99bc9218d286218887e5815287566886a56d48ff23f9285559ca2e28c897e2ec544f3db93654e9d5863db958d4decf6e512497725d897e29742f355982f257950db0a48b6638890da86853633db9181165d65256d956e57ba1aa420915e8fe8c8a1654e734cf934e4d1936e4d8944e39c511b2f186893d8d3a622193791cdce223a98f6237287368e342f30bc888284891195ccc88622095955b7d6de3de8f6e5cc520b4a592095d6d75a5d88c8e61c50671c090661bf57af1b9909a2a650671b9a8e1324cc92419444f37ca1f61c08946139864101fc2be01f833d075c1d6113407f020807e1c057a7224891d5e8cace83b56f70af96f5451cbda2f98d4e451444f260844d04bc12e0cf579f0fea1d906bc2fe06b83a95e6c7fe4f6527349c833e04b802e99ba57e2f186928c3578b22a90094fcd89262590aa626539b4e693f1222c01600b888904bc3462c5812e007808299b57833579f895dfc3760de9c0d5dedabe73184ca73f576f0fe8bce0fb8bf238286f9528cd2221f94a27ef4dc3a468dc15dac81620b87fe638575f7318e6274456f710187015b6d6da5bd550b11e9509597c75e597547708ca2b13dac8163da461f205861d4bcc8ba4bc4a133db8a112a5c4d251d46bf2a586bd379ce2e379488b22282cd3cdcf369614d3f22b8d3d236c4a22364c1f307a2d63a5574f076822a8ba443321f84315d2c82e1ff98f92eedf0a0cc9b3d041c1062ee56972119695367ccf61858d9d5d0dd8a7df8a7a7e74f530528f515cfcbbe8f0573b0e29be95c1d70650e57373d994015cbca5aa1856c320596c25ba53eb3d99915112c8161124f3f8728b328f98b0a82f8f3e0c1a196a2e51ef47b93e9080c2026af57233a98eb258056e7)) (q (ReplayFast.packedGroup 6 0x1608d6673d485373c9d4e0de88512fad1fa11e811a2134a9380a9ec21279fd9285c58273a46032a4800d178c60215e858270b44c311e8a163cd976213084b612e9b85130e1d67934493124855e15e9f8d124de6a15b9e15123c47a5d688220f3c47a55f8c8e58a400f11e891e0f391ea040841e2f08c3e30c800e17884922fa90f6123849613087231559eed130c5567b8849e7a244977db87227e3448f130848e125856e7f744c315b9ec61309ead2facbea14f4493124824614f911e17c8bf2130848e7b18d6a7b24bf3201849e7a7858271048077e3858272447231279e9d178c0261c883ce11e91ea040841e30c800e1248c3e0fb891e24c8b0e8538f9e86b92a623a85e22e28246295853e1ec84f61889fbaa3381dd178c47a0f391ea040841e24c8f9e30c92a630f85e11c8c3ce11e91ea040841e30c800e1248c3e2f0891e22995924a9853e09185e318890e1003c3ce11e91ea040841e2ef85e2003965a54145e30f3847a47a8102107891e2ef889e11c847f2c380ed0f3c91e11e8722448a80e052a86a2f08bd20f38cb211f85e211a888e11843cf052847a2c680ee201847e0f389471ae833d201c5e211b4723341891e24c8efa1c88892227880604d844d201c91e1c8889e22489323bea3de92b472324c8f023be8ef2251891e2fc844e04086fa5e79d5a009891e11ea3ca84ea17a32f847e1c888052fcc9323be891e1a586b21b8a3dea234bef20b95d92fad102a1a4be73da96d91edc7b61b886961aca0622f991269bd4be71b886961aca0621ed8faa9bd47c31ec891d1edc69604d86b21b887b602297921f08bea36f8b722f94beb1a581362cda0862f9e02e20893151edc6961b886b209c87b60b34b7715e85827084a875e4a4d6a0347b71eda622009869600c86e21ac82720c08fee01347b7009869600c86e21ac82720c0804e04da0623b487b62dd8a860098aca2d6a13a05797912ddc6e21a586b281896ae2dda6f51edc02600c87b642983024b84b771a581361b886b28188b768f7a0852f7d6969f696f910fd1f210f97952f2cb1a3a545d368fa212677439390691be0e4a079033c24a09089e2837824a0909e3e67b9e3a2c180ce1748d7279140cf03389e9285d4f6285849a5f04a176e1848679349ab0099f6633f8bea3348d191b5c91a1b5494316f8d065e4493b780857671d46d71b58873151855270f46a71a99c3e1609e811a9c57a1a946d724686af71e857678146a715d9d091a8c5fe4af83b24c54603798857673b45ff33d970d169c3266ff432b0ca83326a4459f16786d61a89fc1167ddb676486a6767422b314859d077ccf6630418b7bb856a71b417305c979100cc03248840470fd83ee8f240332fc83ee01180222f383fa00c818a077a28a37686ad077c18a00c8bf20fb8bce0fe8fae38386b1062c18a00c83ee0fe81de24686b22fc8bce41b9499077c3f60fba742448418b0fd83fa1f280320628822484418b1fc80330fd83f200c818a91281de863822a18d860206f85fd08ad2a22fa83f62f7926a353850e21c9021077c18a9128bea0fd8bce0fe929e33f8cf67c0418b00c8bea0fd83ee2f3818a4a78cfe4489792246824a6058f7aa319299062c1de4a8889a06241df0778faa3c780322fa83f60fb83f22f7915218d863a49a8d4e496822a3489e861209edd077cf6e41b929900cc03249a85a6062c93a4a4403300c893a4a48896912403316291ae00f803249281de06289422fa83f60fb8bce4a78cfe33d9d35250d1ae49283be99391cd24ec7fe48148b364f834d222cbbe914485b00983f68de48479188416023853d201c46649992b10e8cec2a00402b18ea2e2045802a0e8a38a11d8bbe996450315d9df9113cb72993906e2c3a1ee8728b966e88f5e28f8a5620183d720595c500ac02600a88890e8c5029a884f10afc82e1ff8faa613422b79385467c7412f92b906a788841d012c0263c28c722dc8b0a3174043092979100dc0160bfa6529ed82be040812d009c02600d92e5009cbe62f28d0a923802624e97ee5a2403747780274b4804a4c1822a0e88bee00d8bca0128e0a0098be60f592024b58cfa46e80421898cf6a1189aa7e743d70e88bee00d8bca0128e0a2f992d633e8f9e33da0550e8c0363de9301010cbca0128be633e8bee00d8e0a009804233d852a7d58552741a05605d8f9e480422b00d93724c0416f3989f9d012d2260128f8648091b9012c3b649383d63e1844e00d822a0098be601280422f28b723eaa64e900a14e2118b9e27282d205b8abe28f927e2168d0247983a220d977e49192368ec921d211c22a00989420128bf6293914682343d708a8b724ca8f8622c8a1608a81ba3e680364919236486921648783d62118812471927e2c382fe076a65e9de4f874898a162dc925d285c8164b5444f2858f6e1138b72497930d285c0364c0444f00d93023e192d500dc03608a8a564808f96a29403700d8a1611391da20591c5464c99a6e4444f00d844e3e65147) (ReplayFast.packedGroup 6 0xa595ae22488024e242972d893750a2c58a00380ca0b2891e0f489323d78faa097819620d8616348828a19681ba0ba87ce7bd850e4e2942d0a2c91e20d89323ea8f5e0f480ca0b2800e0a2944659395ea2baa3fe4d8802a466428b34886162df80ca0b28a620038b623a98cf63cb919646791a2430913a3bba5d63678dca32095e6273944238a8aea43a896a265a3ea58a41971a588365129242595923e59495ee2ba8b6233d8596372a3fa1d782ee0a2829681c802a4578802405918642096063bb871a22588922ca8eaa19a956e56d838e41e82f60658fd1097c9323ea891e223825e5958802581425f247a6c203282ca24c8faa20d800e097942256c835e56b425f247888e9b080ca0b289323ea88361858d220ba825e44f95990bae6f2964a4767e68582726425f3488616247888e03282ca24c8faa20d800e0979ef6143942e580925657f425f9b0800e1f38a564ed891e20d89323ea888e03282ca097960242a95fd097c61603289323d7800e39f850e0619d6a8448259045df7291d9ee103bc2ee00ad08640390fa1d78335003c00e18e802a24780ee0978c0a045847d097e19600340ef993800e18e891e20da2e20a188ae03283d20b280ee4a5963903be64e00a87fe03b402b993825e0ba802600381160d482fa2c68f628918b2618ea83a8b8802a041a38a10290a601386e68ef8ed6307851e1f6425f009a6520038116026a2e20a1863aa0e831e2c3a2d20328c0a865893224782ea3d8a2da0b28f5e00a81068e282fa42986e6013825e28f8a562e284f61f68ea2121931658e8a825c1448720b996a650970e65c8c868b09829003e64e003447f30088e9003c00e560882e5ed44671c0a7929c390f6448416f7e3816e7db40ef20b98f1033daea770849a77a400f18080ce2c680ee0cf800e18da24611e84660d382fa2c981ae040a64e34141030ee810202281a20fcc5827909dda1269b090eec57a0ee9b821209b2d0eec4b21219ead040c0260fc81021269e422dd85560ee9de9040c026776858215581020ee9dc10fcc0266c2858215581026ba83bb0fda6a506bc3ba26c41a3040857a6ac84b272e41036a59c121269c21033c602003863611e80ce3d78102026a64e5968b0e5cba8629cd8d0632f824a93483ce0de848a35f9c35040d002040847a83780ce3d7860200386361078bc230fa4b6596950647f81a206b83f27f7858272d43f335f84a26e041af7aa8d7e7ab41a306884ca1268745068c7b60f3849e0de9a99040c00e11ea89230c810210740cf180800e18d847a06881023c980ce32f8f362c5a17a2b4847e96781ae11e83f212c849a70485829a59dd90fcc47a0fc8576160a6966c243f36a584826a641af11e8b760fc81ae6a9447f092a6790fcc47a2dd81ae708848671141af15da69679040cf003848e24681a2180863611e847e130866e1c584a212e9e3677283f206b80ce7088b76154a7023b69de9033c22e033a4a674847176bd854615d857a6ce9aa696da70119bc4c211f800e123891a068860211e9afa13284b61279ae60fc81ae19b9b0a3b69aea1549a9608b824a6b08d2e929466f180800e18d847a16085566a59aea964866e53f44c311f800e123891a18081a20cf8b26040863611e83ee837841e1b984c206ba4b630f873233083ce2c3a14e6398716132849e6c69b2e6c8870a07747171cc88521289b826dd9b6e1c581dd214dea67ab882e5f981dd11fc1a20408602003863611e847e934841e2f08c3e1d187b61269fde160855672da36a7c447b76ee85821559aae8da9b491d1dec61608556712a36a7a3447f003863611e874611f84651d1c602596473b1ce9e6a1519f451cec57a1559df9130c6e6a219505123c1a20408602003863611e84c21078bbe30f8c32123a03e7fa85565fa8cca7d4448f11e800e18d81a218084c283781021078c3292d884d068c00e1d1824a1ce860234b873a12381a11d1c73a068860200388521d1891a12386020cf800e18d847a9fba4b685e918a3f687b61139842341a44e322a7025ad97d66be485311ea0de951a1ce983848d1d1c47a60488721a985766c39e061288eda778473b11ea2d232f41a3180800e18d847a21481a21cea47e79d473b0ff857a924a5b680f41a3180800e18d847a47a81a2151857a1ce84b29c0a5b67c4473b6eea5b66d241a30098032003891a180833e02281a211e91ea2c9822e78f9e52749838a1d183068bd873a2c0928d214c47a47a833a2fc855215d9dfa6c19e3e3b6849a77546030038236046824218d847a180891a21494562fa8d0623c8fa69548bf615d84892fdc47a2fd849e7459c12773838a1548cc2770a6524bd4bf7708837a0f3448b12d848a7114beb5158be92fcc47a70c9cb615184825f68eda7124beb11e8d0623c8fa63c081829548a1670c9cb61209c49285c55215d9dfa67c95b9214c00e180891a08d811a093824218d847a2c391fa6398b969998cbe2cd8bea0ce922a4a98a322148a1611e8cbe))) (q (q (ReplayFast.packedGroup 6 0x214c35e0e7481f43888be3618d951facc7e04a47b71ed95f2200961d1edc81a1f996011dbcafe37e90661bf870232a95351d3e89e1834747223a0d10d6c8b60d588b69be40370d6803611f4723849804d1c6c00214e854667a4717090a1691bbc56e73c46af7419cf23969d091a8d4ee200953919bd46a32294c519ac5760e3856a67a8166a03a3ca24c8f023bc95ba5e9a89d199c666196c65a15a853a6a74667199856a154a425199d1f614e9c5e0cb9bf5197dc921549eed196daa21549b35194c5567b9461718587227e3461714e856e7d146030b28597165856a15b85fb7389d0629e9c09165d7421609261159cc22a02802913de3be311a57e0cf438f0fb8faa2dca14e88f80f2411892624c8ab22ad8aba2afa06613d88aa22485da1728c7e1598f0a3c48ebe0e3456741183ee30f841e097801a0078f0e0dc82a60e344f72dc8faa190802a90088ca9aba725130c73283c86e641c4497223a0d2a1f9b79123d4b620094c90d2cce204a40270098349122c02634f41cb00981c90ebc0260eb4487009865d071c026071447f009978911cc026402446f0098fc1119c0263464457009856510cc026256442f0098ba50f4c0261fa43cf009a7fd0e3c02637f435f009a2650d6c02687443570098e6d0d4c02693b43370098c9d0bdc02611542f3009a3750bbc02697742eb009a2d50a6c02693e429300990a50a2c02682c427b009a335097c026882425b009a0d5074c0263914197009a0b5061c02682e412b0098bf9013c026013411721c86ad00ac1d200a863606187ce045863a032800e065906e03c8b723ea824a093812a41b8cbe213837a73d412b32f812a0968d6e0de9aad096c37a6af412b255825a35b965e268812a3488d26652425b32f825a0de833272d425b32f947e1ff837a94094ea847a5fe8ef8bf103bc0ee1bb41970658116074802a061861220b997265a99422849955065c11606581d200a863606187ce18ea8c6092824e20b92ca65097b6037837a6ad41970038196547421b51e950e3239489074c1168f98faa074882e65c41d300380ca00a863618e8116061a3e66e88faa3eb891a3d781d220b82ca2ba829234187ce4b2821aa0f996a60a84326309bae1a8421b76ca1120de9d01074c00e20b951d061ca5603c81ba045800e061419720b8115061c82e4c4412b5d18c8a606411700a863a18d9642045812a0618a5606ea8c603c8cbe0f38f724c58d0680f891a802955e22195a5061c12a045964200a863a18d861200387ce065906e03c8faa32f83ce09381860748d223db8fbe6ef41d3348a045061d5ae5298185065c02a18d87ce04a8116590863a184800e4c58d06065a8c63eb824e5698d228149bc63d99412037962d065c7ce32f83ce3dca036348818756895aa56b412b00a863a5604117590802a18e80ca0b2800e8f99ba23ea8fae2d79316560943a58f963a1e18735041d572209958903bcc8a086402b03282ca00a80ee20b811624c8faa0f4800e04197ce633997a1d692ce19687fe2da410704589323ea83d2247800e065810652383b259f865a1ff9785045c91e24c8faa0038129041c91e24c8faa003810622a889204541072b9862224c8faa3d783d2003842e5f1865a06e81061f392c61e19f7103bc02a247883624c8faa3d783d203282ca00380ee0748186511958a59396562ba8c8a1e1918e5c88896224888e09e41d39c39922074825a311841e962801aa1a853d096c466a0341d3926a3bea1a9121061c00e03282ca0f489323ea891e20d802a03b8f5e07481860a1a49642a95861888cf609680961078bbe30f8c32125846e9b08471096c9323ea80ca0038a8a022872d061c6fe1948185074d44a56396521888dca1e19f75061c836061941e3899441061c83633d8296561880257f889622382f21d595e503bc2d6384835a29d8b623758cf6470958657394421db829900ac91e20d89323ea83d203282ca003802a0b58e1203b835a29d8b623758cf6470963903bcf5e208882e0af94ca621988a225888e1d390d900ac91e24c8faa003802a03b812b207888e20b811704187fe19941071ff94f103bc02a24c8faa0f4891e00380ee20b997a63395421d792da19681ba04a88aa63f92ca185850e04540ef03282ca00a8b66247883624c8faa3d783d2298800e20b81962b9810604a818603b88920ec969d03bcae655380ee0ec919a4be418704a8e222df883600394de52b945e22483569ef94f20748eb246691a22cb8aae40689f225a937a283952a29585f9041c0ca0b2800e24783d224c8f5e3ea802a20b81962b98e222df8836298858a1ffa37e041919a468901a09794de53c8896517a7be4de8aae061819a25a952a29581aa05f8259097c836388a37e46687fe2b982920ec80ee4fc88965b3419754e87fe0ec98fa225972900ac91e20d89323ea8f5e0f480ca0b2800e09781960a2802a511944233d829500ac12a20d8aea8ff82ea59395b257a889200a97229f042eb20d8cf6) (ReplayFast.packedGroup 6 0xafc2be2fb4d1b92686e21c093b933fca662db805d31ec3da137cf9e00a8faa3418c990f6ce560f6a3e600a863618e89269b38cbe1378d06285ccfe23244df137a59231e48a36f785466f546d71519c3110acd0633686d50f6c42a05e8d062dc88f23958926890a14e4558cfe43f8ab60f68a3aa1086d72288c3634043db2dc85d694586d63998a1670c85460f64cff341a2ca1768c36a0292a531ec73a399981510ac42a05e95265e44c1f31e93a510ace561908c9a05e84de1a984ee3078cfe10a8c028728b262ce848e9b3a47a3d2448f2a98f720ed96dd10acc1e190817a13784ee1a98d1a3078e5648ea6cea078526148842a9268bc22f8a02e45886f689b848d346ce56342d53e2a983ca3dc4c1f2dc8c1d33fcc9a05e86a639784de395a28a2498cfe850931634292be10a83322ab92fe6ae4d0b4c58c025f285fd33fc17a1a98ab23308b8636285e1330ccea49b805d326c17a5e44b776ac849a71348ff07f82166b4479b1e69cfa72d8e5e73f479b5d78e5a3ca478b1198582154a69d1b4cbda197c6d215a85521978e667b846d31b49c8214e9c5d1b4c3da399862314e9c9110ace1210a916d137c6a60ce8e66069cb7606944671199c5e1559cb9119c3da1559cf23999d090f6dc6e3999c79046dc5e1519c21028c87271e405f33aa8026e68521015cd06043811a084863a23b84de13984ee11e80568c7a44e01785760de9b0a0859349017c8ee6ac9c3672e9c4e74183329a2902a425878a1e687123979cd224686a5015c10e11e898e329a44e0159ab270d9cba713805e0cc80aa03a8fe23fa902642586d21e29d061c380a272b405715d837a7909b0a776833208580563f983d9046c10e1398ca2326811a084444f0f595c1084c3d6615411b04380323eb862e34186a65e4811a084843b5748f66575421320b987d046cfae9b3a476119410f0408f5a188810e10f811a084a53e0938fae19089422494213a318439046c622043843e0408f5a9d58cbe9d8a0422c1800a23f8ba29139792178a06e0f5811a3e7802a571882e5ff82124f0411b1939862617811a47c9ff110fd06e3308cbd043c6220408f5a043906e1138cc25d6813209380f210f9e3e15d9cb5330cb72330410f18881023d68d065e4833a043864e18f824e17185e232ccd72360884779e8576740410f0408f5a5e486220438fae47e89260ecc5be190410f0408f5a5e4862200c975a0ec811a043864211f8d9a322866f621882e57343b30ec866d188c1023d6a3caa038cde0f5800a92e86221cbc93219acfaa34146235d58c8a618906e34141032118102188872e34d8fca85da4829518601188c8462dc8622918a4828219129188c1020f58cfe188837a19a95c1188da967089c1a0cc862232c4cff15785766a89c8212c833232cd7569939469040c10241b88460f58cb233e85c216f9012906a89a19398625aa97f261a4cfb18f86429b3802932ccb7232c863e3ea90f132cc5bea2687e5040c102211843a2fc83b30ec8bee9b3802a19097324d285be90692ed0ecc82e0ec83ca5ae93c284680292fcd4ca20b942510ec3d610e410311383d6040843b10e95c1040c846003864216e8b0e0d383020be91ea300833e32c810236648472118bf247a979232ccd06113e64e113864d2fcc84632c97923418b7241b8bf25d68cc36e88b06853864d2fcccb25e48d0641b884623c81822fc8cfa33045031409c6d33ec3d60b5a6325d54cc3940957132ce46295196a25304bf35e48bf215d855277e4c9f337a86931cc416106801e4464c6b12d9dda1559dc1317cc5e15585467954c5f77b857a7c94c5b9968bc681843f39bc8461068c1a20ee83f1307c3a23c44847211a3c92fbcbee5744c0f97f9112a034c0b9829a952fecf968b743e30f88445012cfa20124bf72bf8c0d009c3f600947e31a587e1063c1f606341371a581352fac47a4e64bdf14991211dac49e1da47372d88735227c88e227434b0fd834924bc92e00a4ba702394752dfd0c600c43fb0fe8dba04a40c705580c51a7cf6e1a74b6b31a94812d9d79e97d489f22792dd24fc25e3c4419b24f940a4e0819a4eb4b5f000853a1559a4510ec81620b8822619407701d84392cbc0d20134b2b1b9a74d1acc6e21ac82d609ca43d2c5d76e00c4b0375c9f0e7c64aeb2ba9dea15e9f152bac5461559e4122dc8b68344aaf2ab8ee66f44aaf3b88eea6f34aa355596f20b28aa25aa4a835149419112c44a7e1477b934877a0ee84a21329dc91dec3ba9349af61279ae510fc43e1de4a63298856e15e9aed298db621579b09112c57a78443c311283c1283c2921f649f320595a5273d97e2d649976908b590d2cc5a0d2495791d9515215cdf21c047e75e089561ff87e6570443f1a5950a10f44a71299b5d131cbde21544bb30584c612e9e09131c4c630548c707488c50adc2b6013495b33b8129255d5be205984922fcc32a24a34a14f46531949f7a14e9f25194c56e19442630d7826201347b75da87b5)) (q (ReplayFast.packedGroup 6 0x72e40bf21da00902dc0ce039810618ba0de2138636246808295fa58204c812602d80b202f8bbe2f08bc63118a922748f9e3eb97ee29382ca9258d4a06c860e2b6852e1258e51041c62e951a47e92091ea0e3a0de3eb97ee04388220b2882629d40e718b80ce0e380e695183ba2088105039c16a18b838e83783ee213863624680e63e78fae5fb97b20ac8c2211f801a020808e0c587321bfa2529c3852e5a8a48a524847251b43170fb862e18d80e6308847e0238082006891a195a0de5fb82ca213838e05a8f9e3eb97b20ac86ea0c5841610486922f8852e5a8a48a524847321a9471104e232a4185de5cc8b025a88c1e39e94910acc3ee0a180961b984721cc8c4e3458f1a12b8e9e0ef8cf64e740e73eb862e5ec84f601f841e2f18bbe18d83ee213891a130859e837927a00d816a0e38f9e2c38e520ac86e60cfa682039915a19e804e05e8536145830372e85527c542b31bf84ae0a18cf630b8f1905ac62e05a82b247a416b05a84b618b838e2138f9e3eb97b21c1a0de1d7948e52497ee33d94da0a587121c29ea10acc16a12d870618b838e83783ee18d891a3d784f600d927a01f86fe41a82860ac8bbe2f18c320b28f9e3eb8b0e5ec8e523c6830230b8cf69c2430313d83ee1f2851601385360c0814222c416b12d870618b838e0fb884e18d891a31c813a1b9816a0cfa21a01fa57e9608bca2f197b2039867a8ca8302013851614d817a92287127b18e627b540e7039927105ac62e0fb8636246816a023841105ac4b61c1862e04e838e83786363eb97ee5ec94da1d79326523941e33d8dca05a9d0512dc62e0e3884e18d891a12d841718b8636275831647a8416106801e2f1868e22e8c210c5c84e246862e0fb863613086760c5841311c8c210c5c3ee18b86361048c2293a9bb20c585de5cc8b522d58e4e25649d70e383ee31c97761b98cf61678c4e51b8ffa11f459f4e4803627544b70fb87324e4977633d84b6167809611c89d759883b655d459f16786fe5d444b79d78c4613d922a6b8946d0eed1ea3d6946a59e97650afcaca2b08a722cb40cf18b8fae03388725ec40cf18d80ce05e85e1033c84e18d862e0338fae0ee877a17182be47583390eee75605e81a10afcc821de82be47581a50afc49e12d9dda3579ddd033c84e18b891a5e48aea3618c5e3ea8fae27582be033a8ee9d583ba8fb873a0e28c8a12784b65ca8cf677642bf3eb8aea18b82bd275cfae2ba884e18b863627582bf0af97b1275caea0338132275873a1278c690eedd3615e8d71033caea0ee8d82033849a1559dd9361cd86155857a77d4d877cf85467984d836ba85566c24d736029d3521ddbba7539fde081838a0cc9321213c91a19a8faa3e78fae21d85ce16e862e18d8a965e4a48a8379522213a41692d83aa308829a2858c8a4ff973a5c2484f2138a1535ac21a2854d3f73b85527cf4a9718d817921dc5ce16e862e18d8c9a8378a9647aa57e96097ee8fb8bbe05ea55e922849699182862858876322a83d21dd74a21d49b330f89b1285ca1671b85827d14a17155855273c492f7c485521519cb69669e3d21cc2be21c8faa3e78d0600a817a069487321c82c60af83da3d486d62ba48730af81a60b18e5634188f22dc86d600a887289090fd1b5cd06285a18d140c50215486d521cc92e0af887224addea15d9c5d21cc2be24b88720b18d069938d3e35b8c1e8b292a618b892934fc55272d4c1f1549cbd21cc8727c7492f3418b720b1a516337a75a282a11e00aa47a9caa14e4558ab6826492b3db8e563228c1d0b1c2c62ff817a00a892e24a88ae1188d062dc88ca900a6ad34bcc368b24bff3e783db00a81790afc2be0f6817a120cbfe00a43db0af82c7011a80e8f28d0623ca3de3378faa04a90ee3098c3639a42bf39583da3ea8f9e341802a346862e05e979216e85c634b8d3e35a8d7232287721e184820ce810e4cc82c60b2a22637282bd35cc82e5604d6b05e963e5ed92fe120dc361209c4d34fcd0633d8d5e35999720ce85e23478cbe2e2a66a6554d2f05e8d06211931633d92fe5ed9c521209c39346c3da3e7802a3ea891a0158d0605e97920fd89c22fb87ce2118c7b4b2882e4e34bef33a8a4e25c8c6e28a49c34c58cf650083b60f285fe0f392bd0afde7e15d9d050a6c5fe33da39e4af40570f682be395917e3e7802a19084ee3ea8d0605e979233aa06e14a801a1d095662e389c20a6a622414a09a2b48ac2437a7722a2a6ba1b880550a6e2828bf829a28e47432978bed0afc3da3e7802a1908faa341891a39582be05e97920ce8c8639893561368742944a06e33980c62db8b8a9c385e235ca04d031c15633a839203195111d0ce563ab97fe1d09cd20e2940620b97011d0c37a07f9359136d9be15d99f50afc3da3e7802a3ea8d060afa47a32642bf0f68f9e00a86423ea8d062468e5631e8ceaa3f852696485220e98be20ce8c8633fa70e34687e20afa4ae596830613687422b18ace0178a3a2e28bef4fb85e1) (ReplayFast.packedGroup 6 0x3eb81a6906805701593fe3869cd26fa88460e285b25a6406f01d97920fd81a602d864211e891a23ba5129358faa3e78fae1f385ea4148bee13f833a015959e27093fe0c79c367139cd26fa86c202b806d041c0765e4810602d8f9e31b410701d85e202d979233a891a0418a3205d8cf6049417702d80765e48cea246810628c88463ea8f9e31e410733a83f6a0a8156a06810681e80162b48a2a079416b269899e737413b268a7f6018a8e5039dbba1559b4902fd3aa52783be5a4406f1c4806e1da407719a816a13384e2139863a11e80e624680be5a8a3be025807615585822ee813a05e9c5d04ec8ee0cc9b526d29a9e6c486ca398a2b21c4878e6b1908e20c843501dc17604e80760cc9bc905ddfce0cc9b9501dc8ee04e833201d9b4e1669b2d04edeae7c59b827f7855272ea2b208a9d4101dc3321b29bba6cb8e621c48c5201d40bf05a84e218e80e624682ce0cf80be05d813a0ea8952063413b02f816a13882ce0cf863a039813905dc0be05a84e20b3833e18e80e605d813b04e818f2468faa4cc817a1f292be7c09c0a0dd942d05dc16a10180be13882ce0cf84ce139863a03983ee24686fe05e933205da43a821a25a4af82aa17e82c905dc17a02d891a05d86560a281c61a48afa0ee41773eb817502fc16a13882ce0cf84ce139863a03983ee246873202f84061d186721ba891a83c916a02d817a05d88d20a281c60f341774cc817a0c59cba3ea82b21a840bf05a84ce246a0f213882ce0cf84e618e80e602d841245a83aa02f803a00786560c38176109917292292a651683164cc818d104e17605a84ce24687320398c4636e8bb690e8faa97b40bf85d816a133891a83c873213882ce0cf84e618e847a03980b62a683aa34a868e2f1a34a109a48a9ac83164cc82ca6fa80be7419ab25fe9c4e08ac20608a43ab90ea08605e93324af9cba2fc86ca74142cf05a84ce138891a02583aa1cca0f21b982728bd82cd0eac0e624683aa1f286e631643ff2f1a6590eacf9e24680b605a84ce025a3be13884e618e83ee0ea86560a281c68ac83cf1f383bb2468faa3eb83ce4cc92be1a8818f0ac818d0eac91a03980b605aa8ae18e83aa8eb887a3ea88620ed85fe7c096e10eac91a039816a18e817a922435f1b9a74505ac0b6190810f3e78029039c0b6039863a33ea5b9039c0b619084e2144a4e2332850a0ff891a18480e61cca0f28bd810e05a835e89b93321619c0a41683763e79062508931e50685b6512435f02586e683943173ea8299043c8ba0e940e724680b619080e613884e6144a4e2332850a0ff86123d7810e344a5129358ce20068faa3e78fae31b87ce35392a628f8b8e2e28bee10986623ce8316368913241785860de88fe4d74317386935632183150acdcf23989d05063dfde6e09cba7ab9fce7fb8c8608585aa236410f05a891a02d8cca938851219080e61388f9e3eb82b20439b8272e818e7f342b37ad9b2e713818f0858879043c512063837a4ff810e2fb95a64d795e259096261c48811063dd0273485aa1c4887a56583b65a1416b24683ee3ea89c1039c3ee0e9865646983660398105043c1ea39c818e23f9be9041e07a469835d039c40637040b702d8a3e18d891a039810e04181273ea94022919955043c1da8f883aa2d4a275041cede03980b628f884e18b86362468f5e3e78fae8108cf60b28b160f3810605a97b24d09326a4093a1041c0e62468fae02d8a3e81082ca2d8a6660768cf63e7862e3d78a465ea882e0ee40e702d8a3e3d78faa3e78fae0398106049810e81082ca5a984125c482b25c2441381096a60b283b60eed63a59082b33228ae6372a6a9043c1063ea810d049ccf6043d70e0ef83b65c141073ea86360418cf650041070398fae3e78faa02d8a3e21386362468f5e05a940e4e18106043875a1dc93364f381264f041073eb8faa18d8f5e246884e02d8a3e3e7816a503941681093fa2b98c8a32493da21c8d0604184967f388824f3416b81093fa05a82b21cd882e4db416b05a82b320b936505ae0424fe8b623228ae6372875a1dc87869aa93c64ce93d2049c4c221c40e718b8fae5ec80b628fa0423e78faa19a887214d97b60b297ba05a8735033c5c290692f502dc66a18b80ce0fb838e039810602d84f600d807e1078c322a5812602d80ce03981062a5862e13d807e1078c320fb8036213891a130838e18d85c617082b20c585820ee849e3579c510eecd5e72f43171609cb67129cce73e9be61c48eea0e296cd0acc3160aca00a7f79ec6753837a1c4838a55442b30de83ba1279fce0ac9d410eedeb674b82b307f838a4cf412721382b20c58a1615481250c5dcf272e849e71342b318d8cf658f92c217f4133697849e68141277a4849e7c5410f1e1a39102dc62e033838e18d80b633d92be58f83ca50040b718d862e21380ce039810624680b605e810d02dc62e18da85e02d410f043837a049855208588fe5cc9b4d049d31e89b86e61cc934e1d584ad043cb76)))) (q (q (q (ReplayFast.packedGroup 6 0x2b18ab2111844216b847a04c9a7e06b8cba69b414336b870e91ea8fe69f99d231585ae02b84460f8903a33197d2149a3b616f87a269940d301d84721048ac62b2873e2cc80762d180d205084ae8ef870e3c5858212d98c1104c07613084e21048c4695f44c301da68e2b18aca1cf8b4a2d18b422cc80d205084ae1c394d616099920cb89cd12bc58266a414316099a5034c582666407701d808e0fb8b4a2d18a722b08aca1f684ae332814a2f0804e48a896603440771308002135a3be1558ac62aca5f23a58b462cc8f1613080022999a520509a821ea98fa2068ee24ba80766a144d7130800297c8a660148fd6135a68e1559a6a69799e26949a6e66389a20cb87aa53944d79da86fe91a44c302383ee332814a978a8fe2f0922a0af44af2d28b461f687d216fa369104ca660148fd612543bf67185826a041df9ee97264f94053150805101cd9c666999b601c9999021d5fa64540731c38e6263240530ef80721b986f22b08ab2021845e279945607785820ef80721bc86e6021845e014841211cc5863328001117cc322d944130ef807269786e66949a061c38ac62b2873e1bc8ac22ac89e63a5814269b84e204c9771077c3be01c86f22d18b323c5808601486e62b18aca66999aa66f85860008cca1cf999a1c381dd021c05201c808626c811f08c99be15b99a1021cac62ac83be01c86f20218e962b089e6014841200086e6102811e134841608c84c202e423315a8582691408701c80962998a722b28c32107a8a20b4405301c80960fb8ac22ac80521458b5e144814a14d823209182be27984d6963405301c8ac22ac89b201484e651589e5014cac22ac805202189e5014c07226c83be1b983ee2d28b462b08ac62b28ab2960a05a01484d6277a4e22e980021f6860614e9a366929a02a3399ce1ea85ae5f840730ef8b4a2d18ac22b18aca2ac807231186ea11c8566279a0aa1178fba97ca58a00087da2d79a3a68d84d632a80a21b387aa1cf94ee1d494e1117c47211799a21048582000a4e2691445f2d28aca159a0aa2ac8ac227789e62b184e6117864e23984ad161c55615499bd117c05611745670ef80721ba8472159945668d8c460fb8b4a2b08ac62b2a57e96084d2680873ea33a2ca6928c7e02e818600084121ea85a24ae86065f8456711c8072311922a6918b5e1608fba66844c38b28c7d11cc56a1308fba938856e66f4073159807211c8fba000853a693456711c85172b08ab297c89e6090817901cc4723ee898e14599de68f922e01c90be3fc8b5e05ea59a07d853611e811e08c998694b99cd14dcac22ac89de96089d9145c4723ee84c314e800111cca660b28ab22b084c22798c3214d84722ac8ac213089e630c851514dd9c6145c49683f855200044c3125945612785d2130856a67144c3174856a11c437f66f837e67844b73ba99c5125c49e06c849616099c5127ca660b2449706c858211cd99229e99ad0efca6611c84960ef849e020a3ba8e8860112bc39e11f449f2ac8ac22798c320ef849611c8a6e299a1321048caa0008e169388601125cac22aca46aa2489e511fca5a0f044732b08ab211c89e630ca34911ccac22ac84ea021c08627644371048001105cac62b2873e67199aa66899a666699b61c38e6218993c9104c55214e99a10f3c4e63a643bf025a811046c11a15489290eac54666542f70ea9dee15d82f5062c55206243bb228857674643ab15482f50e9c56a47241c707196c90e4d1ca14e9c650c7c62271b43170719c850bddc621519c250acd2fe58f427f668855e665421b1718bb107ac57678440a334180a219a8932945842a3378a0a03ca1422e1802a4558ab22ad8ece28e40bf1579c29028c1ea34188f20ac906e2dc866a890a1ca43f89321b5802a02f8872140910a4ff80a235b830e8b2806e30d862e159821a0f28be902fcd0619a81ea24c86d600a915623c906e2dca24243f8b9a2ad8ab28a2a1ca0aca3de9d08c3e0e3945604aa2ca09784ce18b82a6a10a1021b7a6b20548e161baa3be0bd831609f9cfe7159c7a74385a202f431709f831635b9cb6940832a21f431772f9c5272c832a1c394d509fc552152933109bc27e09b86fd0c3c93a154830d0acc72e0ac800a07a8d0230f85020158d06a14906e00a915621c93fe27280a201b8d6e24e830f1519c390accd062dc82b10b3c2164c642b31cb80562498cd2335842a341a8522e6802a3c191562ad839628e422b592944907ac17a1208d06a3c80f1079cf4694a41c715a853a71841a71329055063c1760a98d0105dcf023414057043817a19a8055049c82e5e640bf02f8c864eb910a0f294a9041c9de13b89d902dc10a13f406f4a9a2c9017de5615d9cd1015c07601b81065e481a602d891a3ea8f9e3eb8b8a0318d1a0158e1a07a8bee01740575ff8d1a015a09606640c733a83a64699b020e4405f0418b8a3eb80765e480b6190891a136805e049a06e339917e031412702d80760418b8a5e484da017806e2468faa) (ReplayFast.packedGroup 6 0x108cbe0038bc203da11a5ec82de3d28d529008a562cd8ba22ad8a2e08d82bd0b7c48218e80a25eca3e632f800e2ce8b9e09382bf09e829f4c28fbd084c212639427b2ab80ee039421300f8bc203d80a2326893222988ae028803e2f080f68a7a11a010817a084864230c8c461e2840a13889528e5829e5a8855a52a850e53b421301d88ae2f38bc22efa11a2c3874aa188b3a3d28d52459864228791d2102840e0be8dda10b41df753855674c417306b85562589f4e3979f5103de29e07797de149403f03d803e00883ee0fd8136028817104dc00e0328b7d03dc0f604d41fb0ca85a66a9413704d893107be49a8c341af0509ebe7fc8e5a7f74143050a056398a03d050ce66397a03904dc1fa2ac8ab62af8b062c38af605098e6028887204d81de5e4804222b88a606b8b9e05ea1122cda49e090a63e5a88afa5318e161ac41af0928a5e973a27a1908d3a11d871e13f413707797928a7a11a0108f4a2e08b3a3b18b9e382824a04da4ae8e5414307781ae05041df8a7a47a3d588ae53441af962863a05e414307e8af68a780420508f4a2e08ec6382832204b84e6133846d050c04207e8b0607b80a2084878a48a8b0e8a78142028a11a034918207788ae06b8b21050d22a010863a1078096050421348a81fa2c38b06028a29e010a3be06c96a218e8d6907ec0a28a7a11a010a28a2e68ba203491822ce88ae3d2a47a459a8f25e481de18e8a561068afa382812d077e47a028979248a80d222b9182846804219084e606ca3be1e281ae4ff827a0669be66fc8d7e6fa41b30cf96a24cc84661a841af5e480421e2a10ea2b833e050d6a21a840432c28e323e5804206b814206c90a2122906e19089560f3859226a8c9906ccf96a298e323e58b0a01081ae05082de19281de2fe82be164827a379a31634c8d3a09683fa0f381b228882120648fee81781fa0d686aa6bd9c220ba9e4d0d6dca66db9fb60bac21624493dd07ec69a1b09af278c9c1e74781fa24293dd0b7c1423e5a8f63d342bf3e581ae050864a38c8b0a2e8a33a29741df38c8ec63b282ea3a641b313b8e99050c1ae8c580423e58e322c2835a9f88b3a86d8bfa0508dea37d827a0778e9a3df81b1077e80e448814a483a05e1bd41432c28e323e581420f7a7e22db835a0af8b3a2fe8b6a86d8b320b781ae077853e17ca0c20e683be08395010f7c4ea3a643bf0d682be9f88b3a2fe8b6e3e581de14fa1b617c81ae05082de8c5861a0efa2a24cb439b17c8a2605583990efc44e14f8cce3558fee42441df9f881ae050a3160d682be2db8cce2ce8b3e14487da0b7976a100960d050c35a0afa7e22ce8bfa2db8b0a3e58b6a86d82de06ba316a039122050814a757a16a817a5ce48385f22f7a0c28a88baa98684760778c2a13c8ddd077db1613e83de07783be5d943df0f7939655e43df0f58f8275943bf75986b635f9d861b69e150dfc97631f435b9f88b3a1f78bf909fc27e15a857667a42df3e58e322c2906e2538f9642880422c2848a25581ae06cc17a14f41af06c8562120906e06ba8c21ed41af2c28f9641b898a06c82de06b91229f88b3a86d85f22fe41af3e582de8c5804231183d20d685f206b435b8c58c463e582de2c2906e26281b2010853e0d68dea37381ad0d6cfc68c542df0b78f962a342df41d8b0a3e5906e26281b28c5804238c82de3cfa1ca2358b3e9fe8afa2228e9a525834a4488cce06142df5b0971906ccf962c281b241b89890afcb722eb41b33e5a8a63e58e322c2824a2968a569f88b3a2fe8f4e2be888a3a694960d2886e5e441afa3d8bf9050cce23349121010c0320fd83ee3e58b0a2bc80422629121010c0322bc83f60fb8f962c281422e8898a010414300c8af22c28f960fd83ee008803e262817104cc8024d440f73e48eb62dc80a23c440d3249805624740af02b8f1e034906e47b40d302b8f763db93e102bd7360288f5e02ba2965138b7297f8f6e1ff93d502bcf5e02b934a2dca5fe1fc935102bcf5e3db906e4ef8b7297f8765026c0f60134077127807602680ae30f80522d08ac20928ba68b29e2d02bcb322ac8b95026cb32026807630f8a660148fd62ac8b9a83f8d060008efa15499ae04c9991026c07602594562998a7202682d101dca6629c807602b807629980523f581421ba849603483ee02385560008cca05281ae48a82be08b851106bc14a332808e0fb8bc281b87160af414303480762d18a6e29c8ac62b283de1a28142023835a8d28bc2155a36a000414329980523f58b321258b4601d8cce3c48c4629b8fa2385413329e99c5034c07629980523f58a6e69780d206c8c4633386ea3858fc66788b462cc8f121b18fa60df844d034ca6629c80af02586e60b740770349a5269780762b18aca1618002332873e681870e02b837e57840af3329a0604c9a5e1c383ea29980523f59a6a24da3be0ef8c1a36b81421e7a3b641f8fce410879202b8cc681b99d104cca6e3158c5269f9a6e30c834902bda0602b8052)) (q (ReplayFast.packedGroup 6 0x868d6e35f884505bc00e0f640f715d80f5049c7ce0c38da6205938d047cd3e160855671a410f2f18bd632d40b301c9b8e7ff89a2801407301c9b8a269a00101cc99e464402f0c78126043956a015891e0288056a03812600ba57e2f08bbe0e3a582043831ea1a815e0559d9601480722f0a86a056815e330926e2d688ae9d24073015800e2e2a08e112402f043831e0b18512015891e0c7807217c889222a81260b1a582028911e0c5880600b835e049a58202880563eb8faa05b822100bc05604982c696080a2247831e01c85f2224a0da22b88aa8ef811e3eb8faa36d881e2e28b5a0568372a1a802e09d84668ca948501cc1260b184d29608056247831e02880728ef823222680b292f811e31b8056247831e1ef87ba33a8e1d02cc31e015891e04982c696084d201c80828eea3be08c87ba22586ea33a80a20f881ee05580b291b81f2013823a0a08ad228a41ef04982c696080a207b84c20c5c56e10541ef015891e04982c696084d201c80828eea3be08c888e0c786ea02884b644781ee0c59c7e7109bfa1c3837656543171609e9e7d8837a1c3959508cc31e33a80a2015a592148a476a0aa802047815a07b83161059c962d6835e0de8231105c56a7408d7673c431715b805607b85820159bfa0d783762d682333bf95b107bc1ee3cc858239041ef1638dc501cc31e04982c61348082960805624780a212d8072148a476a0a854e05681ee603881e0038cfe2e288ea0c58cc20c1a78d07bc31e1498be22f0a802148805624780a208c84163eb800e33f88ea0c581ed105cf169328a7e11d42330c78522056a80291d80560288cea2a78aca387881d01cc056247889a0c787b202881260b184b6134a58201c8c6e0158fae0438b8a33082321054073015891e223831e1ec80a204982c612d911e134a5822078fae3ea8b8a330823269d807111de49a180416f398816e3579fa50b1c0560c780a2a038126052810e85a412704382c60288056049a80e12a850624784f2224888e319a5ce11d44ab0b180a20158126a03831e9648c7624744673eaa5da9c342db233a0d90b1cfae0c780a20158126a038a6224790f69d8849211982c65ec413304c84aa12f41337db84b27864127043831e1448056049820e3ea935e20b9401049c31e0498cea015891e028815694482da225a81a0478b8a33041273ea8056247831e17b84de0838892162812604c936913fc56a6ac44eb15b85826a844df144831d135cbc296244c30c784b7043851112bc56e1559d690ffc53a6d3431704383150fcdd7614e9d890d7c82e20095f504cc82e4d1889204c431f01580a22ff853d062c18a0c743170fc8056247888e0c586e60ff835d0c5c2ca0fc82aa3eb96fe028805605e8595071c1c60c544a31a4803a9ca43f301583f2128a3caa038cde3bea0ad128c056128891e97484dd128c0562478056448814a0fc8dba1ec85320b6920e964860a3ff86910fcc0a201591221f08056448a80e0fca5e22f8a56a1a1449f020a3a1032cc0603244972b08a6e1fa448b6dfa3c66bd448316e87ed0b0e542599400f3e7800d0adc2c20ad44730d8804d016c05a0189c0111bc56a15b9d0911ac9ba2aa8b962e783c22c28f5e0e19635009c366230904e00987d5119c1a612e44633638d7a1579e79112cd4a20740cb2688c520328c95074cc363be83d2074a8dd111cb1a38d44131108816104444341b840d104d3ea646440f5c78cae5c7840e3dd9651103d71e5864403a3c8b9d0fad08a3858d028ea43e30fb83f644843df9e78b590efdcd67338d5e73443a74a088164c5439b112856e1579e6107ac1ea723439333481d1072c1ca9b7804d0d6c36a3d8a7b60d5432b3e3a6d90c8c3a60e44303020903d0bad0d658342df30c841e025a1550afcf120a8cec2a09429f360857a1519b4d09edab215e9a95084c57a70e41e738e82a106cc2fe0e785d687e41af0d881c20e7419b0fd851a23141732619fd504ddff61609cc5040caea96280ed017c05e160857a70940f779d9de21289b0d03bc302160855671740cb44590b69fd403f04884fd003c0a2608800e05e804200f8e3e032a6ce03ba81e03d40ef2dca725032e6ce60880ca003803e2b3a11a0108462326a0daa0a8f5291e8a3a5ff887206640cb9b39822a02803e2ae800e05e8e4a38f8ace84680428a289320348b9a2e882aa0798b3619084e613889e62c98a5e28ea6b2a3f86de0b481b1003c03e2ae8e4a38fa11a010a3e6120800e032863a18da6ce8508ba232f80a2a3c824e03b80f6040a5ba09e829e5ec410392b87e204040f79c38e0a1498c465e440ef120803e2ae8ba2a3c8b9a2cd8e4a38f804203481e63d080a28f9863a32fa6ce04d863621ca5ba33b878a31181d100fc04200f8bc203d82128f9848218e8cbe02882be21c8c460e3817206b8cf603b42bf00f8bbe084848218d863a460846a028a3e60108cbe2f080f60af8c465e482421de97b10afe80a00f8bbe084848218d863a028a3e6) (ReplayFast.packedGroup 6 0xa0a835e5ff80af0ac80ae0819ab1061c8962a78526a0a8ad2a10417300d817aa03894203440ef2f087ad032d73e05c82b5018c3829cb40570e09fa100dc0a20038032032817a00b80620e3853e043818600d952e03480ee015a3be13d96a24cc86424af85ca2dd8b7900dc0ca05e802e0438062003838e12380ca05e802e043853e0038032018838e0fb81e68fc86423dc80365c541e706180ca05e802e043853e0038032018838e0fb86422a980360d78d59061c0ca05e853e01880d2224864103cc58223f40cb01880d20ec8281018c17a0a0802e8a282aa00384ce13884e6104847a02880f2061850a01881e60328d6e35f8e667fb41e71069cf280d9bba0de82cd061c0ee0438a1639980c903cc0a20a0800e139841200b80f231b841503cc28213980d2003802e8a2841202880f20aa84e201da8b209a8186142a47a2ec8896525848e0184187034828200b83ee104807600c80f2003a8b209a8b9a2cf80a210284e604382327eb83ce52581e61ba8ad6061839d09ac0a200b8b0a2e18cc208c810d03cc03210280d213384e6003841200b83ee2dca14e03ca2422ae8abe028826a3c291e697f837e2ed8902116839f0e788e9108c46e728441b358858273d40cb35f8d6e6f1a0220329ed1105c10e0478d92285441318b82810ffc4120ff9b61104c55615b9b350fcc4ae0fc43fb13a9b61015dfae3a3845e10880550fac4d697843db0f6855614e9f6d0e0c56e0e043df05287150f6dee215b9f150f1df3a1519e5d0eec8a215483b90eac36623087d50d0c3427cd8546796434315e855677c42c35a0877e0b041030f08102588961a584869e582433300085520ea42770e183421dd821d088ceb63e3827623241c318784c5050d89e62a98a628498b104ee0422aaa7e504dc30a1758655040c8160f095de5918b0e2aa8a3e556869e0f1935903ad43650f8a1251240ab0d988c288ca9068f381c22b283dd018c13a0188cca040406304d80625de85820889bcd018c3320f685826f3a02680f9eda050806226880aa920a75e03a86ea76e8fde4529fc504ec47a13984ce02881360cc83da1609bce809a03e7b680aa04e43db7399d0a73f9abe7158c12268806202a89490ccc3da16083326af43db6f381420cba3be76e43737d4855273f436b01d8c3e56e89ed026c36a026432b2dc83290c7c02e3ec431b205978d0c5cc2a0fe42df42682aa06c914d0b5e5820b1d0324484297024817d09dcb728408d2e0ca41eb07a855e15a9c2d04bc7b2210852501fc4da15e858266540430fd8a2a1d88982216401701080163c281f20e9812e7d640175e4853e139864e2c2863e30c841e22fa58201588b688d8276007801601d807e6e8831a52f886d09dcb8a90e85d6095410f04b81037d6858271e40570a5827684c86fe30c805604391628e08c3209d841e0068296015886e2f4852e84c86fe04391623188b0a040412f1548556742410330c810201da5821c982de92296a223e94f9015c29609da13230c83ee2c4805601287b5015c05684d8e9238b812d0a5c27684c876e837860109dccaa139827630c8afe2fd876e3c842773f5860108ec4ba12241436f3a02680f9eda05080c9088c4ca80f41f310496e506ccaba8c1419315e9e65001dbba0018d666ef40af02b941500cc00e00a81f200ba28a00c8b0a41ba23e028817a2cf81b2a0386a65e4819208880d220a85be414a24a3589e29088c00e00a803241ba23e2cf81b2064817a0289792a03802e8a281f2034a02e08885be46c8fee14a42231b8a77e1ca419305e80a206441b300c80a241b8b0a00ba28a07ca65a09d88be20a419300ba80e1a9979208e843a0f283b620b82225aea6520bf81b22a7403300c80a200b82c63c2403300ba28a0b28032003802a19b819220b93c21ff984e03488965ef419357495d633d829620d80d100cc8262088032064a64e21c964d064c03200ba28a07c82d61aca36e064403320887f200ba28a07c800e00ca65a109841a8d2801a00780820a082ca09d95f610b80d218b888e0c5854a15481f90c5c87e50a94225108de251242c700ba28a07c80323848e162f582690a0c02e24c427707c841a0a0827607c841a109801a9b191b23848db2a1a8b0a0f389210afcb720af428300381f21068426006a34a85d82ca00a82c6a24862e9359b264fd9fae0a042c72488c9e16542772dc81f200c80a23c2826a0fa8b0a38d426b2dc893d07cc02e07c8d3609d8096376893209aa46a87c82d509dc00e09d81f23118c3e30ca17634d8bbe00a82ca05e82c50a0c2ca3c2831637482810c5c17a0b2a44e19b8dca0ac86ad0b1cf0a0b1987a1e682b220b95c50b1c5963c28282374878a08693f50a0c822209964d09dc1f2311951907cc0a200b81f108ec0ae4f1422353394c907cc22207c8bc2003802a05ea80e5e4a06e08e8ca219085be034423b8dc8233003802a2a98f7212383ca2c7953d088c00e00a817a1a941f32ef816e1a9833a07bd792a03800e))) (q (q (ReplayFast.packedGroup 6 0x91e85c6056815e3b08c6e15c812d0a1c32209a803a0b080432dc828500ec16e2908a3e006803a05780420cdd66a0f0432309a8a3e2dc8f1682183a291e863289c8cbe0b042870a88f123a18cbe45f82850c7e4d203441072ac8ac2041431b340800a38142df25ca0928b2868230e84c10b1c5c2171a09108ec9720f5823a13884e60b78abe443426b28f8269024ca4602488160f042c332c833908cc42a08c42b3201856a1bb42970fe84ea13f423b0f584e213989e107cc9060d741c309384e20f541a77369aaa73a89e2137419b20d81c2116917a0b0419715a8576783413356e81c20c681c504ac12a06582b1035c32259c844d024ca4658c408b14180d208e81a630584a66c14057a0380560b18a61018cc8607b4057448a80e0528296015a80e98880620228701018c0d6448a80e0528945015d122a03814a01586ba9764057a03817a03583ea018809207ca61a448a80e0528a5a05f83a6015917604c80d1015c39a0248c2a1239122a03814a9c3852a066a1c21188055066c19a17d92b507cc446278406305b89a212480921239122a03814a1ae80621f186f5018d12230a80928a08dea3a08e860d28f4a07c83a60189fa1024c0d6a03831e05b80920fa89a2124842637b8df245f833632f4427448a80e0528425111e80e2968179109c6ba1c0431fa03a20e05e405712f831e01543eb9a1856e9a1855e79643e739da0150e3c38e269899a6bf857a6e7438f0c1857a3599e6d0c1dbba267a0190bec9a62669b9e1559b41064c19280c410b23d838a0be40f703d9811026c10a02642cf30fa2c90b2e8f236142af1398cbe2128a5a2c1a0cd0a1c63214a40df4e3881611140db03680de0e08632034426b2dca2ad02cc6260e04093024909a02c426710982ce071425330e8d0107dcf5e2e28d069388ef23e38fa209a41770948175067c4821798177083838105acc2683f413f27c830502ccfb644840a70e184a9016cfb605f8176341871a3bca069004c30a1c840070f5a0de004824a090a59a278816e001805a267a01a1559f325198d66807405b83783d6004824209289e205b822e966a02a75285567cea5960fa85be88d80b20e288f60e740070f58012090824a96680e69659466001401383783d60049c6e332805a6ab922a515824e91a8c4673c9cfa3ba9cfa7129cde0299c061b99caa72d870e24180860e3a7222b740a70a1837629e963e15f82c9016c01271b8cca13e9c49004c0123fd83d6837816a6f9850a28594566ab80a604f81f60f4858a034819e0e29cce172849a71240130f5a0de05a9be61428a165159aae02989b20169c06918869604f83e6737893640180120999caa1ba9cfa24b8a7a0cba5020ab416b08f823673a89e26ab816a05b449b1269cb513edcb612680d113dc2161549b4913cd06e3bc8f5e2dc826b07b9ba205b8c860e188f243f850292e84aa4bc8cde81b84f288d826a2b28a6913cccde149a89e44180ce1169a61137c9a205b44db8f2827e56e43835858381135cfa207b44cb321816d131e2ca4ab80090dfc37e20595610e4c32aa028c363e3a15e0e4a255061d43a2058185130cb06276414344882425e4400f0038141040c00e04041c300381c109dc00e09d44bf0038be5110c00e1104017003801507cc00e07c4127003812511ac00e11a43a700383a5021c00e02142eb00382e9103c00e103447f003847d113c00e11344bb0038aa112dc00e2a044b3003937d12bc00e1f944ab00389b9123c00e1ed448b003967511dc00e5b44467003883d117c00e1fd421f003821d116c00e43242c300382c1112c00e43444470038da510ec00e18a442f003896d0a3c00e0a344270038839106c00e4aa4417003a9090e1c00e0e14413003a53d0f5c00e19343d3003863d0f3c00e19143c300399090ecc00e615439f00396e90e3c00e628438300393dd0dfc00e5bb435f00394310c8c00e52e431b00388e10c1c00e60142ff00395550bec00e5a342cf00388d50afc00e23742b76c584fa03442b319f8a0d0a6c65a2688321022c08a2a242831b481ed09ac00e897425b00390ca237865108ccb362d38f11086e80a0ca8f8e30d83d107bc00e58d41e720283d5061c00e53e4173003960d05bc16e05c404b37c804905cc00e640416f205962504bcf8e2e440d3003831a56040af01e8082a0340a3a03a5e2448403700383c100cc3060be868900bd99215d99d500ac37a0dd999229a400f00b800e00a402f00b80a200d80329938b723c4a5fe3af80ae0e882be30391121e5858a18b85c2a1781a22198c2102bc0a200d816e5e44033028803632680a200d817aa0380ae034894200c88960bf8a9d00cc03605e80a2a0380ae03489422c386a60fd800e00c8642123a7b63d8a0ca111889e04b804e23a86fa147825902bc036028817a1a9a80e003803205c80d28a286423428b0a38d81ee086833a13b8caa1d081860a681e61ec86f6925928a5ff80ae3d9882e59040af05e80ad079c17a0038036) (ReplayFast.packedGroup 6 0x18c80d217085be0fd843e41b821a07b840e322838600184aa160a8d288d828a802843a025a50100bc02a16e803a00b85e2017863209381a2034405f00e802e178802a17085be0fd83820f5906e07b97fe07f820609e84120ce84ca010c112048828a11f402f05e814a1c5802a16e803a18c824a034843e019402b00c801600e83ce00a824a96d802e06488ca037402f3ee802b2dc80420da8b720e880420178cea6c9815a15c801a9bc8cde94583ce00c801629a902e2b2a63a00b834e926802a215881607b92520df954a34999c215d99f900ac3a22dca49a21581ee00a82fe0e18063088840d00be812079a68e00b828e035405f33a9b26056857203883cd010c3d20f3803a010824e13885e1010cb720e88f1600e80320f3805e8ef83d213980428b88b720e88f123d78cc20318062160a26e0de906e12d40630ef81fa23d906e087405f01085e208f8cc25ff80c6017810a0e288f616c82fe211837a084404301d807d00ccb72519a47a33885c63b08a6a01d807e1718016222a0fd005c0160f38a5600580320e88cea2dc8042944880d010ccea5598a2e28c8d322b08a6900cc0160f38032092926608b8b723ff909e0108076023804e1d8a0c606a8ebe3ad897e353404300c80160f483ce08b824a090804200e8b720f18d8601ca2ca01b8cd230d8eb60c68f0e05b8f8a0184073092822e572404300e84e6361800a1a08cda28c403300583ce0f4803a00c84e6295a4b100cc0160f38a5600583ce0f4803a92c84e200c89728fd4033075816205b402307581a61549b45005c03a00886320348016295a27207b8c8a00c804201c8cbe075403329581be17195c9005c02218c80d2005801a00e8242092808e02d85ba0b1803201940b7005808e008824a18c80d200e8d8623c807283e816e323816501cc1be29482dd010c03a0478a5205b8c8e06e40330a88b7203b800a0108f15008c3d6005801e008801a00e906e07b803201c85ba17080ca045a4e29caa90602d8035045c17a0f583820ce84e210181e60ba9aae0819be5032c03a005906e006802200783d607b803201c85c6170a0960a885ba2dc84ee45f800a14b8f1681fa90600da7b60329b6501cc17a0f5801e008801a01c82f22938ca6131811d01cc17a0f58072139917e002979101cc17a0f58502101809607982ea7019cb61b183b100ccc820bc84c9005c03201c816e00583d605e81165e484e641b8062285411700c8072005817a05b88f2072906e04590fe08d8501045c03201c801605e81ca41ba742045840e351821aa02a0ee11d94b207441cb01c81ca08cc16e41b8061072c0762dc8c3e34082a6336803201c80169d0816e0f5906e07b8aee00e817a13984e20758c3e8b2a3a2133a33233c847a1628a06184823266c99ba71b9cde6ab9c4a73d8992315a52241290ae2b88e223db8daa0dc912e44d8efa2e390e609ba3020b981ca06b803508cc3d613884e613d8381075dcea1549f39005c16e00e86320348c8e00588f283e81669218501059e8f296683c5005c03a06e81660928d86005800506ed7920058a1501cc03200e807206f8a5240d82de05f811d01cc03200e817a01c8a4e92c4073293823900cc3f617185be17083ae01c8b422d3823283689fa27d82da06ea09600e8b728318f1609c85e236e85be07583d609a8b8e0c594be00d835a00c42731baa3b909ac2560ce41d705b863201080d22458c8e0ce41bb01c823217085c606ea09609541bb17185ba170a4e205a81ba28d81d609386320c741d717085c606e8a3601c82328f785be0b6a0da2d383f60eb83d600d8b8e0d681d600c835609c8345095c16e08dcfa201841bb01c816a9388b722d38b428318a1a25c816e00e8142058cc8689c81ed050de5e15d9ce901cc5c216f85ba17183f62dc807228ea8f22ad8ace2b0898225c816e050a4e29d6a0fe30980a63ad8ef23a281ee1038c864a19e75029c0a62d6414301c83f617085c616f83ae05087faa3c805e28e89722b38ad22dc83d60e48162821a1be116416305b906e07ba2fe3218339050c5c61708a3a25f80720fd85be0eb81c229583d604ba3be873803504bcb723c5a086097840a12b40a70a4874d00ec26a05b803a292838101cc5c61708a3100ec03a09a816e28f8b7201c8a4230d833689ca80a06e81ee10380a501ccd02336a2ca28f8a42203833500ec26a05b8a3e2dc803a05083ee426812e0058072090823648a80823118f168818b4e058885211a4017963a89230c8cbe1078df20258015050c16e5e481420a7899e269873a8af834104bc4e613880730be80e60c1899e1559f3100ecb7204b807600ea47a33885c6551403b04b826a28f8b7200e82a23c58c4648a8fba01c85c209540732dc812e09a803a0a88f16311922a0108cca01d909a05b8a3e0f4852a33a85222f8813e89c832a5fb8cc22d6a0a2385841a01c82ee0d994a222196c504bc26a05b8b7204b824205294660a88f1631080420e3412f28f8b720a18a86)) (q (ReplayFast.packedGroup 6 0xa800693884362dc8c3e34082a600580023e8800a05d8a4e054803603e81e100ec03200a8006938865a00082260e040330ca8b7200a800614f803205582a23c5a3be9448296000838202c82167269bfa1068d1e34883760cd813e05c81da59b403300a80020e0800608340170008016144801600083820018b729388f129b682a2006815649d8202877840d005c00600a8bda005809e5fb809614f8c3e2dc8d028b28ebe3c3906e422800a19984062c1a696197a36227997a21174017001802a14f83ee2dc9276012a242002c00a005402f103885d00ac00205e40230a482a604a401f06580be722400b05b909a9388299000c01e00280020018022448808e05f8ffe2d78b726e88222831816e4268ec208d97ee00a802e0b5861500bc3f20ff83760c9833e07c83d900ac146448808e0f8a49a04e84862c382468bd8259007c0220008006007885d008c00200280063ee805607983b22088171000c00a000807a0918b7205f8fb6051802230f8b9e2e58ab206340230018b721c6a06a3bc8b9d000c00a42780023ee8cde0018d023098089000c01e000a20e002800605f88f2023915205b800641b823643fa4c1007d06e018400300280062dc801a000871a016a06a4548eb6110400300288f20018146053a20e05b8b7230fa4de09782a615c800214e8b9a41b823645f8995002c00a0018b72007853e6e8906e088816e07b840e0e18c860ac917e96081764478156241852a06d839d007c00a0018b726e8906e05b81ee321801730fa4e2340917e062401306782b5002c006a03906e088840e13c90ed001c03a00a800600782ca005803a00a8006002802200b801e004816e00c824242683e5005c03a00a8006002802200b801205b80162dc855600c8c8e3218d5e03481ee7d086322eb87cd00cc17a007402f7ce855680a4023007808e259800a004816e001802a09281c20e0906e07b8c860398206077401f002800600a8a16004816e0ca906e08d840e043400b004800600a803a320800aa3c979213981b9004c00600aa20e0f580121398c99004e20e0f383d6001802a00780225e483ee13884ce2c1803211f813600b8c4a85d809e26d8d0e5d3828a380831200485da04b8ad6114402f0fba41625e81ae8f380720134023a3c801f883800600a803a05e811d002c11e97c8d85001c00a001a89285d94562dca74223c8c3e097a656007a3628e8830212b80763408b7229682a60d98035007c00a001a4622dca74223c8c3e097a65685d945612b81e6a24807600b8d028b2802a005803a05b802229797ee41ba2e223282a607b8c8610383660e1827612e40072dc800a01da74223c8c3e097802e8b2945600a801600e803e007809e10180960f583d2034804205ba0fa323802200185520de88ca41b9b4a7d2840e07b80da0dc838608a8b8e11584a9010c00a00f84060f5809e5158a5a01789e100fc00a30f8d0201d8b720a9a74223c825e00b8cda8b2945633c802a00e841e11e84ce139803e2c18066971946242c82ba3e38b2a01081b227a90ba2b489fe0d8873e06682be7c885527324043002806697186be9d08c3e10784e6133945629683ce01080360738311019cb060028c3e10784e69d09456278897a29683ce010c03200d813611c403f107906e07b84e6133802a005803a184816e2578aee5fb8022297863208f8c86232840e0e18daa12a91420c28c02827826243382d225a89ae940938e03a9fe20cb9da900cc6be082402f023a0c5002c02e3be8ef29d088f200a801600e8b723e38fa200c83820f583ce05ea4b20cc8b8e297803e13b8682002811a0c382a624182ea1198c0a1ff820610b83ba0ea89fe00d80c20d4403f0f383d601083ba1058476173830e0bd88f611987fe10b83aa00f8035010c3d60e0820607f8c0a04489c6048a6222a2847e1c083aa12b403307b804218c80d206080323228a5a0f1404307b81261229ba205b90fe32183c500bc02a0058b72100802e088812500bc02a2dc803a23c804200b83d5010c6328588033034816e83e8c8e059850100bc02a005803a2dc863205e901e92c402b0058b72019807e297a24201f80660058a5e2c1802e83f8c3a9d68a02a3c83f600a85be086806e0f5838217085ba00c8b723bc80ce01096b20ba4043010897a2798ac202980b66fb82066ad40b702d846612c83b6347837d02dc1e65bd847d01fc02e83f83f600a85be41b81ee01b80660f5802e33785c216e8032005803a2dc8c3e30e817a2808142321816e0c68b0625e81060448b923bc80a501bc16a00b4067019807e89c406700a863200e85ba034806e01f81ee322843e05083de019407f01b802a18c80d200b85be16e83f6092824e41b821a07d843e10380f501be4e200b405f89c82ad00bc02e3ee802e00a85c216f80320fd801600e805e0f584e2139906e086840e0e08b7203c83be23d806e01f80362c3a4b604083b6112407f906828a01cc40612b406f02782aa0a286be00d405f00b802a) (ReplayFast.packedGroup 4 0x20841e127801206284360118b7200880263be803209b801e01340330a9a4dd007c01e0024027009802a001a3ca002849e0048b723c386d237c81ed009c02a001a3ca30f800a020841e0048046009402300a80068f28c3e002808210780120118022009cebe3ae8ef23bd84320a0402300a80068f28c3e002808210784d210d80162dca2ca93782a6054836218181320998f8e9e54017004800600a800a2dc8ec20058c3e008802610d89fe34040270db8c3e020841e1348046337815e2d68ac60b38495008c00a005849e0208ec2001802a0118c3e107809a009800a005849e30f80821078012001802a0118b7210d818a48c81ee1b4823605b80fe23c8021009db26009800200d401f03f8255005cec2004800600a80020e0a3ca92e8cde00581ea3408c3a30d801e988899a05b82e202440173b08b7200a80068f28cde3408c363c38252004a4ba136800a0008fa208d80aa07b816e00d8c8a26fa076034401300a8006002a58205aa3c9002c00205e8006002a80e8f28cde3408c262dc8012136400b0058f8e00c802a001a4e210d8b7230f8d020a9803a00f83660008382189865a8b280163e8800a05d96be293839608581c671687a623d842d00fc032))))) (q (q (ReplayFast.packedGroup 3 0x5c401b001800e00aa80e002a58208c82b1005c00e001802aa038c46005840a034800e001802a002a80e96082b20048c8a13540170038b7282184ad004c00a001800e02b8b723c4a6da3c28ebe3b080a28eea1de004911200b4013003800a00180ae3c28b723c48ebe3b080a28eea1de96082b244781ee399842211b97ad003c01e0058cde14b8156006a6f2836801200a800a00080062dc80223bc8f8e3e8a89e2b18ac229b827e02e8d4230f841e134805211485f201a890e12880b2a33800d008cb72000800a005801e337852e2e68b062c3959d007c02a001a3ca30f800a) (ReplayFast.packedGroup 1 0x6000881a021400705c800220b8085000c00a001800e00aa80e00480ae0008382005841e447801a0488fa207b81861e083ca)) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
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
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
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
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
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
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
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
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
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
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  intro h16 h22 h30 h38 h56 h78 h92 h94 h102 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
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
  have good : Claims4 f s27738 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 9 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z907,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z907,Z907⟩,⟨(R u30 (R u22 Z1528 22) 30),(zp true [22,28,62] [] 0 0 (by decide)),(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨bk49.1.2.2.1.1,(zp false [5,9,33] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z178,(zb 48 0 (by decide)),Z178,Z178⟩,⟨(R Z1040 u92 92),(zp true [11,31,59] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u30 Z1636 30),(R (R (zp true [31,35,37] [] 0 0 (by decide)) u38 38) u102 102),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),(zp false [5,53,54] [] 0 0 (by decide)),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z356,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z356,Z356⟩,⟨Z1196,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1196,Z1196⟩,⟨(R Z1939 u102 102),(zp false [18,23] [40] 1 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2991,(zp false [17,20,54] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [37,59] [32] 0 1 (by decide)) u38 38) u102 102),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R Z1359 u92 92) u94 94),(zp true [14,35,61] [] 0 0 (by decide)),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk107.2.1.2.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3198,(zp false [20,24,53] [] 0 0 (by decide)),Z3198,Z3198⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 18 3 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z960,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1575,(zp true [25,26,59] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk113.2.1.1.1.1,(zp false [5,18,23] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 55 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u22 Z1099 22),(zp true [11,61,62] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u38 38) u102 102),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2832,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),Z2832,Z2832⟩⟩,⟨⟨Z391,(R (zp true [13,62] [32] 0 0 (by decide)) u78 78),Z391,Z391⟩,⟨(R (R Z1250 u86 86) u120 120),(R (R (R (zp true [13,37,62] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R u56 Z2055 56),(zp false [23,51] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1411 u92 92),(zp true [19,22,31] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3250,(zp false [20,39,54] [] 0 0 (by decide)),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 26 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z991,(zp true [11,19,38] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1591,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1591,Z1591⟩,⟨Z2628,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(m.conC 7 (by decide)),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R u30 (R u22 Z1115 22) 30),(R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u56 Z2852 56),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z455,(zp true [22,59] [16] 1 0 (by decide)),Z455,Z455⟩,⟨Z1301,(zp true [14,19,62] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨Z2178,(zp false [53,57] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z3080,(zp false [17,53,63] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨Z724,(zp true [7,14,59] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1432,(zp true [19,28,35] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u56 Z3279 56),(zp false [23,39,51] [] 0 0 (by decide)),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 35 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1007,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u38 38) u102 102),Z1007,Z1007⟩,⟨Z1612,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1612,Z1612⟩,⟨(R Z2680 u120 120),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z340,(zp true [7,62] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1177,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1177,Z1177⟩,⟨Z1875,(zp false [5,54] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨Z2942,(zp false [17,18,20] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z500,(R (R (zp true [28,37] [32] 0 1 (by decide)) u38 38) u102 102),Z500,Z500⟩,⟨(R u30 Z1318 30),(zp true [14,26,31] [] 0 0 (by decide)),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,6,17] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk109.2.2.1.2.2.2,(zp false [18,39,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z783 16),(zp true [7,25,61] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1509,(zp true [19,41,59] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,51,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3320,(zp false [24,53,57] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 14 0 (by decide)),(zp false [30,57,63] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z929,(zp true [7,59,62] [] 0 0 (by decide)),Z929,Z929⟩,⟨(R u30 Z1532 30),(zp true [22,31,62] [] 0 0 (by decide)),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,17,18] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z183,(zb 51 0 (by decide)),Z183,Z183⟩,⟨Z1068,(R (R (zp true [11,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1068,Z1068⟩,⟨(R u30 (R u16 Z1641 16) 30),(R (R (zp true [31,37,59] [] 0 0 (by decide)) u38 38) u102 102),(R u30 (R u16 Z1641 16) 30),(R u30 (R u16 Z1641 16) 30)⟩,⟨Z2787,(zp false [5,57,63] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1201,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨Z2017,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2017,Z2017⟩,⟨Z2995,(zp false [17,23,39] [] 0 0 (by decide)),Z2995,Z2995⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [41,61] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1365,(R (R (zp true [14,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1365,Z1365⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,18,20] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z3208 u94 94),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z35,(zb 20 2 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),Z35⟩,⟨Z969,(zp true [11,14,25] [] 0 0 (by decide)),Z969,Z969⟩,⟨Z1579,(zp true [25,31,35] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,18,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 57 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u30 (R u22 Z1103 22) 30),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨(R Z1756 u38 38),(R (R (zp true [37,38,41] [] 0 0 (by decide)) u38 38) u102 102),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2836 u120 120),(zp false [6,53,54] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z400 u80 80),(zp true [14,61] [32] 0 1 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1254,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨Z2082,(zp false [24,53] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨Z3047,(zp false [17,30,51] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1420,(zp true [19,25,26] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk109.1.2.1.1.2,(zp false [3,20,57] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3261 u111 111),(zp false [20,51,63] [] 0 0 (by decide)),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 27 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z995,(zp true [11,19,62] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1600,(zp true [26,28,59] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨Z2648,(zp false [5,23,51] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z310,(m.conC 6 (by decide)),Z310,Z310⟩,⟨Z1155,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨Z1841,(zp false [5,9] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨(R u56 Z2857 56),(zp false [9,24,53] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z472,(zp true [25,28] [16] 1 0 (by decide)),Z472,Z472⟩,⟨Z1306,(zp true [14,22,35] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2203,(zp false [3,5,9] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R Z3101 u92 92),(zp false [18,20,53] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z761,(zp true [7,19,26] [] 0 0 (by decide)),Z761,Z761⟩,⟨Z1436,(zp true [19,31,38] [] 0 0 (by decide)),Z1436,Z1436⟩,⟨(R u112 (R Z2482 u111 111) 112),(zp false [3,30,51] [] 0 0 (by decide)),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,⟨Z3294,(zp false [23,51,54] [] 0 0 (by decide)),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z139,(zb 38 0 (by decide)),Z139,Z139⟩,⟨Z1018,(zp true [11,26,28] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1617,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1617,Z1617⟩,⟨bk113.2.2.1.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z344,(zp true [11,26] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1181,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1181,Z1181⟩,⟨Z1881,(zp false [6,53] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨Z2962,(zp false [17,18,39] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [31,37] [16] 1 0 (by decide)) u38 38) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1322,(zp true [14,26,62] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,6,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [18,53,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z791 16),(zp true [7,26,62] [] 0 0 (by decide)),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1515 u94 94),(zp true [22,25,31] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,57,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3325,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 17 0 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z933,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z933,Z933⟩,⟨(R u30 (R u22 Z1536 22) 30),(R (R (zp true [22,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z187,(zb 51 5 (by decide)),Z187,Z187⟩,⟨(R Z1089 u86 86),(R (R (zp true [11,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R (R Z1673 u92 92) u94 94),(zp true [31,41,59] [] 0 0 (by decide)),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u56 Z2796 56),(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z370 16),(R (R (R (zp true [13,37] [16] 1 0 (by decide)) u38 38) u78 78) u102 102),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 (R u22 Z1214 22) 56),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨Z2032,(zp false [20,51] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z570 16),(zp true [7,11,14] [] 0 0 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1397,(zp true [14,41,59] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3220,(zp false [20,30,39] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 22 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z980,(zp true [11,14,62] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1583,(zp true [25,31,59] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z244,(zb 59 1 (by decide)),Z244,Z244⟩,⟨(R u22 Z1107 22),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1781,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u38 38) u102 102),Z1781,Z1781⟩,⟨(R u56 Z2842 56),(zp false [9,17,57] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R Z405 u80 80),(zp true [19,35] [32] 0 1 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1276,(zp true [14,19,26] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [30,51] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3067,(zp false [17,39,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1424,(zp true [19,25,59] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3265,(zp false [23,24,53] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z88,(zb 29 0 (by decide)),Z88,Z88⟩,⟨Z999,(R (R (zp true [11,22,37] [] 0 0 (by decide)) u38 38) u102 102),Z999,Z999⟩,⟨Z1604,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1604,Z1604⟩,⟨Z2669,(zp false [5,23,63] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z328,(zb 62 4 (by decide)),Z328,Z328⟩,⟨Z1161,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z1853,(zp false [5,23] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨(R u56 Z2864 56),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z480,(zp true [25,62] [16] 1 0 (by decide)),Z480,Z480⟩,⟨Z1310,(zp true [14,25,26] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk43.2.1.1.1.1,(zp false [3,5,23] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3105,(zp false [18,24,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [7,19,62] [] 0 0 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u30 Z1467 30),(zp true [19,35,59] [] 0 0 (by decide)),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp false [3,33,54] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,⟨(R u112 Z3302 112),(zp false [23,53,63] [] 0 0 (by decide)),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨Z162,(zb 41 4 (by decide)),Z162,Z162⟩,⟨Z1027,(zp true [11,28,31] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1622,(zp true [28,31,61] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z348,(R (R (zp true [11,37] [32] 0 1 (by decide)) u38 38) u102 102),Z348,Z348⟩,⟨Z1185,(R (R (R (zp true [13,26,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1185,Z1185⟩,⟨Z1886,(zp false [9,53] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨Z2972,(zp false [17,18,63] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨(R Z511 u78 78),(zp true [31,61] [32] 0 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1326 30),(zp true [14,28,62] [] 0 0 (by decide)),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,9,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u30 Z3171 30),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R u30 Z3171 30),(R u30 Z3171 30)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,31,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u30 Z1520 30),(zp true [22,26,28] [] 0 0 (by decide)),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨bk113.1.2.1.1.1,(zp false [5,6,23] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3352,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 17 5 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z953,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z953,Z953⟩,⟨(R u30 Z1542 30),(zp true [22,38,59] [] 0 0 (by decide)),(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z192,(zb 55 1 (by decide)),Z192,Z192⟩,⟨Z1094,(zp true [11,41,61] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(zp true [31,61,62] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨Z2827,(zp false [6,20,51] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z383,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z383,Z383⟩,⟨Z1233,(R (R (R (zp true [13,37,38] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1233,Z1233⟩,⟨(R Z2046 u111 111),(zp false [20,63] [40] 1 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨bk107.2.2.2.2.1.2,(zp false [17,24,63] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u38 38) u102 102),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1407 u92 92),(zp true [14,61,62] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,18,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3236,(zp false [20,33,51] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 24 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z986,(zp true [11,19,28] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1587,(zp true [25,35,59] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zb 59 4 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u22 Z1111 22),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u38 38) u102 102),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2846 56),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [22,28] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1283,(zp true [14,19,38] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [51,54] [40] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3075,(zp false [17,51,57] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R Z665 u78 78),(zp true [7,14,19] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1428,(zp true [19,26,59] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨(R u112 bk109.2.2.1.1.2 112),(zp false [3,24,39] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩,⟨Z3271,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),Z3271,Z3271⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1003,(zp true [11,22,62] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1608,(zp true [26,31,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R Z2676 u120 120),(zp false [5,24,54] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z332,(zp true [7,28] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1168,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1168,Z1168⟩,⟨Z1863,(zp false [5,51] [40] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.2.1.2.2,(zp false [9,53,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z488,(zp true [26,41] [32] 0 1 (by decide)),Z488,Z488⟩,⟨(R u30 Z1314 30),(zp true [14,25,41] [] 0 0 (by decide)),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,5,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z778 16),(zp true [7,22,61] [] 0 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1503,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1503,Z1503⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R Z3312 u120 120),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨Z173,(zb 42 4 (by decide)),Z173,Z173⟩,⟨(R Z1036 u92 92),(zp true [11,28,61] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u30 Z1626 30),(R (R (zp true [28,37,61] [] 0 0 (by decide)) u38 38) u102 102),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨Z2734,(zp false [5,51,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z352,(zp true [11,61] [32] 0 1 (by decide)),Z352,Z352⟩,⟨Z1189,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1189,Z1189⟩,⟨Z1890,(zp false [17,51] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2985,(zp false [17,20,33] [] 0 0 (by decide)),Z2985,Z2985⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [35,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1353,(zp true [14,31,59] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk43.2.2.1.1.1,(zp false [3,17,24] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3186,(zp false [20,23,53] [] 0 0 (by decide)),Z3186,Z3186⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,35,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u30 (R u22 Z1524 22) 30),(zp true [22,26,61] [] 0 0 (by decide)),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,6,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3359,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 9 2 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z923,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z923,Z923⟩,⟨(R u30 Z1529 30),(R (R (zp true [22,31,37] [] 0 0 (by decide)) u38 38) u102 102),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,9,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z179,(zb 48 1 (by decide)),Z179,Z179⟩,⟨(R Z1041 u92 92),(zp true [11,31,61] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u30 (R u16 Z1637 16) 30),(zp true [31,35,59] [] 0 0 (by decide)),(R u30 (R u16 Z1637 16) 30),(R u30 (R u16 Z1637 16) 30)⟩,⟨(R (R (R Z2784 u86 86) u102 102) u120 120),(zp false [5,53,57] [] 0 0 (by decide)),(R (R (R Z2784 u86 86) u102 102) u120 120),(R (R (R Z2784 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1197,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1197,Z1197⟩,⟨Z1996,(zp false [18,53] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2992,(zp false [17,20,63] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [37,61] [32] 0 1 (by decide)) u38 38) u102 102),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1360,(R (R (zp true [14,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1360,Z1360⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [3,17,51] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨Z3201,(zp false [20,24,57] [] 0 0 (by decide)),Z3201,Z3201⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 18 4 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z962,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z962,Z962⟩,⟨Z1576,(zp true [25,26,61] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 57 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u30 (R u22 Z1100 22) 30),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1731,(R (R (zp true [35,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1731,Z1731⟩,⟨Z2833,(zp false [6,30,54] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z392,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z392,Z392⟩,⟨(R (R Z1251 u86 86) u120 120),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u56 Z2059 56),(zp false [23,53] [40] 1 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1415,(zp true [19,22,35] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk109.1.2.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3255,(zp false [20,51,53] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 26 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z992,(zp true [11,19,41] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1592,(zp true [25,59,61] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R u56 Z2645 56),(zp false [5,23,30] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z300,(zb 61 2 (by decide)),Z300,Z300⟩,⟨(R u22 Z1118 22),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨bk107.1.2.1.1.1,(zp false [3,23] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u56 Z2853 56),(zp false [9,23,51] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z459,(zp true [22,61] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1302,(zp true [14,22,26] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨Z2199,(zp false [53,63] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨Z3089,(zp false [17,54,63] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨(R u16 Z729 16),(zp true [7,14,61] [] 0 0 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1433,(zp true [19,28,61] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨(R u112 Z2472 112),(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u56 Z3282 56),(zp false [23,39,53] [] 0 0 (by decide)),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 35 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1008,(zp true [11,25,59] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1613,(R (R (zp true [26,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1613,Z1613⟩,⟨Z2681,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z341,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z341,Z341⟩,⟨Z1178,(R (R (R (zp true [13,25,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1178,Z1178⟩,⟨Z1876,(zp false [5,57] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨Z2946,(zp false [17,18,23] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z501,(zp true [28,41] [32] 0 1 (by decide)),Z501,Z501⟩,⟨(R u30 Z1319 30),(R (R (zp true [14,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,6,20] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [18,51,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z785 16),(zp true [7,25,62] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1510,(zp true [19,59,61] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,53,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3321,(zp false [24,53,63] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 14 2 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z930 u86 86),(zp true [7,61,62] [] 0 0 (by decide)),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u30 (R u22 Z1533 22) 30),(R (R (zp true [22,35,37] [] 0 0 (by decide)) u38 38) u102 102),(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z184,(zb 51 1 (by decide)),Z184,Z184⟩,⟨Z1082,(R (R (zp true [11,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1082,Z1082⟩,⟨(R u16 Z1642 16),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u38 38) u102 102),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u56 Z2790 56),(zp false [6,17,18] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u56 (R u22 Z1205 22) 56),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z2018,(zp false [20,30] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨Z2996,(zp false [17,23,51] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [41,62] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1371,(zp true [14,38,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R Z3209 u94 94),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 20 3 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z970,(zp true [11,14,31] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1580,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1580,Z1580⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,18,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 57 5 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u30 (R u22 Z1104 22) 30),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨(R Z1778 u102 102),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u38 38) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R Z2837 u120 120),(zp false [9,17,24] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),(zp true [19,22] [16] 1 0 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1255,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨(R u112 Z2084 112),(R (zp false [27,30] [40] 0 0 (by decide)) u92 92),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3052,(zp false [17,30,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1421,(zp true [19,25,31] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3262 u111 111),(zp false [20,53,57] [] 0 0 (by decide)),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 27 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z996,(zp true [11,22,26] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1601,(zp true [26,28,61] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨Z2652,(zp false [5,23,53] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z314,(zb 62 1 (by decide)),Z314,Z314⟩,⟨Z1158,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z1843,(zp false [5,17] [40] 1 0 (by decide)),Z1843,Z1843⟩,⟨(R u56 Z2859 56),(zp false [9,24,57] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z474,(zp true [25,28] [32] 0 1 (by decide)),Z474,Z474⟩,⟨Z1307,(zp true [14,22,38] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2204,(zp false [3,5,17] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R Z3102 u92 92),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z764,(zp true [7,19,31] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1437,(zp true [19,31,59] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(zp false [3,30,53] [] 0 0 (by decide)),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,⟨(R u112 Z3296 112),(zp false [23,51,57] [] 0 0 (by decide)),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨Z141,(zb 38 2 (by decide)),Z141,Z141⟩,⟨Z1019,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u38 38) u102 102),Z1019,Z1019⟩,⟨Z1619,(zp true [28,31,38] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,30,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z345,(zp true [11,28] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1182,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1182,Z1182⟩,⟨Z1882,(zp false [9,17] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨Z2965,(zp false [17,18,51] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [31,37] [32] 0 1 (by decide)) u38 38) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1323,(zp true [14,28,31] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,6,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk109.2.2.1.2.1,(zp false [18,53,57] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z794 16),(zp true [7,28,59] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1516 u94 94),(zp true [22,25,59] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk113.1.1.2.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3326,(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 17 1 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R Z934 u86 86),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u30 (R u22 Z1537 22) 30),(R (R (zp true [22,37,59] [] 0 0 (by decide)) u38 38) u102 102),(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨bk113.1.2.2.1.1,(zp false [5,17,30] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z188,(m.conC 3 (by decide)),Z188,Z188⟩,⟨(R Z1090 u86 86),(zp true [11,38,41] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp true [31,41,61] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u56 Z2797 56),(zp false [6,17,51] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z371 16),(R (R (R (zp true [13,37] [32] 0 1 (by decide)) u38 38) u78 78) u102 102),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 (R u22 Z1217 22) 56),(R (R (R (zp true [13,35,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨Z2041,(zp false [20,53] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,24,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z576 16),(zp true [7,11,19] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1398,(zp true [14,41,61] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3232,(zp false [20,30,53] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 22 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z983,(zp true [11,19,22] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1584,(zp true [25,31,61] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.2.1.2.1.1,(zp false [5,20,33] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z247,(zb 59 2 (by decide)),Z247,Z247⟩,⟨(R u22 Z1108 22),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z1782 u102 102),(R (R (zp true [37,41,62] [] 0 0 (by decide)) u38 38) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u56 Z2843 56),(zp false [9,17,63] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [19,61] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1278,(zp true [14,19,28] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [30,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3070,(zp false [17,39,54] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1425,(zp true [19,25,61] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,23,54] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨(R u56 Z3266 56),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 29 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1000,(zp true [11,22,41] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1605,(zp true [26,31,38] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨Z2670,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z2670,Z2670⟩⟩,⟨⟨Z329,(zp true [7,11] [32] 0 1 (by decide)),Z329,Z329⟩,⟨Z1165,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1165,Z1165⟩,⟨Z1856,(zp false [5,24] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨(R u56 Z2865 56),(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z483,(zp true [26,28] [32] 0 1 (by decide)),Z483,Z483⟩,⟨Z1311,(zp true [14,25,28] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [7,22,26] [] 0 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u30 Z1468 30),(zp true [19,35,61] [] 0 0 (by decide)),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3303,(zp false [23,54,57] [] 0 0 (by decide)),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z164,(zb 42 0 (by decide)),Z164,Z164⟩,⟨Z1028,(zp true [11,28,35] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1623,(zp true [28,31,62] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,33,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z349,(zp true [11,38] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1186,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨Z1887,(zp false [17,20] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨Z2975,(zp false [17,20,23] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z512,(zp true [31,62] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1341,(zp true [14,31,35] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u30 Z3173 30),(zp false [20,23,30] [] 0 0 (by decide)),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,31,61] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u30 (R u22 Z1521 22) 30),(zp true [22,26,31] [] 0 0 (by decide)),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,6,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3353,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 18 0 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z957,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨Z1572,(zp true [22,38,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z193,(zb 55 2 (by decide)),Z193,Z193⟩,⟨(R u22 Z1096 22),(zp true [11,41,62] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [35,37,38] [] 0 0 (by decide)) u38 38) u102 102),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2828,(zp false [6,20,53] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z385,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z385,Z385⟩,⟨Z1235,(R (R (R (zp true [13,37,41] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1235,Z1235⟩,⟨(R Z2047 u111 111),(zp false [23,24] [40] 1 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z589,(zp true [7,11,61] [] 0 0 (by decide)),Z589,Z589⟩,⟨(R Z1408 u92 92),(zp true [19,22,25] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.2.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3239,(zp false [20,33,53] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 24 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z988,(zp true [11,19,31] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1588,(R (R (zp true [25,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1588,Z1588⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,20,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(m.conC 0 (by decide)),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u30 (R u22 Z1112 22) 30),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨bk107.1.1.2.2.1.2,(zp true [38,61,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u56 Z2847 56),(zp false [9,20,53] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zp true [22,31] [32] 0 0 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1284,(zp true [14,19,41] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2155,(zp false [51,54] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z3076,(zp false [17,51,63] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R u30 (R u16 Z683 16) 30),(zp true [7,14,22] [] 0 0 (by decide)),(R u30 (R u16 Z683 16) 30),(R u30 (R u16 Z683 16) 30)⟩,⟨Z1429,(zp true [19,26,61] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R u56 Z3273 56),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 33 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1004,(zp true [11,25,28] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1609,(R (R (zp true [26,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1609,Z1609⟩,⟨(R Z2677 u120 120),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z334,(zp true [7,31] [32] 0 1 (by decide)),Z334,Z334⟩,⟨Z1172,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1172,Z1172⟩,⟨Z1864,(zp false [5,51] [40] 1 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z489,(zp true [26,61] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1315,(zp true [14,25,59] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,5,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.2.1.2.2,(zp false [18,30,53] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z779 16),(zp true [7,22,62] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1504,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1504,Z1504⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3317,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z175,(zb 44 4 (by decide)),Z175,Z175⟩,⟨(R Z1037 u92 92),(zp true [11,28,62] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u30 (R u16 Z1628 16) 30),(zp true [28,38,61] [] 0 0 (by decide)),(R u30 (R u16 Z1628 16) 30),(R u30 (R u16 Z1628 16) 30)⟩,⟨(R u56 (R u22 Z2749 22) 56),(zp false [5,51,54] [] 0 0 (by decide)),(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩⟩,⟨⟨Z353,(zp true [11,62] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1190,(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1190,Z1190⟩,⟨bk109.1.1.2.2.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2987,(zp false [17,20,39] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [37,38] [32] 0 1 (by decide)) u38 38) u102 102),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R (R Z1354 u92 92) u94 94),(zp true [14,31,61] [] 0 0 (by decide)),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3189,(zp false [20,23,54] [] 0 0 (by decide)),Z3189,Z3189⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,37,38] [] 0 0 (by decide)) u38 38) u102 102),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u30 Z1525 30),(zp true [22,28,31] [] 0 0 (by decide)),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨bk113.1.1.1.1.1,(zp false [5,9,20] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3385,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 9 4 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z924,(zp true [7,38,59] [] 0 0 (by decide)),Z924,Z924⟩,⟨(R u30 (R u22 Z1530 22) 30),(zp true [22,31,38] [] 0 0 (by decide)),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨bk49.1.2.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z181,(zb 48 3 (by decide)),Z181,Z181⟩,⟨Z1042,(R (R (zp true [11,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1042,Z1042⟩,⟨(R u30 Z1638 30),(R (R (zp true [31,37,38] [] 0 0 (by decide)) u38 38) u102 102),(R u30 Z1638 30),(R u30 Z1638 30)⟩,⟨(R (R Z2785 u86 86) u102 102),(zp false [5,53,63] [] 0 0 (by decide)),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩⟩,⟨⟨Z359,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z359,Z359⟩,⟨Z1199,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1199,Z1199⟩,⟨Z2006,(zp false [20,23] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2993,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z2993,Z2993⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [37,62] [16] 1 0 (by decide)) u38 38) u102 102),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1361,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1361,Z1361⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp false [3,17,53] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨(R Z3206 u94 94),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 18 5 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z967,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z967,Z967⟩,⟨Z1577,(zp true [25,28,31] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk113.1.2.1.2.1,(zp false [5,18,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 57 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u22 Z1101 22),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z1754 u38 38),(zp true [35,38,62] [] 0 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2834 u120 120),(zp false [6,39,51] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z395,(zp true [14,25] [16] 1 0 (by decide)),Z395,Z395⟩,⟨(R Z1252 u120 120),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u56 Z2068 56),(zp false [23,54] [40] 1 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1416,(zp true [19,22,61] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3258 u111 111),(zp false [20,51,54] [] 0 0 (by decide)),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 26 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z993,(zp true [11,19,59] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1593,(zp true [25,61,62] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨(R u56 Z2646 56),(zp false [5,23,33] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z308,(zb 61 4 (by decide)),Z308,Z308⟩,⟨Z1148,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z1833,(zp false [3,39] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨(R u56 Z2854 56),(zp false [9,23,53] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z463,(zp true [22,62] [16] 1 0 (by decide)),Z463,Z463⟩,⟨Z1304,(zp true [14,22,28] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2201,(zp false [54,63] [40] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3099,(zp false [18,20,23] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨(R u16 Z732 16),(zp true [7,14,62] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1434,(zp true [19,28,62] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨(R u112 Z2475 112),(zp false [3,30,33] [] 0 0 (by decide)),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3291,(zp false [23,39,54] [] 0 0 (by decide)),Z3291,Z3291⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 35 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1009,(zp true [11,25,61] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1614,(zp true [26,59,61] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,30,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z342,(zp true [11,19] [32] 0 1 (by decide)),Z342,Z342⟩,⟨Z1179,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1179,Z1179⟩,⟨Z1879,(zp false [6,20] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2958,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2958,Z2958⟩⟩,⟨⟨Z505,(zp true [28,61] [32] 0 1 (by decide)),Z505,Z505⟩,⟨(R u30 Z1320 30),(zp true [14,26,59] [] 0 0 (by decide)),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨bk107.1.2.2.1.1,(zp false [3,6,23] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [18,51,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z788 16),(zp true [7,26,59] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1513 u94 94),(zp true [19,59,62] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,53,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3322,(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 14 4 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R Z931 u86 86),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u30 (R u22 Z1534 22) 30),(zp true [22,35,59] [] 0 0 (by decide)),(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,17,23] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z185,(zb 51 3 (by decide)),Z185,Z185⟩,⟨Z1083,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1083,Z1083⟩,⟨Z1660,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1660,Z1660⟩,⟨(R u56 Z2791 56),(zp false [6,17,20] [] 0 0 (by decide)),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z365,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z365,Z365⟩,⟨(R u56 Z1210 56),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2023,(zp false [20,33] [40] 1 0 (by decide)),Z2023,Z2023⟩,⟨Z2997,(zp false [17,23,53] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨Z559,(zp true [61,62] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1383,(zp true [14,38,61] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.2.2.1.1.1,(zp false [3,18,24] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R Z3210 u94 94),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 21 0 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z971,(zp true [11,14,59] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1581,(zp true [25,31,38] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,20,23] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u22 Z1105 22),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R Z1779 u102 102),(R (R (zp true [37,38,62] [] 0 0 (by decide)) u38 38) u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2838 u120 120),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z403 u80 80),(zp true [19,25] [16] 1 0 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1267,(zp true [14,19,22] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R u112 Z2093 112),(R (zp false [27,51] [40] 0 0 (by decide)) u92 92),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z3063,(zp false [17,33,53] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1422,(zp true [19,25,35] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [3,23,39] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3263 u111 111),(zp false [20,53,63] [] 0 0 (by decide)),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 27 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z997,(zp true [11,22,31] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1602,(zp true [26,28,62] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨Z2663,(zp false [5,23,54] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z320,(zb 62 2 (by decide)),Z320,Z320⟩,⟨Z1159,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z1849,(zp false [5,18] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R u56 Z2861 56),(zp false [9,24,63] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z475,(zp true [25,59] [16] 1 0 (by decide)),Z475,Z475⟩,⟨(R u30 Z1308 30),(zp true [14,22,59] [] 0 0 (by decide)),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2205,(zp false [3,5,18] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R Z3103 u92 92),(zp false [18,23,51] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z767,(zp true [7,19,35] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1439,(zp true [19,31,62] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(zp false [3,33,39] [] 0 0 (by decide)),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,⟨Z3297,(zp false [23,53,54] [] 0 0 (by decide)),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z159,(zb 38 3 (by decide)),Z159,Z159⟩,⟨Z1021,(zp true [11,26,41] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1620,(zp true [28,31,41] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk113.2.2.1.1.2.1,(zp false [5,33,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z346,(zp true [11,31] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1183,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1183,Z1183⟩,⟨Z1884,(zp false [9,20] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2968,(zp false [17,18,53] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨Z509,(zp true [31,38] [32] 0 0 (by decide)),Z509,Z509⟩,⟨(R u30 Z1324 30),(zp true [14,28,38] [] 0 0 (by decide)),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [3,9,20] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3153,(zp false [18,53,63] [] 0 0 (by decide)),Z3153,Z3153⟩⟩,⟨⟨(R (R u16 Z803 16) u48 48),(zp true [7,28,61] [] 0 0 (by decide)),(R (R u16 Z803 16) u48 48),(R (R u16 Z803 16) u48 48)⟩,⟨(R Z1517 u94 94),(zp true [22,25,61] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,6,18] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3328,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 17 3 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z936,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨(R u30 Z1538 30),(R (R (zp true [22,37,61] [] 0 0 (by decide)) u38 38) u102 102),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,17,33] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z189,(zb 54 5 (by decide)),Z189,Z189⟩,⟨(R Z1091 u86 86),(zp true [11,38,61] [] 0 0 (by decide)),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [31,59,61] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2807,(zp false [6,17,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z380,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z380,Z380⟩,⟨(R u56 Z1221 56),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2043 u111 111),(zp false [20,54] [40] 1 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z577 16),(zp true [7,11,22] [] 0 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1399,(zp true [14,59,61] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3234,(zp false [20,30,54] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 24 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z984,(zp true [11,19,25] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1585,(zp true [25,31,62] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,20,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u22 Z261 22),(m.conC 8 (by decide)),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u30 (R u22 Z1109 22) 30),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1784,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u38 38) u102 102),Z1784,Z1784⟩,⟨(R u56 Z2844 56),(zp false [9,20,23] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [22,25] [16] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1279,(zp true [14,19,31] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [33,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3073,(zp false [17,51,53] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1426,(R (R (zp true [19,26,37] [] 0 0 (by decide)) u38 38) u102 102),Z1426,Z1426⟩,⟨bk45.2.2.1.2.1,(zp false [3,23,63] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3268,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z3268,Z3268⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 30 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1001,(zp true [11,22,59] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1606,(zp true [26,31,59] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨Z2674,(zp false [5,24,51] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z330,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z330,Z330⟩,⟨Z1166,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1166,Z1166⟩,⟨Z1858,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1858,Z1858⟩,⟨(R u56 Z2866 56),(zp false [9,51,54] [] 0 0 (by decide)),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z484,(zp true [26,31] [32] 0 1 (by decide)),Z484,Z484⟩,⟨(R u30 Z1312 30),(zp true [14,25,31] [] 0 0 (by decide)),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,5,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk45.2.2.2.1.2.2,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [7,22,35] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u30 Z1471 30),(R (R (zp true [19,37,38] [] 0 0 (by decide)) u38 38) u102 102),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R u112 Z3306 112),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨Z165,(zb 42 1 (by decide)),Z165,Z165⟩,⟨Z1031,(R (R (zp true [11,28,37] [] 0 0 (by decide)) u38 38) u102 102),Z1031,Z1031⟩,⟨Z1624,(zp true [28,35,61] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,39,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z350,(zp true [11,41] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1187,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨Z1888,(zp false [17,23] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2976,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2976,Z2976⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [35,37] [32] 0 1 (by decide)) u38 38) u102 102),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1342,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1342,Z1342⟩,⟨bk43.2.1.2.1.1,(zp false [3,17,20] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u30 Z3176 30),(zp false [20,23,33] [] 0 0 (by decide)),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,31,62] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u30 Z1522 30),(R (R (zp true [22,26,37] [] 0 0 (by decide)) u38 38) u102 102),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3355,(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 18 1 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z958,(R (R (R (zp true [11,13,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z958,Z958⟩,⟨Z1573,(zp true [22,59,61] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.2.2.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z194,(zb 55 3 (by decide)),Z194,Z194⟩,⟨(R u30 (R u22 Z1097 22) 30),(zp true [11,59,61] [] 0 0 (by decide)),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [35,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2830,(zp false [6,23,53] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z386,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z386,Z386⟩,⟨Z1244,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1244,Z1244⟩,⟨(R Z2048 u111 111),(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z593,(zp true [7,11,62] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R Z1409 u92 92),(zp true [19,22,26] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3241,(zp false [20,39,51] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 24 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z989,(zp true [11,19,35] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1589,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z1589,Z1589⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,20,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(m.conC 1 (by decide)),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u30 (R u22 Z1113 22) 30),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨bk107.1.1.2.2.1.1,(zp true [59,61,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u56 Z2850 56),(zp false [9,20,57] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [22,35] [16] 1 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1286,(zp true [14,19,59] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨Z2175,(zp false [51,63] [40] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3077,(zp false [17,53,54] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R u30 (R u16 Z685 16) 30),(zp true [7,14,26] [] 0 0 (by decide)),(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,⟨Z1430,(zp true [19,26,62] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u56 Z3275 56),(zp false [23,30,53] [] 0 0 (by decide)),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 33 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1005,(zp true [11,25,31] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1610,(R (R (zp true [26,37,38] [] 0 0 (by decide)) u38 38) u102 102),Z1610,Z1610⟩,⟨Z2678,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2678,Z2678⟩⟩,⟨⟨Z335,(R (R (zp true [7,37] [32] 0 1 (by decide)) u38 38) u102 102),Z335,Z335⟩,⟨Z1175,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1175,Z1175⟩,⟨Z1869,(zp false [5,51] [46] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,53,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z495,(zp true [26,62] [32] 0 1 (by decide)),Z495,Z495⟩,⟨Z1316,(zp true [14,25,61] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk107.2.1.1.1.1,(zp false [3,5,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [18,30,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z780 16),(zp true [7,25,35] [] 0 0 (by decide)),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1506,(R (R (zp true [19,37,62] [] 0 0 (by decide)) u38 38) u102 102),Z1506,Z1506⟩,⟨(R u49 Z2505 49),(zp false [3,51,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3318,(zp false [24,30,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z176,(m.conC 4 (by decide)),Z176,Z176⟩,⟨Z1038,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1038,Z1038⟩,⟨(R u16 Z1631 16),(zp true [28,59,61] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R (R Z2781 u102 102) u120 120),(zp false [5,51,57] [] 0 0 (by decide)),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z354,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z354,Z354⟩,⟨Z1194,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨bk109.1.1.2.2.2.1,(zp false [17,54] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2988,(zp false [17,20,51] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [37,41] [16] 1 0 (by decide)) u38 38) u102 102),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R Z1355 u92 92) u94 94),(zp true [14,31,62] [] 0 0 (by decide)),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,17,30] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3195,(zp false [20,23,63] [] 0 0 (by decide)),Z3195,Z3195⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u30 Z1526 30),(R (R (zp true [22,28,37] [] 0 0 (by decide)) u38 38) u102 102),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u113 Z2521 113),(zp false [5,9,23] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3388,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 11 2 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z925,(zp true [7,59,61] [] 0 0 (by decide)),Z925,Z925⟩,⟨(R u30 Z1531 30),(zp true [22,31,61] [] 0 0 (by decide)),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨bk49.1.2.2.2.1,(zp false [5,9,63] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z182,(zb 48 5 (by decide)),Z182,Z182⟩,⟨(R u22 Z1044 22),(zp true [11,35,59] [] 0 0 (by decide)),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u30 (R u16 Z1639 16) 30),(R (R (zp true [31,37,41] [] 0 0 (by decide)) u38 38) u102 102),(R u30 (R u16 Z1639 16) 30),(R u30 (R u16 Z1639 16) 30)⟩,⟨(R (R (R Z2786 u86 86) u102 102) u120 120),(zp false [5,54,63] [] 0 0 (by decide)),(R (R (R Z2786 u86 86) u102 102) u120 120),(R (R (R Z2786 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1200,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),Z1200,Z1200⟩,⟨Z2009,(zp false [20,24] [40] 1 0 (by decide)),Z2009,Z2009⟩,⟨Z2994,(zp false [17,23,33] [] 0 0 (by decide)),Z2994,Z2994⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [37,62] [32] 0 1 (by decide)) u38 38) u102 102),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1362,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1362,Z1362⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [3,17,63] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨(R Z3207 u94 94),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 20 1 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z968,(zp true [11,14,19] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1578,(zp true [25,28,61] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,18,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 57 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u22 Z1102 22),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1755,(zp true [35,59,61] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R Z2835 u120 120),(zp false [6,51,53] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z398,(R (R (zp true [14,37] [32] 0 1 (by decide)) u38 38) u102 102),Z398,Z398⟩,⟨(R (R Z1253 u86 86) u120 120),(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u112 Z2080 112),(zp false [23,57] [40] 1 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1417,(zp true [19,22,62] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk109.1.2.1.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3260 u111 111),(zp false [20,51,57] [] 0 0 (by decide)),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 27 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z994,(zp true [11,19,61] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1599,(zp true [26,28,31] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R u56 Z2647 56),(zp false [5,23,39] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z309,(zb 62 0 (by decide)),Z309,Z309⟩,⟨Z1154,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨Z1837,(zp false [3,53] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨(R u56 Z2856 56),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z471,(zp true [22,62] [32] 0 1 (by decide)),Z471,Z471⟩,⟨Z1305,(zp true [14,22,31] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨Z2202,(zp false [3,5,6] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R Z3100 u92 92),(zp false [18,20,51] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z750,(zp true [7,19,25] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1435,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u38 38) u102 102),Z1435,Z1435⟩,⟨(R u112 Z2478 112),(zp false [3,30,39] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R u112 Z3293 112),(zp false [23,51,53] [] 0 0 (by decide)),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 35 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1016,(zp true [11,25,62] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1615,(zp true [26,61,62] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.2.2.1.2.1,(zp false [5,30,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z343,(zp true [11,25] [16] 1 0 (by decide)),Z343,Z343⟩,⟨Z1180,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1180,Z1180⟩,⟨Z1880,(zp false [6,23] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨Z2959,(zp false [17,18,30] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R Z506 u78 78),(zp true [28,62] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1321,(zp true [14,26,61] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk109.2.2.2.2.1,(zp false [18,51,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z789 16),(zp true [7,26,61] [] 0 0 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1514 u94 94),(zp true [19,61,62] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,53,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3324,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 15 2 (by decide)),(zp false [33,51,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z932 u86 86),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u30 Z1535 30),(zp true [22,35,61] [] 0 0 (by decide)),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z186,(zb 51 4 (by decide)),Z186,Z186⟩,⟨Z1088,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1088,Z1088⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(zp true [31,38,62] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u56 Z2795 56),(zp false [6,17,24] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u56 Z1211 56),(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2028,(zp false [20,39] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨Z2998,(zp false [17,23,63] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨Z565,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨Z1385,(zp true [14,38,62] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3211,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 21 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z979,(zp true [11,14,61] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1582,(zp true [25,31,41] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 59 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u30 (R u22 Z1106 22) 30),(R (R (R (zp true [13,14,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨(R Z1780 u102 102),(R (R (zp true [37,41,59] [] 0 0 (by decide)) u38 38) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u56 Z2841 56),(zp false [9,17,53] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z404 u80 80),(zp true [19,28] [32] 0 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1275,(zp true [14,19,25] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨(R (R Z2098 u102 102) u120 120),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z3065,(zp false [17,39,51] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [7,13,37] [] 0 0 (by decide)) u38 38) u78 78) u102 102),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1423,(R (R (zp true [19,25,37] [] 0 0 (by decide)) u38 38) u102 102),Z1423,Z1423⟩,⟨Z2329,(zp false [3,23,51] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3264,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 27 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z998,(zp true [11,22,35] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1603,(zp true [26,31,35] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨Z2664,(zp false [5,23,57] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z321,(zb 62 3 (by decide)),Z321,Z321⟩,⟨Z1160,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z1850,(zp false [5,20] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R u56 Z2862 56),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z478,(zp true [25,61] [16] 1 0 (by decide)),Z478,Z478⟩,⟨Z1309,(zp true [14,22,61] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z2206,(zp false [3,5,20] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R Z3104 u92 92),(zp false [18,23,53] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [7,19,61] [] 0 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1466,(R (R (zp true [19,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1466,Z1466⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(zp false [3,33,53] [] 0 0 (by decide)),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,⟨(R u112 Z3300 112),(zp false [23,53,57] [] 0 0 (by decide)),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨Z161,(zb 41 1 (by decide)),Z161,Z161⟩,⟨Z1022,(zp true [11,26,61] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1621,(zp true [28,31,59] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk113.2.2.1.1.1,(zp false [5,33,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z347,(zp true [11,35] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1184,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1184,Z1184⟩,⟨Z1885,(zp false [9,23] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨Z2970,(zp false [17,18,54] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨(R Z510 u78 78),(zp true [31,41] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1325 30),(zp true [14,28,61] [] 0 0 (by decide)),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2242,(zp false [3,9,39] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3158,(zp false [18,54,63] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u38 38) u102 102),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1518,(zp true [22,25,62] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk113.1.1.2.1.1,(zp false [5,6,20] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3351,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 17 4 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z941,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨(R u30 (R u22 Z1539 22) 30),(R (R (zp true [22,37,62] [] 0 0 (by decide)) u38 38) u102 102),(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,17,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z190,(zb 55 0 (by decide)),Z190,Z190⟩,⟨(R Z1093 u86 86),(zp true [11,41,59] [] 0 0 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R (R Z1676 u80 80) u92 92),(zp true [31,59,62] [] 0 0 (by decide)),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨Z2813,(zp false [6,18,53] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨Z382,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z382,Z382⟩,⟨Z1232,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1232,Z1232⟩,⟨(R Z2044 u111 111),(zp false [20,57] [40] 1 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z579,(zp true [7,11,31] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1404,(zp true [14,59,62] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨(R u45 Z2312 45),(zp false [3,18,53] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3235,(zp false [20,33,39] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 24 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z985,(zp true [11,19,26] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1586,(R (R (zp true [25,35,37] [] 0 0 (by decide)) u38 38) u102 102),Z1586,Z1586⟩,⟨bk113.2.1.1.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zb 59 3 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u30 (R u22 Z1110 22) 30),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u38 38) u102 102),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u56 Z2845 56),(zp false [9,20,24] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [22,26] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1281,(zp true [14,19,35] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [51,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3074,(zp false [17,51,54] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1427,(zp true [19,26,41] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨(R u112 bk109.2.2.1.1.1 112),(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,⟨(R u56 Z3269 56),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1002,(zp true [11,22,61] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1607,(zp true [26,31,61] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨(R Z2675 u120 120),(zp false [5,24,53] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z331,(zp true [7,25] [16] 1 0 (by decide)),Z331,Z331⟩,⟨Z1167,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z1862,(zp false [5,33] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.2.2.1.1,(zp false [9,51,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z485,(R (R (zp true [26,37] [32] 0 1 (by decide)) u38 38) u102 102),Z485,Z485⟩,⟨(R u30 Z1313 30),(zp true [14,25,35] [] 0 0 (by decide)),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2225 43),(zp false [3,5,51] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk45.2.2.2.1.1,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z776 u111 111),(zp true [7,22,59] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1477,(R (R (zp true [19,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1477,Z1477⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R u112 Z3309 112),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩⟩,⟨⟨⟨Z172,(zb 42 2 (by decide)),Z172,Z172⟩,⟨Z1034,(zp true [11,28,59] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1625,(R (R (zp true [28,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1625,Z1625⟩,⟨Z2731,(zp false [5,39,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z351,(zp true [11,59] [32] 0 1 (by decide)),Z351,Z351⟩,⟨Z1188,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨Z1889,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1889,Z1889⟩,⟨Z2979,(zp false [17,20,30] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [35,61] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1343,(zp true [14,31,38] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3179,(zp false [20,23,51] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u38 38) u102 102),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u30 Z1523 30),(zp true [22,26,59] [] 0 0 (by decide)),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,6,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3357,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 18 2 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z959,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1574,(zp true [22,61,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,17,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 9 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u22 Z1098 22),(zp true [11,59,62] [] 0 0 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [35,37,59] [] 0 0 (by decide)) u38 38) u102 102),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2831,(zp false [6,23,63] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z389,(R (zp true [13,62] [16] 0 0 (by decide)) u78 78),Z389,Z389⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u38 38) u78 78) u102 102),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2049,(zp false [23,33] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨bk107.2.2.2.1.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1410 u92 92),(zp true [19,22,28] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.2.1.2,(zp false [3,20,30] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3246,(zp false [20,39,53] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 24 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z990,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u38 38) u102 102),Z990,Z990⟩,⟨Z1590,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u38 38) u102 102),Z1590,Z1590⟩,⟨Z2626,(zp false [5,23,24] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(zb 61 1 (by decide)),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u22 Z1114 22),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,5] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u56 Z2851 56),(zp false [9,23,24] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [22,37] [32] 0 1 (by decide)) u38 38) u102 102),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1287,(zp true [14,19,61] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨Z2176,(zp false [53,54] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z3078,(zp false [17,53,57] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨(R u30 Z688 30),(zp true [7,14,31] [] 0 0 (by decide)),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1431,(zp true [19,28,31] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3277,(zp false [23,33,53] [] 0 0 (by decide)),Z3277,Z3277⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 33 5 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1006,(zp true [11,25,35] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1611,(R (R (zp true [26,37,41] [] 0 0 (by decide)) u38 38) u102 102),Z1611,Z1611⟩,⟨(R Z2679 u120 120),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z336,(zp true [7,61] [32] 0 1 (by decide)),Z336,Z336⟩,⟨Z1176,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1176,Z1176⟩,⟨Z1870,(zp false [5,53] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.2.2.2.2.2,(zp false [9,54,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z499,(zp true [28,31] [32] 0 1 (by decide)),Z499,Z499⟩,⟨Z1317,(zp true [14,26,28] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,5,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.2.1.1,(zp false [18,39,51] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z782 16),(zp true [7,25,59] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1507,(zp true [19,38,62] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk113.1.1.1.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3319,(zp false [24,30,54] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z177,(m.conC 10 (by decide)),Z177,Z177⟩,⟨(R Z1039 u92 92),(zp true [11,31,41] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u16 Z1633 16),(zp true [28,61,62] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R (R Z2782 u86 86) u120 120),(zp false [5,51,63] [] 0 0 (by decide)),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1195,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1195,Z1195⟩,⟨bk109.1.2.1.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2990,(zp false [17,20,53] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [37,41] [32] 0 1 (by decide)) u38 38) u102 102),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R Z1356 u92 92) u94 94),(zp true [14,35,59] [] 0 0 (by decide)),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,17,33] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3196,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3196,Z3196⟩⟩,⟨⟨Z883,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u38 38) u102 102),Z883,Z883⟩,⟨(R u30 (R u22 Z1527 22) 30),(zp true [22,28,61] [] 0 0 (by decide)),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨Z2522,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩,⟨Z3412,(zp false [30,33,39] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
