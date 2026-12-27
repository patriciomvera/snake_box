import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s37888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2007157) (lf 7010501415318493364236) (lf 57349)) (node (lf 4093878293) (lf 3383707) (lf 8560145030894435418160) (lf 4093878293)) (node (lf 8929061900174174208146) (lf 6715398552731947221016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1071970524325265550) (lf 950340894362599432) (lf 1071970524325265550) (lf 1071970524325265550))) (node (node (lf 40134926082057) (lf 17249034485) (lf 8781388847497343172622) (lf 40134926082057)) (node (lf 127005338443943) (lf 116561319460892) (lf 1153049056546455612) (lf 127005338443943)) (node (lf 66524279136297) (lf 810743593928343580) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973286937) (lf 950356289538883622) (lf 5973286937) (lf 5973286937))) (node (node (lf 87420906365067) (lf 3326229) (lf 7010510435711887654948) (lf 87420906365067)) (node (lf 129205167055019) (lf 1144050657881211000) (lf 129205167055019) (lf 129205167055019)) (node (lf 105015911309471) (lf 7379517371482252951582) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315726437) (lf 1062965524495695952) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403111059) (lf 3408201) (lf 1044926379994873894) (lf 10403111059)) (node (lf 97318524510351) (lf 7379508356586416799760) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333745221) (lf 9371900847131911159852) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 792708304966385672) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1204363) (lf 16443547829) (lf 8707628891700623392780) (lf 1204363)) (node (lf 104464276177038) (lf 774708755769425936) (lf 1044932977064607794) (lf 104464276177038)) (node (lf 31339638464533) (lf 7822239225953552613400) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912791167120) (lf 950340894631034892) (lf 114912791167120) (lf 114912791167120))) (node (node (lf 110512261111941) (lf 141304358953199) (lf 882783596854083598) (lf 110512261111941)) (node (lf 57727112241189) (lf 900812295390167080) (lf 9445777908613570691140) (lf 57727112241189)) (node (lf 67624059232299) (lf 900819985864507420) (lf 67624059232299) (lf 67624059232299)) (node (lf 679963) (lf 950363986791481392) (lf 679963) (lf 679963))) (node (node (lf 7600770206283894702214) (lf 3227943) (lf 7010555471708161441828) (lf 7600770206283894702214)) (node (lf 59926403964941) (lf 774698303697944592) (lf 59926403964941) (lf 59926403964941)) (node (lf 516157) (lf 9371873817837565493278) (lf 516157) (lf 516157)) (node (lf 15906676901) (lf 630578718649188360) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136316053) (lf 3391829) (lf 9002803834970951778346) (lf 117110136316053)) (node (lf 131403384938639) (lf 9150485859658302554128) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502109321) (lf 7822347324439237607470) (lf 119310502109321) (lf 119310502109321)) (node (lf 8523735119) (lf 1044909887320424456) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 4630814725) (lf 2039929) (lf 855760899175546892) (lf 4630814725)) (node (lf 417827) (lf 89620398440472) (lf 127550328635448) (lf 417827)) (node (lf 134152566636692) (lf 9371900836136794882072) (lf 134152566636692) (lf 134152566636692)) (node (lf 102762974726248130400632852) (lf 950340894765252622) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 9597722763) (lf 17249067257) (lf 9002749779680795328532) (lf 9597722763)) (node (lf 57728185999369) (lf 1116999921649516590) (lf 57728185999369) (lf 57728185999369)) (node (lf 1126004372998078634) (lf 1144027563506122780) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778271) (lf 1153037515030003762) (lf 778271) (lf 778271))) (node (node (lf 1140957193) (lf 3227955) (lf 855774093315112996) (lf 1140957193)) (node (lf 130303739125925) (lf 7379409277394614468624) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663171) (lf 9150404808059149271080) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 666607515668217864) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671546515) (lf 3228003) (lf 7674728333653995716650) (lf 10671546515)) (node (lf 3288702993) (lf 927825091356753944) (lf 3288702993) (lf 3288702993)) (node (lf 1053955576127045770) (lf 9371873829932193398836) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1144045712428351662) (lf 8560172030501967134728) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 2617368583) (lf 1153058410315186392) (lf 7674728317161321299980) (lf 2617368583)) (node (lf 99517413499013) (lf 107213926793244) (lf 1071986461069115448) (lf 99517413499013)) (node (lf 135802505322675) (lf 819747494782369820) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777875) (lf 1044951121959649300) (lf 1777875) (lf 1777875))) (node (node (lf 774698310208405636) (lf 3260681) (lf 81367887446036) (lf 774698310208405636)) (node (lf 1044928033423917192) (lf 927848738104918074) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4228341815) (lf 7822194193255813709854) (lf 4228341815) (lf 4228341815)) (node (lf 1892581) (lf 129756532932668) (lf 1892581) (lf 1892581))) (node (node (lf 97316510998665) (lf 3244349) (lf 9445777891021384646692) (lf 97316510998665)) (node (lf 61026184060971) (lf 6715389541134645952528) (lf 61026184060971) (lf 61026184060971)) (node (lf 4899528711) (lf 7822230229749414133804) (lf 4899528711) (lf 4899528711)) (node (lf 1117020816129425608) (lf 9445471630853560107016) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 972861642219094152) (lf 3178869) (lf 96761050234928) (lf 972861642219094152)) (node (lf 63225610018867) (lf 6641584554839210524696) (lf 63225610018867) (lf 63225610018867)) (node (lf 100949364644900102929465358) (lf 9150512904345811009594) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8657903665) (lf 7674485122781442850828) (lf 8657903665) (lf 8657903665))))) (node (node (node (node (lf 155655) (lf 112434528969722038816768052) (lf 8707601870102859120652) (lf 155655)) (node (lf 85837127663780156267462668) (lf 3506559) (lf 8707746005082144538672) (lf 85837127663780156267462668)) (node (lf 31339638579237) (lf 7822203197156533583896) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465169) (lf 74772361183240) (lf 5436465169) (lf 5436465169))) (node (node (lf 79791760605869319544422404) (lf 140754267570412) (lf 8707628892800135020558) (lf 79791760605869319544422404)) (node (lf 127005875364007) (lf 139648916504604) (lf 1099009158747635772) (lf 127005875364007)) (node (lf 8120639541) (lf 927837185984806940) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 950367284655325222) (lf 16711885013) (lf 16711885013))) (node (node (lf 96216999387271) (lf 3359007) (lf 9445480653445977653284) (lf 96216999387271)) (node (lf 8633913990596238000266) (lf 6346364587667236257808) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 140200551866527) (lf 9371765731446508404766) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852630117) (lf 1071984262045827155) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801122323) (lf 3375437) (lf 8560226090190170095654) (lf 46732801122323)) (node (lf 131403519221927) (lf 6863008529720864587792) (lf 131403519221927) (lf 131403519221927)) (node (lf 99135754527523827993837576) (lf 9371756733043346669614) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1941613) (lf 8560081958509419560968) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1597587) (lf 8523817079) (lf 792710504258076684) (lf 1597587)) (node (lf 253981) (lf 878300893047848976) (lf 882803388063383602) (lf 253981)) (node (lf 64325524299813) (lf 7600896311467144855576) (lf 64325524299813) (lf 64325524299813)) (node (lf 679955) (lf 950357387305697292) (lf 679955) (lf 679955))) (node (node (lf 110512261243017) (lf 1153061709118619886) (lf 1071934784022216718) (lf 110512261243017)) (node (lf 31338833174537) (lf 954870334661230632) (lf 9003056057440805912656) (lf 31338833174537)) (node (lf 94902964506261946789871642) (lf 1144014369366392860) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728715) (lf 1044951123838697520) (lf 1728715) (lf 1728715))) (node (node (lf 7600842271574514024582) (lf 3457321) (lf 8707655926492527198244) (lf 7600842271574514024582)) (node (lf 33538393350157) (lf 837748699420655632) (lf 33538393350157) (lf 33538393350157)) (node (lf 499769) (lf 6420241649148895789096) (lf 499769) (lf 499769)) (node (lf 1892455) (lf 8559919828922833928200) (lf 1892455) (lf 1892455))) (node (node (lf 954862087250813074) (lf 3359063) (lf 1062942977796014122) (lf 954862087250813074)) (node (lf 8781442908838841073806) (lf 9371873810140984098832) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668906121) (lf 9372062977818008420398) (lf 128107668906121) (lf 128107668906121)) (node (lf 110621361574202983892762670) (lf 1152996279987929096) (lf 110621361574202983892762670) (lf 110621361574202983892762670)))) (node (node (node (lf 13221568645) (lf 113643749955258445950943320) (lf 855760899175579660) (lf 13221568645)) (node (lf 1466531) (lf 878297595049787416) (lf 140746078781496) (lf 1466531)) (node (lf 65424767508531) (lf 783713199668314140) (lf 65424767508531) (lf 65424767508531)) (node (lf 972894631594852500) (lf 116008006647822) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 10403045515) (lf 3195139) (lf 765693304540315668) (lf 10403045515)) (node (lf 92919941079177) (lf 1116991674574110772) (lf 92919941079177) (lf 92919941079177)) (node (lf 9224227823600260169882) (lf 6346436652957855711262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2097368) (lf 116011630624824) (lf 2097368) (lf 2097368))) (node (node (lf 5435957261) (lf 3506485) (lf 1062939679261163556) (lf 5435957261)) (node (lf 130304007577741) (lf 9371657637358869921808) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899512325) (lf 7822320299542938452008) (lf 4899512325) (lf 4899512325)) (node (lf 8121032805) (lf 9445399573259522048008) (lf 8121032805) (lf 8121032805))) (node (node (lf 12282159239) (lf 3260777) (lf 8781587021274110623786) (lf 12282159239)) (node (lf 401425) (lf 6198817661073102192664) (lf 401425) (lf 401425)) (node (lf 5436383245) (lf 9150422830154240180278) (lf 5436383245) (lf 5436383245)) (node (lf 8657952873) (lf 8781587002582412951560) (lf 8657952873) (lf 8657952873)))) (node (node (node (lf 11208302727) (lf 8523833451) (lf 8707800028486463782924) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 100066497314844) (lf 1062953972912341052) (lf 8412490009117514285188)) (node (lf 855784546461073558) (lf 954855485616750620) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728711) (lf 1153037513016737812) (lf 1728711) (lf 1728711))) (node (node (lf 94567463469188) (lf 3195149) (lf 1098959680723943444) (lf 94567463469188)) (node (lf 32438747504683) (lf 1144021520219095098) (lf 32438747504683) (lf 32438747504683)) (node (lf 4228309039) (lf 6862972508620426952734) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 140751649374268) (lf 1876131) (lf 1876131))) (node (node (lf 792713258540826760) (lf 3408193) (lf 765703200144965670) (lf 792713258540826760)) (node (lf 25841409253391) (lf 9150359758868735950864) (lf 25841409253391) (lf 25841409253391)) (node (lf 15503794375) (lf 9150404810258172526636) (lf 15503794375) (lf 15503794375)) (node (lf 1117020815994978472) (lf 7010510420318724866056) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1946378251) (lf 3252619) (lf 1062946276330897456) (lf 1946378251)) (node (lf 92487031301390908245950482) (lf 7600815246673852039192) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858300559) (lf 9372062984415078187066) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380159482921549872) (lf 6051198665889813790732) (lf 13577380159482921549872) (lf 13577380159482921549872))))) (node (node (node (node (lf 1138821) (lf 136905641320661) (lf 8560036924712169029644) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 89619861569552) (lf 9445669811227397324848) (lf 86441664369572064459407374)) (node (lf 33538661834773) (lf 6862999526919656341528) (lf 33538661834773) (lf 33538661834773)) (node (lf 663625) (lf 950363984107126792) (lf 663625) (lf 663625))) (node (node (lf 92918464454791) (lf 17181868268) (lf 8560081961807954444302) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 927831144039825438) (lf 8707908142365311565886) (lf 8486322024707362447522)) (node (lf 8120639513) (lf 819754091852234780) (lf 8120639513) (lf 8120639513)) (node (lf 1777817) (lf 1071972720931880998) (lf 1777817) (lf 1777817))) (node (node (lf 96217938911371) (lf 3178789) (lf 7010528450110397169700) (lf 96217938911371)) (node (lf 33538393350187) (lf 6862873421732043227152) (lf 33538393350187) (lf 33538393350187)) (node (lf 140200551768223) (lf 9150422816960100646942) (lf 140200551768223) (lf 140200551768223)) (node (lf 7852564517) (lf 1071986467847127148) (lf 7852564517) (lf 7852564517))) (node (node (lf 83417800140907063963435012) (lf 3490125) (lf 9445777892120896274470) (lf 83417800140907063963435012)) (node (lf 105015105904807) (lf 9150404794865009737744) (lf 105015105904807) (lf 105015105904807)) (node (lf 128106595147973) (lf 9371765740242601426990) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726061) (lf 801715504221143048) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1409359877) (lf 16712130791) (lf 8560081960708442816524) (lf 1409359877)) (node (lf 1946361873) (lf 900827137522073616) (lf 8781505960878864318514) (lf 1946361873)) (node (lf 93091568025198314593222676) (lf 7600959361861928157208) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728659) (lf 950367282910494732) (lf 1728659) (lf 1728659))) (node (node (lf 7379454317793297612932) (lf 1148555360443678910) (lf 8781695092272004923406) (lf 7379454317793297612932)) (node (lf 26940786647049) (lf 1116999921515298860) (lf 9445804950002544263272) (lf 26940786647049)) (node (lf 94905178124557991190806554) (lf 1116994970222805020) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1663131) (lf 116010422566962) (lf 1663131) (lf 1663131))) (node (node (lf 26939175854093) (lf 3260715) (lf 801730897652367396) (lf 26939175854093)) (node (lf 59927477723173) (lf 1116971880478375952) (lf 59927477723173) (lf 59927477723173)) (node (lf 466993) (lf 7600833269868454576168) (lf 466993) (lf 466993)) (node (lf 16040927463) (lf 639585917635510280) (lf 16040927463) (lf 16040927463))) (node (node (lf 1237015) (lf 3391835) (lf 936842186350624810) (lf 1237015)) (node (lf 1450033) (lf 711652306021744664) (lf 1450033) (lf 1450033)) (node (lf 8560262138234951729288) (lf 9371765743541136310324) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203773452495) (lf 1044909887320457224) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 11074183301) (lf 113643749955257345633878072) (lf 1062926485121630220) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 927848735823216664) (lf 1071961172301299768) (lf 88255274378863047984037892)) (node (lf 34638307680295) (lf 900806791724777500) (lf 34638307680295) (lf 34638307680295)) (node (lf 974937) (lf 950350790772703252) (lf 974937) (lf 974937))) (node (node (lf 13624500363) (lf 3285391) (lf 8560081965106489327636) (lf 13624500363)) (node (lf 128104447402121) (lf 927848737836482614) (lf 128104447402121) (lf 128104447402121)) (node (lf 33539064504349) (lf 7600815249972386922526) (lf 33539064504349) (lf 33539064504349)) (node (lf 876645) (lf 130856044576824) (lf 876645) (lf 876645))) (node (node (lf 44533509398537) (lf 3506487) (lf 8560145024297365651492) (lf 44533509398537)) (node (lf 8707655931444491223180) (lf 6715371526736136437776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1026937276696404162) (lf 9371900844932887904296) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500509225) (lf 738665109437841416) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3825410069) (lf 3285391) (lf 8781713122063677227050) (lf 3825410069)) (node (lf 97318390276241) (lf 6715326495137909162008) (lf 97318390276241) (lf 97318390276241)) (node (lf 7315431437) (lf 9371846809433940754486) (lf 7315431437) (lf 7315431437)) (node (lf 8657952817) (lf 8781695088973470040072) (lf 8657952817) (lf 8657952817)))) (node (node (node (lf 13355835527) (lf 2056435) (lf 9003056020057410568204) (lf 13355835527)) (node (lf 30239724216359) (lf 109955994902556) (lf 1062957271447273532) (lf 30239724216359)) (node (lf 1107989974220062870) (lf 810742494416699420) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1630359) (lf 116009483042852) (lf 1630359) (lf 1630359))) (node (node (lf 43432789811215) (lf 3162383) (lf 1098959680723976212) (lf 43432789811215)) (node (lf 90068884478223274941366282) (lf 1144024269602144328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8523341871) (lf 9150368773764572102686) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1062965523287736382) (lf 1892515) (lf 1892515))) (node (node (lf 936845489248239752) (lf 3522881) (lf 7674638259462424887334) (lf 936845489248239752)) (node (lf 61026049810447) (lf 6862972500923845558288) (lf 61026049810447) (lf 61026049810447)) (node (lf 15503777927) (lf 9150422824656682041388) (lf 15503777927) (lf 15503777927)) (node (lf 8255266859) (lf 8781397851398063046664) (lf 8255266859) (lf 8255266859))) (node (node (lf 10671579275) (lf 3449251) (lf 855780690384879664) (lf 10671579275)) (node (lf 102816485367955) (lf 6715389545532692463640) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532717255) (lf 9372062992111659581512) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 7231790286609372577804) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1138823) (lf 16712114389) (lf 7010528436916257636364) (lf 1138823)) (node (lf 105014031999119) (lf 734173610343907344) (lf 8781713125362212110384) (lf 105014031999119)) (node (lf 64324987412501) (lf 9371756720948718764056) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448521) (lf 936823495659749384) (lf 14027448521) (lf 14027448521))) (node (node (lf 110512261111943) (lf 115457138711704186097745982) (lf 855761998687174670) (lf 110512261111943)) (node (lf 1384489) (lf 1144001175226703902) (lf 8560226106682844512324) (lf 1384489)) (node (lf 34638710399019) (lf 954862082686615580) (lf 34638710399019) (lf 34638710399019)) (node (lf 761939) (lf 116009885728810) (lf 761939) (lf 761939))) (node (node (lf 113810124955783) (lf 3309861) (lf 8781415881189735350308) (lf 113810124955783)) (node (lf 24741897609229) (lf 9150269686876188377104) (lf 24741897609229) (lf 24741897609229)) (node (lf 1144019321196232862) (lf 9150485867354883948574) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15638241477) (lf 6051162634893771505672) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108257235091) (lf 3457359) (lf 7231916403891613597738) (lf 117108257235091)) (node (lf 131404458746027) (lf 7822257235954015617040) (lf 131404458746027) (lf 131404458746027)) (node (lf 119311039013061) (lf 9371783754641110941742) (lf 119311039013061) (lf 119311039013061)) (node (lf 8523735147) (lf 74770817679368) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 2483134469) (lf 17114783975) (lf 9445525676248111906828) (lf 2483134469)) (node (lf 1297053187236364304) (lf 1116982327450206224) (lf 9445831941913494585394) (lf 1297053187236364304)) (node (lf 134702322458773) (lf 7822347312344609701912) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 1044912086343999500) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 1006739467) (lf 1056895) (lf 6567779561946705330196) (lf 1006739467)) (node (lf 57727112224777) (lf 878304193596047406) (lf 57727112224777) (lf 57727112224777)) (node (lf 138001528610987) (lf 1117002666804314140) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820701) (lf 950373882530496562) (lf 6241820701) (lf 6241820701))) (node (node (lf 44531361898505) (lf 3457327) (lf 1044925280483213348) (lf 44531361898505)) (node (lf 97318390292645) (lf 6420178585559972954128) (lf 97318390292645) (lf 97318390292645)) (node (lf 581699) (lf 9150368779262130241576) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 8707502788712033533960) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268893331) (lf 3318163) (lf 1098971775351881770) (lf 10268893331)) (node (lf 401455) (lf 810731499300290584) (lf 401455) (lf 401455)) (node (lf 647243) (lf 7600959377255090946100) (lf 647243) (lf 647243)) (node (lf 1144045712696983758) (lf 1152996279987961864) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 1105927) (lf 9445854497302812360920) (lf 7674701295563557027852) (lf 1105927)) (node (lf 95119098552453) (lf 107212987154460) (lf 1071971067906097208) (lf 95119098552453)) (node (lf 93696104703966975552176150) (lf 1144001175226662940) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974919) (lf 116008409333780) (lf 974919) (lf 974919))) (node (node (lf 3020136461) (lf 3514795) (lf 9445525680646158417940) (lf 3020136461)) (node (lf 128104984289417) (lf 1144014371850010678) (lf 128104984289417) (lf 128104984289417)) (node (lf 4094009373) (lf 6420241643651337650206) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 116011630624828) (lf 942183) (lf 942183))) (node (node (lf 114908697059469) (lf 3277113) (lf 8707800041680603316260) (lf 114908697059469)) (node (lf 1433647) (lf 7822176171160722800656) (lf 1433647) (lf 1433647)) (node (lf 1026937276495052932) (lf 7600842279266732589100) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608430249) (lf 7674584199774221926408) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 84122774184073) (lf 3441009) (lf 801737494722134064) (lf 84122774184073)) (node (lf 97318323159184) (lf 7822131139562495524888) (lf 97318323159184) (lf 97318323159184)) (node (lf 1695823) (lf 9372062982216054931510) (lf 1695823) (lf 1695823)) (node (lf 7315726385) (lf 6272532573176966791180) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 1122313) (lf 17114816747) (lf 666610814203101198) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 113260637044764) (lf 1071971067906097212) (lf 88859811120682653817520134)) (node (lf 3825655849) (lf 927836086473162780) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 1044951123033391140) (lf 5973385289) (lf 5973385289))) (node (node (lf 43433863667727) (lf 3457297) (lf 8781713109969049321492) (lf 43433863667727)) (node (lf 96218878664843) (lf 1144027568137027662) (lf 96218878664843) (lf 96218878664843)) (node (lf 69823216705567) (lf 7600869293167915466782) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990851) (lf 1062965523690389572) (lf 1990851) (lf 1990851))) (node (node (lf 3422773267) (lf 3227973) (lf 1062940778772758566) (lf 3422773267)) (node (lf 91277957943850287122169870) (lf 9150368766067990708240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 40136939708425) (lf 9371846803936382615596) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 7231889363602151653384) (lf 15906726091) (lf 15906726091))) (node (node (lf 837756402512576650) (lf 3187075) (lf 1062946276330930224) (lf 837756402512576650)) (node (lf 133603213631667) (lf 7822194189957278826520) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071971074416656582) (lf 9372062998708729348180) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16577896691) (lf 6272631652368769122316) (lf 16577896691) (lf 16577896691)))))) (node (node (node (node (node (lf 90117) (lf 66528306159701) (lf 7231862344203410636812) (lf 90117)) (node (lf 4093878285) (lf 3408255) (lf 8707718983484380266544) (lf 4093878285)) (node (lf 8929061901273685835922) (lf 6862972505321892069400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1712209) (lf 950350789967396872) (lf 1712209) (lf 1712209))) (node (node (lf 79790579942186610048679940) (lf 17249034477) (lf 747675607495917582) (lf 79790579942186610048679940)) (node (lf 100616656707719) (lf 136350381572124) (lf 1071986461069115452) (lf 100616656707719)) (node (lf 66524279136281) (lf 819750793317302300) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901657) (lf 950357389050527782) (lf 8120901657) (lf 8120901657))) (node (node (lf 96216999387275) (lf 3424537) (lf 7674593222366639472676) (lf 96216999387275)) (node (lf 6862972516324592599178) (lf 684626310076760080) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140200551866551) (lf 7600878300367170224158) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852597349) (lf 1071972723750453328) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013756563) (lf 3424585) (lf 1062940778772791334) (lf 12013756563)) (node (lf 131403519221931) (lf 7600869285471334072336) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729259970569) (lf 9372062976718496792620) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 792708305234821128) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 1335435) (lf 16443416757) (lf 8781415867995595816972) (lf 1335435)) (node (lf 855771350710796430) (lf 878296495001272336) (lf 1071954575231483954) (lf 855771350710796430)) (node (lf 64325255864357) (lf 9150404799263056248856) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 950349690724188172) (lf 1728595) (lf 1728595))) (node (node (lf 92919001391241) (lf 141304358953151) (lf 936826793187835918) (lf 92919001391241)) (node (lf 31339370061863) (lf 900827139132686376) (lf 9003074065242245660740) (lf 31339370061863)) (node (lf 34638576115755) (lf 927841584031383580) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 950367285326413872) (lf 1007691) (lf 1007691))) (node (node (lf 7600842263877932630150) (lf 3260711) (lf 7231916400593078714404) (lf 7600842263877932630150)) (node (lf 33538393350181) (lf 783705503086903312) (lf 33538393350181) (lf 33538393350181)) (node (lf 516153) (lf 9150539910550412492830) (lf 516153) (lf 516153)) (node (lf 16443547845) (lf 7010393326728413020168) (lf 16443547845) (lf 16443547845))) (node (node (lf 117110136283269) (lf 3473749) (lf 9445525692740786323498) (lf 117110136283269)) (node (lf 131404458745999) (lf 9371846788543219826704) (lf 131404458745999) (lf 131404458745999)) (node (lf 128106595131529) (lf 9150512897748741242926) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735087) (lf 1062924286098341896) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 9463472261) (lf 66528306077753) (lf 1044912086343680012) (lf 9463472261)) (node (lf 1351843) (lf 83567380234264) (lf 129749620326456) (lf 1351843)) (node (lf 1499191) (lf 9372062965723380514840) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 950349690858405902) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 10403029131) (lf 2105593) (lf 9445471637450629873684) (lf 10403029131)) (node (lf 89464347826477860678582280) (lf 1144009973803499566) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1126004372998078618) (lf 1117009263874179100) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248755921) (lf 14160461880) (lf 17248755921) (lf 17248755921))) (node (node (lf 26939175837705) (lf 3309875) (lf 882795691481989156) (lf 26939175837705)) (node (lf 130303739125901) (lf 7600770206279531741200) (lf 130303739125901) (lf 130303739125901)) (node (lf 1613893) (lf 7822257249148155150376) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 7674512142180183867400) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12282159251) (lf 3309923) (lf 8560172049193664806954) (lf 12282159251)) (node (lf 3288670225) (lf 954846689523630104) (lf 3288670225) (lf 3288670225)) (node (lf 7315480645) (lf 9372062981116543303732) (lf 7315480645) (lf 7315480645)) (node (lf 7449976937) (lf 8781532959386884407304) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 4764852231) (lf 1153058410180968664) (lf 8560172032700990390284) (lf 4764852231)) (node (lf 125906229502117) (lf 107214061027356) (lf 1099008059235991608) (lf 125906229502117)) (node (lf 135801968418983) (lf 837761893560287260) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777863) (lf 1062965520469164052) (lf 1777863) (lf 1777863))) (node (node (lf 79174300680324) (lf 3293449) (lf 1044916484390191124) (lf 79174300680324)) (node (lf 1044931881915957384) (lf 1116994973108994106) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 4228341807) (lf 9150359766565317345310) (lf 4228341807) (lf 4228341807)) (node (lf 1925349) (lf 130849266360380) (lf 1925349) (lf 1925349))) (node (node (lf 114908697043081) (lf 3277117) (lf 8781713118765142343716) (lf 114908697043081)) (node (lf 34637904994343) (lf 6862963493724590800912) (lf 34637904994343) (lf 34637904994343)) (node (lf 6912860231) (lf 9150395803058917769260) (lf 6912860231) (lf 6912860231)) (node (lf 1117020816129425576) (lf 6494001586253917896712) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 118757524684936) (lf 3195253) (lf 855780690384846896) (lf 118757524684936)) (node (lf 63225878470707) (lf 6715371531134182948888) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644900102929432590) (lf 9371873833230728282170) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7047094321) (lf 8559928838321111941132) (lf 7047094321) (lf 7047094321))))) (node (node (node (node (lf 155659) (lf 13724904574675183108148) (lf 8781388846397831544844) (lf 155659)) (node (lf 1302559) (lf 3539327) (lf 8560226095687728234544) (lf 1302559)) (node (lf 31339638579221) (lf 9150368770466037219352) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465225) (lf 116007603994632) (lf 5436465225) (lf 5436465225))) (node (node (lf 79791760605869320014209030) (lf 17181917428) (lf 8781415869095107444750) (lf 79791760605869320014209030)) (node (lf 127005338427527) (lf 139646432993308) (lf 1153055653616320572) (lf 127005338427527)) (node (lf 66524279119897) (lf 954858784151683100) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564368537) (lf 950373881725190182) (lf 14564368537) (lf 14564368537))) (node (node (lf 96217938927759) (lf 3473695) (lf 6494019616045590200356) (lf 96217938927759)) (node (lf 8633913991695749628042) (lf 6420151563962208682000) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 105015642808479) (lf 7379535385880762466334) (lf 105015642808479) (lf 105015642808479)) (node (lf 7315693637) (lf 1071984268823871592) (lf 7315693637) (lf 7315693637))) (node (node (lf 46731190542357) (lf 3391821) (lf 8707800042780114944038) (lf 46731190542357)) (node (lf 105015240155279) (lf 7379517363785671557136) (lf 105015240155279) (lf 105015240155279)) (node (lf 99135754527527676485877768) (lf 6863008546213539004462) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 893035) (lf 8707655911099364409352) (lf 893035) (lf 893035)))) (node (node (node (lf 7158066364012550996100) (lf 8121147447) (lf 7010555458514021908492) (lf 7158066364012550996100)) (node (lf 2080579601) (lf 837759150552727568) (lf 1062947375842558002) (lf 2080579601)) (node (lf 64325524299797) (lf 7822257240352062128152) (lf 64325524299797) (lf 64325524299797)) (node (lf 1745107) (lf 116007872430092) (lf 1745107) (lf 1745107))) (node (node (lf 6198790635083801870468) (lf 1153061709118619838) (lf 8781505941087655018510) (lf 6198790635083801870468)) (node (lf 57728185999399) (lf 1116985077504344104) (lf 9445777915210640457808) (lf 57728185999399)) (node (lf 94905178124558541550665770) (lf 900822184887795740) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056403) (lf 1062965522348212272) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 3162411) (lf 9002803831672416895012) (lf 1187857)) (node (lf 59927477755949) (lf 900799095143366672) (lf 59927477755949) (lf 59927477755949)) (node (lf 8657543225) (lf 6715389554328785485864) (lf 8657543225) (lf 8657543225)) (node (lf 7449944167) (lf 8707493781512778776584) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822230218758660702340) (lf 3424599) (lf 1071950177184972842) (lf 7822230218758660702340)) (node (lf 8781505959783715651726) (lf 9150539902853831098384) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262142083443769540) (lf 6863008549512073887796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203773485263) (lf 855758700152324104) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 10000375941) (lf 113643749955258445950943288) (lf 882782497342455820) (lf 10000375941)) (node (lf 1351717) (lf 878301993096364056) (lf 882809985133166648) (lf 1351717)) (node (lf 34638441930791) (lf 810734797835190300) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098997070630109332) (lf 116008006680590) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 11476787339) (lf 3219847) (lf 6567833605142233874452) (lf 11476787339)) (node (lf 128104447402149) (lf 1116999922052169780) (lf 128104447402149) (lf 128104447402149)) (node (lf 4094124085) (lf 6715371534432717832222) (lf 4094124085) (lf 4094124085)) (node (lf 2097360) (lf 116012436029496) (lf 2097360) (lf 2097360))) (node (node (lf 44533509398541) (lf 3522869) (lf 1071946878650122276) (lf 44533509398541)) (node (lf 130303739076749) (lf 6346436645261274316816) (lf 130303739076749) (lf 130303739076749)) (node (lf 97926681115941660810297348) (lf 9371846801737359360040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121032777) (lf 6125057697579801018376) (lf 8121032777) (lf 8121032777))) (node (node (lf 6715326495144419672198) (lf 3309929) (lf 8707908131370195288106) (lf 6715326495144419672198)) (node (lf 97318524526761) (lf 6346391613663047041048) (lf 97318524526761) (lf 97318524526761)) (node (lf 7315529741) (lf 9371783759039157452854) (lf 7315529741) (lf 7315529741)) (node (lf 7449944145) (lf 9002947931467330224136) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 13355786375) (lf 8523833403) (lf 8781587004781436207116) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 107214597963804) (lf 1071961172301299772) (lf 8412526037914533249156)) (node (lf 1107989974220161190) (lf 1116985074618007580) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023635) (lf 950350791846445092) (lf 2023635) (lf 2023635))) (node (node (lf 94567664820356) (lf 3244301) (lf 1153002877057695764) (lf 94567664820356)) (node (lf 58827831877675) (lf 927851487487967304) (lf 58827831877675) (lf 58827831877675)) (node (lf 4228309023) (lf 7379481342685233922078) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 950373883335802942) (lf 1925351) (lf 1925351))) (node (node (lf 936828446616682632) (lf 3440961) (lf 792724797640802342) (lf 936828446616682632)) (node (lf 61026049810471) (lf 9371720687753653223440) (lf 61026049810471) (lf 61026049810471)) (node (lf 13490512007) (lf 9371765739143089799212) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 7674593206973476683784) (lf 1925227) (lf 1925227))) (node (node (lf 3959660571) (lf 3375481) (lf 1071953475719856176) (lf 3959660571)) (node (lf 92487031319405306755432466) (lf 7822176175558769311768) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405666967751) (lf 9371873840927309676616) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380159482921353264) (lf 6272559594774731063308) (lf 13577380159482921353264) (lf 13577380159482921353264))))) (node (node (node (node (lf 1204357) (lf 16443662549) (lf 6494019602851450667020) (lf 1204357)) (node (lf 87421577519247) (lf 79169333723152) (lf 8707908134668730171440) (lf 87421577519247)) (node (lf 64325524299827) (lf 7379508360984463310872) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436416017) (lf 950367282642059272) (lf 5436416017) (lf 5436416017))) (node (node (lf 110510650499207) (lf 2089087) (lf 8781442890692871716878) (lf 110510650499207)) (node (lf 8486285992611741450374) (lf 927848736225869854) (lf 8781695118660283990078) (lf 8486285992611741450374)) (node (lf 66524279021593) (lf 837768490630152220) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885001) (lf 1098994318696153126) (lf 16711885001) (lf 16711885001))) (node (node (lf 113810124955787) (lf 3195173) (lf 7674611236765148987428) (lf 113810124955787)) (node (lf 26941055131661) (lf 7379382255796850196496) (lf 26941055131661) (lf 26941055131661)) (node (lf 860289795624386718) (lf 9371783745845017919518) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778560549) (lf 1099008065611399276) (lf 6778560549) (lf 6778560549))) (node (node (lf 83418980840616371454885892) (lf 3359055) (lf 792726996664057898) (lf 83418980840616371454885892)) (node (lf 96218744414351) (lf 9371765723749927010320) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035271) (lf 7379535394676855488558) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676909) (lf 801715504489578504) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 2483101701) (lf 16712130743) (lf 8707655913298387664908) (lf 2483101701)) (node (lf 237593) (lf 927848735286345744) (lf 8707908135768241799218) (lf 237593)) (node (lf 99517816152213) (lf 7822320290746845429784) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 950373879980359692) (lf 1744981) (lf 1744981))) (node (node (lf 7379454317793767399558) (lf 2105473) (lf 9445777878926756741134) (lf 7379454317793767399558)) (node (lf 57727649128485) (lf 1144008874291871788) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015911276715) (lf 1144016568389681180) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056347) (lf 116010422599730) (lf 2056347) (lf 2056347))) (node (node (lf 44531361898509) (lf 3309867) (lf 9002812838871671652388) (lf 44531361898509)) (node (lf 59926403915789) (lf 1143993478645252112) (lf 59926403915789) (lf 59926403915789)) (node (lf 8657510449) (lf 9150359772062875484200) (lf 8657510449) (lf 8657510449)) (node (lf 16577798375) (lf 639585917903945736) (lf 16577798375) (lf 16577798375))) (node (node (lf 2080579607) (lf 3440987) (lf 1044928579018129450) (lf 2080579607)) (node (lf 3288719401) (lf 756688302966538264) (lf 3288719401) (lf 3288719401)) (node (lf 8560262142083443769480) (lf 7379535397975390371892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203773452463) (lf 1062924286098374664) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 13221666949) (lf 141303956300009) (lf 1071933684510588940) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 1116999920173121560) (lf 1153025966801928248) (lf 88255274414891845003001860)) (node (lf 93694038668630720082395158) (lf 927828389891653660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729111) (lf 950356288330924052) (lf 729111) (lf 729111))) (node (node (lf 7453250302387237781643) (lf 3293443) (lf 8707655917696434176020) (lf 7453250302387237781643)) (node (lf 97318121808009) (lf 954863187500105782) (lf 97318121808009) (lf 97318121808009)) (node (lf 33539064438813) (lf 7822176178857304195102) (lf 33539064438813) (lf 33539064438813)) (node (lf 942181) (lf 134154579509304) (lf 942181) (lf 942181))) (node (node (lf 82209907429028706310520840) (lf 3522871) (lf 8707718976887310499876) (lf 82209907429028706310520840)) (node (lf 1062946280693907596) (lf 6862945479326081286160) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 954873085387358340) (lf 9372062974519473537064) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108807751456828358694338600) (lf 738665109706276872) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 31337759285257) (lf 3342703) (lf 9003074050948594499626) (lf 31337759285257)) (node (lf 97318457409704) (lf 6862900447727854010392) (lf 97318457409704) (lf 97318457409704)) (node (lf 12249124504285802479684) (lf 9150512902146787754038) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7449747505) (lf 9003056017858387312648) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 11208417415) (lf 2056427) (lf 9445777877827245113356) (lf 11208417415)) (node (lf 88858040197222780681601030) (lf 109962102112284) (lf 1071964470836232252) (lf 88858040197222780681601030)) (node (lf 3825655861) (lf 819749693805658140) (lf 3825655861) (lf 3825655861)) (node (lf 2023575) (lf 116009483075620) (lf 2023575) (lf 2023575))) (node (node (lf 43433863553039) (lf 3211535) (lf 1153002877057728532) (lf 43433863553039)) (node (lf 90068884532266470469812234) (lf 954876383787122766) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8523341855) (lf 9371729702649489375262) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1071972722542493758) (lf 1990891) (lf 1990891))) (node (node (lf 1204243) (lf 3547567) (lf 8560081975002093977638) (lf 1204243)) (node (lf 34637770711055) (lf 7379481334988652527632) (lf 34637770711055) (lf 34637770711055)) (node (lf 8486430125394151096454) (lf 9371783753541599313964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 6494019600652427411464) (lf 7181262891) (lf 7181262891))) (node (node (lf 12550660251) (lf 3473785) (lf 882802288551755824) (lf 12550660251)) (node (lf 133603213615283) (lf 6862963498122637312024) (lf 133603213615283) (lf 133603213615283)) (node (lf 113813078204559) (lf 9150539936938691559502) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255348851) (lf 8559955859918876213260) (lf 8255348851) (lf 8255348851))))) (node (node (node (node (lf 1204359) (lf 16712114357) (lf 7231889365801174908940) (lf 1204359)) (node (lf 87421510402190) (lf 711647910458277904) (lf 9003074054247129382960) (lf 87421510402190)) (node (lf 33538930286629) (lf 6863008534118911098904) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858284177) (lf 1044951121154342920) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 84122371432581) (lf 115457138711701987074490430) (lf 936826793187803150) (lf 84122371432581)) (node (lf 26940786663461) (lf 1144001175226966046) (lf 8707800059272789360708) (lf 26940786663461)) (node (lf 33539064487979) (lf 1116991671687872540) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 950357389721616432) (lf 1007709) (lf 1007709))) (node (node (lf 113811198697607) (lf 3326245) (lf 9445498667844487168036) (lf 113811198697607)) (node (lf 59926403964965) (lf 9371630615761105649680) (lf 59926403964965) (lf 59926403964965)) (node (lf 1144019320927797406) (lf 9371846796239801221150) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15638241445) (lf 6272523563778688778248) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283283) (lf 3490127) (lf 7674638261661448142890) (lf 117110136283283)) (node (lf 131403384971407) (lf 9150422809263519252496) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035269) (lf 7822320302841473335342) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960527) (lf 855758700152291336) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 4630618117) (lf 17114783927) (lf 801717703512834060) (lf 4630618117)) (node (lf 303139) (lf 1116999919636250640) (lf 104457765879864) (lf 303139)) (node (lf 99517749035156) (lf 9150512885654113337368) (lf 99517749035156) (lf 99517749035156)) (node (lf 64327135043605) (lf 1062965519932293132) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 2885787659) (lf 1056889) (lf 738671706507608084) (lf 2885787659)) (node (lf 31339370061833) (lf 900827139535339566) (lf 31339370061833) (lf 31339370061833)) (node (lf 102816351084699) (lf 1144024264971190300) (lf 102816351084699) (lf 102816351084699)) (node (lf 761885) (lf 1044951123972915250) (lf 761885) (lf 761885))) (node (node (lf 3288473615) (lf 3522863) (lf 1062939679261130788) (lf 3288473615)) (node (lf 97318390292621) (lf 6641539514444890226704) (lf 97318390292621) (lf 97318390292621)) (node (lf 614467) (lf 9371729708147047514152) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 9445372551661757775880) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671562903) (lf 3514795) (lf 1153014971685634090) (lf 10671562903)) (node (lf 3288719377) (lf 819738698689249304) (lf 3288719377) (lf 3288719377)) (node (lf 15772278987) (lf 9150485879449511854132) (lf 15772278987) (lf 15772278987)) (node (lf 1144045712696983726) (lf 7674701293364533772296) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 1006706695) (lf 1153058410315284712) (lf 8560145011103226118156) (lf 1006706695)) (node (lf 125905692598437) (lf 92369915805724) (lf 1062977062656868408) (lf 125905692598437)) (node (lf 93696104730989123407757334) (lf 774711497837576220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 581655) (lf 950363984912433172) (lf 581655) (lf 581655))) (node (node (lf 80999653353768227677749252) (lf 3178761) (lf 801722101559345172) (lf 80999653353768227677749252)) (node (lf 792726454291169416) (lf 900822190994817082) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 33538661785629) (lf 6715389548831227346974) (lf 33538661785629) (lf 33538661785629)) (node (lf 942187) (lf 116012436029500) (lf 942187) (lf 942187))) (node (node (lf 97316511015049) (lf 3391803) (lf 8781587017975575740452) (lf 97316511015049)) (node (lf 26941189349415) (lf 9150341744470226436112) (lf 26941189349415) (lf 26941189349415)) (node (lf 1630279) (lf 7822203208151649861676) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 8560027915313891016712) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 84122707067016) (lf 3457393) (lf 8560090987698906873904) (lf 84122707067016)) (node (lf 1466419) (lf 9150296712871999160344) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 9150485882748046737466) (lf 61028331806735) (lf 61028331806735)) (node (lf 8657936465) (lf 6493893502061884063756) (lf 8657936465) (lf 8657936465)))) (node (node (node (lf 22541666230281) (lf 17114816699) (lf 6272631653468280750094) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 113254932701212) (lf 1098992666072973372) (lf 88859811120685952352403462)) (node (lf 3825655833) (lf 954857684640038940) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 1062965521542905892) (lf 8120901717) (lf 8120901717))) (node (node (lf 81604190059559036492267526) (lf 3178773) (lf 6494001601647080685604) (lf 81604190059559036492267526)) (node (lf 129204361732267) (lf 1117009268907638868) (lf 129204361732267) (lf 129204361732267)) (node (lf 69823216672815) (lf 9150395795362336374814) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990819) (lf 1071972722945146948) (lf 1990819) (lf 1990819))) (node (node (lf 10134659219) (lf 3260741) (lf 1071947978161717286) (lf 10134659219)) (node (lf 91277957943850287122137102) (lf 9371729694952907980816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729259986953) (lf 9150512896649229615148) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 7674611221371986198536) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944730714125) (lf 3219847) (lf 1071953475719888944) (lf 15944730714125)) (node (lf 6863008549520194945170) (lf 9150359763266782461976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 936862535504150670) (lf 116010288668720) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443662515) (lf 6493992581253686394892) (lf 16443662515) (lf 16443662515)))))) (node (node (node (node (node (lf 155653) (lf 66528305913909) (lf 7674584201973245181964) (lf 155653)) (node (lf 6241361933) (lf 3441023) (lf 8781505959779352690736) (lf 6241361933)) (node (lf 1482805) (lf 7379481339386699038744) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 950356287525617672) (lf 5436465225) (lf 5436465225))) (node (node (lf 79791760533807327459983364) (lf 16846332141) (lf 765690006005432334) (lf 79791760533807327459983364)) (node (lf 127005875314855) (lf 136352529055772) (lf 1099008059235991612) (lf 127005875314855)) (node (lf 3825639465) (lf 837765192095219740) (lf 3825639465) (lf 3825639465)) (node (lf 1777877) (lf 116009617260582) (lf 1777877) (lf 1777877))) (node (node (lf 113809185431691) (lf 3391773) (lf 8560036937906308562980) (lf 113809185431691)) (node (lf 8633913991695816810658) (lf 5829855753602429288464) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 105015911243935) (lf 7822239229252087496734) (lf 105015911243935) (lf 105015911243935)) (node (lf 7047258181) (lf 1098994321514725456) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 3457353) (lf 1071947978161750054) (lf 7748434236364146507923)) (node (lf 105015240155303) (lf 9150395787665754980368) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874249) (lf 7600869301964008489006) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 7010555456314998652936) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1597579) (lf 9150688575524852891828) (lf 9445498654650347634700) (lf 1597579)) (node (lf 2080612377) (lf 878297594512916496) (lf 1098976173398360114) (lf 2080612377)) (node (lf 64325255864341) (lf 9371765728147973521432) (lf 64325255864341) (lf 64325255864341)) (node (lf 696403) (lf 950350790235832332) (lf 696403) (lf 696403))) (node (node (lf 110511187435657) (lf 141304358887615) (lf 1044913185855340558) (lf 110511187435657)) (node (lf 26940786663433) (lf 927833893154439208) (lf 8707908152260916215888) (lf 26940786663433)) (node (lf 34638576050203) (lf 954863182198259740) (lf 34638576050203) (lf 34638576050203)) (node (lf 1007643) (lf 950373882396278832) (lf 1007643) (lf 1007643))) (node (node (lf 7600842271574581174410) (lf 3309863) (lf 7674638258362913259556) (lf 7600842271574581174410)) (node (lf 26941055082509) (lf 810727101253779472) (lf 26941055082509) (lf 26941055082509)) (node (lf 516145) (lf 9371900839435329765406) (lf 516145) (lf 516145)) (node (lf 16443547813) (lf 7231754255613330292744) (lf 16443547813) (lf 16443547813))) (node (node (lf 810731505810817156) (lf 3490133) (lf 93462515351594) (lf 810731505810817156)) (node (lf 7010555477762724118670) (lf 7822347307946563190800) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668971721) (lf 9150539919346505515054) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449731119) (lf 1071931485487300616) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 10000343173) (lf 70926621024313) (lf 1062926485121597452) (lf 10000343173)) (node (lf 1368227) (lf 107212584484888) (lf 130849266171960) (lf 1368227)) (node (lf 34638441930803) (lf 756691601501437980) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704470204565) (lf 950356287928270862) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 11476770955) (lf 3162371) (lf 6494019607249497178132) (lf 11476770955)) (node (lf 89464347826477860678565896) (lf 1144021519413788718) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1126004372998013082) (lf 1144030862041055260) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17181638864) (lf 104459175182392) (lf 17181638864) (lf 17181638864))) (node (node (lf 44531361882121) (lf 3375413) (lf 936838887815741476) (lf 44531361882121)) (node (lf 97318390243469) (lf 7822131135164449013776) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704851525) (lf 9150422822457658785832) (lf 5704851525) (lf 5704851525)) (node (lf 1908841) (lf 8559955857719852957704) (lf 1908841) (lf 1908841))) (node (node (lf 10671546503) (lf 3342691) (lf 8560226092389193351210) (lf 10671546503)) (node (lf 401449) (lf 1116976278524887064) (lf 401449) (lf 401449)) (node (lf 5033730061) (lf 7379535399074901999670) (lf 5033730061) (lf 5033730061)) (node (lf 7449976913) (lf 8560226073697495678984) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 9597689991) (lf 2056315) (lf 8707745985290935238668) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 98966985670684) (lf 1153052355081388088) (lf 6641602578041397330052)) (node (lf 105015642742935) (lf 900812289282998300) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023641) (lf 1071972719723921428) (lf 2023641) (lf 2023641))) (node (node (lf 774698310208405636) (lf 3326217) (lf 1062930883168108564) (lf 774698310208405636)) (node (lf 1044931881915941000) (lf 1116999922454822970) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 4228341791) (lf 9371720695450234617886) (lf 4228341791) (lf 4228341791)) (node (lf 1990885) (lf 130856044576828) (lf 1990885) (lf 1990885))) (node (node (lf 114910844559501) (lf 3350935) (lf 9003074047650059616292) (lf 114910844559501)) (node (lf 26941189316623) (lf 7379472327789397770256) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302181895) (lf 6863008545114027376684) (lf 5302181895) (lf 5302181895)) (node (lf 1049465172316979368) (lf 747672308692598792) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118757524668552) (lf 3228021) (lf 936845484885475376) (lf 118757524668552)) (node (lf 92484965266054652776169490) (lf 6862945483724127797272) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858300615) (lf 9150539925943575281722) (lf 114912858300615) (lf 114912858300615)) (node (lf 8657707057) (lf 8707502790911056789516) (lf 8657707057) (lf 8657707057))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13724918087123332661300) (lf 9445471633052583362572) (lf 77978150488493595035746308)) (node (lf 2080563215) (lf 878285499884830736) (lf 8707800048277673082928) (lf 2080563215)) (node (lf 64325255864371) (lf 9371729699350954491928) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523123217) (lf 74773166489608) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 79791760605869320014209028) (lf 17181917420) (lf 792711603769704462) (lf 79791760605869320014209028)) (node (lf 127005875298439) (lf 139651063988252) (lf 8560172060188781084734) (lf 127005875298439)) (node (lf 3825541145) (lf 1116988373152940060) (lf 3825541145) (lf 3825541145)) (node (lf 1777865) (lf 1044951123167608870) (lf 1777865) (lf 1777865))) (node (node (lf 113810124972175) (lf 3522847) (lf 765702100364902436) (lf 113810124972175)) (node (lf 1417261) (lf 6641512492847125954576) (lf 1417261) (lf 1417261)) (node (lf 140200551833775) (lf 7600896314765679738910) (lf 140200551833775) (lf 140200551833775)) (node (lf 7315693605) (lf 1099005866588143720) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801155093) (lf 3440973) (lf 8781587019075087368230) (lf 46732801155093)) (node (lf 131404458762415) (lf 7600878292670588829712) (lf 131404458762415) (lf 131404458762415)) (node (lf 99135754527527676485861384) (lf 7822239238048180518958) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 893029) (lf 8781442887394336833544) (lf 893029) (lf 893029)))) (node (node (node (lf 1089541) (lf 8523800631) (lf 7231916387398939181068) (lf 1089541)) (node (lf 253977) (lf 878304191582781456) (lf 1098976173398392882) (lf 253977)) (node (lf 64324987297813) (lf 9150422813661565763608) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 116007872462860) (lf 1728707) (lf 1728707))) (node (node (lf 7379382255801213173892) (lf 1153061709118554302) (lf 8781587005880947834894) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 1116999921246863400) (lf 8781713142954398154832) (lf 57727112241161)) (node (lf 94905178124558541550665754) (lf 927843783054671900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728667) (lf 1071972721602969648) (lf 1728667) (lf 1728667))) (node (node (lf 9346855575561) (lf 3195179) (lf 9445525689442251440164) (lf 9346855575561)) (node (lf 59926672416781) (lf 927820693310242832) (lf 59926672416781) (lf 59926672416781)) (node (lf 499761) (lf 6862963506918730334248) (lf 499761) (lf 499761)) (node (lf 7047274535) (lf 9445363544462503018504) (lf 7047274535) (lf 7047274535))) (node (node (lf 954862087049461892) (lf 3490135) (lf 855777391849996330) (lf 954862087049461892)) (node (lf 8781505959783715618958) (lf 9371900831738748370960) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7969930299079227113608) (lf 7600878312461798129716) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773485231) (lf 882780298319200264) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 11074117765) (lf 113643749955258445950812216) (lf 936825693676208140) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 878304192119652376) (lf 1044939574134423608) (lf 88253503491431971867082756)) (node (lf 31339772698647) (lf 819741997224149020) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 1062965520066510862) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 13624270987) (lf 3227907) (lf 792714902036152340) (lf 13624270987)) (node (lf 97318121824393) (lf 1144013272338382900) (lf 97318121824393) (lf 97318121824393)) (node (lf 4094124077) (lf 6862945487022662680606) (lf 4094124077) (lf 4094124077)) (node (lf 17181638864) (lf 127557509644344) (lf 17181638864) (lf 17181638864))) (node (node (lf 3288473609) (lf 3359031) (lf 1098968476816998436) (lf 3288473609)) (node (lf 792728653582860428) (lf 6420223621556246741008) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 125908377215173) (lf 7822347321140702724136) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032745) (lf 6272631650169745866760) (lf 8121032745) (lf 8121032745))) (node (node (lf 1253401) (lf 3342697) (lf 8781695107665167712298) (lf 1253401)) (node (lf 97318524526737) (lf 6420178589958019465240) (lf 97318524526737) (lf 97318524526737)) (node (lf 7315628101) (lf 7600959378354602573878) (lf 7315628101) (lf 7315628101)) (node (lf 7449944113) (lf 9445669789237164769288) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 10134610055) (lf 8255266875) (lf 8707908114877520871436) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 102265520603164) (lf 936856480001851452) (lf 8412526040113556504708)) (node (lf 1107989974220161174) (lf 1144006672784883740) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728663) (lf 950356289404665892) (lf 1728663) (lf 1728663))) (node (node (lf 1171471) (lf 3293453) (lf 936830091722719252) (lf 1171471)) (node (lf 90067113590792198824411146) (lf 1117002671837872200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8523341879) (lf 7600842271570151194654) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 1044939574134595646) (lf 1990887) (lf 1990887))) (node (node (lf 7674638247921714299016) (lf 3473729) (lf 792724797909237798) (lf 7674638247921714299016)) (node (lf 34637770743823) (lf 6641611572038928285712) (lf 34637770743823) (lf 34637770743823)) (node (lf 15503843527) (lf 7379535393577343860780) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 8560036922513145774088) (lf 7315742763) (lf 7315742763))) (node (node (lf 3959676955) (lf 3408249) (lf 1098975073886732336) (lf 3959676955)) (node (lf 102816619602099) (lf 9150341748868272947224) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858267791) (lf 9150539933640156676168) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380159482652917808) (lf 6493920523659648335884) (lf 13577380159482652917808) (lf 13577380159482652917808))))) (node (node (node (node (lf 1335429) (lf 16443662517) (lf 765688906225369100) (lf 1335429)) (node (lf 105014032031895) (lf 107212047613968) (lf 8781695110963702595632) (lf 105014032031895)) (node (lf 29140480991253) (lf 7600869289869380583448) (lf 29140480991253) (lf 29140480991253)) (node (lf 663569) (lf 936823494854443016) (lf 663569) (lf 663569))) (node (node (lf 92919001325703) (lf 115457138711704186634747998) (lf 9445525677347623534606) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 1116982328389730334) (lf 9445777905315035807806) (lf 8486322021408760414342)) (node (lf 94300641405253634983526424) (lf 900818886352863260) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564270233) (lf 1153037514224697382) (lf 14564270233) (lf 14564270233))) (node (node (lf 113811198697611) (lf 3227941) (lf 8560054952304818077732) (lf 113811198697611)) (node (lf 59926672416811) (lf 7600743184681767469072) (lf 59926672416811) (lf 59926672416811)) (node (lf 1144019321196298414) (lf 7600959365160463040542) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15906709733) (lf 5239505895649074839560) (lf 15906709733) (lf 15906709733))) (node (node (lf 83418980840616371656237060) (lf 3408207) (lf 792726996932493354) (lf 83418980840616371656237060)) (node (lf 131403384971431) (lf 7379535378184181071888) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455614601) (lf 7600896323561772761134) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307833233580) (lf 7674647250169005228040) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 4630585349) (lf 17114783987) (lf 8781442889593360089100) (lf 4630585349)) (node (lf 237585) (lf 954852740864573456) (lf 8781695112063214223410) (lf 237585)) (node (lf 134702322573477) (lf 9150485864056349065240) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 1044912086343901196) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 7379454317793767399556) (lf 8658083961) (lf 6272631656766815633428) (lf 7379454317793767399556)) (node (lf 31338833158153) (lf 1144021519279570988) (lf 31338833158153) (lf 31338833158153)) (node (lf 105015911276699) (lf 927851479636181020) (lf 105015911276699) (lf 105015911276699)) (node (lf 137453047988378) (lf 950363986925699122) (lf 137453047988378) (lf 137453047988378))) (node (node (lf 1140973577) (lf 3326251) (lf 9445534696641506197540) (lf 1140973577)) (node (lf 59927477723149) (lf 6198817656675055681552) (lf 59927477723149) (lf 59927477723149)) (node (lf 11806492702015303909424) (lf 9371720700947792756776) (lf 11806492702015303909424) (lf 11806492702015303909424)) (node (lf 15638257863) (lf 7674485120582419595272) (lf 15638257863) (lf 15638257863))) (node (node (lf 3691192343) (lf 3473755) (lf 1062942977796046890) (lf 3691192343)) (node (lf 26941189333009) (lf 774702701744455704) (lf 26941189333009) (lf 26941189333009)) (node (lf 8560262142083443753096) (lf 7600896326860307644468) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131407143362735) (lf 1071931485487333384) (lf 131407143362735) (lf 131407143362735)))) (node (node (node (lf 13221798021) (lf 141303956283625) (lf 1098955282677465100) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 1144021517937393688) (lf 1044949469739221048) (lf 88255274414894044026257412)) (node (lf 93696104730989123407855654) (lf 954849988058529820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680007) (lf 950357387842568212) (lf 680007) (lf 680007))) (node (node (lf 1155085) (lf 3350935) (lf 8781442893991406600212) (lf 1155085)) (node (lf 128104984289445) (lf 1116992774085738550) (lf 128104984289445) (lf 128104984289445)) (node (lf 4094074925) (lf 9150341752166807830558) (lf 4094074925) (lf 4094074925)) (node (lf 827459) (lf 140751649374264) (lf 827459) (lf 827459))) (node (node (lf 79724190736521) (lf 3178809) (lf 8707745998485074772004) (lf 79724190736521)) (node (lf 1062944631225090188) (lf 7379454313390888255504) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1026930679425286276) (lf 6862972516317008347180) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 7010501413119470108680) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3825410057) (lf 3375473) (lf 9445795908718429044778) (lf 3825410057)) (node (lf 97318457409680) (lf 7379409281792660979736) (lf 97318457409680) (lf 97318457409680)) (node (lf 12249052440094292082700) (lf 9150539923744552026166) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8657936489) (lf 9445777875628221857800) (lf 8657936489) (lf 8657936489)))) (node (node (node (lf 13356032135) (lf 2056379) (lf 9003074034455920082956) (lf 13356032135)) (node (lf 88859811120685952419553314) (lf 109955995164700) (lf 1044949469739221052) (lf 88859811120685952419553314)) (node (lf 31339772813337) (lf 837764092583575580) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108004269683425430) (lf 950363985986175012) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 43432789794827) (lf 3244303) (lf 8707908119275567382548) (lf 43432789794827)) (node (lf 90068884532267569981440010) (lf 1117005970372755534) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 69823216705591) (lf 6715425577628246376478) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925315) (lf 950373883738456132) (lf 1925315) (lf 1925315))) (node (node (lf 3422724115) (lf 3178821) (lf 91263492096038) (lf 3422724115)) (node (lf 61027123585063) (lf 7600842263873569800208) (lf 61027123585063) (lf 61027123585063)) (node (lf 1646665) (lf 7600959372857044434988) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 765686707202113544) (lf 16040960235) (lf 16040960235))) (node (node (lf 12550627475) (lf 3506553) (lf 936845484885508144) (lf 12550627475)) (node (lf 133602810945683) (lf 7379472332187444281368) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405532717199) (lf 9371900865823608832078) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 8707529812508821061644) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1335431) (lf 136905641074869) (lf 7674611223571009454092) (lf 1335431)) (node (lf 104464276209814) (lf 878288798419763216) (lf 9445795912016963928112) (lf 104464276209814)) (node (lf 33538930286613) (lf 7379517368183718068248) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027448465) (lf 1062965519663857672) (lf 14027448465) (lf 14027448465))) (node (node (lf 92919001325701) (lf 115457101795695841518534718) (lf 1044913185855307790) (lf 92919001325701)) (node (lf 31338833174565) (lf 1144021518340046878) (lf 8707908145663846449220) (lf 31338833174565)) (node (lf 33539064487963) (lf 1144013269854748700) (lf 33539064487963) (lf 33539064487963)) (node (lf 680011) (lf 116010288349232) (lf 680011) (lf 680011))) (node (node (lf 113811198828687) (lf 3162407) (lf 792723698129174564) (lf 113811198828687)) (node (lf 33538124898317) (lf 711647907975233552) (lf 33538124898317) (lf 33538124898317)) (node (lf 4228358201) (lf 7822347315643144585246) (lf 4228358201) (lf 4228358201)) (node (lf 16443613413) (lf 6493884492663606050824) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516071190661) (lf 3539279) (lf 8560081977201117233194) (lf 99516071190661)) (node (lf 105015105872015) (lf 9371783738148436525072) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912455598217) (lf 9150485876150976970798) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735143) (lf 882780298319167496) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 2483200005) (lf 16577781943) (lf 8560090967907697573900) (lf 2483200005)) (node (lf 319523) (lf 1144003925214478352) (lf 107756703416376) (lf 319523)) (node (lf 134152566751396) (lf 9371873814539030609944) (lf 134152566751396) (lf 134152566751396)) (node (lf 102762974726248130400632900) (lf 1071972719187050508) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 2885804043) (lf 17249067257) (lf 738671706776043540) (lf 2885804043)) (node (lf 57728186064937) (lf 954870335063883822) (lf 57728186064937) (lf 57728186064937)) (node (lf 138001260109995) (lf 954876376337989660) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 1062965522482430002) (lf 778319) (lf 778319))) (node (node (lf 5435957263) (lf 3162419) (lf 1071946878650089508) (lf 5435957263)) (node (lf 130304007577771) (lf 6715326490739862650896) (lf 130304007577771) (lf 130304007577771)) (node (lf 1614019) (lf 6862999535715749363752) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 6272559592575707807752) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268893319) (lf 3162467) (lf 7674701312056231444522) (lf 10268893319)) (node (lf 3288703017) (lf 837753097467166744) (lf 3288703017) (lf 3288703017)) (node (lf 13893197963) (lf 9371846808334429126708) (lf 13893197963) (lf 13893197963)) (node (lf 1076488969238724782) (lf 8560145008904202862600) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 2617319431) (lf 1153058410315284696) (lf 8707718963693170966540) (lf 2617319431)) (node (lf 99517145063557) (lf 107213658325020) (lf 1071984262045827128) (lf 99517145063557)) (node (lf 105015642841255) (lf 783718697226534940) (lf 105015642841255) (lf 105015642841255)) (node (lf 974871) (lf 950367283447365652) (lf 974871) (lf 974871))) (node (node (lf 95117487743115) (lf 3211529) (lf 9002812830075578630164) (lf 95117487743115)) (node (lf 1044931881915957412) (lf 900827140340645946) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 11658617006051033448476) (lf 7379472335485979164702) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 942147) (lf 127550328823868) (lf 942147) (lf 942147))) (node (node (lf 114908697059465) (lf 3440955) (lf 8707908128071660404772) (lf 114908697059465)) (node (lf 34637904994347) (lf 9371702673355143708688) (lf 34637904994347) (lf 34637904994347)) (node (lf 5302198343) (lf 9150368781461153497132) (lf 5302198343) (lf 5302198343)) (node (lf 128108474212521) (lf 8707601867903835865096) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 972861642219094152) (lf 3482023) (lf 8707664940288851722288) (lf 972861642219094152)) (node (lf 32439284441139) (lf 9371657641756916432920) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465414) (lf 9371846811632964010042) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315529777) (lf 639588116658765836) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 40133852274697) (lf 16846315707) (lf 738668408241160206) (lf 40133852274697)) (node (lf 100617059377319) (lf 113262784528412) (lf 1062977062656868412) (lf 100617059377319)) (node (lf 8120639543) (lf 1116987273641295900) (lf 8120639543) (lf 8120639543)) (node (lf 5973385241) (lf 1071972720797663268) (lf 5973385241) (lf 5973385241))) (node (node (lf 81605370651179753903570950) (lf 3227925) (lf 747687701855387684) (lf 81605370651179753903570950)) (node (lf 102815948431499) (lf 1144030866671910996) (lf 102815948431499) (lf 102815948431499)) (node (lf 69823216672799) (lf 9371756724247253647390) (lf 69823216672799) (lf 69823216672799)) (node (lf 8929278100447367282850) (lf 1098994320709419076) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403094675) (lf 3342661) (lf 882796790993616934) (lf 10403094675)) (node (lf 97318524510375) (lf 6715425569931664982032) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874309) (lf 9371873825534146887724) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846282987) (lf 8560054936911655288840) (lf 16846282987) (lf 16846282987))) (node (node (lf 33537051025429) (lf 3416479) (lf 1098975073886765104) (lf 33537051025429)) (node (lf 8929061901273753084066) (lf 9371720692151699734552) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1071971074416656526) (lf 14160748600) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16846315699) (lf 738667308461096972) (lf 16846315699) (lf 16846315699)))))) (node (node (node (node (node (lf 90119) (lf 13724918087124272316468) (lf 8560027917512914272268) (lf 90119)) (node (lf 33537050976269) (lf 3473791) (lf 7674728336952530599984) (lf 33537050976269)) (node (lf 33538930286643) (lf 7600842268271616311320) (lf 33538930286643) (lf 33538930286643)) (node (lf 663631) (lf 950357387037261832) (lf 663631) (lf 663631))) (node (node (lf 79791760605864921497911300) (lf 17248985325) (lf 8560054940210190172174) (lf 79791760605864921497911300)) (node (lf 100617059360903) (lf 139646432731164) (lf 1153051255569743932) (lf 100617059360903)) (node (lf 3825639449) (lf 900815587817930780) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 116009617293350) (lf 14564368585) (lf 14564368585))) (node (node (lf 87420906365063) (lf 3440925) (lf 8707610890496253411364) (lf 87420906365063)) (node (lf 8633859947400709554314) (lf 6198790635077291409424) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200551866543) (lf 9150404802561591132190) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047258149) (lf 1062977069569114216) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 3490121) (lf 8560145025396877279270) (lf 1220629)) (node (lf 97318524477583) (lf 9371756716550672252944) (lf 97318524477583) (lf 97318524477583)) (node (lf 99135754527527676485877828) (lf 9150395804158429397038) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9224444023324234301610) (lf 7674638242969750470664) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 1335443) (lf 8121147507) (lf 792710503989641228) (lf 1335443)) (node (lf 2080612369) (lf 810737552788455440) (lf 1153019369732112434) (lf 2080612369)) (node (lf 33538661720085) (lf 7379535382582227583000) (lf 33538661720085) (lf 33538661720085)) (node (lf 942163) (lf 950356287794053132) (lf 942163) (lf 942163))) (node (node (lf 110512261177481) (lf 140204310388927) (lf 1062927584633257998) (lf 110512261177481)) (node (lf 57727649128487) (lf 954855490918711336) (lf 8781695128555888640080) (lf 57727649128487)) (node (lf 67624193450027) (lf 1116992771199516700) (lf 67624193450027) (lf 67624193450027)) (node (lf 104576584825608356753915930) (lf 1044931877553201200) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7600842271574581174406) (lf 3326247) (lf 8560081973902582349860) (lf 7600842271574581174406)) (node (lf 59926672416805) (lf 819734300642738192) (lf 59926672416805) (lf 59926672416805)) (node (lf 4094107697) (lf 9372062969021915398174) (lf 4094107697) (lf 4094107697)) (node (lf 15369543845) (lf 7674476113383164837896) (lf 15369543845) (lf 15369543845))) (node (node (lf 954846693886673028) (lf 3539285) (lf 1044928579018096682) (lf 954846693886673028)) (node (lf 8781505959783715651750) (lf 9150512881256066826256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035209) (lf 9371900848231422787630) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438094895) (lf 1098953083654176776) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 11074084997) (lf 66527500640313) (lf 1071933684510556172) (lf 11074084997)) (node (lf 1400995) (lf 878288798956634136) (lf 134148203708472) (lf 1400995)) (node (lf 31339772796967) (lf 774706000279355420) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098997070630109380) (lf 950357387439915022) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 13624254603) (lf 3187075) (lf 765693304271880212) (lf 13624254603)) (node (lf 97318121824421) (lf 927848737702264884) (lf 97318121824421) (lf 97318121824421)) (node (lf 1126002723126591642) (lf 1144050653250650140) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1769680) (lf 116011227922488) (lf 1769680) (lf 1769680))) (node (node (lf 3288473613) (lf 3391797) (lf 1044925280483246116) (lf 3288473613)) (node (lf 130304007577765) (lf 9150296708473952649232) (lf 130304007577765) (lf 130304007577765)) (node (lf 6778593349) (lf 9371783751342576058408) (lf 6778593349) (lf 6778593349)) (node (lf 8121032807) (lf 8707529810309797806088) (lf 8121032807) (lf 8121032807))) (node (node (lf 12282224791) (lf 3211625) (lf 8707800044979138199594) (lf 12282224791)) (node (lf 3288670225) (lf 1143997876691763224) (lf 3288670225) (lf 3288670225)) (node (lf 7315529797) (lf 7822257256844736544822) (lf 7315529797) (lf 7315529797)) (node (lf 7449976881) (lf 8707800026287440527368) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 10134560903) (lf 8523833459) (lf 8560226075896518934540) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 107214463729692) (lf 1044939574134423612) (lf 8412526040113757855906)) (node (lf 135802505322663) (lf 927833887449874460) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777815) (lf 1098994317488193556) (lf 1777815) (lf 1777815))) (node (node (lf 94567664820362) (lf 3178765) (lf 1071938082557067284) (lf 94567664820362)) (node (lf 1400875) (lf 1144016570873266234) (lf 1400875) (lf 1400875)) (node (lf 8523341883) (lf 6715398556030482104350) (lf 8523341883) (lf 8523341883)) (node (lf 1876163) (lf 134154579509308) (lf 1876163) (lf 1876163))) (node (node (lf 114910844559497) (lf 3375425) (lf 9445831934216913190948) (lf 114910844559497)) (node (lf 61026184060967) (lf 7600833256674315042832) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893181639) (lf 7600878308063751618604) (lf 13893181639) (lf 13893181639)) (node (lf 1117020816129196200) (lf 747672308961034248) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1269787) (lf 3277173) (lf 1044931877552980016) (lf 1269787)) (node (lf 92487031319406406334308386) (lf 7379454317788934766616) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967755) (lf 9371900854828492554298) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380159482921549904) (lf 9445372553860781031436) (lf 13577380159482921549904) (lf 13577380159482921549904))))) (node (node (node (node (lf 1106053) (lf 16712114419) (lf 747674507984289804) (lf 1106053)) (node (lf 4228112399) (lf 79167186239504) (lf 8781587024572645507120) (lf 4228112399)) (node (lf 33538661834789) (lf 6715425574329711493144) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465169) (lf 116007604027400) (lf 5436465169) (lf 5436465169))) (node (node (lf 84122371432583) (lf 16779215084) (lf 7674638246268285353998) (lf 84122371432583)) (node (lf 6715398561535624495238) (lf 900827138461597726) (lf 8560226103384309628990) (lf 6715398561535624495238)) (node (lf 8120639529) (lf 1144009971319816220) (lf 8120639529) (lf 8120639529)) (node (lf 2040025) (lf 1062965521677123622) (lf 2040025) (lf 2040025))) (node (node (lf 113811198713999) (lf 3244321) (lf 765702100633337892) (lf 113811198713999)) (node (lf 26941055131685) (lf 6715299469142098378768) (lf 26941055131685) (lf 26941055131685)) (node (lf 140200551833759) (lf 7822257243650597011486) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 1153049056546455635) (lf 7852564549) (lf 7852564549))) (node (node (lf 46732801187861) (lf 3457357) (lf 8781695105466144456742) (lf 46732801187861)) (node (lf 131403519221903) (lf 7822239221555506102288) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614661) (lf 9150404811357684154414) (lf 114912455614661) (lf 114912455614661)) (node (lf 892973) (lf 9445525674049088651272) (lf 892973) (lf 892973)))) (node (node (node (lf 872488965) (lf 16712130803) (lf 7674638245168773726220) (lf 872488965)) (node (lf 253969) (lf 900809545336029200) (lf 1153019369732145202) (lf 253969)) (node (lf 93091568025198314593337364) (lf 9371783742546483036184) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1990867) (lf 950363984375562252) (lf 1990867) (lf 1990867))) (node (node (lf 7379454313395251101828) (lf 1153061708850118846) (lf 8707908115977032499214) (lf 7379454313395251101828)) (node (lf 31339370061861) (lf 1116987276527599660) (lf 8781713156148537688168) (lf 31339370061861)) (node (lf 94905178124558541550600218) (lf 954865381221548060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056395) (lf 1098994319367241776) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 3244331) (lf 801730897383931940) (lf 1140973581)) (node (lf 33538124849165) (lf 954842291477118992) (lf 33538124849165) (lf 33538124849165)) (node (lf 1056829) (lf 7379472340983537303592) (lf 1056829) (lf 1056829)) (node (lf 7449927719) (lf 6493893499862860808200) (lf 7449927719) (lf 7449927719))) (node (node (lf 954862087250813060) (lf 3359067) (lf 882798990016872490) (lf 954862087250813060)) (node (lf 8781505959233624260750) (lf 9372062961325334003728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560226109437932765320) (lf 9150404814656219037748) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407411798191) (lf 936823494652952584) (lf 131407411798191) (lf 131407411798191)))) (node (node (node (lf 13221601413) (lf 113643749955258445145505848) (lf 1044912086343712780) (lf 13221601413)) (node (lf 88255274414894044227608610) (lf 900827138058944536) (lf 1062953972912341048) (lf 88255274414894044227608610)) (node (lf 65424767508519) (lf 837756396002066460) (lf 65424767508519) (lf 65424767508519)) (node (lf 729159) (lf 950349691261059092) (lf 729159) (lf 729159))) (node (node (lf 11476885643) (lf 3252619) (lf 792714902304587796) (lf 11476885643)) (node (lf 128104984289447) (lf 1144021519816441908) (lf 128104984289447) (lf 128104984289447)) (node (lf 4094124061) (lf 7379454321087469649950) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 129756532932664) (lf 843877) (lf 843877))) (node (node (lf 5435957257) (lf 3424567) (lf 1153011673150750756) (lf 5435957257)) (node (lf 1062946280693907620) (lf 6641584550441164013584) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 117111478853765) (lf 9150539916047970631720) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047028777) (lf 6493992579054663139336) (lf 7047028777) (lf 7047028777))) (node (node (lf 1677893641) (lf 3162479) (lf 9445777894319919530026) (lf 1677893641)) (node (lf 97318524493969) (lf 6641539518842936737816) (lf 97318524493969) (lf 97318524493969)) (node (lf 6241689613) (lf 9150485880549023481910) (lf 6241689613) (lf 6241689613)) (node (lf 8657952849) (lf 8707908112678497615880) (lf 8657952849) (lf 8657952849)))) (node (node (node (lf 11208351879) (lf 2089211) (lf 8781695091172493295628) (lf 11208351879)) (node (lf 1368103) (lf 107214866432028) (lf 1044942872669356092) (lf 1368103)) (node (lf 1107986125593821334) (lf 783720896249823260) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023623) (lf 950357388916310052) (lf 2023623) (lf 2023623))) (node (node (lf 25840603766799) (lf 3326221) (lf 1062930883168141332) (lf 25840603766799)) (node (lf 90068884532267570048622626) (lf 1144024267454660680) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4228243487) (lf 7822203200455068467230) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 1044951124778221630) (lf 1892547) (lf 1892547))) (node (node (lf 936845489248256136) (lf 3506497) (lf 7010555472807673069606) (lf 936845489248256136)) (node (lf 61027123585067) (lf 6715398548333900709904) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893165191) (lf 7600896322462261133356) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 8707610875103090622472) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671579283) (lf 3424633) (lf 1153018270220484656) (lf 10671579283)) (node (lf 133602945179827) (lf 6420241640352802766872) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405666967695) (lf 9371900862525073948744) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577380158383141290032) (lf 666609714691473420) (lf 13577380158383141290032) (lf 13577380158383141290032))))) (node (node (node (node (lf 1597573) (lf 16712114405) (lf 765688906493804556) (lf 1597573)) (node (lf 105014032031887) (lf 711647908310794256) (lf 9445777897618454413360) (lf 105014032031887)) (node (lf 64324987412517) (lf 9150395792063801491480) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 950373879711924232) (lf 5436416017) (lf 5436416017))) (node (node (lf 110511187370119) (lf 115457138711704186634616894) (lf 78069352562702) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 1116999920575774750) (lf 8781713133058793504830) (lf 8486322024707295297670)) (node (lf 1531963) (lf 927840484519739420) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 116009885696042) (lf 16711884953) (lf 16711884953))) (node (node (lf 96217938911367) (lf 3260709) (lf 8707628904894762926116) (lf 96217938911367)) (node (lf 33538124898341) (lf 7822104113566684741648) (lf 33538124898341) (lf 33538124898341)) (node (lf 1144019321196298398) (lf 7822320294045380313118) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16443580645) (lf 5460866824533992112136) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516071190675) (lf 3440975) (lf 7010555475006696325162) (lf 99516071190675)) (node (lf 105015105904783) (lf 7600896307069098344464) (lf 105015105904783) (lf 105015105904783)) (node (lf 128106595147913) (lf 9150422825756193669166) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 9445534681248343408648) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1409392645) (lf 16577880247) (lf 9002803818478277361676) (lf 1409392645)) (node (lf 204817) (lf 954870333050617872) (lf 8781713126461723738162) (lf 204817)) (node (lf 134702322573461) (lf 9371846792941266337816) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327672045637) (lf 1044951121422778380) (lf 64327672045637) (lf 64327672045637))) (node (node (lf 1138699) (lf 8658083961) (lf 6493992585651732906004) (lf 1138699)) (node (lf 57728185999397) (lf 837765199141748782) (lf 57728185999397) (lf 57728185999397)) (node (lf 105015911211163) (lf 954873077803057180) (lf 105015911211163) (lf 105015911211163)) (node (lf 761941) (lf 950367285460631602) (lf 761941) (lf 761941))) (node (node (lf 26939175854089) (lf 3506477) (lf 90163980468260) (lf 26939175854089)) (node (lf 90673421238059478307602444) (lf 6346391609265000529936) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 565315) (lf 7379481348182792060968) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 8559928836122088685576) (lf 15638257831) (lf 15638257831))) (node (node (lf 3691241495) (lf 3490139) (lf 1071950177185005610) (lf 3691241495)) (node (lf 3288719401) (lf 783709901133414424) (lf 3288719401) (lf 3288719401)) (node (lf 1663051) (lf 9150422829054728552500) (lf 1663051) (lf 1663051)) (node (lf 140203773255855) (lf 1098953083654209544) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 7231862348606289805445) (lf 141303956185305) (lf 1152998479011217420) (lf 7231862348606289805445)) (node (lf 99517413531813) (lf 89620801110044) (lf 1062963868517138488) (lf 99517413531813)) (node (lf 93696104730989123407855638) (lf 1116979577059786780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974931) (lf 116008409301012) (lf 974931) (lf 974931))) (node (node (lf 3020038157) (lf 3449251) (lf 9002803822876323872788) (lf 3020038157)) (node (lf 128104447385737) (lf 1116999922186387510) (lf 128104447385737) (lf 128104447385737)) (node (lf 4094074909) (lf 9371702681051725103134) (lf 4094074909) (lf 4094074909)) (node (lf 876647) (lf 116011227922492) (lf 876647) (lf 876647))) (node (node (lf 97316511015053) (lf 3211577) (lf 8560226089090658467876) (lf 97316511015053)) (node (lf 1062946280693858444) (lf 7600815242275805528080) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8412670170696942895236) (lf 7379481350381815316524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915945) (lf 7231862342004387381256) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 84628054252196339615170568) (lf 3408241) (lf 801737494453698608) (lf 84628054252196339615170568)) (node (lf 97318457376912) (lf 7600770210677578252312) (lf 97318457376912) (lf 97318457376912)) (node (lf 12249124504285802479628) (lf 9371900852629469298742) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7315726417) (lf 6051171644292049518604) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 7305658333200028598407) (lf 17114816755) (lf 9445795892225754628108) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 109964249595932) (lf 1062963868517138492) (lf 88859811084653856798556166)) (node (lf 66524279136309) (lf 900814488306286620) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 950373881590972452) (lf 1777753) (lf 1777753))) (node (node (lf 43432789794823) (lf 3293455) (lf 8781695095570539806740) (lf 43432789794823)) (node (lf 102816082665643) (lf 1144027565989544014) (lf 102816082665643) (lf 102816082665643)) (node (lf 69823216705583) (lf 7379508364282998194206) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925283) (lf 1044951125180874820) (lf 1925283) (lf 1925283))) (node (node (lf 3422740499) (lf 3195205) (lf 1044926379994841126) (lf 3422740499)) (node (lf 61026049777679) (lf 7822203192758487072784) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259987013) (lf 9150485875051465343020) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 765686707470549000) (lf 16846266603) (lf 16846266603))) (node (node (lf 12550627467) (lf 3539321) (lf 1044931877553012784) (lf 12550627467)) (node (lf 102816619585683) (lf 7600833261072361553944) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532684431) (lf 9372062995410194464846) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255332403) (lf 6125057699778824273932) (lf 8255332403) (lf 8255332403))))) (node (node (node (node (lf 1597575) (lf 16443547861) (lf 8560054939110678544396) (lf 1597575)) (node (lf 104464276209806) (lf 756694357259911184) (lf 97860561862706) (lf 104464276209806)) (node (lf 64325524332597) (lf 7600878297068635340824) (lf 64325524332597) (lf 64325524332597)) (node (lf 14027399313) (lf 1071972718918615048) (lf 14027399313) (lf 14027399313))) (node (node (lf 110511187370117) (lf 141304358985967) (lf 1071934784022183950) (lf 110511187370117)) (node (lf 22542605918217) (lf 837761900606865448) (lf 8781695121958818873412) (lf 22542605918217)) (node (lf 33539064422427) (lf 837769590141796380) (lf 33539064422427) (lf 33539064422427)) (node (lf 1007699) (lf 116010288382000) (lf 1007699) (lf 1007699))) (node (node (lf 6420178585566483398790) (lf 3211559) (lf 792723698397610020) (lf 6420178585566483398790)) (node (lf 59927477723179) (lf 756683904920027152) (lf 59927477723179) (lf 59927477723179)) (node (lf 4228358193) (lf 9150512888952648220702) (lf 4228358193) (lf 4228358193)) (node (lf 15906676933) (lf 630578718380752904) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108257235077) (lf 3375445) (lf 8707655929791062081578) (lf 117108257235077)) (node (lf 131404458746023) (lf 7822320286348798918672) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906181) (lf 9371846805035894243374) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927759) (lf 936823494652919816) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 4630683653) (lf 9372063017957968363702) (lf 76969840934924) (lf 4630683653)) (node (lf 352291) (lf 1144021517400522768) (lf 114354578489400) (lf 352291)) (node (lf 134152566751380) (lf 9150539907251877609496) (lf 134152566751380) (lf 134152566751380)) (node (lf 102762089264516544363790356) (lf 1098994316951322636) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 5033517067) (lf 2105599) (lf 7231862348601457147924) (lf 5033517067)) (node (lf 57727649128457) (lf 1116988376039227438) (lf 57727649128457) (lf 57727649128457)) (node (lf 855786745484361882) (lf 1117005965339246620) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1040479) (lf 1071972721737187378) (lf 1040479) (lf 1040479))) (node (node (lf 44533509398543) (lf 3195187) (lf 1098968476816965668) (lf 44533509398543)) (node (lf 95119232770189) (lf 6862900443329807499280) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630403) (lf 9150395800859894513704) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 666607515399782408) (lf 16577781927) (lf 16577781927))) (node (node (lf 12282175639) (lf 3195235) (lf 8560145027595900534826) (lf 12282175639)) (node (lf 401453) (lf 900803493189877784) (lf 401453) (lf 401453)) (node (lf 15772246155) (lf 9150512901047276126260) (lf 15772246155) (lf 15772246155)) (node (lf 1144045712696787118) (lf 7674728314962298044424) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 1543626759) (lf 1121531563521933528) (lf 8781505939988143390732) (lf 1543626759)) (node (lf 125906229469349) (lf 94568939094044) (lf 1153049056546455608) (lf 125906229469349)) (node (lf 105015642841239) (lf 810740295393411100) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038938879508502) (lf 950373880517230612) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 95117487743109) (lf 3227913) (lf 9445534687845413175316) (lf 95117487743109)) (node (lf 8560081976655523119240) (lf 927843788759089210) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1564735) (lf 7600833264370896437278) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 127557509644348) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114910844559503) (lf 3178813) (lf 8781695104366632828964) (lf 114910844559503)) (node (lf 26941189349391) (lf 6420241635954756255760) (lf 26941189349391) (lf 26941189349391)) (node (lf 6912811079) (lf 9371729710346070769708) (lf 6912811079) (lf 6912811079)) (node (lf 136904835670185) (lf 8781388844198808289288) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 118757524684948) (lf 3506545) (lf 8781451916583824146480) (lf 118757524684948)) (node (lf 30240126951443) (lf 6346436649659320827928) (lf 30240126951443) (lf 30240126951443)) (node (lf 100948774286038799349235726) (lf 7822347331036307374138) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8657903697) (lf 639588116927201292) (lf 8657903697) (lf 8657903697)))) (node (node (node (lf 40134926016521) (lf 16846250171) (lf 8707601871202370748430) (lf 40134926016521)) (node (lf 96218610196615) (lf 116559171977244) (lf 1071984262045827132) (lf 96218610196615)) (node (lf 31339772715033) (lf 1144008871808172060) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901705) (lf 1153037514090479652) (lf 8120901705) (lf 8120901705))) (node (node (lf 81605370723237347941498886) (lf 3277077) (lf 747687702123823140) (lf 81605370723237347941498886)) (node (lf 102816082649227) (lf 1144050655733727352) (lf 102816082649227) (lf 102816082649227)) (node (lf 105015911309487) (lf 6863008537417445982238) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 1044951125986181200) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3375433) (lf 936839987327369254) (lf 12013707411)) (node (lf 105015240155307) (lf 6862999522521609830416) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535120437257) (lf 9150539918246993887276) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 8707628889501600137224) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946329101) (lf 3359103) (lf 1153018270220517424) (lf 1946329101)) (node (lf 8929043885775664726162) (lf 6641611576436974796824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071971074416623758) (lf 950336496316022792) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9224480056519836713138) (lf 738667308729532428) (lf 9224480056519836713138) (lf 9224480056519836713138)))))))
set_option maxRecDepth 524288 in
private def p37888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231c48e93331f3e210c38187091e860aac39689c70ea615d495e844f089a112c4008e191c2a385c7bc8fbf0a6e16042bb89cf0cbe26ac46b8997140a19343f98d610f1e3f1a7bcc53d00aa1c9c2aa49cf8e123d0c2ba92bd26663e7c15588431f76200470c8e151c2e14dc2a185810aee197c4d588d7132e281432693290fe63f1c3ea88c31f991fce4e789bd0e5a1c0c11e8e190e421e543b587750ef61b7c7e48f7b1ef21fcc3e49317112e1ea42dc85dea6534ccc7cf82ab0e5a353c6bf825f0f1e3f1c3ca87750ef63dec7bc93171b4a0e2c79a52bd8c6618ec7df89c98a7a01543938556938f3e7c42187030e123d0c4e388cb13c62034319863b1f7e255e29e80550e4e1562468cf6b0e123d0c7cf932905320b547e2870310861cb44ab86330c763efc29e80550e4e155c2ba8753139223444ac92bc92af3dac384932905aa3f147cf88430e060a6495e89571196278c40652bda57a3e7a994c7091e864ccc7cf93271f7e1c3c31d93291f8a210c40682ab0e5a08f44f088c7123a09d41ac83d2a6534ccc99382430e3609a402693351e4e4ca47df5335a6664c9c7df87091e8618ec38d93351f2a090c1338269009a3c9c7d7820700221c3c400823d1c2e4cfc7bd80bb063a1e54375876b0eea1d8c7e4884106d6203417889e1125727e4495533f8ef60c241f6864d19494cf63bd8794a66b08f43848f4326663e7c0ba87f5088e0fa449e88c712ea278499a93271f7e14dc387803f0c7620242a58841108615d43b38fc4a66b3e7c223823d0fea1c247a1817507d224f4463895505320b547e28843257b4af424a4709a666090c02887091f8e1c84134826d05aa101421984391f8a3e547e58703267d4ae64fd893e8e1301449998f9f04864cd479392b9080a10cc21c8faf1f2a3f2c12087f50e124cfc13486e10dc61c6c7e28843100e2784463891d127a4cf47b5934307ce125c24d8f7b018a0c229a1c443088a0a441c28fbaa6830904004805907d2110c14a533d84820aac223933ca67f1fd4120933f1f3d4ae699a8f2700a24ccc7cf824304da099437286ff0e361c941638fc51f963dac95c8f7b268210347ca817f256a06b40d281bf0d16078a9a0c72d1f96210c14c934126860a64070812b02ae3cd405e836900c24c5c64089210452233c47a80faa6871cb401080c11e6a4c5c48e88c713c206b4319880ca6830f3c07552b9a666090c028826d0e363f1495c93351e4e031418383830f863f2299ad33526663e7c202843308723e547e582410fea1c249989327267f0a6416382d51ed63f142238843100e2784463891d127a4cf62da800907d14ce6149933780320c1a99ac0512666090c136872726614cce121830d068e0d1419c8fc71f5e3c9c7bd876d01764ccc99a8fbf0e4e4cdc1358299058e0b547b58f9f1f8a1cb499c8f43267a06b4380853d0c6619147e5841f108620344f188cb138e1d4c2ba8554a67b08fc0b9817f1f2a126c22382f3125e27a4203894107c94ce67cf853d1e4e3ebc0c38207083a15542ac86870b6619c497792bd17714cde99a8fbf0e4e0d1c7e38faf068a3c9c19c8f7b266602ec3b6830d080a4cdc7a193391f2a10d470b933c91db26e4476533d8a7a15542ac933b8d0e192a99cc037040e14f405d823f093605d4179892b118e23ec0c986330ab14cde202876d047e10cc21c8f9f1f2a3f2c24d87090fea0bcc495892f118e233c4f08941100e11f41f35335868a3c9c1a3932892f327a44bc533380aa4cc62e88fbea65f1fec200532d86fe0c0a995c04d1e4e1c84994c5d11f8d4c9e12180550e4e09a2992c0bd1e6a02ec7938157016e4c8e1a2804d01c14c8631d8bf8a63f27a448a531d8f0a0344184531b883a3eba4e0c8cf13821b7a98cc6850d8d4c5e11f806106d209da484ca011211049e38f8888824b049400c8126a62b1fec21a8824a627123c23e849117c514ae7d78fcd0a563e7a988c05d0e5a09da987cd330e9e35da986c0d10d694c2e4f789f112d51da63b48ccf0e9a3462984c9f3130b27744c253078d1a187c3634fc397aa1d2c5ed4f799ef20dac7e4857d1f853de67bd857d1ef11da63a7874b19a91d9e3b486e10ecd4c1631586850ce94c0e062833b01c1167e1ca93008b23167c2c88674a6031e043de4e2f9c5e19d297fc4b308061bcc18552fd8f060c1a97dd2fb0fc61f7492d52fba3ce1f5c8f452f9898e4bde43f887d0df94bd6969822325e707c401545b58e5a09e22d7c5b50cc616ba978c53d0c8a1c8c2ac477d8efe1df435a52ef8d2a0782976c69503c54bae4fe89a0a5d307c406952e78b721752972c5bd0c01236646c899aa5c71cc43dd52e190ea4b7e17b84c4a5bb186496dc5670bfd4b662b386190bf54b5e43d88aca5ab21d444747c19ec63e041558f888f7f1e0418544d18f821bac3df44c18d2e078a0f2c1eb09a212b20edc1e50cce076a25fc4c10d6612fa969c1c103de088a968c3a1052d4b3e38b8760a59b1e443c986fca59707cc10e52c988e61384963c3dd08ad4b1605485b0a5870f74265842ea5831a0c241884ca57f1f2c3e2927c9b5f36bc6118473182d36be243847b1b5d4af67a181d11f3d4aee06180c70d694ae637b86e300a209b295bc23f06de126417752b582fe0ffa7abc23b04a13c967ab803900663c927abd003005e3d5a959c04b01c5) (ReplayFast.packedGroup 6 0x316c05a82330d222f7a0f2c3dd03c902d662d8d2b046a08cc5a58bdf27ba02d469a53e5a4ee4f8e3e991f8a7c3142496553dd917e1b2205ac1bb273234cc23e882b116e13b405a8d2d10d64e8c4ff8a0113d64f729efc1a10c954f769cc8d33260e34bc694c67f0e96213a05ad3991a6622dc35f81f32596086c28280ed021a34a469887a71136281c4ee89990d8e4c1c30180b51a5d4f6e1f6843ea7b315142e953d78c5e1ad29eac7370ec94f4e95d802aa7a321c444553cf8e36099a9e6c1f1043524364b9890ca797140496553c982ba078a9e3c42922694f164f8894e920727c448153c3906220bc37e53c190ea222a9c7d38f13fd4efe4b3853493cb27a44f253bd90f6142445853bb8c56192a9dcc0d502d14ede3158646a76b1dd49b853b382fe0fea05ac55d0bc502ce059800f01694ec638a87648f671eb43d986fca75f0fb4261447588ea115a9d6c1f10202086a4a9c97312a54eae3bd8306a75328044ff53a79066071c9d2c3ed08d94e8e35f882d09da225a9d0c5670b654e7e2c689a1934227f44c0539d8a02071c965539b93fa280a9ccc68f27214e5e0dd81dea72b1cc44545393837e077a40bc80f102e1bf2482c9fd12094e4646186c8a71f28044b3538d837e20ec236538b83764b2a9c4c1f70b7e1ad29c3c81d0d1221729c2c1f1043909460208250a5b316f496c5383810e247648e89f911b51d063a0873f0ce94e063c087baa6ff21ec9bec83b11554bc6122874125e14dee02580e8a6f30bec37e5377818a03829bac7150ec54dce38b8762a6e31c543ca533d867a4cf29b7c15701c10dd6225872f06e94db606786b4a67f0dfc3bd8304a65b03149964fbf8e620b82075c249267d039e073801101d524567df8914a6d71a4c33a53378e7a1e0499b8296a6d31c5439b82cf0ec54d8e12493628e771cec2fd53678ede0dc405e82f0925b0e1c39b82cf138d1b46030836904761b4413b86cf0dae093c9ab93608da308ec48e891f13f227ec488892d049e1b449b0536580da19d24b1c9d112c54d8e0bf8437265d4d8605e836905e1113e2278faea6bf09241c2845d05214d76349875f10bd0dd611d829d06ea09d29aac0cb26a94d6e39a85aca6b34aec0745357925624429aac381060d4d4e4aa8910a6a3080c06d534f8ad216ca7b5c2a11ed534f669e84cf18bd4d360bf804b03494d2e3968752a6930cec18453478ad600aa9a2c5370c76152a9a1c2490dd61bcc14b801b08054ade3b792b6a67f006401082970dda100a99cc23b0e2210a41275335817204c406d53338d0e19d2998c17f2657014c32281aca5e301d414a486380a64bc242dc85b0cca218a994c1f703ea00aa474c9fb11d14c9650089eaa63724bc4679316918b231400652bd872601bc18386eb052d3f360fa84c29c331cc470c4fcb847a111c1f348c9919200327dfc9e912c13eee02680e89f2b1e0c35a4f87818a03a249ec9f912793d0e0a380da9e6b01d433a4e19914a1eea70ac7310ec93586398876293cf25ec4e889e68ab314f42ac49cf8256038a4e3c06f0525271636f891f13f626fa4aac9f9123924fe12180550e4e09aa490c73110aa1d8a467c8cf1241235e463876d11ab24d4468c6df11aa27122fbc53f00e217dc39d8572918f1db417740b79f3e02dc7c385271f5d1fce3bb87790d691c262a086b4851b1bf4015828d0dfa00ac41e81c908e102de7cf87091e864c6c05b45b5923e14ae4fd892c816f4ccc12180b7058e232c7bd852b1f760e142da8269001e0a3c22e8f950fe6126c7d747f3a66602dc4658f7b058e14ac7dd8385048616d4134800f05261cf47e4876f051e11747ca804d1e4e02ec22188c70e123d0c22689411f5e233c18e892f05e516d63848f430e4a3f2c99980b7058e4c9c38d85af257a3e7c7e288430dfe1b844658f7b118e3efc01f853704860a44149805900de3cd405e87f311a23eec22e8f9502ea1fd400688090b6a23123f9c4430e123d0c3928fcb266602dc16393270e3616bc95e8f9f1f8a210c37f88c70a563eec22e87f291970b1c121837d11ae09a437086e32671231e16388c72666090c11f82411ef63e541be88d704d21b84371829107da232a46bc00f00220a4c375830691a312647d748cb86fa0c12463d333264e3efc1218267265609923f9cf950fea1134404893d0b6b27e44f0452b9f3e14747d740b7816e3eba226c17507c902de7cf80b70a3a3eea10cc92b12bd02de2958fc70fe611347e5852b1f5e3f1c05b8f7b063e1db43928f6b047a1c247a193331f3e090c13684351f2a05d4223849b07ca2504467892f264a0bca05bc44d1f9614ac3928f6b047a1c247a193331f3e090c1bf88c704d209b414c82d5086a3f147ca8175088e086405b80cb018a3cd47938061006e16d448f88cb119224fc00686dd07d108667a18f9502ea1cb411e8e17060e0c0c37a87850f02125c25b8fc907ca24fc465891f04ea16d41bb80591e6a00ac0c28671043217e409448c79f8e1fce026805526623c9a2c0c93d13f22552295c44d1f96221c295444d9ed608f43848f4326663e7c12188d108963eec7d7844d1f8a0b5438d8269005a0134793820707b20f4c095835906fe0e347bd8fc90ede0c7405d80db05e215de49588e6889f14a47cf444d9f3e0aac39688430e061c247a189c70ea615d495e880d13c2)) (q (ReplayFast.packedGroup 6 0x1b7a4dac9c30dbd26ce4df86de8d4f26d435349b193661a9a4d7c9b70d4d26b64d786a6935726c4353465f9356197a466c9ad0cbd0036466800ca8eb1cb413cc23d04f151ce25983050de60c0c0108400a8e306ec10e489b8d7e226a960c82b25814ece12493b2a6cf08fc9b35355848e4d524e3c245138d4c563929314a65f0924997459f8e7a167a97ec24725f91efe12387be84db090c136426b848609aa2a8c53d0aa1155e29e85568fff18bc3ff41858c620612133c24304cd09a6121826884cb090c1324295848a0a5214bc245052d0c0e1238302852709141494291848a0a42147c245051d1936315864c8c9318ac32445c18a8217022a9c53d0aa551be06192b28aab14f42aa45738a7e15ca185c24706150c1612383048613091c1844307848e0c1a7acc0b71eb1100612484008807092420143ff84920ffa1fdc24907f50ff612483fca56b092495a546d837e13029fcc50127f124b6122892ca63b091c98e48cb8672232aa35c1b903b950ce3099432a8d31a343645467809202aaa32c5690ce9518e00d81aaa8c3042ca2fc1f30a0a087aa2ec0430155075e03c81d6a8b71bb43b153df836a116a9cac62b103e4f7a41cc83927295166437937ca8af159c33a5455884a10b489b54538b2e19d2a28c63b1d5d50b61e387eca85302940dd92ec932326ec4c853f18cf24fc29e7c1bf03c126864d0858682030404083802aa72319c42d9499383424ee2323c6470d1e264a323c0b52722191c4c983c50cca21bc1198bfb117e1a3445d874d115622a43b39429242d4e463488992a64b4c2c29a4bf384864f3a4c9d3dd0c8f191c05a899317e61a3c4c980b50c8e4e445f9d42d17e6133c1198bfb17fa22dc41486bf10d6139ca2849ff84662ff24c9c691272202d44c9848f08f212146b48d63037e2abc5588229046a077c0f18ce316d2065c62d81f1129d264e4c984cf016a08d499289ff260e2daa4ffc86b09ce1b2436388b313fd51461e28897289f4e3c29a5325846a264c26780b50ece1b2436388b3264a360ca26c74d24814c9643584e713ff4c944ff8a0112ce51261e28534a64b1afc44b889910522da43d0861d1af5264e32380b51ae235cc35f88b7091e08d43638b630c06187c30e8d6d1ade16e433f855d0f421774a2493251325512e43988710df951266b9874d1052213aa23c6b3111d260e4f88982913b22742c35445846a08cc5844bf384662fcaa21c23317f5510642789eb14021afc4ff8896928327a44a0543f9066206c42e539b90d61afc27a882d112d256e9cd895aa87b21ac27a81e4a87705bc10d808f013607bc9795439917e504aa1bc481286b20ac42754338ea201fca18c5450b1925463458950a6fb143c9be542f81aa175a44ed41112fd18fe312863e8c8f08a444e454d8c8e15343ca542d891e12345fd542b93aa1fb2a14c38d07a5509e2ae858aa84b1fbca11c9ef13e22762325c6890c955086121843ca83310f4a0c843ea83f4f1422d48d3801a26e4469538d8a064e32235c3ed09fe25340fa81f708d525464118950a83b1c5437e541b8c4a061c320541980a209a2a0bc67103b922769cc889d282a227467180b5282e1d341e288bf19ca22cc2479419046a2cdaa0cc69110524c1c3638cdd0c06187433f8cdf280b213c3d0940513e5505e44e9413282b08cc5e549a593762692a09c6910d9122769cc889c9ee301c40914f5f9fa23d7c1508f70a82328044c9540f90ea206c445489d83e602d444e848f08f212146b48d630a02253244ec0b5281e22729d7c7310f71253643a93ae913b07cc11a8233273a2fec5848bf1260e20ac5fa87510cfe2534965821f0cce06c4076810b021a4f743638bef17ee2ff430184f128021e9c44e494da73a2fc441581f309be14242828bfd17de1afc45b884f13d628044a689ff2802226c0d887a7043604345fb540f83e602d434881bb27161b1c9ee86c90436137c282860311660f149e48235281d4f260dd93c8a81f2da45af874d16d6503635f882928194eae12393aaa80313eca00540d8f461fb444d940ba7522752325c62b0c955026329865108b5501e312867b031e201435c8640a80b1fb44edc9dd13b5500e3a6884ea71b0fb49c653df8a9a191a99dc821111d45be315882326754486284938a8c972064325499b9f0a45bc14f912092a318ac9ef494f8376086c0f181df0202253a3e0d17305821f024a7c19718b524ee4b9893a913b1afc4a8894f137627c44cd8a050bc21a8c44e540184e2116a9ffca071273277449c53fd999221329fdc1a3033600aa9fcc1c727ef07cc11153cb8e96162a235c1bf08d211b43328c5b050e07840ce802a88d311a4339846aa77306fc34581dea6ff18ac411864a9a6b1d2c3f64d338a064dfa698c5ef024934be07693b89a5b02949764cc9a5d627b262dc09b011e00aa5efc4891697201442640b598b6332462d80b504662f7a05ac6910d8e1b2405a81c7279634b49cc8d33046a133c5a593070c3a34bc3b3874b117e34c405a8d3509ce1e84933927f0a1613429fac69503bd4fce4fe895aa7e318942a2863ca7df010c07253ed940225323d6c7ad10694fae9d489ea935328044d4865e906b20d441c86fc92e325cc4b853e9940e26664ee8998a7cf21bc45552c79046222a05acc5b016a33261148cc89a5720ac23b92c6816b) (q (ReplayFast.packedGroup 6 0x2604973c98b03fe4b9aacac1f3043d564e33386710b6156463798824ab1f4e6c4a99546ab1b4e6c692558b83de070410e5589905a115aa45c1ef291550f617b835292b750f44ad939aab0f010c07155858b721782ac1c2f7097d526e43a84c2a9030714a4d532d8c2216e42ae932c931f18442dc9481131d560633d867f186555fe4158829195137d66fa87a51b4d2336466884eaafb1a3430f85b2aaf71afc35e8ba8aaf31a3430f86ccaaef1bcc3ca55758b821ad2485c90b042125263208949085d55ce98f88eaaae3199c364556baad655ccab89195065e404aab9c30f064a0c8c80b5571862e0c64814556baad6447c7fd831d221555aeab58ff90652443aab7c30f064e0c8c8da556d862e0c6c8fc556b86260c447ff41cb82f6072aab4c6ed1049518e0079462aacf0144ab2c72504d9558e3a58a00aac321c4446555f80a61562aaec89b27d6213aaadc6b70c8116962d285930ce91cd639a87330ce955663dc83a8aa6b54d42fd55578c224e7aa9ac3a30bf14f1e38b9534a4730c5c19191a2a2cf459c91c93c7245d48e62098417229d459e8b3923925155556390834b04d9554e414882b1725554640286b727f9553e2a2863e9baf20a44158dd6aa9b20a44158c24aa9702f41af82ecaa930d0c9d55239881e48e24a9c953141525264d28948aa8f13d46955229a1b618ec9145545a7d64e6aaa1c0a9037e4bb2a96d52d0b5506be49582f0835306bc00981a8aa831cdc14b553f802202b2a9ec679131d54ee3d1889aaa73032c0155537813200aa4f1c0cb13c554d638a88909217242c2f1553390d613dc44b5531818a0c1aa97c06928b954b60248558aa57198c2fc4287850e00aaa94c7310e2e1bf2a60c4f7298125360f9894caa4f0134136552590522132a91c27d05b954863ac875d0df9547e13f82daaa3b1c74a8dc7750df9546618084c48f631ec43d586fcaa2f1c7c2aa55158056544e0f88113043554463a5867f10521afc2dc855d0f4217744cb899913ea281c34f8894aa1f4bfc0ed550d8ae619d2a81c7a50fd526264c485d69323264450449f59306197c2c581b12a05233646689f4aa1706f4057550990f622c2a83c66f0b6554160df950380f2078aa80c735259d53fe2b385f8a9fb06fc0f154fb8d46175aa7cc9b913065152a7bc39b260153d62dc89aca9e7013c2a954f18aba5032a77c22329db044408b802a92e701bc4b954eb8ea250daa74c0a303b5539e05181e2a9cb1e2444454e38bc604dc3f654e187f21ffaa0bc663282d1d6e3ad86fca9bf19cc0f154dd8376078aa6dc7750f2953662a18801276d516645f9458a9af143c10e54d59332281c44d539f8a8a1adc9cf863ea7fb4ff432054d3809e1552a68c6bf036a20b44668a09112952cea598a06a99f17749f48894a99b030407254cb8d1a1b1aa64c285107a1d0aa63c0490159531641d850f116152fe41494bea987006c0d2490b9332242aa0dc801283553063d18898a97f1e8444a40e180960382a5ec50b28fd52ee41b83ef0ffd52e63518894a96f0bfc26254b58d0a1b12a59c9990bc152c625e86b4a95f00840d245f58efa17d42e05435890650d2a56c5670bf552ae2ae85dea95301242a952c383924b0a96cc10525b1529e34788c30d89263e2a2863f0ba6263c4d154a5839e3e8a4d0c6b70a8a268431f54a3935e2822a50c68527b9527e2ee87e7293b23644ef4d2f8bbe34bc2eb549b838200aaa4cc221292f086c0f98514a92b1c8c2aa549381da05aaa48ccc90c79523e3d285e2a91b1c1c7ab548b83820612a44c73d052d521e43788ac936b234c4da537f8d0a4dfaa42c10f0bfd51de45f94769a6722fc69954838e321552a40c7c30bb951fe13e8470a8ab5154424547d8e961632a3dc8c511f551e602a872704d951de41d93e6a8ab19642c3543390de22a2a06c5b90bb9500621982cb08dd4d861f68468a69350442ee534180a6155299fc7a309f6226a99bc27d08d14cb63d085dca62320cc42f52ff808a012432452d180d619d2961c1c300554af62e985dd131350444c4454d8c56153246bc23f11ad280645a940c93fb09149a049fb8cf250ca4fcc82d280127c612492fe93df11cc96149e988565152128c71304a1278e12392bc93bb0cec99649d3848e4cfa4e8c2472691273611e93609387091c99b49bf871a0f5a226c241089926ee1569310918f08fc4634273847a09ca4b9c24525a10fa612083e887cf09041f343eb84820faa1f2c24107c909de11e827684f708f413d4275847a09d2178c23f05e10bb611f82ec85e708fc17942ef847e0bba17ac23f05e9152e29b854a849f08ec1274255847609522efc6bd0bbd190631286408c7b189431e48978d7e225a108c6c10421226635f8898912b1afc44a45e38d7a178a2eec6bd0bb9178635e85e084a708ec129424d847609324a5c973129526be4dd89ae919b26ec46649879376261a006c9e9001923f64f488fc91bf27a446f49b393f626ca464c9fb119126f64fd89e292ef27ec4bb491393f6244a4c7c9dd131d23e64ee88f892532774494465f93e2197a4dcc9f113dd26ae4fe89aa931727f44c5494793fa251a4d6ca01135925964b289d2936f25944e6497d92ca25f247bc9b911ed238e4dc88e292b327444ac48ff93a223fa36fc9f90dbd23164fc88c491e327e447846df937a) (ReplayFast.packedGroup 6 0x5a12b15c3132c55248638b8920ac6f0adcb1b4fcb881a3f2a99fc82d267d07060e0821aabdb1c1caf65639884a58e2ab6c30f2ad950d63419434adbb22dcb6e44ab8e4612aaa97c2cd2a5d5b863989374abb31cf4aec41cb80ce072ab05c7812c153eee0628fbaab97011cae555818d065602a6bc1c729ad2536280894c84a308ec12849dd848e27724e9c33d13a5270e1ca89c2adbf1a1432455678872559a9cac68727295b7643584e72db15b6e3d095af11315b664148896ab3f17fc2fe856f2b3d4cce31593328beb1ad406685f4a57b16e495e56d783e6086ab6ac1bb03c64eb462d56d3a48640fc2e8923ca4c7206c4485165a2ca498c20f84292275498e9219285084645228b2d26322ca106c94256cd8d0a4eda8c7c5410dea14fc377861d2d9a17ea89ec53d0a7e1bbc373868d0c3e16ac2d680a70ec53d7e7af918f05820ae489e56d1844e2a12b62c0a92d895b3e952920b0f8e4a9ab66c10f0f7617e2b65c2d304d15b26359888cad8f294c3a58a4e958b1e943d08ac4a31f3f448c7829f22bd5b1629e853f0d2a16c2afbd59325d957d6afb95f4ad870c5c78d56c18496574c19895ee896f12dc35a56bf90ea2232b5cc83b2d715af616a9418ad770b54b4d56b9837e19d2b5bc1c708e12bf6578854515f9274606289d0ac0f095c21e4105820a16f42fd498f8aba1aec3408545031618fc4d0899f2822263a7b1cf632c0e5adc89c82bb1eb55adeb0391268c8b09f427f8470895719142ab44a989561a94254475b8eae1d6ab16c0cb0f0258b2aa2c6832a8a50d2072c00f00320392b5ac04f2d671c7c2ac56b18a3209f423756af8e6e0b1c38d8269001e0a4ab56c1d117695aae21984c2ad5310dc0ef5549818a5522b53c249048e131ab52c7870df926ee11e89baad4709fc03b56a1a6a6094aa97c1612a5d5a7e03480aaad3b005407455df809a577ab4dc71b2d3301341345697a6ae58eab4ac73705215a4e3fa83eaad2300e4b3d568f8e360b5cb46c04704d159ce1689672ad17021cb44c8e312315a1e3758794ad0b0b641ec5683840e18ec63d56818e6e4dd2b3fc5a7015d59f601c80b92cf755cc12a428b8dde0a2c01556798e6e0a52b3bc06900ca0ea2143c2f9050d59d636983e8ace71cdc0348294ace31db4178566f8e7a0a420d7c76f06d606bab36c06f051d597e01b82072cbd59ae0348292acd31cdc149566780b6021ab32c12d00b6020ab31d3532c99598627984ed09ce33faab9d57301b5597e47680daacbb139c66b565b841e03eab2cc05d2c8d595e39e8292888b128c22283e6acab112c13a565386da02f4178565180ba09e2b27c76f05e1593603083772c8d592e034802a9a8f13cc6a3564983aa020ab23c72f04ed5916030872d04ed590e06587beac830194090563f83a22ecab1ec73d138d58ee01c824cac731074210914c88ab115415b82b51f7911568a882c11ea9114e22a865d08a558de15982b91f011a5e34986970161072e0ec81caac6b032c1c98306ac6700cc7ab56318ef60cf49aa562f8b3a3de2b16c39b060d58ae05d835b05e158a63d38898ac4f20a445a8894ac4b04749fc56238ff60ffaadec04302aa56f2afcc06703b257e2b10c68910324edab0fc7970c0158762d187190092155ab0dc17d019200aaa60c86b2981586633f874b29f1585e3d0932d105a5352b0ac68b0136067c0ee5613a052447c19991f8ac230c1418580c506ad3f2e3fa8fcaa4af012438c85a30aa9479692b91e50fb24952b07c77b0e420d043ca4fbb867e3eeab06c74b14ed582e1c18306ac13581c89c910505523d6ab03d607053a0ad47b656079f420a7c8bb56058aea1d82b01c71f0e462242ae6c74d18c93d8e7b182b3054e0afc7a54f63ab9a0ae41508f62ab9b57347a75601a25a0cbc81c55ff8026038aafed5fd2366451c18791f6abfb57f41888323222957f68938317233957eeafd9147209e0c948fb55fbabf640c41919006abf70cbc1949126a61f02d43a6930eabf3011405855f7abee451418c904cabef0c7418b9004abeb46c480e832f222557ce22095f182fe100a6a7c63b1a9d574eaf895d3202e0c6c7ff55d38642574aaf8d05122920c648da55efabde0c741979116abdf408418b9008abdb0a8412755eb864249daaf4c0110042069aaf3c00f0036069aaf2c2a1054e447aaf1c25f104210f2af0c0472bbf1c8413455dd807a010401c8ff0abb740fc4229056abb30e54148494b900a252aaebd3c70ec557568a2904d064a47d2ae9c333221d269e0268264824f207c09393b69297501c0c789a7129610c2ae8c3832b9f1e0418255cd855a43eaae5c2d304c9572601081ac84cf1c8413355c78d76036410449738e7a25caae2c6850d91570e399883eab83014c01541138232044c01555bf809e56f606080e2ab77031407155b9848a090c16f55b780a2015432455b58e621d84ad9c6e30f79116611e824108b156c634e85dcab5f1a8c2ee55ad940e266499655a7a76e569c9dd55aba59a2232ad4d3bb276e05fcad3c0530349569617b834eab470a043a155a1801e038aacfc5bd005556763758760ab37012c02786488203562c08050c5839e4312080c10125e7562c110821f038a4bca457c835115d04260818109005555560269554915b030409147ad91561eb445655998dca0ff2acbc9a10b0e)))) (q (q (ReplayFast.packedGroup 6 0x4d226a4c74b1a9142562ae88cc93471adc2a2874b134518f633d86b70c793e3e81c8f8f025a4252a32c83d28c9542619f93768a0720ec2819508b00b1c7c2a849a38cfe268ac01c5670c365c62c00d6dd271e5bcab6cc821102a1bf29ffd3ff06f113e641481ed09f221acbd896d9140628149f989b91092107c20684acae670efcb9957f18d1a1864362542f869e0d343c4942ea8ab3de4bf88554934718f44d192eb130a27b4a2a57ff8e9a212abfec4c52ff71e142e057f989d649a2bfbc47d1a515fd634293baafe71a342b386190b594d1e29f9346afe31c7c1a757458c2a0eecba2554f8d6e1d2caa789a125d619644f68d28af9b01f49cf536184fa4d82a96d44b2f99548e30c85670d1a54b4a7d54d984ae0f2ca91834f05f65482428c9b913062144a6c8586aec7159cbb157ef84fa0b6abafc3cb2ebd5f6e1e597daafdb19544d557eb907622a2bf4c8012d995f9e30e9318afcb0c3c8a757e3905611f442657e18e2a1d82befc5b914fd5f764dd805d27055f6e13e9738afb3208440a87b2afaf234c49257d5903e1e4c44757d384fa0f3c1d257d18e9618443f654a390d6528cb6e57cf8c0e03e4ba157cd911a222c40992ccaf97212ca1187e6935b16e4a0889ad2f931954a0657c7809a5db2be2d247084e44fabe1c6ef0df220fcb9a5559848a5562373c6e70dde1d82be0c5bd0d691bc637486f10ec54ff633d93fcaf7f0b4cbbb57bd837e11c2bddc47108d220dc20057b993d64ea444d57b783a207549cf57b58a8a30aabd9c65f13615ec6414886b09f25102aebc8392bad5ebe37186eb0ec55eb6028826aaf571c7499e57a98f1e1fbaa05c5a70ecd1fa6a0587e8896308fc12084b0af4f0144bb757a584ae1102af9d5f308795e8e060811eaf4305fc200579f907a20dc966579d8c225092bcdc6e90dee1e52bc4c74b2f115e6634293bb292a5b7abcbc59d25fe1552bcac78f0782035c819579381a20c2aabbc6e52aed5e463bd8308af17090c123834ca1cb0b94a90978a9e8f3d1c872578f84ae0d32913c411244d5e368f0841123ad5e2e17282db0e6e4b3abc4c3bb140135263a68d48a907166ca41578782fe130abc2c95504e55e0e2f486b4af031c84135577f8cca199c236577d8ad602642d8577b80ca02aabbccc410a8a30dabbbc725068a5a627a3c1d103aa3d1aa52c1d121dd496e22e840288c347a492d87cd24c1117e230845f0ce949968f792650f9a497a872d4a521c95dd60799584aee715ac2d957718ef60c12bb7c72104d90bf617e84c4aedb1c94135576ba376468c191911aaed315bc300576790de2232bb2c2f70755554608785fc8917122caa85763adfe17fcbb0c11b00555cdeb9b91ca850f0eb414383aaaebf095ca91575d8e3e557abadc2cd2eb301a4057575790f64c3426255918dc65642baac24308750c0617484ae851b0c0417f828c8a9b1a1c2a657538f125d46400888eae9f19943338644ae9b01e40c3939eae974bfc0ee57498772138c3d285350fda276c4b6574787720efc5f75491900a5242b30c4eb09ca372a97dd66125f6344aba2c7a52e8652743f557438f4a5612a7dc68d0c324e82a12d425109d275e4ea89d72752262c44b869b29f554de34686190ace16ac2d980492a6d4d8627f9360a8ef1a0c248884e8a1b1434a3b53e7917e4f9aba0c5b90aba5bdab9fc6c70cc617fab9ed1292ada467ab9dceab1e0e1f347885089a14e41fc18b9088aab31bc412386f72ab15ce612b82daae6f46a442191d2ae6b14fc3168674ae671e3c3f557318c5621bc95d572f81ba037c015546b8d160664a35572da6ea1c54b43572b86fe0df4238572987e25c92b93c6610cda077281bd0370c763fb2b92c1b90309448e8f9912306624822b91c6610cda077ab90c1bd00ed5a8e2b596a2ae3f0924122846eae3b47cc8fe863b219d478e8f185290a4614c48f851e3ae3a478c296923aae3b149429091e0ae3715ac03b52fb89ca4beab8cc5b30b5a5c5e38c8558969719ec5a557159c9219d2b89d6dd10d6132c1ee971194064fcc2564a7f8c4a1adc4d54a6b94fe2a040154a6994d629a401555cd8e9657329a4c7a1041a1fb4327934913a95016a4e87ec841b20a4a02408d9052504410696e88117022c000808cae1f18443c685470ba5212e425865110a14e7e308874b273d5c364f593a92db95c2e41497098f425c1e44d9705a7d25612a48c6b70cf61d2c2a2949110a15c0e1e69200a9cf06fca735701888210ec3fd8402adff045497256fb8d921994b7d56fd8a0a4b2aab8d57104415bee437851111555bd630896f4adf3186ca5656f7905221ac3d094ce92ff1b042dc855d0b0e25fca0889a9041b08342ef56f58d6e15143418d290e9627b44f992eb130a18fc0e7858cade713341df8534ade316e42ae949eaddf1a3430c86c6aaa31a0c0c69550addb088433386c6add7139c2708ca8adc7071c28582208bbb5b8c5ce84ed171115963d086070fd5158e2dc87a11136281450389b9278a26644ed85dd0fda1fac32d864f0ac615943a687490f16115c22d884d0fea271413b56e98d7e4ea44d4869f2db15b9e30e86c70cc6199c2fd86b104355b9635b954eadc713842738b9297cf1d343a58be6a5f713842738d08a3cb4bec8f255578cf2555a9cfc679273d268633c89a085170914145568582ce) (ReplayFast.packedGroup 6 0x15860278560a8fb1514a3e5509809a5422146c4ff079e09f408482db08d20b8c1d283f90e360a32384c62d0e115d4618e91a2ae4b123cbff47e78e961f9ab81d28523720c548fe56b1837e5ac2b7ac62f10495bc61fb9724ab8f0924baa52c58d2a4b1260dc491183509fe13f9720822b0454bb055a58cb6178a848c3c70e9a4242a03c74d0779332640294071992212aaabc3f703093f167e29157053e4622a72c3cf29ab04240b454b790024b522b1c5631405527ea7e939300f2061caab5485830e2682a1bc80513454f4e33681bd27a54cee1db8a00a4970f34ad2496f879a25ba26dc4db2b8d42563d094d528193b1699494b700552f863a6943694d706e40cb81dc938b4cb4a4f94cf132e1e2443289b92ea221224d6c8012a4925febdb96f490d3184499687a10b7215744cb94cf0d3e197a34cd3bb0c9a1a1c7bc4563a7e612ba2b0c5592d664cea1dec3bd2f51157e0bf853980a206b2046c2290119116630e9484820720e4bf092cf1111023604682990ac62f84a1c810309121a44a7386c730ce180c30e8a6b036e20ac69489eb27da115c1f081b7105634a44f593ed08b611644f9898513da262c9d4874b0cfe1a64a2096e911364cfc34d86a310d214e42b0855f2e1e60d234cd4110e9619fc3608a8b212a3304350869f0d321a744d694272f9e5c3c3cd872f138a5962081c563011a2f84a1c869129ce1b1cc3386030c3a25fc081847d14d732a4a888ca292ff32746489617192d040e5f086910d8e18743018563011a50e4a7398670e96028c33f857504162544a749831032e078c0c38553036219b40de897f0a2e146c43a83cf0206553c535497f8cfe1b047628f9b249625fc2bc88291199537e34894e697c3158c11694e50a4614c4a6f8bc710522f8444d8a0713b65f42a72c22d29be2f1c41484f317c25242a6fc86f117e4f74ae286cb0cca2f0c45489a30f2e2004a7296f08957014c2555491af7234a28dfc47d09222eea776c4eb305d3a9e33185fa9a8f1994a6f408d8452023253dc1bf0a2d29c62728d46811b023453885630d2250e436386030c3a31b4a888c66811b08a4046496f89fe5d92046d80b091e158c3a88a710cfe15d4420876712de125c34886c70c0618748df98671d4e20a4a20884f0d361a8c43389eb13da4ea4046898b113629ecb8787a30f3a0f14a128c890f1e31e446b82f7079a4672753d867091e1d4433f820b1952425441583c5284a3bb4753878f30ba146a8dfc497091e1d4433f9491105213cca20884f0d361a8c43389eb13da4ea44c5889b011a29ec1e2942514021e74b87878f1912235c63c84ff05ee46fa046c67f0aba0232a48c48f0ea233041e2855d0b72601c64e9491198a21444cb89d90bbe5f3c3f7820f191e1e3c27f970318fd425633f86c119524254660585d879a31fa4b7c5630aea21043b3980b12de29c24bfc67f19523304662882b0a8a25fa4b7c48f0ac61d4433f869130ba1b1c301861d12de5ec465683c5041925be247875119660f14c038c9d0996524429a896f1989601e4a88cc5300e479ac2ec4e509e632caa20c8292881602ea1c8a70b00f19fc308954f24aa061c0b381daae271574305980a94e308a41168bb3045a08a42b18a710cfe1d442478bc7105213cc42789eb2752226c5f0c7970f461e845db8bc10c3a043cb9f4a718ac608a445f857510821d9c5f08a7124bd2f862ba95cc94eb1224247849117c129c624784911765158e114985d0d22601ca7380a30d8e1874301930728725c4c43a8a7714e229d45398cbb196a619c65088292e161e840db847d01da03e444d8c870ac6281450383cf077e4f144cc816918ee116c22b940d01be0bdc13783db0ab6131cb909328ae27539c3609713195632ec65a8cb703da528e2dc86b70c4a528ab89d85f12a232ac65d8c95194207b4b895807b0ba1a44363861d0c064c1ca1c822919763194ae68cb5091e601a081c103257605a2b94c1972e51619e27584f3195161961e682f70749618e23e84891921606634a819f303161861fb81acacc313ccb30585f89ca13cc6ee585d845a4c1c1148bbeb0470fb4c11585ba7ba19949f354e190265382c2cc2a52cb1615e1e8816eb0ab1d341e287ecb0a732740c68cc4b0a3092412384beb09f208c447584d8b0e4c269848d28af971e5cbe5550faa1e5e62c25d46b0055612638f871d276d611e3d2980ab08b012c0d3584384ae0f441ab58418d06120c41588ccb07f1e5ca78583d84ae5692c1dc7a506f1523e2ae948ea6cb01c49b2554f8c22553ac1cc065005553ae33f94eaade3180c30f861d177e5bc45e058378e962efac1ac9c52c8d0bd61b882f4b06700cc129572983ea5ca2af6d5ed26a651d2aa0c0a307a2078c17282db037a5502c18c09d033a076a4f0c6df13c15ac6b58846cb05f13bc6c5582d8e0e0952c15c3c518d160a633881e2af834ca4be0802ab04f2ed412b8bb2b04b1c4c12a582389fe560ac10d2bb0b81607e27784eb19056076037811eb037566c07158198a9e4bfcacd95b700ad53c630294f0b02f0f241dc8b0aade31d2cb785815845a2ee2c09d3251095604630f9318b01f1a443635095905606dc84a580d900a212ac05c7ed293a178a4b7c96b10a31d2c33f89b910a2196469448d991b225ba4d1c6111345602623e84890922303ac03c5b9078a)) (q (ReplayFast.packedGroup 6 0x1ae2ca806b0ae54e163889832a6d7091412383a8a43f3cbc0a08fdaa26306fc0dd8512a25f06e49e94d5d90522d2a5d6c2172f052d7e28093a6836706cc9cc8d5c836706ccc058b5e8b2303b487445578e661cd42c885570d121d9a5d5c7650ec620cc9b54ba58e3e545c2a88b9f80a6571444397f4971f2e3c5ccd2bf24ea1f0c93b4b8fa4f249fc3eb928296ef055c10d4b5996b255bcab6919496b3447c8a48315221d2d160098402965f0ad415490fe93d321bcaeb489d913a27a4be24b17885244ba51ac413227d105e20b840d084644c220bd137082e487a504c2d517e513e633f874b116a13e217ec02b26520bf22c0c4950b02625a486c1bb2dad22563d380f329662252269c3dd2e224e6a180c1eb09a60c02350c1f32709195632a8b4504522cba32fc6c1132e267432f890d0d4119565ac8654935f1a349ee4655975a28d45c784ed0d7e4e645d588bb08fa20ac5bb8d29173e2cbc58b81e703e62e64b6e886b14125bbc5d286bb0b72425432a89ae962f28d45c784ed27322eac45d847d10562ddc6948b9f165e08cc58b96ef03762e9410d80ed2e154e1628292e096ef4e645d588bb165e28d45c7882b13d64ea45ac8bad29725b745bb8b990a0a4e2cc554b59965e22fca0998aa946f17d44584a35838e4e645d58a37146a2cbcc568691273a2e6426793dd0d922eb445986c710525b742738603140a282c4dc8971270a123c7b88b590a16550c5bb8b9f30e70ee4ab153859a5214d45cf83c5314d3dc634898731abd17b634881c71076143ca6b8d5f270a1ab436386750bda3dc29d2c833274962be03a8292b15b2c5c1198b2eb15708cc58b58a99116216c42e87332895629eaa18b58b14b06f404b92eca71f4e3c9cd58a391a624cac50c71510b54c6e98d89ccb13f0e4c39b89c68b7f16fc3c386b301a55a96316862f0d521aacb5249e78e1e279ab29c76d2ca562762cd8550b1371a443664795861a1e524f3c63b268a279c40658998dd61d92b31c633104957be0df869528c9525e3b682f2a5e31cdc916d2f1052a01cc33a514dacc6094a899d4970a35437618d95eea1b7180431050b9803200440574415a172105486d8429081e437285cd0b92266453420c9130a26710442159132a17342e485e84132181436e20a90db082e43c220ac42d084e105491640ab8032004405555ef8e1a0954488892b0eda2732ae9d5d32bde0cd418f8ff8b12f1fd41f458958e2210b401e8252b0f700d4c3d8086b12702f49b380ff11ee24cac48c01900220a4c17c8268b11f1c1c1295875888e61d2003c277000e0bc266ad5bf2b7a16b2555caab17da08cc6354b5ba7d258a227ec4fd2c2d2ab69d494110f42178410796da95572aac66a822918d52aae3488aad15562d6c363988d8376078cb6a988982ba07bc10d4b5bb1122d6ac45c11d2dc5622611a8c6ab10f06f4083821aaa17077ca8581dab10b076cbcb9318ae13181cb84513582ea0642861d885310e430c2089134b10f109c20790deb10b453c8798415245d10de21b92b4b10716ec30058818036008409150958c0e4252b85c6072e1561fe0be81f8b0fb090c12282dab0f75a241285879869e223c96a8873061561de49f826b0e3616c2c3ac955127a594436cc6d907d161ce10e81e303be0194022961ab0e3011c38d826ab0df032c181586d8c6218ac0d6574b8d16067cba5586b8ff60ff2a1dc1bb28755eb621c97acaf6f016c017812d010d4fee9fd97f4acab00440915613ac265eda923c2070325489615196548f071e0c184513fa27e44cc916841b244944fe89f914d0812491a89fc407081e44fac34c8330c891786a0893a90bc1617e3418491109957762fc85fd0ade047a85fc037040e036a801c06106ca09da7f4d5dd217e3fa401f9002a17f00dc01d90beb0bb447489c82a721f9584ec2e961306460c948285613b0ba40cc1979612b0bb0cc4199832720515edec2e97b71ff60cd4b0957b786565edac2ed12920120ca48a4550d8e825432c04c86f117e222a6d7d8091b5d60d6416845ab05f1e0c18256e790de2222ac0c17d034952e6278953aa1d306eca4b8d5e8bc702a4a7d45e18bc6178432c94b8a1770434b7346a18d4208426afc1bb04410dbe3b7836f05dd356e18f88c69ab311744b94d5787f60ff400d8d558dda0a5a44ed0e121d210a485d41b3913a357c45a8829260e355cac08bef0366356430e931912fe356a0d9c67f0c2222d441486bf2e8215744348d55212a06c40d984df25963362ac0d3071aae22d434897ff0d8e18746ac489d917e50e49ee886f2b8a55e4ac086650d96356c6ab88a90c0618743a585450f2e3564a78855d1139602e11a8c6e929f253cc03c1ef2da95e4e34788c10d911e163c2830683930724236571f837e20ccb8f574380320c2ab51c0992d455bee45f96faacc3181cba152fbacc24beab78c1f52de15b9633c96e4838307bc0e053438f0a5e4a075c45d072212cc0759343061527d633f89f4afff181ca8854e38c1e538aa7cc67f29f1263e303898eaf9f1d5442c57b9859e0f5ab7fc56d2dfd5ede1968ffeaf5320c4430508f8eb60b927f0cfe10286423a485c6310c5e0ffa32ec89911361a9432e865912155b6e44d86592db527e623f89f8aecb0b9c1d557618ce211c2baac72104ae1e52ba9c48f1d3918f631e97530ba5) (q (ReplayFast.packedGroup 6 0x2f2eb0b8d7a956b4e64c79497f8316023222cd39919c620ac44a818b08fa34a44f58ab51796116467288bf2b8a25fc6704459836a062c415847d1a5227ac9d494110cfe13b44f08bb529725ba43cb8cdf19b2156c22c4ab5a75250449cc8ce3112a50e43488ce50d8e2ed430e8cde8457644c1178235188d089ec8b822704552ace27584f31ad528865108ab3156a2ff445f886f26fa35e442081b303160ee444a85750e96040c90b808d07a9040e43781029af3311ca1c94149aeb35f41dc874b0f4a5c4a5fecc7f0c8e2ff4a6f990097fb27fc63f4ab5956a4e64c754ab5a8b24e646c14ab38a1a31fc5598ab517fa142cc6598ad28892ff6286990318fd28865108bfc9613230c347943e94432c241198a20976b157430587a12b5e589a584ca211612632cc784b09944208b46234a2194422ed46ba8b09319608a45e54d75944208d45da4cdd90a2265a530c29d23cd288e40a94ba944328841178a2314c2297c6bb8c46944708d4510ccdd1aea288c5108b371aef142cc564d75b196537c3238c4699bb062c66e808d1aed33761148b2097fb33746ba884103662ff46bc869129be4c1c36380b5261e13c4301933a9af32ff40d98bb504522fde5fb889497fb2ff40d98691112a1b1c30189529aeb35d49cc98f49aeb33746ba8d77a9be4e64c7b4d75a7322fea5fbcbcb12a642ec3058bf69adb185c4a94cdd8366062c3d184f1112a08cc9cc8c7d13c320a4248949092a713c4c39447592a611d2405c9e1101511d60da83dd08e931c62888bf58216357a5b3c55d0c0a0ee43d297d1293a50325b2d3a928221e8430796da93030e3c1ea489596ca260444a8b67046a08bc6239121271624349ce8c7f09be03b4639882d03165c24b778c7896cf2d9c114930716412d9e5fa9121271624349ce84df01da50a40c58b6b16c220b4b8496ef16cd2fd69838b36912b2d944c0943917ea4c1c590822f18ea4e64b778b210d221b1c301818b14c2297c63f8c7d18f2311c41496dd09ce21ac2dc87a1212a5c2444a8a05140e196c07681b3278a276cb71942d18e602d4aa3951518e12fd69838229046a2cdc0dd98330c8d2d964c0818b273235dc63b8bf51af21afc35d8229046a33745b290bb2f9a35d46b686070b725b7443581eb2dee5fb6bf68a02af9b20a40c5808d19ba4e2c48690bb09be03b4b848d7497eb50e44c0c98117ea08cc63b47998f3a1e6498d4d81823a517a4c0c981176a4c1ca224bfda88a2ed24c0d307046663c2115c22b1769062e0c5991d323622cca3498fa83172ff445986cb323a22d445995c513026474c8d8c7f1b0235f40c5861d2f9a2daa4c0cbfd31f21574c8e867f323622ccc908c7f0e96182c2c389812b8a4bac6c0818b2dc9648645a991c97fb6474c8d98ed17f963e645995c531f12ff645a8bfcb1f36474c8d854531f1647e0e38833297964769cc991cb227644c590591db23622e46c1591b91661b24332943310de6024446871d29b56466adb9564b22f2c841128b08b22b2c84a86c23717693cd679a950cb22708a459b5911870261ba21bc7fb086d643e0de81e293f306d44fc52c9a7da4b22b5ed6bd0879643606092b2ab83029469698a503b606e4ae056e790465b9ac85d177056645aac84cb2f1ecd641e1cf966eb20b014c2a9590384523392c80c23516d563fe012802903f21c22c7ec801301163ee45a8d78b1f322d46c058f78c8e31f2c7acb69046a31f2c79c22518f92fc65f8823318e563c611b8b20b1df08d45b458ed9166504ac75cce3045231f2c74c36900c24c5cc73c0fb11ee2492aeed5dd024963960b280e6b1c7236c04156578712595ac70c1d300620222c6fc1cd010951eea3d9134b1bb26dc3a95345807e4d12c3ac17530e9636e02e872d055a09e22c0c4470b0163662218402b1af0b3c9ea569382ea5a4a9b7c0c126dd63561c69432901318cc40456cb808e5b2ac69c0492a2d634606c80d71605601ec03821aaa2b06ecc18983303c6077c3108095032e5452322c1bf0c89633e1e5834cb03b0e1cc0e58cd917602324cfc99f2dc95316a6b86b32989632e08596e2b19321ac44c58c792762672a04d3c52811631674e8e9b088e3a02c61c7c70fb23c2a9cbc691272d6306282938aa97721c4a5d499f933e5044a7852ff82160404acd92ff02d128de9f0850910f619cc51b821ea96312eca5858bf8a0a4fdac5ec043015a62ee00c80e2b17302740f058b78e6a1d92c44c1bb275a622462d545789be14d2349c69328ad62d62f784d0b16722fcc58d4fb09a162b60dd8f70af5b1c94bd658ab8492091423458a783e621ec28484c4a6a305049a840078e5e1dbc1b58006b12f255449593170dae2732c23c5970ec9440ec239103055a3f12c23c24b05723f128e0c8b71052226a7bdd1c10b063deaaaec4f10f4e22dc414955c9e4b00d479246cd8d1e1b322c0c40d0b01242e40293fc8ffb242c95a87fd0d6960ce05492ecb0430edc3d2837ab0174c743bd936d061150b63a6942caf8b183c10657838186038ab88ce370282386a264c249048e1322b3dc76705b2076aaebc1bb043555b607998469ddb10ac29a4cff819a048a674c6f30805339e7768ce919fe138c6734ce989c213a46745203a40248143e19202a96704d40978f1c9ddb139477653d3b0421ad29d3c3330e1a59ea2b9c3212215) (ReplayFast.packedGroup 6 0x175637a88bb0baa2a7452c86f5146608cc11a8a47143a1a4498397ff151d17565289439148d07eea78899513161aec2dc86bd0a8a267c53f81fb0ba9294e3d088b911351bd69cc86f4941b0af415b8f4e931f1d3ca1346f58dea00a45728691131e2a5c0dd939d22425f0a4c7c22915091bd651986f5150a294c89e8aed131e2a8c57d46f59476283437a8a52941b28ec50696d1152d28360148ae5004a007c48698c102451bd61188a84842b21aca5f4029a732085489e8a55042a28cc0148a0d03d6297453394390de9299e35e94a3147d297611a8a0d942a283411b8a44941b183c1e488bb28722a342738b650f422754a1687ed14ba1d14b62402994aa28cc29e802915022854b668a0d0996208c5334a0d879222ec29e96cd1546208ca1c8a67151a12242738b65277d00a601487b9846a195237ac233141900a610a868703d6133c52a8a330d7a14f400b86f500521bbc32493b71046069411a94390f7228fc43596dd0f4216e435d8a031dc626aa52ad399042a2a1489e8ce2949722e453e46e78922497a10ad39914660854a1c8a5511761b9c24b86bd002e00a4012801f10de22fcc7f937d149629dcb068a4514d215747878ac5836a6102525c8bf117608ccb638a4b08fa497a551c53d002e00a4b6f96cd1046069252acd2f150908569cc8a33042a2bb45808a4f917256b453e42158dea1bbc3dc93990dce28cc10a8a4f2dba20a43d08af5140a281c4dc89db1176023469a8a8e949f22ec54e822f011a28fa10ac6f50dde1ee49cc86e7146615043168afd0d6a295427396dd10521e8457a8a05140e26e44ed8d3514ee133c93f874d154649ac10a8233149e1a44a6f97c294ab4e6454684cf158a504c1198a54958b2bc43a58a330c162a3437a86ef0f721b9c93f9275158a1b0c11a8233147e2954c6581bb2f852bf645d853d17f62a3457884cf0e964a04440926f2d9a2bf25fdc4e72dba20a43d08a05140e282c4dc89db12e234d453b84cf24fe359ca098bfa9acf22ec441888125064a243ec88430a6934d645d8d290a6234d257ad6dd140e276c4cc8a0513061e8441488bb0d7a35a46b3855d0c161d2c57a92b1254e3c2450686c313e935a627388bb13c2359e518823514ed34d63058d349ac7042caeb4d2f8466294a671c23514752fee1198a4e962f46ec8ff8315250d2be6b6f95672d992bd6307867f0e9615745fd4af38742048a575d6c12ba52b8689f8ae1162e105a570d13f083e105a568c22f14292b1e23c944894fb139c44cc86b0f422262528c23314b128ce5198a7d14a12a4e4198ce28e1321d43844a7d846629f2519ca7d152629f434881bb2e6a34bc568883315ea28cc579867b0c4a50e457c939d15c25b7450192eb120a21ac35f86b9099e07ac4d593930c7f061c2e2c63f0b8a0822519d43915f21a440dd97351a5e2b444198af5273a2b84b6e8a05116e264c98c8a7d158e180c2448851046a2bac89e8a329a5f50e434881bb08864e64be14a9384522a4a672c68b0c911c260f9870899c71a3cb9a4ce185ae61c266fc77b2c69336e1c389c699b3108c9c24c7fa5da1a549c84c79814e615a623c3392d952ff63b6962a8f531dbc3d44bfba9c6509a5fbc29b0da12f2e7c18b6b82763cca55ac0c12b4222b2558c1ad001e5952510d421283127fe9cc8da892ff08f439788d0912b566413546479ea60a9487f45dd8bba43840ea8f408bbb07440e78f9888eb1a440f14459840608047f9422b89ea20b423a939a836708ac22c85dd2732191c4ff897f112a42ec0d98ab109da360a0d9c18b08fa34a44f593a9156a06cc51094b90c1635f255ad46118f2182c0c58c7918ea5d0463f4a2183162daa4ffd399112a42ec0c596fb036631f45b38c788c8f4e6444a90bb260e062c51086470d222f2c4ff88bf02062ad45f8c74b24bd27fe85d8a211796191c3489399112a20ac55a89ff17ee35ca4ffc82b09c22fc44ff4bcb8c8e1a443429399112a35ec6bf898f17f5191e9cc889527ba191c6b884e11561191e36386030c8e4e649ee897f112a11f45e58bf789da2fc633f818b1a521d2c4f5944128224ea44358bb51add2f2e44a867f08fa062c6b98d7d09c2133c694874b0aba1aec5b385b913d627b44f989f7036650444c5898512e20f3ca7894270a6a1f1c03c8d2e94434e6444a90bb0316518455781b309d22884363860315622dae4a98b671af92ace503899929e12ac60c58bcb1b052886a3081b3155e4e6444a90bb0416199c34896d701da510c0c58d7504662fda2eec4590456288455985dd155e22549cc98ef288a1a44c6086c70366180c11a895316d52abe284985a8bbb4e642ee864708e611f455a8d6315622abca1c869103763dc40f181df306214545b1c095032e00aca7693cc8bbb22549cc818b31de19fca22823528722d8c5b585dd10d62d863a59440956708ac22c8ab3273222fcc8a8b2118fe22540c584ed18fa11f433f874b16c25104486886b18e92d8644a867f03160f243a58d6d2f8a51040d9886b318204746b74ab395662c8255ac47b08fa2fea559d4132a1925fe416882b1b0511661158a2108b22d8411a8c7288b342ec6b38bf1273235a444a818b28721a44bff8d6a845708ac9cc8a210316116466d808d1ad111661159399112a28840c5845912fe2ad45fd94390d22360c3638ab30c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x3804701843312fe1fd47034beb862602ec5f54dc584ae0b2c74b86ad0d5619ac3368e651dca3a44a008433098e3afc24d940e97d712e44fec5271d0d21767058ed109723a1223fc2431d323a5c189880d0e1e00ec29b80bb080a1c6c11f862b0c6211fc42e8e0b1cae3b0c768814300a210cc3b7943f1d6224bc24d87f51282237c4e083eb0e5200243b2857531be069a42ec80d1d2e090c74c847f10ba10cc2938e5890bb20341218e991d2e11fc189885d17d6050c01d80bb080a149c7728eb3287e12e43fa892f1d0e250446f873713fa4ec42ba808697d7149c707485d84863a64189870f0176101438d82bb0546387c7008e03287e10cc39b892f1c0e1d8c4f287f50aef2104403447f900218ec330866d030e078418980bb0c5610fc42e82070a3e31a45e1847f1c163b440a1943f0aee42fa23fc62b05763844151847f1c061174652485d8cc219b40f0862b1d86383c86082bb17d520363878e970176101412180472d1e0b5c1868dc5068e3a64745863b10ba17241da8ee51db650fca05892f1082279440643b58c7600ec74b80bb0c56081c752897d1dc615d41da90bf11d6239c47e892b287e44fc76843b598d204ac1da80af2cee322a752c0bb11de299a42ec8010cd619842e48ea52816230c42e4e8b8486371474c968f068e0c3416b870f0a6e3a5c05d823f0b923a2c7568e9f1ca63a943b784330b4e3a6c9d8849b0fea1ca446a82f29d175a3c18682d71d2e02ec11f94430ede50fc4978e8b1cb23b6c21985a71d664ec43fa872913813a2eb47830d05ae011c1218e8b086651162938e569d173a5c05d80d50d5a1aa431686310cd619b4745873700d259acb39802b08da0e740694e8ba87e24bc49a876f047e3a2c3fa85271d613a2e4e0897f0e523a2c2d393b0a887090c74c8ed10a4e3b92a1fc3612c9d50562ba87649b8b5a3c16b804701aa0d4ca1f85d11d2e1ab4355862b0cd619b47708e631d9e10cc26394151d7a11bc747849b088e371c2a285c91b8a169c780543f8cc2061c2e885c91e02059c2d3950b016550662e88e62a82b0b5c38d82430cd619b439b966b2ce65a941cf846ca7ab1c6c9ea540f888e35929f0c62b12ad4efe0e99826a77b19b433081e28357078c0d553a78d56223a9c8c72d20054e1602496b2a6d710b48a6530f86ce616274cc731261d3a5e74c8e96a693059c36353458cc2491a987c62f0c5a1c54a8d52a78eea1ef2944c15f07ad49ae33086c8a48f0594363519583aa3dc28c7c843155545de0b180e6a2d7012cc365133871a22948994e998a523a6289fc1d103fe18ec0ca513d8c56154a882c59d295143f62ba8552a1e3010c3168631018260e2708ce5b03a63842860ce5903a6383a81bce5303a63812804c6610d693fe648e80829f83176c69fd64d124a23dc07f4ccb86224142570cae11996404c18f902899970cd4190919495c340cc8cf831d23f12b465688325065a0c4c88b4ad195a24024187902095a30c541938ff895830c941968e7a957b3de4bd693b69577174477a4a63891e11f46654a49891a34fa51ac6e10dc61eea44ec5cb1df1108e33485f30d69047e065811e8837227420d9639217a108c8784417946a105c89f4a35946a2b8220dc89d2c72106c20f90c08b6b09cc2da88c689731dbc1b596590b6a0bc225bc4b9096d28961668ad0815b05fc0d3401fa06e40b200bca63005214f400b801f27324f7445f943915825bbc34281030d96292455d8abd0c3a1d2c2a28a25015a01f47e04a639b06289411a8a629f8f160c7e350fb8b06152a579c0c102b217bc0378af293cf00fc4f350e586e2624a870c039274d423e01b92469ad718446b54f71805e5992551c3a315452a060a78a80949b0c445264215916a085213fc09504fd3d0e45c94b895730c5455c4f259186503a66cc2b519b13c3e20c96929e1301e47924ee38e1e4d1257ac87d15e9360e8c780289afb0d14b5d4d7b8696577a6bcc0d12ff51e1606887848c7b1adc31e4d75a11e4392143d36b050d21a635f88689ae7539caa0420d916a08326b8c8b5269135be45a97fe9ad719eca3e4d698cf6553a6b3c8b52ded34d645d98549a5f03ccba24ce383ee5d5a5fdc8b52e152bf635b953c95f722ecb924af5906e5382578d2cd2f3e2bb6144847095d306ecb0a810095bb010ca664ad180d2595a1d0c3a12c792ae61af80bd2ce12a8e45298b4951f44e415690fc8f832a3c55187c1057a0aec7b64aa3951e3d948b582bf22ed2a3e5478aa3054a0a9c7d04aa3951e3e0415691e6951f0a8c15582a91f1129865478a6130ba0a8c1559126951f2a3cc8582af056e45ca547d0fd21f60af48824a6185360a84530421d8d6a19b410e4025848e004401280cb25e5087ec37830303e2087a540c14d028240ba53fc12f0172018406d80fb11e2239a53ec39b2c85299e0ff8f4294ab1b94a2d4a4d86c21dbc24d82ee948f0f2cc1e46f5b1da0232014c0290dea1be611498cd15a11bbe33294328bab16e4a1740298dde00a42ea8a6f046629322eac7090ba91bbe2ea86f5108206ec37786f90d22291a37cc5d522421bbe2ea869127ba00a457486ef0dea21040dd86912e6a1be441f86c70c0629bc52a8add12a62ae411a98cb145929764cb8a05176929565379307046a28b2528d3b708721922523d39d2f8528ce9de867327c1) (ReplayFast.packedGroup 6 0x3a643f18e6088ff397c2e58e62876b0ed423f82071db61f74770447f876a11fc76d85cb1dc111fe17383b506be101431584a30da610d44ab86dd1dfe3c1423f8ef48dbb172444e46d3806e0c4c05d862b0da6052c2e485cb217e39ec77c8f0711d6587498f8e1d05620932369c62b1dfe3c0473b90e10ba2050c77a961d1c2d128e28f831301aa0b9c1d883b506a60d7c25186d31d9e172c76546d38e8a0d7c13a879706260ec415e8441016a0b7417280690da62fbc2e58eea8da711746b244a38e8a18ac63d86690cd6198421a895710be16ac36a8c7d18ee210c2a28efc876b0d7c1248275062602ec202866b0cc23a641da8edb1dfe081c25184351d96217c78282bd108631f412b8c6a894700dc73b83c397f260b21dac35f04ea092474c83b50fc63b7a1dac7e30747092474c85271d990d7e13a835f06260b9c1d880d51caa3acc10383a31d720ed4251834d04860f0a251ca5f07873a643f18eba876b3ae42e58ebc87470d7c72a82751d66147c75a8207006e0c4c05d82e7076203540a390bf11d6239c49583a31d7a0d4c55c818b1c8e2a8c76043a385ce0ec41d18ebb1d32090c1a6979a8747233c98f8405074660b473743a38eea18bc31682430e425d5437e873d1d060d6c153939118ba0e8c723427586be0c4c05d82751d7e1b4c72a427584ea0f0c18980bb05ce0ec4202862b086a1b7412b8261094625cc72b8ed11d0a3b4ca1f892f119e4c3c70583b512ae3b224b9c3c304ea149c251c435062602ec173862b1d0e3b947738ec30546128c25c8edf1c1e11fcb0e8ed88dbb09d41e1831301761b747438ee51d860a8c25180b509723b7c16b8e0e8dbb09d421a94450c560c4c1038c7b12ae149c36aced30c763b2213ac313017609d47278e7d0da700dc4b94275878610141af8275062602ec75f8e831cde50fc14d969684eb0c4c01c82751222217436e824c84eb0c4c05d862f0c622554495943f1da23a44157835b2c560bb436b849731b209d21e1c52d1cb20d7c2968eb3080a0f0c369831301763b947618e73287e4d5c42e46d3886a3b9a1e1c52d05ce18ac25183c31dbe11fc4ab8ed887870d7c29684a3006e0c4c05d840512e6091418980bb0c5e18b47688e7d1e16217439b891112560f0c3b5876d0dfa1c5478843c385e60bc424b835d0785128e3e68ee487d31c4412a43c38c5e18c475f925b1de50d7e17386ad0d560f6c1af849b098e511418982e7076203541038c75069a095c63183b3062602ec17689330786597a1afce5906be00e418980bb047e10140ba8e11094650fc4978933263e2504126825505320acc14d86d30daa0fa4469844300b23a14b3c8ecc894738441af84a300720c4c05d84051cca1b7614d8e848947384436e84a31d8e38441af8039062602ec2028ed11c3e39965fc963a9c3f0e7c39e8299056259ac7054e1186be00e418980bb080a21745fccbf91231359639e839f052d2fbe1228ef31de21cf4533c62f0c5a54721afce731d861b7425183db06260b9c1d880d50c5e18b4336866104863594533835f087e3b5c7728725073e1cf437e8e110eea0784860835317dd3846164966a86bf0f6c1af82430c5e18b421f8ee51c961c9439e83a10dfa0b2c3ba8c739dbe1f647704a679d860c4c05d840518e60d6c728803714ce07440ff88eb1b8b23f489a4c739d860f6c335866d08de35947438dc5088e0c4c17383b101aa39641a981ff18e537162238243080a18bc31687211dca1dd437e87291b8a247c95c852b2c561b6c1f481751cb1380639782749b8b0a8c22382749acb02ec189943f126623b46e2497392e650fa36ec6dd1cae0c4c05d80371aca05d401b8313017610141f586db05e625ce5fc89328dbb0c4c05d84050dba25cc4738dc59cb200dc5334973925624f417982ed2a961b6c1ad83e707d6110c0ba8e4112e6394236ec6dd1dc935964a18bf991da299a42ec039055e0932406c7cd1dbd1b7672c80bb062650fc4978941263e08fc202803702ea11341f58443088e11e436986dd04a6003402c87cd1ce63b7c40682cb1d0d2036b3c8e868aef3a5c35686ab0cd619b4406847f0aee0b5416582571b8a50042198e9f098e3a6cc62831d093635922bbc80d1d2e15dc330866d0e360c34134805103c20c74315885d0c763b0c86081ff1785217638d826900a239622bbc47f101a00ec74b80bb0e36090c42e8e990aee09a405a80511c222fe431d8e011cae3994154876f1ca25abc1ac82f1126623b49a88e5897f3198433681e10c562fe470f8e0b039e395a70fc6610cda0784315848d17f13846330866d03c218ac74e8e53206e4c822bbc2431d321c3c29b80bb080a1c6c11f83471d3e3ab43b78dc508663a6c24d87f505e624bc4f289c10e5215dc3b14dc59d3a3a7c315866d0cc2078472990370c76081c5e1485d901a2174406866d0cc237140f094190c7617443158ee11d9e081c0e98bc29b8b3a5c05d84050e36090c21985d11dc23b3c75e849b1b8a1cdc3988e8f1e220aa425c4dc58fea3a5c317862d0dfa5a943b582f3125e250422283e71f963bc422199071d1d2fae2e88ece88ff11fc40093a690bb174470e447f9d2e0c4c406870f0a6e02ec121862b0cda198474c847f05320b2c12b885d17d6061c31d81e103a22fe25f5c2cb05323a5c18980bb1b8a1dbca1f893517d6)) (q (ReplayFast.packedGroup 6 0x1e1418281f70d69337e630848f194d216e66f931310b536ae95d937a90b7123423c8c22876712141d985348eb71d6c42d4d7fad9a4d04bfa4d65873601942f7815d1a9d356621a976c9a9f032c0914cdf99be4c4c5f64cdf88f64c4c6a0491d81062474b2c4c7d8e0e0ae47ab4c7b8ede0dac1784c7786320c747394c758dc25a1a637c15f0d8d2ff640787fe97f300bcbee4bef82ae22b25f5c6890ce92cde38d82d50ec522bea9586c690f31874aa84877872605a23d9c87710f21ecc4574b2188365e8420b4ac1801e530a251c4a31ecd2aee00894ae9573493492787c324a129fe3d2923094cf1c6438b93b694bf004c05749fd845e2c924e1c4e309d236aa4b9c233179d217620590f28dbb08b45e244a38946460236acc5b03b918b649f93b68aef0da41b8918489470ae487f435f89fe4e9216ec50529dd09d636e8abb1e01062e01b820f03fe29fa05ac66b0cda11b202bc05724d602d41b24057880a062c05a84a306be15dc126891911da0b7413a8e97048e1b5402b87c70fba21747814057876203541ab84a30c563b847318f11040e4cd472687d31e0220343158c7b0c5a18c477c854518ee169c1e483b900ae2c840848c6e913b0d9c700485d8c56174477d880d8e3262722bbc0b5101a0b742bb480d816a0b7473e83650fa239fa1b2c88708810d7e05a82751d2e0c34560877b26e202d416e83251cfa1f3473c422780c25f5a05ac2dd06be0d9405a82570d5a03541af82dd04ea3a5c1d886690cd619b440683c30e86337c16497270436051c0b48227166d20361af86d585ba0ec4c61973a816b0d7c0c582dd04ea3a5c05a83658652203477240b5876202d41a083652e75089e0b482268da70cb4770447188e23c1a23fce631e2618ec77c44719e26210c767436586ca0d7e1af93e103160b7423f832908e21b7410386d51df2217416b86d290bb3874b9393bf1d9d1b4e3158c690ba2151478085a718c911fe77083a38f8e3b921afc2752c1e3a5a0c5c2751d2e0a640c582a3054a0e8c23f834106bd11fe0c5829b054639c21d1c18b05460b7476887c71d9d0d7eaf08e0a83170d7c0c583291d0d062e1af818b1d1e0b743e38e9083170e8c1af8e51053209d474b862b06824c9c0c58e891d2a221c74396831d250e8e1af8e6b055e3a121afc2dd04ea3a5c31583a308fe1cdc1af86d3055e0ac4705961d1d9e1b563e385d11df51b4e39b835f0aef39f43e38e7a86bf091c317862d06bd11fe1d1857708fe39e22bbc2af05663b3228fc5d11db10e8e13a8e9707460f0c14c82470a3e1b4c39298910aee38749f085d11c251b4e1e193a68aef18b431880472c95147e1e182bb27c22fac76443c3848e18bc316877b0e421bf21d1c73707460aec15f8ecc87471cdc1d18e1b057a382a1d1c7370dc20a6413a8e97008e09a41a083a31e0e0af476743a38e6e0d9616e98c286bf1deca0e42dd85ba14b476142a7854e4e4216ec3bf05ba09d474b8781048e18bc316835f0e7a0e5437e825f04c61c94aec93db2b9d0d7e16e82751d2e1e04123862f0c5a0d9437e825f04c61c6c1af80b486cb1cc41af82dd04ea3a5c3c08365016a149cbaa8c7286cb09d474b83410a4e31ca1afc2a3057a3a3216ec2751d2e1e0412383b101aa18c41af830d08820d5c1e18a670e521cf416e8a610a3e5c041d183648a3f10ec13a8e97080a0fb4259851f10ba39cc7278e6b1cea081c2258c608a3f24444aa89fd06c6149c76b436386c648921b2c3b104ea3a5c123878108820f0c1af80d506ae299c39e8a6105ba1ca418684a3080a29f41b2885d122224644aa88ed0a3e400c99a8e87040e394228fc5291c950d967398e4f1c8639ac103836518b90e8e335866d074511c673183b58ba239721afc2751d2e1e0412383b1087611041da83ed13860f0c1af8325065239ca1e1c62f0c5a54a21dac62f0c6219ac33695cf08060e8e1ca839908e10d7e16e8a61016909d61d1835f049209d4189866b0cc20f0c72c83b5086a399c9d38e9910be398415e88430a3e095c555451f840631f21dace5907460ed413a831301760b9c1d880d5080a393c220834d10ba062c4888e691256221c7319497157212647208aa31cb50f0e06a83a306be09d418982e70762101428f8441069a0f0c0c5885d122224ac2938ee90aee221c7704577862602ec5fe967115720d74369451f81aa0e8c1af824904ea0b9c1d8862f0c5a18ac21a851f04ae098c1a987751d321bf439e8577040e1b547868e8d054631a431d89571ded1b5615e97232c7d15de330866b10be18ac77393e11dbe3b6442182bd1a9d147e1af843507460c4c173862b0cd619842938ee727c23b6431d857710be3b7c4218d7e8787035418982e7076239cc1a682072e465ab21d1ce57006e0d7c72b83b5049209d418982e707620354317862d07460d3413183530eea3a6476186fd1d9a147c103873d0fc23b1c7428ed515460a9c7249335312e239a1d1c31306be0e8c72b862b1d8639c4103843518f6255c36a43a3876a0d7c13a83c31cae0c4c0c58039017610147618ed50a3e081c7638aa31c9204c499a90e111d63b3c98f982d07450f0e01c824b06be092413a831301760b9c1d880d5080a0d4474c8e5707863b32369ced71d0e356472544a3807200dc727447f857a39c21dac35f049209d41da8e5f08fe) (q (ReplayFast.packedGroup 6 0x16ba677c83b0a1e5ada669c5f923fd31c6a198791106930ce0e2971a97b308a459d49ef869e5f1c1a949458b4a3cd23dec6ed0f79194e356821a8ca30f744f78949128a194c32892c894c708d41148b048f7b1bcc3de47b98e9e1fb208cd513023200aa2fbc6910a1e535ca628d5f260e1ab42fb96b88b232f642c88a631b4a30cca1c8df9117213c43dc90bb1be630e46f2939d121a37540768c41905a5c2261cc5b90c0e1aec3d186bf03d653044359116986708a46914a6397b216441148d23318237945318df91172139c3dc98cb217637546f99617260e37b2531c59117b208a46918c710f7121b632a98cb1a4516465ec886d14c61ee43488591185718743634591845250e434884d11bea16441dc8c2b21d21b1c0af8159206a080c8fd4c2b8d2234746928d6f186516466d38da119de36342c88bfa94c721b45ec87b90d2222eca6f9439260e1b1c6a487670c0618742688df514c60ee43f689d5275230846a8848f24b9298e6d38da11ade366a436cbd910da63043488229046a1954a1c8d25260e1b1c68b861d14c52b4e28388bf25ae5f649e04aa9917e47ba553c60f0f4234d2531cd6f1a3921b65ec8c2b0f7208a461c886d1a1e350c6e38c71217611e41e2874d1bce377c2dc86071ae121b635d869103d6133c553886d037631c40858bf51b06375c10d84df03de4c1c531847d15a65b52531c8bb0a6a259c4b593a913725b746948dee90db22ec531886c954f0ec41e28cd315522a9c63890bb021650ec6a88d4d187f180c10a4c398452392468782291c92341423e88bb10db50e46eb886d140a26e46948c33a60e345a615cbd90f721a4445d808d3196537c669848f078a1d340df94fd1a5a345c3b3861123ce059c92a4c2190523d0a604c10700ed202e0dd98be8c8b13fc05183cf26c2191413e8665266e0b6c81693ce87c70f8c4054bd9984208cc61f88bb08fa20ac1148bd9187230242748c2b18824cfc5028235137219546949307186530ae60483b9117622fc5578c2b099e14d44b589b91a5251a46194c39987e08a45ec847d2df631049188c2b28c21ee2610c233184230fc1148bd928b2310411a8655260e42ecc658c331872302491cc60b12a548c6b6e8a05137220a445d8d29046a30cc9838654a45f22fc365421590d61afc10a52258c0e56128cfc6bd1056120c3a5860b1a5215744f58ac5282256c2236c83708d94666bd28887148d44fe3a6933aa25756ec1a74d7384ae35ca894c00f317537d66fa87a10f46368288bca03140e26ac4cc97c8a2171abc35884c2a1bf1abc44550cb877655b2863c6172f1134ae92490f3080e1094997928a90db56346824453ab1653b411041e588ee0f740f28d2b0952114c351886d0cb64c6c2ef50b78dee00aa819c0f9291d363627684f11b1940b60289860a04304740145013837e5caa801c7a1155a50aa4e3c0a329b9263e30584932612263a1cec39d138d39065288e409ff73fec8019147066a401a801c3310666413a7fdd06d22ba0cbc93e4fed85423d927e6cd79096d3cf623284671e6929467bc8a509e2313448f5469da99e1a74a68498f8d0202044c74f0d9af21ad2720d5b7157a5db434c4cff8d7e21ac35d8215842a16e4bf68d6697db1a44720442380e219a435a842319fd29d682b9287064246ea524ca7514912f8e243847317c529d653a8487090a2fb2524ca751492305a785d0b7085644aa782c62b2b364d62453c8a710bb1fe441f44079e0a101c42e4f05a45e107486f4f03aede55944484f01801e00640744eff9fda3c740e990269df721d42634ef7a3e640b418e91989deb21148d245f98bf246ec19490248bf30c4c18890568a835dac2a097e523fd150691c8311225914fe29f85410bf200a25accb591dea3bdc188832b222d3bde894831f22153bd65ac956f06625cf2779cef31dea409c19590449deb0cd419491e89de7478481f832d24850fc61f88fcc9d73031475c4ef18d6e4fc2775d7b5184d3b56438881311153b1e763960106460ca48064ec7a0ae453c19291fe9d83008cb4e4ebf8d7a5f7a665cebf1996433275fd78d1997332c20e840b23b1332e867840721952b865708ebf1d820c4c6654ec19d7e46d419490209d7f0cac1968315202d39fe0108e7e9d73010c0744eb58c561ad2752c015004e06b274ad39919353a4ea7692f29d171a2c7454ad195a2073c0e88f7495a33cf40ea90c68ae72b442b94e91860661bc067821a8ac721ac17484f70ac654ca745d47932324eda741c18303f1386e3ba92e28ae7386c74183330ae53a0e7fd831b202539fe00980e89cf30044ae44e778e4a549a57ec5b915f939d61d88151026e3f8255dcabb2b0255d23b1c71b0ec51bbe37786c89ce3166c2554e6f91c63dc2735c7412cd539a62688a352a45399607996609cc3180cc074e5b804257fa72ac9d50fd50726148829310760722727c0512f421b941354d8f9b1e0ad415d91269b1f479c15891389563620455849ffa9be1a4472493990d9250e498386c71166339c30e89ff011a363a726cd6f19d939260518e478d2253726c7cceb19da35bc67949ff93fe363c6ce96171b45390e43788bd111939060dd81dc9c3f262c975863c9c372b44894919f063240ca70bc74b0c2e1fb2708ce1109ae132c6584e119936133c6db40ad835202b421e4e01860e) (ReplayFast.packedGroup 6 0x5b9ca34951687670ecc9dc46578d0a4c1ca8743b392a21a149cc8c35076608d411486c70d9250e45a38cf119f6180c4598d272fce4c1c27887a309ae2de468f8b690a6a2364a0643b392a2504ca2c88b3046a1a14363862b27320ecc5d78aff1b522c0485d981129be2ba4c4484d11bee3cf46a98abd0ece1e947af43b3846a1a14363939d0332067c315939907662b945cd8ae31b2e42ecc0894df15d262243d184d11e7a351455e87671ebd0ece9cc939d25ce08d47088c350d0a07ac43583b31b6e2de429a89672752225c32b8c5b0d7647ba62dd4c11b452de60df848503c62aac05494df0c410ece9ce92e7037e1874a898a3b14722e145bc802b298215bc505930512e2351c1d98095155530d669194df1a7130ae0df8ba18a16114a54bc5b9152d1b560dd93ad0da92da668f855d1a310a36051828c8f674e641148d268f5b1ecc3d64b4f952a5b8a58ccb5312b62d3a565c3c907722dea564c2f72fea5b340cf94549567230cae24a978c0a52aa549cc5b29a913260dd8a932e3e35da16ec1f30a0a132416e4a958332067ca764a6389da585a530c7a7156658a24ffc1bb275a07cc43a8e49310e1ad485b85c0874b091412383a4933720cc9c341fb83f634749cc823312d322e445994131885253e1198d0e86f3199c10d43018466298a0fdd3991be20c044a792e706f207ec26b818f045208d435c8969168e2de45cd8d23037653040f5886b1406282c9f992eb12e212b41d9853515561034c1986410cf22e824b4c94f06f21a4418082291be24e644b48cf11a2230e46158d1e92d30de40fd8df127320c044a784d7031e347498390bb25ce1a444ff899b29ce2aac242853512ce25a49d492eb2dca376ca608d9c933743a40768a60929f0de418081fb080a08d46f893991a3a18cc4a7899b147228ec5cd895b1aee2e424cdcd8325c50de618081fb045208d41198df127322c645ed8c2d217607ac43584e712b630ec61198cb1b1a302a180c1fb09ae08a411a8df12732266c1808b4716f24e746fc8b90860307ec6f893990602266c34884d7031e10141148379121a03b49ce90bb205a4c1c530ca611ba637e46d14a618f42267cb84882d1b9d266e18098c1129f4e641148235168e1a440fd84051be20de698386c70c3a4b7a180c229046a08cc6f89399262507ee1148235046637c49cc81fb170a2b2c5648cfb182e48c485d86911b7e361c3d381bb03be061c4cf94291b7507ee11482351be24e6435c8379152a1a44363860303f64b9c4a78a3914762d1c5bc8d23173606ec3d194c103d6133c4358a03140e24149f989db095e0c043f582e716d21e240ef81872a2a08241eb80d506a5253e9cc8df103f64b9c54a86910d8e08a468e861d260e253c6788d111872347a4a7cd830d22271c5558d390ece266ca7e894f02ce09141218a6093371a444e3851521d2562c083815d02be59b481a8243133507ee54a86910d8e08a411a8df1273207ec51c8a3b168e2e6c6bb84cf09ce2e446cd9515155507ee54a86910d8e180c1148df12732187498381fb1a22347c6f78d1883f74c1c54a86910d8e18743018df12732271c5fa98cb1556137c0fd84cf040237849648dda83f737c49cc81fb1bc2366c6e941fb9be24e643d08a971b92373c43581fa952f366c9274a95845208d41198df127322c645ed8c2d21764c1c4358c3b186a1e8430581fa86f308a411a82331be24e6498986910d8e2a548168379168e33c4983861d0f46346468f899f2c2e061c9c98d0686f340b434886c70c0621d44a681f3121a06ec94580ed16f2348c5c887a3267e281c49c89db06f21fac1738789098e5aa496a4a95b1822a5c54a8b4708d64c1c30e8d07206647fc68c531396322f6c98990bb273a4c1c61d8c231aa24c86b0b8c34a05b137c9c5902ca6272c64a308bdaa61313b42738dc8a5cf13c42738d969b6f36dc6c38c391b7d4b8e0dd869124623a940ef52df99f6346468f818f25931e844cf528bae5224340f981072d4e40d2935c1072069496e0148108a06b06ec9d690bb005240d2927d6171bb547feb0b8d1e9be34e6468e8233046a08a46218baf1a4e47fc57f8b011b86063c9188da9217637dc3d2899f260e37c2918c6910376042cc0351ff8d222bfc580894ea3df1af4a7a503598b600ac0ce8beca06713b42798d06a05b13c42798cf09e6b0674130843a9b97028c9e74d99846a2d226c8cd991b96138c6c84d9989d213846cc4e559586005c0154b0d846a2c32724c10d121937e627888b907724cfc239944e9beb06f404781e29be71ebc9724def90d61e840fd4ded84662c426f3d8a5005516264c185889bcb183c3d08b651ca9377e12b9607283610ea6ebc3cb2f1d0d7e0df835e9bab19d43a098ae9b8f095c17b98ce9b4f08d458d4da5846a08cc58d4da183e6141496f480b823a202a6cdd38f158d3636b148d739d7e280a6a8c4f109da30026a6c71531ad3476a1c8d1c9a8708d46a14d498d2235ca69cc3b9078a34e24ffc3b9078a27fc69c4d4384522d1a26cc4d9036534b62ae8605134134960ce98b89a470ee41e48b789a3b4e641198d1d046622fc9cc86b9046a1bbca3486cb16321e5c61a86030c3a348c61d8995133e15149734d23917e42ec98386ef187660fc61a4d1d84522f6a68bc60b2065343e11a8b188dbf1b7c46d4d058e3e)))) (q (q (ReplayFast.packedGroup 6 0x20a445d84ed1bf210bc68a909514a6196c3278a05141626e49e28971109a213cc1a853510021da413783b101462ff2217c4ed0d0a4f746c197e72632180c45d867f0e962144a20896b140a263452e869b0d4614d456391c1152233b41d883bf0f8e33440d985d30bae028c17b854301aa51aca17864900a253921efc4d703f6079403588bb12a227fc11a81e92632180c34286c9167a2d0435d84ed1bf219fc3a5885128822ce44b58a05131a1a8c29a91c107620efc3e381b30bae2b2406a8887287907a698c86030d0a4f74364823503f607944a8806b13fe22ec5a48d0915362a6467e93072fce20ac26b8d1b1a4219fc3a58d2910a21aec2ae85b915ca0ecc4f689f3120e265c4c685df2e1e33cc3cf879b128e2614a13858700b6150c2a48649276e061c4008887086210bc12583e107be492c4da81b303d2136a2e0ccf71ade33e22c6cd031ade3402035c87503ca1a1431593990e1206ec0f9939d27162434890974b0d6a4c645d680cd00d61702038c3b91e861e8c9ff406b8c561bac37b86f3107e19d4038806b3095079611981fb11b2302c11493190c0607941808bd30c3a07ac35d821517ad07960fd88d9046a4c643018c0b03ca4c1cb778b11182e2c520f2c68503ca208c9db937f03464c640fd88d9046a520c3018c0b1176150c5288c112176306433f874b1846254c247847d0a623094b6e8a051306161c2c6855d00f2307c60387b317d1309655e8c289833309c60b8c309823180c45d8b110c422c4c43584e70cfe1d2c4a99441161611f4c458b0e981707949bf81a30d0a208c9db92d518160c0498395169817079441192d50f1221d40fd88d910521a149db854326fe068c31581f3129a1fcca8b854d260e36846a882352dde2c5435d850c91b3079460588d91821302e0fd88bb0d0a079441193b70a86528411a93191636180c30e9307187a30dc2ae8ae50cfe1d2c606858731962614aa68c2513e65fda0f2c23303ca4c1c58681e518164c1c1804c0b8466079498381fb181652846d3823526325bbc5888b150c06305e35d8c38981707ec45d81e5260e135c5578da7105208d4b77939d162a2c3c2768df92e122c2c076945e83cb08cc0f28c0b03ca07ec2448301182e07ec45b868504524c645ea86030c3a214452e8bd6982f1a149ee81e5182308a45ee41e58d0a07ec0f28c130c22305c85d8c1527ba15742dc8ae51832359c5ff94611821305e58681e58d0a07ec26b8489182e42ec98c86c90c0622cc0f28c2318621aec61a8c27187307ac10a4c35a8c24e746028df91839308e98c860321761a144288953140a2974b6e8c2928c2301a0f2c6850d9222cc98c860327ba42ec0fd848909ae30dc61e885107662b944b5895d132e1e7c6069461319630bcaa68c251a5213844f58ac72de64fb40f24c178d0a4f740fd84890d0a369c45b823526322c4c301862110a2254c5028b0b2dba0474a2f8b10981708a45e74bfd8d0a4edc6bf8f790e320b7a5edd5431669229e02780e28bef183c86544d390d6134a29fc53f2b3d17b62fb85ec8e731ce44534bd19066404a5d7c70521f52c062058b008ddf22fc3774ba78866393a5cdc03318f92e164178bfc95bb055456e4b7d809e520a5bcc38f02be34c25b4c9c72a292d9ec3e8d748aaf1b842ab49e1b0a23b1229ec53d2b8113d645a89e089a713d42694b478a7e5d8a580c2a930e92bfe05e98e895cb22ec5b34ad780f2440a56ac47d09222f42533d3470b65293e95d981a947713c42738c028cbf197c54b4a3782623cea4ffc47d091233d24c8c47d09122df24adcb9d172a2e5c4a7ca5d0d0a182c42847b384fa0f3c16f43b38c0e1a1466e94f083f707ec9cc859112b65714459931904661a141d993990f664f744a8894f1846310cc08861d146e293a3d9c229046608d41d9939913fe1eca4add5c5116608a411982350d0a0ecc9cc899127ba1ecc4ff8a371476299c85d8b8512b62eba533d3992b8a22cc34293dd13220ecc11a823304521ecc4ff8a3715ca60445338dbf1b86585c6dd4a67a73208ccae288b313221a149ee83b3046a08a43d989ff14ce2b940dd8a3714765f0c98c895b15fe623251dd5c511662e6c85d98111475299e6168c1712b6310a4ffc68527ba571445993190c5621d438481f30d6a299c9c598c103762434ba580cd175a170437586f3107e19d4211806b28d627fa533d31318851eceae288b3045208d43d94991ab8a4c641148233046a0ecc9cc8ad515ae2e446118d0721766044c4481bb28d65d2c9d6802b020e243445f899085bb520416e4a4fa64230ea51dcde11bb6585c6f44a3789c24c246f449919ba6373c6ec8a4f1b9121b60f98a36874b042c1d292fe8f671a141d99399168e341cbf393071a3e4f7468c8a630f65143630385b914a626442e943b3a73207ec1d9850d046a08a44364a3994ce1d82286c3b3273214340e3850b319608d44a796e32b165d2c51c8a3b29d92b969cc8b9b174e55ec5d786bb03d621ac30385b90f42445c525450da73214346a14ae383325bc2286c3b3273208cc11493192b8a60445ed8d190c06187445994df1a3e2aac3b483c5157a14346934abd8f4250149964967ac0e06ca1d9d39903f616449cc8685076608cc114894f0d924f746058bdb21764e744598c43187630e461648d990465b349bf81a3117e) (q (ReplayFast.packedGroup 6 0x44841e483b91671079643a810903f64e6411a84a90d2250e43638b87169228fc51e894d037607cc48681e5084654545bd83d716ba59b43a682711d0245cc33a8a552b8512a6119823506022abc58d445392fe249a217d46f04350a1e0f5886b1ae65b7210ac48f179e2b545e4936117a508261198109161907a645d8be126162b1a0c7c47d031d07965c98d091b622b64486972924d5063e99297e2823308cc5ee4109845207ec24484d700d64e6411a81191176164433d86b9031e20144a589491992042412583db0e961d34415823303ca1a44415943903d24c1c6a594e71ba107a6aa98ba32a862d720f2c405035207945ee89af17a907960f29307183a516461b41e583ca516458d41e5972622fc861411983f612240359399116e20a42c881098d72063c485406b845208d410481e900d607944a881fb050e07ac08493070d764c64b778603042a2e0a084c20903f607944a8806b03d208d414396dd140a26e441488b7085e06ec98c974b0c065e640cc81092176289c5148b810232254c6948d5f16da142c4c8410983ca07ec4a88235041207a421793190c0601ac14381eb0212114cc6586bb042a36e44a98d8488a707ecb6e8a05137207ac41488b70d7608546d697f71b710a1e3428b7f260e5f9c6d98d6f1b69082611481e512a207a4104943919f908260f481e512a21a14a0988bf26322b345678235311a2e1a0f4c22903f607a441488b70912135c0f2823504126064983858d050e07ac26996dd09ce282c98c96ef12e2180c0148535078a114caa18b4d143e30ac59a445383d633fc5c6428783f607a441488b70912135c2c681e504124c1cc0c823500d625445168b3f14562dc40dd845326325bbc2858603172e2e249fa85b903322a54286821b163207c4b51802a841308d40fd81e9105222dc24484d703ca1a142c693190c0608240f584d32dba139c5028a0b10a225c429a83c5050e2d041d9cd0129be333a143d3190c0606ecba59799050e5f9c1d998cb29be34da1d9c1eb19fe3732143cb8b146228bc5a78b72841308d40f4806b03ca1a140fd8209167e342cbf383de84134c640fd81e9105222dc24484d70b1a224c03581e50d0a06ecba59799030e066414397e71b060824c658d93129e3652104c1fb105222dc24484d70b1a224c1d98bf509be224c0fd8829116e122426b858d0766358c0f3810b03764eb4ba58603041210c656d988c841307ec45b8893091219fc3a5885128821a6c10443b38a2a0eca143d3190c0622dc4498685145a2e54515895b050e2144a89811909be2814015821b238215bc358961e87bf35bc68643b3956e2ba2143ca2d1456114c5b841e98452135c03581e50d0a07ec11a8287260e07a445d9307303212244a89413037622fc98c96ef173a28f451f860317520eccaa18b5d0e9a5d245d08b7a876728fc51e8b9d03764fd45c9819927660f7427083b3152a086c0f88de687672ea45bd851509a229fa143c23509ae01ac0f281fb07be50e445d84890d0a2a745a48d1b2fce18444288d2112d625744cb89d915ca0ecc54b8cf30f2e03b421881bf29be195cba58cd703320f14a0385350366137c1e682868863344c97d85171a1214d41ee83b12eca12a21efc1fb1176122426b81e50d0a504c0dd88bf26325d2c301979903320f7c85d9513147a2e8c51f802b10a204642b7896b1abe137c29a83c5159609fc5ae43df83ca4c6430181fb282622fc0dd974b1176122426b806b0d0a18841ef98cb29be10c46ee8deb1b3e352c3a69748886300a445d885112d610c41dc8ae50a6a138c6f14431958634ec08083c528ad0f7e0f281bb263218849d680292e965e640cc818703f6504c45f86bb0c0622ec244806b0d0a0f7c6b1810b17ea079c26f820910a22bbcb6a4209805207ec45d848909ae25ac483853504120ec406a955915250f7e0dd93ad00525d2c8748515020e2ba472a8aef15ca2bda0f4d3dd16910426310931880d707944a8806b046a04249838bd9045207ec45d84311052135c244858d03ca07a40df86850c560424a329395260e606411a8ae315ea01ac50c8a1d16720f7c5a185b90c0e2f6c286c74d0ba5042611a843103ca07ec0358951021208a4217c685085e2cea084c22903f622ec218882909ae12242c6823503ca07a457181bf00d621d4342862b2732143427f93192e96180c08497e7143228745a0867f0e9621444ec85d7166a078c04a97c08baf22ec3428299078a501c720942503661e2417b92e12f060d52084c60315c61884a6f87690212345466785b90ba5042601488bb0d0a21444ec8a5d152233440848d35280e1e5c4b781b28ba70f146b8458d87723d0c278944e8a1b1a1459c8ceb2fce393226dc7a10fda2754a0893a9176910c60f48d3300d607944a881fb046a10c45c386f519f910c611a81e503d207ec0359399091208a469988bb0d0a2d2498397e729be346c6908e410ed2335c308885115ca0f144ec8cf30fde501c3c4924b03650f7e30c86fd0f5e2d1a0f4c22903f601ac0f289510d0a08d40f483df16764c1c217d7e70b810f7e0fd81e500d622ec4a889ff046a07a4414868509ae0f7c98396ef167a2d0c35d84ed212a294c3278a05141626e44b8884d109e14d440087d9276e150c28643df89ae07ec0f2806b12a227fc0f4868527320f7cbf3858d2fce) (ReplayFast.packedGroup 6 0x291c6e3987d2e720b943c8856105025fcc01495212db20fccb034209a73201ac2c886b903f619ec312811903ca20a445b86bf0212082410a897304664c1c5e982e91f86133c0f5886b2dba139c5018a0528824fcc4d589b9091e2b5429884ad0b6e21245e485d707b620045eb96070c3a06cc36385630cc65dfca9a8bcc842b08240fd939900d6164433d811903ca20a445b8109092e21d4119930717aa3f0c2188d29109208542988801179a4b547a187a30f121fa2218d30717aa20a44f589ed13724ea44c592eb14ba3d0c5eb8bcd0c3a043c36386630bf616dc30884da860313b452942e984662f52104c1190602079644986bf00d607ec9cc82090d221b1c2c886250d72079417493071b0612a421884cf03d621acb6e84e714064fcc4d584b1095e14ec3b980bf0b0e123ca6e988d01462a822c3d6dd141625c450289b909ce19ec41488b7109e1634a9296f30e921d1c2ea44a9a17619ec31286030d2220a445b86bf0e9612a443596dd09ce2814a2089f5091e1574a6e988d01462a92254c691116e12a424794dd311a028c54f44a9a17620a469489b914ba2b7cc448d69030e2fb2174c1e500d64e6410485910d7207ec33d86250d221b1c30181bb0d7e08d42c385d305d211f40ef84a9030e133c0f5886b2dba280c48292eb0b8a26aa174c2090d2206ec363860300d64e642c881e5046a161c2e983590d7207ec33d8625116e1afc17484cf03d621acb6e84e72882280c5028a0b0e921d1c9f989ab137225c425884af0a761dcc05f95252de6175640188d505e10ba634886c70c062e54b779833172e0ba45a945d38d7207ec33d86250d7e174c26781eb10d65b74501890525d626ac31f81de8ba72dc45ca84f1227e60cc5a9458780d64e64104859103f61a440dd81df2e9a5372254ca2d145635dc5c442e98b721432143c50b3156134a0f2c2090d221b1c48693c904124e2c26f98c1273a01ac9cc85910d2207ec11a81e505d24e64035820903762434c60823503f61a442c8938b09be03b433d86c70c060a1cb779833095244fc1e2874d041a2dd2254cbfb16ad0a1e0f98875273201ac084820903764e7448698c1046a07ec34885912716137c0f282872d4e1b1c3018b73227e12a45aa428797025bbc14341e590ea19ec3638603105222dc4a9874b16de11f4694944113da1a8c0f244db8a8a18f2254c7090d22545436342e9891e11f4a6e8b5101522e2a143cab127e908260fd806b2732164435c8209046a08cc17484a9260e42ec6138287186112a65898b110d1a5bbc0f586c7187e2c52174c233046a082403593990b221ae40fd867b105222dc4498109273a0ba498390bb28c2304c60e8c31180a13446a8847d0f423d0c1dc858d2aba280c26c8be71316095c1e892051d5a3f3430385d485d34e740f98875105222dc5898b0f2dde11f42768b1514a65c2484a8a0501da196c9e295952dae115c33683db1f9a131a104c1fb105222dc10490bb0466174c17498cb095234a423e85310bae307a254c9eb13724ea452e96dd18510ba60fd874b041208cc2e990bb00d64e642c8867b105222dc0848a3b09b6161c26781eb10d65b7469488491406123c23e853110024fcc25484ad095e0f6c2eb8c0717d20ba44b345d78c16063a2e9d0bb105222dca30939d1aa2161c694847d0a62300460f860b2ac5161e41489eb13724ea452e8f43180d136e6149239180512a685d8c15181e182cc65895317fd08260fd806b2732164433d8829116e082411a82330e9612a458884cf03d621acb6e84e714062814a2093f31372123c23e84ad10922c1c58783db1002581c0d985631616142c99b44a98e9619ec41488b710ea2534587847d09da34a4a2089ed0d4618440f2c5451c3d063e3a584da823301ac0fd939903ca164433d81190d224c1ca0986c7287222cc301861d031e346c690874b0a8a15744d08587030e2614a74939313e6335c5f08d08831f07eca1c8d830d221b1c983806b2732164433d8109031e36f457789c70ba662246a58ddd29fa133c6e884e103d1063e0359307095207ec08493990b2250e46c186910d8e18743a58545031e271c3b385d30bae133c93745d78c3a180c5738de331121574a428bec8ba721d494544a9a95264145f6418fa5c637045728d88823301ac9cc859103ca07ec0c78119117e21bcabc8103117608cc5ea8fc31346151440092a1300a222208cc119031f07ec03593990b2219ec0f293070952133c2e988bf10de4df4c2d96fb0206137c45d82330bae1d2c60e8c050772063a2ebc8bb2501174e85d930700d64e642c886b903f619ec1198c37187a1d2c305855d2ef2565a254c1e521764c1c0fd84a9155e5bec1198c2718062b9461444a9895208cc61744a983ca518485d930703f608cc6068c3715ca30f20f2c1e5095250e411a85d70ba608ccb7d8b048baf516418045d38ba6133c11a81fb00d64e642c882330cf62c2cc0b8b0f09c622ec0c7d8fd031d174e11a8dec89af11f460d44a983ca042403581fb273212a46d286910b2219ec11a8b9d169228f45c38a3f099e06ec6bb8b9309c207a45ae8d2529ba2d8c0ef44d39abe4084c5644a983f63694565869103ca042411a8b9d169228f45c38a3f099e1b1c5b483d716ba123c8f04423815a5e920f2c4a92872079425498c11b3107960f284a91596))) (q (ReplayFast.packedGroup 6 0x413a03ac7372cd201d45734a478dc21b8c523829296232c449214b19808e01a451f95ef015d2c56160924296270adc9214b1183a643ba50fcbcb143e04d48464b0fa36257ac8264b0dac9a2494585c8e323292c1e0a79276960b1cc42f7930095ef01ac591406780ce4b4257ac0472ed929863238a61223d28c602e8a3095332a647ef81351e412bbe154924295db403c81f82a91e412ba649f882312ad1cee3c284d1270258b439d4ae780e62eaa571c737166d2b7e38d8e1495b73ddc7d983211e412b668608ec295ab1014b314acf853a490a3bfc73109a21eec51a877f295a3852566d1a524860c6c89b4acb86d246d2564cac9321245d2564cac9053e2cbc89b4ac99ea60a747cc4ac780de353a561d14b063646da55bc06f17dd2ac6558926f0b0a3eb2558c57d0afe3ec2552cf531f660c6c7bb4a93952649da550caa1228e3d4c160913695432a8415a82b71f612a8692082b91f312a6609781411e65128e54c84a28667429c7ef833320f92a7e199904895232a448c14a9d8cde620a54cca9905420ab47a94a9ba0fa0c6c8424a99a28e3ec414f9180952f18ac5f54a95a4ee4514199904c952746c418d9144952343fc18d916894ff0184c5189cc94c30a7c7c14a518e624e02058c019002202c2527d5c510490c161868304844752041114a4780320c1a51fc0472d3d28f6961846e947731240778b22946300bc0434a2f80ae38b2516c68f10c128ae7738ed90c763962514c92b000d289e5138fb105764902513c2bf057a3e6250fc14d16d52876193927c9437286c7a982bf228d286e15982b11f61191e32382b105363d9a50cc5750c41285e1b3964693ff1cac397918093df15d42aa49c783a644d24d5c25124e126860ea909693231dd419e8383131b5dc443a8e0092e71db4190931a92df059c1c783d692d700ccb19891911c601744aec14f2c91256e1c187811299253e02d813901fd253619d953092970b6439b837d2cd50b46168989e929301a416888d4928f0d2c8bb490b92ae4b1ca3c4907806655cc5cd490582ca0d2407348d98b363de246ac04302c659fa444c721068e5b2a41fc3392c591fa615087b3b12e244412847af8e3e534a35fc0b9025a036a35dc44b28e91ae62f794f68d3b042c28895708caf5bac65984ed193d0f6618683d88c9308dc5e346458c8a138c2788cb28c8b32142738c8e8c7f0ee41e48b228c7b18543088b2a8c1318243d087a3191103c60468bc481df03bc0788c888c4b60dc5e2460b8f4232fa304cc8f0f4a33022efc31920ad17562ea8b1d046e2ec22eac22f045a2c0a2e9cb330f462c8a2e2cbb70f462f1a2e0d3431f29161e01297908ac7632c0e38e908ac35b7c34298848a770c3496a888f0f062d6227bc1a52b025e1a26dd03f226e0c648d244d9907a2bb2267c77929fd12c68a4840924550a268a59053063246da0fdc3cd05ee13fcc3297d3051207ea066c0cd1d6912be3158a4e89531e8491243f78c160fda218c17b2b4d0fde340882d07ed108e27b8a6087ef1e842ae869c87bf61acad443b38f4e1824079970685d3199cb1195a8851b03cc119423583765d2c615423396b6598210ac82b036a0852114c257084508562748456841320ac23e884e83f713fc17b958325c20fe496689ef288d07ae27f933707ee5d3c1468645033e372a0f4c8292a764fac5f041e5891e51020c7c84323ed046673789188213185c428406b845201aa05fc545183901ae03581fb2732046435f88b703ca164431286b904121a44084818f260e1b1c30e8215099e07ac43596dd09ce280c9f989ab095e12c429d8773017e161c298848f08fa0ecc2eb81e8842b0f7c685418f82120824348939900d6164408c81e503f6063c247847d046a2cfc59a8b3d2dba53f4aa18a0500f22d044c18d6a831f04249cc806b0b221ae4312811903ca1afc0fd82351436285c59f84cf03d621acb6e84e714064fcc4d584af0ee602fc2c3410984121a4408c81e503f622dc3638603042a4c1c30e8109091e11f429883b3031e07a666894df1a05042608c8893042a360c10481fb0212079411a82e92e5221d4348823303d2028c1e7983130fa078c89794e483d308cc10486910d8e085430e81191126360c98381fb0212079411a82e90c064e6403585910cf620a445b8769109e26e421883c503d20834548846a8863334452e8cce83d3082434886c7042a187430181fb273201ac2c8867b023207941e281e9041a340a119c2090d221b1c10a861d260e07ec084811903ca08d41748603105222dc11984f10772558c89f858d199e352426c421583f6042408c81e5041208d417486910d8e180c0358431042a123c23e8b3526c22cf210ac1fb00d604640f28209046a1a44363860302120ba42188215036613641df84a905324d848f08b3d09da48ec1c6838506fe0e2c9229175234a425c3ce8afe895308540d983bf09b20f648f0421583f601ac08c81e5041208d434886c70c060424174843128264e642c888b730462cf40f48b352332061c10a8d69168107a608c84ed03f6082434886c70c064e6403585910d7219ec41488b7078a1d340f4942504021e24a5b93fc8863224c59c84f107721e8cab18a01227e2d043a28b352a8639a428d8b3d08fa4942174c6910d8e2cec983861d0b8108ce7268cea842b21d405483cb04ae) (q (ReplayFast.packedGroup 6 0x2b86123824909be12fc03584e714d9293e1218247069e09245328417110e293a546c24704865e2cab581b2869f0d3c5ac81b28df71bec37493991049293e37d86e92732293a27dc82d09f52a1637095b294ef005c123953894df01ac6404a5990ea60ba510c32f222928569cc869128721b1c983861d00d6327464d8c951ade325a384d5f314422d1413446f9802e224459d868f315100a66538cb12736331a00bc06b0df200a452c90bb142a1be452c8709005208dc57096ef2872005a37cc6f9273201ac5424a459086486a00bc029217628549cc8a8d150a29bc53b823709ce431c52280170d2206ec08e96e32f8517e62fc8cd28a6334242968531248534268fc852923d12b860358a44942b01ac50a45f98bf25d4481c435395c20d4c0d94b179a122c5c8d1831f24392bfe1a18f8695d7083c57f435586aa2bac0d94bdf90522f7a17fc29d23010ba608e962525a60ba49fb42dd85fe0b7267ac3b119ea33da686c32b062a46cc8dc8d0b90864692684cb1706220cac8ea4cfb9a7a01ac67d4d0780d632ac2658c94824f21bc45f888d1daa049ca8d94329a0701ac6584a6580d62992680cc6518ce31ac2eb8c6c99ff08bc5e94a5b80d6296a67ec06b188931760358c5c99f7132c6314cf9910252d2284c5092416484c3e292148a1314243eb87cb24311426284920c99ef5b3c3e987dd255d33d63e687e325592b5e56b8fc51ed63d62679cf2d201a0ae48394cf1863e41ea676cced1fae0cd483f4ced86620cbc7f24ceb863a465a568cad11e8e0c7c2ee4cdfac264ddc5ac47b9865e41ca1dbc3b70f713376087925a9477215cc5b43fdb0d64f441fe40ef947603bc0798c5299af34c43a14c5ba3c221148fb4c13a8d21882207cf91081e3d42203cc13080e316a668d44b2b55333e64094c1192518b6345862c89271a0c2494cc98826475a27dc4fb076531f64ab95f6946f0af47ea41439f1e28dc09b81431fcd17062e0830a98ef1f5c8fb4c71882e4ecc20d47578eae5ea262dd22721d5315604c977298870254c874481964a327464d8c81218e3252138c44102fe10f2111c2230ce215bc97a4223a5ca1804358822283d31204138933f09f607a4a048a04986b5984c6398208c5b30d43164c3f8cc660a244ac791259a4f0cbe743fb87f6225261ecc8f04e232a261dc5fb0bfa15b49c04c39adde3c32320c67d0c8130a6148828f0dda006c1ff42fdb0a20bf2131c35706a6098c9bc4a5f8036297a08dc11b185130de0238045088130d6bd68af503b530c63379432974306745d04c2fa072039e18680e698571404c284c298ade09fa612c2492841308e4299452981b44ac1ab4a3380564d1c60445098f86483a236c50914650fbe1f7846c974309742204a3394662e84c5343bb877630325bfc8b516fd2e0e1058b8296370b2c58d407189e201c22c6c8b90b19304645c8c10983f5e5c8824c1b838e52f25f5c06b303d2e5e3028bea8907120c5cb4b0587362c125a0c1591681306603586448d7f00bc35f4bf7861e2fda2b1d39d0ac5175e45a85d6982f01acc334ac787262b1a55bc387156d28fe1648a3e982b25447454b8590e22e1255dd86d15752bc6c558af08ca3132c3284c13880a34aa55ec607157930462738d9a97f30ab45fc418b86e6062a5fec06b17f9303e08e802929d921fe43f951883d313ec0f44c0d81e660ea603c06b18b12c8e6038b22981732c49ce8c56980f047459644938926500a602d0d3241218ec90d4751903a1a2498842c3890253ac3a8807f13e624a4161428185020b7a5f4d46917d1300e370956898034e645984beb8a8a1adc5f54bffb19a32e25feccdf08f211f46354bf59bfe015c7024a639172298a4e3c031138d28de51b8f2c97d7157495e4be98c421b2a5f3c38b07a92f761168c5697b7167498c4b8780d62e1a5ecc06b18a92f5e0358c4e97ab01ac5944b1d80d62c725e9c06b18a12f3e0358b2a979b19fc9e54bcb87124a9a211c86b0845051e0a394b3243d051e0a6813b028e3c525e4c6e32b392ebe5d78147029a3c8a5d7d02b02823e125d5cba307162ebc5d54ba39746051c0a68f1e976b05941ea4baf828204d47ee4bab9e3e2ea60978f3097473e040a09026974358b4aca4b618cfe2d825ced58b1d252e5e41593de972b01acc314b7180d62dc45984b938d2253f25c6c7a117812e2e0358b2d045e314a5c4c06b078a0f2458f4b8798b208bc5994b7b80d62dea5c1c06b011a17525c0c9d90fdd2dfe273980096f708dc598414b827e052c78a4b75828a3f6a5b9c4f318912dc61178c5696df01ac598823717891e9e6468cc70f4e32fa5b6ccb901022f125b5c5852d162e6a5b1c8e312b92d3619e837d148e4cf2558cab116992d7696680e696b7452c83e8371221d2d560cd916e96a3421418c907c96932d247904b4f806a2eba5a6d2751f5e160c93647ffa8961ffc9664b499eee0c647a9498d8ef626325a3c0192a7d0fee00983fa8aaf168c0248765227a57e42ab4b43818a4fba192ce731d3e0c947164b4186965332517ca2f1d3d2cfe7f7904b0c76415259ece9718ee38b259dc71d31412ce68a3904f063246ca530d141235a0c64824464794c2191c8b64b358f2631c258dc71b00eb01d4b4a43958e7a0e549c04a27944e47dc8f082c11f05286e50d911f1f060ae48fb4ae7abb6) (ReplayFast.packedGroup 6 0x36aa57cc30d15f139561868e769c030c347004add861a2b72727c30d1cfd3936bd281b2843f0c3410f4e49861a602a720c30d3221387e186979095e32bc40d94bf3861a2fca63ccc790365385618693709bef0c349b74df1861a536a6f7c30d2d9537b618698e49bd70c34a3c4de9861a5af24c0c30d1301379ea1781b294130c3450446a18d4206ca3c1c30d0f05378e186982e9bc30c34c374ddfb0f206ca3c2c30d0f09377618695649bb70c34ba34dd9b04606ca6e9d7db036534ee69d81b29ba35d7c0d94dcf861a5dba6e6c30d2f4d372e18697709b930c34abb4dc3861a5e6a6e0c30d26ed34e669c81b29a6334c40d94dbf861a5cb26dec30d2d1d36ee18696849b730c34b4d4db7861a57426dac30d2c5936ce18694cc9b630c34ae54267861a099a6d6c30d2acd36a6186947293c70c344f14da7861a4d526d2c30d26f5368e18693269b3f0c3498e4d9b861a4bf2689cd1303651e463c881b286970d2c0d94347868e06ca12cc2590365098613081b284db0c34136433f867e06ca1a2c34503650d261a481b286870d0c0d94341868206ca19cc33903650cf619e81b286770cec0d942fb85f606ca17cc2f90365095e12b81b284d30c341344265861a09921e9c30d07a50c0e186830287ab0c341ea43cd879a06ca074c30d01d10c261868308860f0c34183435786ae06ca1a8c35103651e4e3c981b284b7096c0d9434d869a06ca1e8c3d103650f2e1e581b285ef0bdc0d940dd81ba06ca06fc0df036522566ef81b28a9b1a1432588192c423b546cd888b1122014c4399517112a15326cec1c728c9334666881b29b37580c40f96cc84c7098c0d94b118086012c5888fb29b3313b4ac444d38a22134a6cbc1bb1a4a077c6218197181e36569e6802a861f3a5c6ca8311061e39ca6cace9f062e39b26c9c16127dd3626195906c9b0f1cdc3b14d859b0a3016602832906223c6a6c2cd8506520c748624d859dfe0c4480a81d31fd5360e818831d2339301678e831d1ee52cfe921884324f929165228d8324252916188832b2395007e59f801f06520cac83290750c763fd200fcc05066a007a0c7ca451b0a0c7cb81818f23c136168d09193108646726c1c31f23392ca659383dd165128a64aa8a289aef0aa4b2c4b3fae3a2cfc19690ef24e218ec9424d75ad16094a16ec7810df9005e00b82dc9ae7005ca964cd1802e334244ac0171129098e00b8262822b005c08a4223802e088a089c017022528ce00b8a3285fb005c17e4b9d802e2e723ffc0170ffd2d7600b8b5c947b005c51e41fb802e07ea0f5c01703d508d600b82348dab005c36a43a5802e0e926b3c0171aed2cd600b8b3495a7005c569446b802e11aa6b1c01727851d6e00b875a9aa7005ca7747ad802e1eb2578c01715e12da600b8b689a9f005cc564d4b802e5b626a4c0172901351600b912e93c3005c4f04d43802e4fea69ec0172fb134ee00b94d896cf005c5b34d39802e5e7a69bc0172a6d34c600b972e9a57005c9614d27802e586a691c0172651040600b81009a43005c9794d1f802e54823d8c0170f61347600b944a902f005c40b4835802e20d268dc01725ed346600b92f49a2b005c97c4d13802e4b3237ec0170df900ae00b802a8bbf177c8dd9025065e446a688c1d52485343e3c792a49817302c6534d09a5061f3493e4cd386225cda522d213148a47a2658c3352276441c1548f5c98e30cc46388fa3053a3dba638c2b5053e45e2615cc2b06623cac15a904498573c647fb82a91ff90bfe92082ff228d2a563e2906e94d329a454a4bf9a4ea0cd48334a6994d20cc419a9004943b2fe48a38a1d23ed2fe65fc83230662484a5fcd15d0656449a5f1c2992b9a1d3c65c4baba42647dc19a903090fb0e4414945b79e16447a0d2d1e123da10a488e4127880a106c20b817f024e069227bc1b306aa582cb0941cb890a2f8a093c1272d9a005c202801d0836105c0bf81bd1cf200aa093c017080a007420d841702fe06f40158c71256a21f427b8127002e19b435a912f01a20d52093c41b2eba005c20d81bb080a105c95a86ed0ce6199c00e8127039513de00b801d096a4ca40de84f68397005c202801d18e2106c20b817f256a21f433393b700a62fe40e592d50cda56a489781bd265200ac35a85bd01a216dca8b84c50a364c1c36386032aee0d341e5851b00d62ff45c58b7117562ccc2868b1e97f3106c2028417256a230c76a4bcb9d4651447294213ab2a087410992ca96b31cf45e54b45868a4c9a575c345058e5a62570d119065e408a2efcae1062e177a570d14f063a4032534d159065e41a2532c1d103aa3c5a52bc58317f1293e3968aea8df70b3c03a46f5a33a407c19491b2882b01ac52b402780d62a0a00ec01d117e2994ae28414803b2a245708a4f00d6007452b8027045a2902013c06b14ae1bd454188b9004d1bd603586f5045e2842013ca650486092446190c322ce2064752401d94ca01ac1d88027002a008c1228249003a1bec53481c7185629b459d8a83106611ba59dc8b709961224a2796dc8df701ac37d83b1048e090c00a80230dd2105498c95c511662cec53c861901c635fc4438354967701ac5088247048600540118de50f12038c1aa46fba17629e420a98112b8a29cc4599616882b090c0138015049206b437d841495c32b84544c06b1511)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc7c7be4cb19962410a2c3c3812b2a161a667cec3231e3b9a658c7c3208d327676782ab1d1d326e92182ab2305324e33686690c623f0a54dd08915360cc46494a939526325e64b831f0662444a64bd1c7062e456264acf4d063e3d72649ccf12111324693e8b151f653206834831d238d2d465a88bb898e31c840288268972b2e5480f833523952e5618f831d20d92ce68d39241063a0c5c8218d7b227117b659c85ed063a2e5262dd10d202a0cbc8d24c4b8e3a37c2615d1d125060c5c8b14bdf9dc238ec1978e7a97733f647eb83171fbd2e5618b9006964b1de486f871d0f290c0e3c284b706052b9e0738354944304bc0a08f38927317e4510884592720ca418e8d83108a464a510c5f918b62b9c1898ef5236524e649c90270622405249cc939108a2856188903093fb039c7168ad931a124e680f88452049226680a83171ff90c0e3c28de326da0c0a307d3990c1e1d9a269c4d31591183e98383d88bdb288480f433399da0cca269cc2b18e232c2240ca59111910beb618f1886f71dec3ca423380d608cc62589fd00d608cc6258a1530290c064168300846701ac1198c9721760dec78a423386f63c54035823311763a52119c23300d61e5c3d086ef193908ce035837b177208cc6489399260e326c8cf8c9486f701ac269806b06f608cc648842f28723272217c06b190213a445c842f09f6325a217c89302565bbc240437b80d608cc64898c1192613841bd8c9d10d610bc64b86910d8e186464a939919362e545b0442f80d610bc269ca15164910be1e4812b3182324c035823319220dec64e88b92736281c4ed899903764e6464d8b950bae2a9c5bf8c9518be4fd405483cb095203b421794b286f70074269423380d608cc5928bdf038e4e741108c9301da0dec08e8c970c1e516464e88b909ce22643d0970486f701ac1bd8c9d046617b478a437ba73a324c0358c8109c6071c5ef822101da562c1198b25079222e466787a3140e24e41bd826f2f7508ce5ef81c700d6516464e88b9273a324c273886b3196088464080ed021a08cc64b4bdf80d6137c28785010a162f7c64a806b193a324c4358c8111725bbc64b9629140e2664a65861f1cca2c925efc06b0a1e32742808c930a16320426f857511722f7c64b90bb00d612069cc848097bf01ac2118c9c8df3230c37c48b7916e2f7a00bc247002d2c862028b2081df04ac0774b61916a2d827c2d611069d2bf62448f848d770aac35d46058c0a2bf259dc4e7167507a645a81e8938f102c4e34ddf808260925a0c2451f0d0b7612382dc8ae701345a043518ae60d421a6d56b06993096612801c90ff571c00e43f989fe614468d84c310fe0fe437e424984921fec37e4dd9916a544229dc53b1bbd1ffe3c987fe96330a1458c41fb9bb207ea286c48f0a19194623986509bd330946f44fddb00a255ca7983569fb734744464357ac260d5a65ac06b19693f5674b8315862a0c4418f8eaa862b3a7c18a8ee09f8b16446574f6985423da265cc06b1971183665e860d196d3f0e03b802a9f2b10cc6e64f8b846e2c7a7a7c2a12bd93c2e7d1831f1ee92b365668f0b221a0cc48d44f0b862e0c7c89d4151a5b6297c29f414b82a202dc0a58f0a9e5f123c2468bc49e173c2c7974b7380d63d3c5b98c8e81e303c45d84f4f89de13c46034b7580d646fa324c06b0c9104fe798813f1f0105465ba8150864f3e2c1938f951e9d0c9e193832b1ea53e2e7c58f5d06463eca7cac3311f053e3e1178bd88bab01ac2ea46db85b2056c1eb43e7925624f41f283e700161b6c17942f58ede02f417a4f87818201bc0154e759a46131a0a5c14b1cea02da7c2c06b08e6329a6ffcdff0d693dce75486b4829739d40a542dd8e620b727b7c81b08813dae26a84cd19253cee0358489090e2f122abc7190aad0786bd68af503c13cd679a8f3b23d2477420590d29e773cec79e840b21aa1f0c8684f3da3ce1f0c8f54f3ba3be1f0c8ed4f359e6a1f1c3ec90f7246a102c92e4f3588c23cd420590f50f9a43e279ad2330f9a48da6abc45d1aad30a622e8c289e5b1a5c9884f1d855e3e22785c13f02663c725bac1391e1505467f0815116e93c8eab98f569e2f363c78b82b922393c6e1d5845d0751307e9a085a1183d3c5e15f8d8e833306640154f1580d62ee411b8b249e1b00cc1264c9380d6324a26ec06b09b93c2e73a8fe1025a40ba604cd49181200aa782c1f30a0a526a781ccbb0f4232d267bc72104d133d66a4821a8a13142467a87d919ed3c063a186fc9dff47c48248313235920c6154916c905f20bc4188d939a3a344c44743ad875a0ebc724833c8a9b230c2a6430d861a364a27bc30d09ed29661868a58976b0c345da4709861a1c22236c30d08d9269e18689a683675f540d94d739ae606ca66fc30d19bd303660681b285fb0bf40d94ed5b08606ca5f3c30d17cd3b1618693ee8e770c3439d4a47861a291a3ffc7ff03653ae61868eb881cb0c34072498d861a26325a1c30d16853b06186968c9d4b0c34b4c4e93861a4ed2485c30d121530561868c1481c30c340704563861a158a2c3c30d0b0d3a461868f0483f707ec0d94229845206ca745cf350365371e6e381b29baf375c0d94da19b4206ca59acb35036539fe18693aa9cf30c349ac4e77861a3c0a737c30d1d8139a61868f0098eb0c3463a4dab861a) (ReplayFast.packedGroup 6 0x3aac7228175007e14dc24d870b017a525c497894112f2003422683eb0a96018c02f84490fee18e431a85c32f6607f411342a78d561ab417384c7080a0a9c7148e2b1c4238c4100c49b007e080411342a78d5a1aac17384c7080a02ec1538e5d1df23b2475b8207006e1db424d82f318c624bc2468dc4854f1ab435582e7098e101401d85d11932398c7678ebd04c3126c113cc63091a11e489a807b87ce23ea02cced91d3e3b841a285d11c59015e00f800b086a10141218631076201641b08e9700ae089c18a807b04c2169c1538ed91dc2171c76d42a78a4e3b2476585c71d9d09861d88227062a31cca22824321e20bbc1308ebb0fb23af2130c6690cd619b433082610a4e5c52130c49b2a9624bc4a088cf089a098429382a71d09098676684471d19089e12190f1047e0d2c6bd83111b7a0b2472c8ed91dbe3acc7258e87007e14dc0ba80bd044e0a9a02bc01f00ae0ec41304361803e015c1d88360874737c43a14059803e015c1d8805906c33eec130ce2b0a4e28ba02cc01f001619b497786610cd216b42d8805707621c9412180591c5a2b641308fd51d4a3a642b982cb0752376a130cec300ae38b41d8825706960e8c29989211dd1016635586ad003e002c21a84c71d2e19b497780570d520c4412b80591c5238ac7108dff09360aec0e98be480b3007c74b831104c2095c35586ad001610d4263866d25de198433485ad048618c4335834b06c214e40608b41005628f402c85b511de3a1475882a509360f245a948ef9036216a2dac3111c0e38747058e0309360d6c15184470b6914e633086690b5a19b497786ad0cda02aa1b0c6ad0cda0564055400b80160d847578ee70a4e3b4a005c00b0cd219846be83450b6211fe0b080e686c3002c7dd857508fe394c7518ee3007e25f447283611faa039c6bd812b0b220a6405381591c0a599c72243618d560d8223fc00b0d5a19b423f8a2b0a7216440b181592e4e02aa2c8c2430c6219a433085ad0b5636f403d45398c560f2432a447f80163eec74b86ab06220d861a5888e85df5c8c51f407b812634c2005c01f0aea090c31786310cd219ac33686610a7216c423f89e717ea28bc5f9800b1c4238c471393a71dc63a64b0789751c7a3a5c4aa892b06c21dbc9878a4d1fc20bbc7128e29256e125c201845d1c5d002e5f98a2f080a18ac02b802f1ca63a8c771820712f625f42c888ff11de32bc8478195099a002c12b90bf00f631a25f9ce3f00ae3aba4f3c6610cd214e42d8871b13ce3bf471f8ee70ba2395c78949e7803e198433485390b6210142ba8bf3274e0b5438d83471cae36fc72c89e71db12fce16a8e211c624e9c1a38dbf13cf21044f3447f8cc219a429c85b10e36007c23f8bf3003e198433485390b621c6c6528bcb1456395c9d3447f994a2f2c5158e3f1cae316c23f4e57a67a0d1c18e8e96994b0ec472b4539803e15d49d388890a7232945e58e579cae015c71f4ca5911228bc202862b194a32bc266825718d260ac7578e531d465d4c4f34ca5911228bc2c880570a4e38aa2c8c4970c5610147138eaf1ca63a8c771803712ea25ec49e88ff1e1e065474d83ed1d3a11ec6524539803e4e9c44485391cae1aac44588c30c56164272bcbcb00ae2fca64cce3b1dc2081c7314c5b9dfa174471f4bf39c4218ec718401f803e3384317862b0cd619845f98725104a230c4304bf398b6007c67080470cd619849d397810152217c1198f3b1cae3b0a29cce671c7e081c77340ab84363f9a00fc01f0cc219a42d8871b048618bc3158ff518b65c9c7f58e570465007e33086690b621c6c62d8539015618bc315866d17e63f843af8e9725de2094b07801f1fd6164426a8c989feb209442a875519a1395e72b8e67083a3b4a72bc41f0856395a7f5c62b14562b647eb4fe58d5a1aac3178631098a131c28083fe8a7318ac31885390cd219847f285b105aa087635686610cd216b435586a90cda5c9c7f3821d04360e2c9444fe78c3e17527f2c6ad0cd219b4330804719c20b4c2d581672e465dec10d85d4815745acaaa804d0cd2198405585b130ee1c6c3af862b0c5e20949d340abaaaa1aac317862b0cd2198467085ab02c6039c055825b274e2094461888c815719a43308ce10b56058c02680e32e4602aa1d1cee107463a7a71bcfe11d2d2e46335866d08de38fc7158e271c52389471b844710860f045c84fe19fc238b41888e269fc30c741898e9e9faf01ac5e14c5b80a261b244cc899063a316a7aecfd722220cbc7ae4f4d9e9a0c9237ac6f5063a0c4c8fb4fd997720cbc83d4fd794c20c747ae4ef79dee0c6418e90bc9def432419790b49deb3bdc1898329235d33ae77a8cea9f873bdc188901a942b407c50a904e9f0f3bfc77a902a9ebb298480c831720013d3671383231c453ce61c1938095c347d4197912485132b841444183830605f421f4ae195c20c7418b900a971b2e345e34f15a17a073c7a94f0b907a5d843a14ef586520c4480c4ce583423392506c2c114193a563f98794882f101420b934d083539ee2f68aa11cf60adc18b8c5a9cf739ec18e889905823c6273dcc5b05823d32732d0a921020c5c8454de38b5a0b642d54d9b813a0b8244cc899207d087e51a8df08427454c82e832f24d100963c2821f004a366c1094d838b0a15fc8314cf19e163e62676cfcf1f62)) (q (ReplayFast.packedGroup 6 0x1c9431788c31049017e31d8e3e80af39541a2401f803e3b842948ece803f017c3558057058e01ec00f40638432137200fc8cb1d2e0b1c00f86ab0d5a131c315800b139202ac05a80631c6102d6315800b139201ac28f85d11cba3adc764803704c102ae16388cb274e1c9435686ab098e18ac00589c90c5e19b43308405104a07847218059039602d41c283d70a3231bc10d40578156015c9d380510c5618c43368661087206aa055c0570d56029e169807baf5a223a02bc62b0016272402f86ad0d56015c16993a70e4a2bd47608c47080a3a5c263807b1c623b6472e8eb71d9200dc0fe407b8ba2018e7158e2d1c42080471440578d5218ac00589c900be1ab4355972700c60ce474b84c700ae38c47158e2d1c4238a46ff849b03a63baa02bc05f0c56002c4e480630d5a1aac19c84c71d2e015c2e88e5d1c26074c7644057ae4e18ac00589c900ae08cc12b85d11db23adc7098e891d92126c1548be480af5c9c335866d08de18ac00589c900ae01ec05580a71c5102ae20584471ca1029e315800b1392174475b407b8c56002c4e4807b014e063420580bf1d6d029e315800b13920ed203dc62b001627247188e21031a02fa031d7270cd619b423786ad0d561aa4031807b014e111c0558ad9066a38840e98dfe815718ac00589c9177602fc06c8e30814f38ac19a8ec280f73acc19a8e2880c73a1c19a8e2480bf018c1a2804d04861ab435586310cd219b4263805f11960314371802b1bde37dc03b4063868a018c6d693a680c701ec74b8d7d0c56002c4e480a72e4e02ac77c8ecf1cc63af47838e1d0b06074c031849b184d02ae1a2831f00c5029e1a297bf087e36c203dc345009a090c46580c513a239043718def1925018e6be862b00162724335866d1d8628ac76c8eb31dbe1c94bdf8aeb2e4e383c56c846f1d0e160c2238c1c80bf1ab435584c709860dfc4a6403f84ce0d1a00fc0631dc20c84716400ba7c2017c01f801f001610cc21c84050aea090c355862f0c46223c689834106961ca474b823f00f63b0c74e8ec91da637f47588e2b0a6e1c3c3fa849b017600ec26e896112be25044bc89e5138224ac1f383eb0a96201c3b9877105da05dc0bc8637105626c41ae835b283d01ee01f801f001610e4355888f06823a5c11f82430c5e344c394805f04ae10cc202807b1d5e3a8c74f8e9b0fea14dc387849b09ba25844af894113820f9c222876f0886631475099071d5901ee355801f001610cc01f8439111e0d041a582430c5e344c02f8257014e19ac336846f1d2e02ac74c875500f6216c2d3980e815719ac330885f17f9029e355801f001600fc21c888f048618bc68982570cd6198439b885f014e0af42938cce814f149c76f407b815601ec74f8e2d1d0e383c0538ee4815738ac74e8e851c163b44053c0bb054a12e203dc07b0d561ab417384c7093601ac29398c5193d01ee2938e9a80bf007c01f800b08721aac1a3888e80b338ac02bc5d11d9100fe00f800b086610e4334866100ae01ec2d8888900b200fc19a851e807f007c00584390866015c03d803f1dc2017c03188cb1d2d01ee38d8de880bf007c0058ecf08663af474784470cd619b423784390cd219842d8885f08e23c1c1698c9d1a81016601f878f1c75015e01f800b00ae31c402c8e2d1c760cac71340578cd6198400f800b0872015c42f86690b6200fc7f08e970866097c05382c9172201641d183c280b301643698e9e80b30ca419a8eaa80af002c028862b0c6219b438d82693066069a01fc00b00a2090c3348661007e015c7ea9509018a16440ac8163192616c41658db880af19a43308d7d0b6216ac0b180e6807f002c334866118e200fc16a88890b6100fe0058c71003e10cc21c82430c5e00fc76c8ee71d3e3acc29b870f0fea015c6de8e991a3e0b2c7078ee50ed63a1c229930e80af19a43308056807f19a4330803f00af16c44a385aa807f002c638801f0866090c35686ab0cd219ac33686611b7a500474c82cb0b5a583c2b98e97098e0ea41888e9b1d5a3a04c628e4509360ddc6c5400b803e1ab435586690cd619b4330800b0e4a10d402b803f0b624bbc02c805f00f63eec6be8ea51d2e131c74e8e9b05961d7c81b849b08de135c616407b80be016402b807b1c4e3f8419a8e972c1e3aaa03dc6ad00b219b401f92ef0cc219a42d685b105aa0f6463780aa80c70c7c18e8e3a80bf0164336803f25de198433485ad0c3e27f202cc01f007e015c12b8059043a3a7a02cc01f04ae002c336803f25de015c21a84050d5a1aac02c8fbb2eee3a5c2638e9d1ca63a6c702903709362f94035847900f6271a02cc05700b20ce41a0805e80b31ab400f8257001619b401f92ef00ae10d43558e97098e087474e8e531d36389c81b849b040e2ef201fc057003e002c21a84050d5a1aac02c88891d3a394c7518e9f1d3600fc031825706820d2c74b84c71c4e07f624d8207044d018e00f800b086a015c02c88891d363a7c39282430d5a19a4335866d1d8236f41648e8108de63146f88ead0e860f0c68a8e971fc2126c1b590f10752362a02cc05700161c9402c8def1d3e3aac7ea83351f76389a02cc05700b23a5c19c8fbb00bf3a8c75585d11c4d01662ba801f0016015c12b8059086a101412186ad0d56188c11f82e7098e0a9cbbb90f11d3a394c6fd8ea31d36) (q (ReplayFast.packedGroup 6 0x13cc301913f15ee11241de87ef0fda1e343ce87a1171618d4b77867f16c21d9cbd8886717aa235c17b91a68893180c4148b1d13aa276455689b9171634a431a42c580d61a4411782c527ba3162162c22f0c2a22e45c48cfd0d224e643648b71301e0b142478829285a27544ec93a91372589c69486a317a635c430c8b8a858b01ac1178cfd11661e845c582c5174a2812162c22f00d61e8c62487a1171618545c48cfd11662f7c1de87ef0f12230cb778b7118a2123c41496dd00fe34a462789f305ee21d44948985058a27ec125844917b12f7e117806b0f422e2c67e88b313b22e964dc88c316e2123c41496ef1a5231423b4c76900d608bc5f18b1e89af575426b8323065240125c8c62f061e091c3bd86fc96d701e414c83d9144d2d4e2598ce906092c3e5ef8331066a388a53ac78f14ea475418e831f20ed2a3e345959b1a89087610e8a8e92eb3c5c4ba4a8fac122a3c7f68f50951f0ae45474b039f463e742e88f1e960315d4a4a40ab808603040554ae182c20f6256cc0391e452b461c882de958700cc5b54aab87a20f3462e4aa5868e0b541e946358c3a18645e7436191860d849e38634953f1994a834a7ba4f20cc48ad444f9f9e113c3e28fd094cb013c6e0481780d6174a311c6230bbd1d5e3ab8816844f0cbc1134a2f945e4c6430f8ba494c313441448a4d80d6182251ec61f0aa928be07383d5069928b65878c81066a0c7c80e4a2b8dca1bb43b246938d261aa4b7c4a159026207c37e4a13a216367a392c8a509a1063e1a783531d4a36e4392818e93fb490c877922b23063ecc580803100ba638a4f3c9e5148a0cac18f87d7233527964f287dd18ed279693a87d923e9274668491f8831f063c4e88d0d19a62cfa4e8d70306560c448e946f58dea28524e5c06f2f45157e219855e938f3bfc6758f868fc71f5c3f191f8938306643458c429363075405b47cda4061f343ec87c725251f363e692909313011c6e742198e0a08624becd511b2125ee334862f1e010876b0482b7043925d67d096371ea1253665c8947811a2f4a43bc37d10ed25061b48a5691f701749c198da8f9b1f3494b48efacba333245bc8b70fae1f2c8b148b7a2b21f0c8ad450fa912143c0e38d1891631d2c33f984c833f18acb7a4199833e0662455c1f1005522660dd8a7a906300c401a8ff0900f00bc04142cb8596361a3fbc06b19850fc63b4808d19721d3c555401783e614141f8801709891e0e0628da48433160c39682190ea50d4606580c106a11dce1aa83531b5a0f2cbd6477180561c06067930c8da71c7444387ad106a6352347c92511ee596a31cc5b90f42181c4c4940c8c6f4e6430646358d1e1d5c37c880f19a1188e14487c90bd9183603585b5917622e46634591920a1b2a2b9d1b9063241522b8d591104a1e54ab045399eba2982299c86b16c11036299841f081a4762299ccc923c1149e1218247069d0bbebfe86b485830bbc160451fa0be416c3e1905c89b7499c294924c89af2b8481744c7a5ae22ac261c775106911ce08a9769005511c6b948c4330622782229c309079a0c2a226c88706ad11262578354888b22fcbb344399dea3f0a1f5c8750f050f9e5528c9506620c5c7bf43b59e560cc478c43a380d62c7a1b0c83314590d760dd821b071651c21adc1f10222086a192c83511510c862b89720862b3c7c18e8f7485df0bbc8c3829f1f790bbe15c8f6885830b048a842ed87020d52160d101055a3d52153cac31855084e10982a7066a0cc480042a7953e450213ac89909b50986242848908e63502113d16122120ab47b0421d85560b047a542198b06272c47180d71461081e38287030e024a8a100c0a905c107f6876917f214649ec8a2936b24f107863ef92868397031407441aba15e429418f908682f33e0c41891e082ef3d341928329065e39b205fc7810eea0d3a05bc06b160502ae032802a814f01ac598407bae1a22da02fc06b1425016604a802a803f002c02c801f05a6058485c9322803f198436393bd00b218ac3188165308a01641a2804d00be007c9de862b1fae4c0c568405980be007c315800b1392029c03d97271fae2b647a3852900b101ee053862b0016272402f807b05a6059cb9180b2814f017c35580a7015502d6163838907ad02ae028817880f709d47188e3b0b8e38ca02fc66100be072c363405f8cd619b41a3805f18e20b1c6e6843308de014444482430d56198405580b51d2e01ec6378be7130202fc458817680bf2224390805f15b202dc0d58e571c5506ae315801f03964d1476586150ca902de444834704861aa43188669035601340e5934507aa02dc0f081150bf5078600f862b268a1954005806b0c1902de72f81d3016d06ae4448ad911121c8472b8a6480bf2224b93801f0c563f5a00fc01f00be06ac0e5c3470e42002c354866902ca15cc6f890da83571984363405f8356007c1a387210c56002c4e486610d924cf474b888714560c74718805f1c4106ae00f8051111205e63158631277a069a0bbc6ad0c6219b41ea8d5325f502fe334866b0cda198476b831d1c5d01ee35686a900f502d616382d5068e19a433583c31b6e1d0a055c66b0cda0d1c6e6843318e20b1c23782d51b5a1ab435586692d56131cb1883c30e8644cc445407b81a6324a00fc01f0d5601ec21a888e80f718ac9d386ab111a) (ReplayFast.packedGroup 6 0x14c40ae90a702560f341e783830712368c13491b5230649c438d894124f900c6103815d214e001482880b90a6204ac0b392770062460c2c092830d7614ac2ec86cf236a1b5c1e6838d1b7a49a4527927c8daf14c4018918305a6155a367cc4707061b8498046bb82ba429c298803123060b4c1ac8369236a0f4c19c452b82ba429c018918300c2081c0029051017214c409580ff11ea23cc467852b04ee1b5c396927d0e3636f462382f12369160603083771f8100c629881670062161201bc531006e00c42c081670b0b28945c745818a6200dc16382071f66061c002905103fe073c0ed8bb2806f081c0ae90a7000a414405c85310256460c030858124ee059c7d981cf1ee2236c4aa88f12c9a4a0c01b8359071a09ccbfc80fa806f057485385310b0249dc0b38fb3000a41440ff8207039e3dc446e88e90d7e236c4aa81872306018411e8037017204ac2ab82d529d2490c4fe927d176e290ca3a86bb06d223142219269236a05cc5a94581a30600140ae860302d60014828853105a6155c5d283cc8aaf081c298815d214e0f4c62e83391595081e0ae90a7000a414405c85310256081c7d9816724ee16048da85850aae43bc01b81ff01b6239c49588f126ce4a0c512918300c20da430380fe8aaf14c41038fb302ce49dc14c800520a21b3c2ab8b288d9f14c41038fb302ce49dc93e87cb2506289464d45858a62081c7d98167053236f493e83d3171e0e2464d45818a62081c7d98339119636f429ecc9b24f9081e58a927d0062015e5779182806314c49cc8ae2800b14c40b0853d1afa324429881611f66059493b815d214e016c29e80571afa49f41a28207000a00c401a90ef24e236b4219872724864a149158aeb1a22210c2c09182840f14c40b2927702c23ecc29e8d7d24fa16141a2815d214e016c095808711b6255410383d306b226ec5c783892305081e095815d214e14c40b08fb300b6059493b853d1afa49f42c2808711b625541639243230623ec39686bb088e4c5c934922b236a12cc4ee40579afa49f42c2834500ae37ac4d39285040e49c414c82c7167e00d4921895d2306239439698dc8a7b0574853853102c23ecc02d816524ee45240199243056a257446e891319b24a1429e86cf080a12c421087df0ff643bca6f92b48d9f14f4298924302c23ecc8a4803302ca49dc0ae90a700b60ad44ae88dd1226236c4aa988f04a649f436782cf2306593498b928312b646d23efc233248645242588421269a43ba29ec7e3229214c40b08fb3248600cc0b2927702ba429c02d82b512ba23744898cd9250a04ac1e987df14b6037456182511e1a49f4938840517ea215429e8a488fc714c492181611f664524019816524ee0574853805b056a257446d88f102560d643f191b5017a03fc07d85db041e4a0c1c692688fc714c492181611f664524019816524ee0574853805b056a257446d895512b60df4941964d23051f7e29883d32292057485381611f66016c0b29277025620fc366957924e21d9c2bf927d057261ea3e8c7d324ed14966dc833e84c31c5c124415d84c247e43ef87d102ba2a8c292926882bb1f7c0ae8fb302b24144017826106a60d5c8fc812b1dc24a0c4e887e3230634441b347e387262c6a1b3c2a500ba0d9c48e47d18fbe09840ac835323f24a1c3f187d125051f8e9438b050fc249f23efc26123f21f7c98c8957069e0d5c02781550fc61a34c0185590dc21c64a7b8d088fc74c647ee47dfa60e49dc13087e324fa47e43e9928324e21f7c45988c1294e24a44a648c1821a042cada88c109a124a6130857f0afa3ecc93e81550ece0b5c1ab47dfa4ee47e43f2928684c3057c93b8bdf04c24a1cabc86cd0ece1f7a41fd28724ee2fcc38c87df8fbe49f2130cbdf107e4524494838102be49dc0ad8fb30256098493e83d305722b0c02e918307422e3a130cbdf107e4524494815b1f66055c828802f02be49dc095989f2306017414f8be517ea15d451888db11ba2554489824d1eae1b3c3889651250a110c42a826124852fd63b3885524864a144ae968919b12fcea5a95790aa12f961c083d297bf20fc8a4892902b63ecc0ab9051005e057c93b829907a236d47209283171e24b48c1924300ba1cbc4ae88db12aa0dd4b289269088e12cc915483f9252055c828815f24ee0ce441f85c924e2368c16a8b8e974b368c594492982ae41440af927712522ca62e492709253055c1aa815f0f39243e7bc8957153e4cca0c7cd31005603140c748d78576490a454cdbd0779219e15e92428f3b4c644ab44c982c658bc1ab44498546490a1deceb9069d0afe2ba85830aaa49c211cc2a5057e460cc4f927c846b4f74332886f117e22a44458c4b0889022e0358b331172022c57b8235140e276c278863f102e4e6459883bd301e20a4be88bcf0c6a550c59690e901da5c2211ac06b18423002045c06b166622e4c608bd510d6022cb6e93a316621324593408b80d663045ea886b09ce06ec1058691039a22e45088a0513724e6459883bd301e0a645b482330996122411c8d5d16c2243c32a8bcf11be08d405493f501164ecc5948f92877b2e240358b1f287201ac5998b31091e1d34c078603077a2bdcc608bd509ce21ac59d9441046619ec4a88654877b13c489f42c5858a2e240358b1f163a017c9cc943931da2dc4599980f091e)))) (q (q (ReplayFast.packedGroup 6 0x452400282052306018414d8a17123e244c1038251114e49c2103c1e1000a337a102c03103c21e5c4a489d083c300c48539149000a07847d98043040a0cec8da9367125e4c7c467821924ee081c8c189492eb649f42ce92430e0e49c415b80411ead08660f08fb30062081419d91b5214e4d9c3e5927d05b224bc467931f008645240028ee10f9e4a1c10c87372ce65d6ca9781bf0b52168c611927126e645946ef4219a14e460c103cacf2c990816018800501cd078601890a722920014073833b236a02f41b89367125e24cc98f88f7173649f410c825124e22df493b81518bb6253a08cc9b1248500c6853914920a20d5c1aa8031023205447d9812d000a0784bdc918306ee2bda0f0c05b025a02e41ac837f06fa49a4103918282a30d5c08c8355229200142d382d9129602cc52f940b1456460c0e688411b760f5c03083770e5e0bdc1bf8bd124d2100c915845104f6248c4ac924309620a7424a4119a29249f4589811924e249f48a4905106aa0d5c00281511f6604b402d85832f6e61ec46d89552c9a460c0e4c37d07a905461aa835702a20b341be815d800a0f5a0a8c11924e214dc8a4927d0e0e414401c80b906aa0d5c11d8797000a460c030964d229a247c2028913119252340b983d92486459421084b121de588c9978045097612f42598f0b07aa0fe44f08095103e518a08cd14924fa1c1c828803901720d5c0029243056e05447d9812d00b6017c08c90ef0392021c2ba815d09564a120e4d14924860adc82880390476236c46e88c5122605ccc4784052656459208cc2b7007210840e98119311d057693e9243056e3364585891882a3490c8a4800500921674bad9183229a10848b280fd895643ba018c79700622e3a03ac15116ad00c60188fb3214e414493b81330172252c13291828063429c93b9051026602e43e5927d006241445949276806349dc38c8219214e3b842c09183059e0df403a400583c23ecc120815d214e016c13681c924fa00148288031229200e405c812b02d6180c14883731736241c4888919040a23c447180871ee231742bd8583044a03f43d292bc86e70a440f08fb304820f4c298429182ba00140f08fb304da072493e90510062452401c8355214e0a448c1924303aa3dc446e8913311e12c407582bf8a4649a2148c1e1039200c413782e084f3016c1b9820f31ce26ea0f0c26d000a00c41aa815d214e414405c85310256059c93b81e1079e0b341e8918324861604941873b0a4649a4452848083c314c40b3927704da072493e800500620d540ae90a720a202e4095827923061604941829103c23ce2148c531000a00c41aa812b02ba429c82880b904da059c93b8279230616049418383039249f4396806122920a4426881e183c214c4002803106aa0e0c136815d214e22941e9926906e62aaa148c6ed0dc21c1c1238039017204ac2ec87b10e765234488891b0c6e23c44db80fd0c2202343a942798a62059c0e4858484db072493e8031162645220e4c031229209e47d981c904330ad492141c984da072437085310432460c167829102ba001401883550dc60a4c00c845327f2291c13c8fb30e3249c437f90512292429c05c812b04a22b6448c88e319fa08947b8421984f23ecc13681c90e2e4a1401891490432244c66c924284330574853800520a200c48a482791f660a7c46e821884f314c4136816724ee072438c9271000a1724828426d800a4144018914906aa057485380b90a6204ac1c1837d2506460c1208fb302ce49dc132cacf0b0109060ae90a7000a00c41aa853106fa460c030837f24d20e0c94183592292414405c812b040f0a7c34796588393001401883550a623b8437d918303920a641e882d91f66490c103928314a21cc427b930125b25e4c3b0420782ba429c0028b0d20a1072677085310df6460c0189149159e14c41038fb302ce49dc77086fb23060014018835502ba429c82880b9025616040e49282840f05748538ee10a621bec8c1803122920014828829f040e4a0cb26892511c608666888f70840f00c4002835503932944bc98d60806f01841bb8d3e80633b8413280310e362c6c10c9182806309941368241000a41440188fb3005e0574853805b006e43bc02882070a6204ac93e81c90432460c163966f2f5a09a41358443250a10149218b3f04f20afc04342798172236c46e88e111e223a44ac80fd01b6089424a41c984ca09b40e4800520a21c9c93885c90c3a49da132c241000a41440188fb3005e0574853805b006e43bc0288207017214c40958359079a0f3c07f82691b4623d438d927111be49f42c18086848300c47d9803721de0144103800520a214c40ae90a70bb20724941826d079a0f3c13482651b5a368c37f871b08664a14921927124fa48ac0ea85370e5609043fa8f710f361b7a136d28300623ecc002905102ba429c095826d230608641bb87270e3649c452b927c84db4a0c103853102ba429c16388cb236a0dc462e41c9806e43bc02882430a6214ac54284d10432460c163873d04d610cc0e488a51fb50866298821907a2155a10cc00520a200c47d9802f02ba429c02d803721de01441038531025609a46d6826d05aa4a14202843324862cfc93e922b04321cb438184470fea49c413c88fb123e15d44de8809139114ae0188fb3006e43bc028800520a2) (ReplayFast.packedGroup 6 0xe2c5ce40098176001c9b3812f126623b406d803b2c5e49c2000c299000a011402b83d90012429c0038339236a4d9c49988ed0062414405c812f014e0004055c06b01b5029e14c804500ae001400490a7000e00c4828812f07b20ce48da837126ce24cc47b80b901f6082c2ea806b058a4e643a68b3080af011400380a700ae0ce48da4057800e011414c8009214e015c0538fb320a200bc096805b000a02f41b8936721ca24bc49985d90bb6237c47688f724ee1afc07d86210aea089404240a7853200141ec4057800a0f641a24045a486001c022804d23f2002414c8797000a3b8415e82bb054649f47d991830a4a28fcb3987372eb259ac1d58695037e165c2338674808b47e414c8007048600141a980451f66490c15e82a324fa460c6708dbd00d228fcb39873710fa59ac0df83ef04c5011646b91f880130a6400380091f66011402b91f904720d4a02bc0091f66029c4968056814f00246484045800a235c8fc8d7d16d60d12004c299000e00140328047015e002401891f910ce49f42d380070532002401891f910ce49f40038005008e5dec03280af0d2a165c66a403195c20d12004c299000e001477080450062414400380090532001493b804700ca02bc64d927d0b462ca2022c0050532011cbbd8065015e1a5477091f906a629dc0dc80450892460a022c3931cd500260028299000e011c03280af0b4e49f4004886723f1002614c8007000a3b840048031870e336c58c966c8013001c14c800500ca011c05785a70a79001e8a48031000e002414c80451f660194053835706aa0e040ae40a785322354589927c808b0ae4158829f026d00260048357069e47e42938031000a029c0229183139603940558b411f66012c588814d17da02da072c9cb2b1603acc86948a808b011407e80e51f6503f6004835723f2001c8a4930f26a6081a072c00900620d5c1a880052b0d029e022800906ae0d3c003803122921e5c1c98397230649a4053891f122609449388b7d13a1029e8fc872f06c6490a022c03100120d5c1a791f92292001402292710082029c1c9918315ba3ecc0a68367039e1e0c87740a7a29200140188357008a49c4020834f23f2378407297a3273a278c6d98b4323062c447d9814d06cd0026018811f014e064400440a78e5e1cac07e400983a2414400380312292029c93e892d2306490c004891f122658ec1289165084249c473890ee8013490c01881d106aa032c828811f00123ecc8a480052ca20dd4221844724d248ac4f8817f028207540ed80b6814f07840048fb303a2414408f80050282205cbc980a683c300247d9914917362464471803103a20d540658007000a08148c1981d158e1d2c0f04205a0a205043a58a3083a3047c0048fb3000e00c48a480050322081c19d8911236a28a48c1892d156e272c93e81d103c3490c7d986191c8e07540358bbe83a300142c195bf24e1064600283d4823f45240048fb30066001c018800506b20e1c1c0918306aa5964060891f1226081c10c8045809e36ca004c03100ca001c004927d05b2235417686da801300c4002800907aa0e041aa80c11d8900268a487070062490c0f08065000a093c488891712aa24f447f820507ae0b348c18a2906ea46d493480cb0676047c10b9051008a00e400490ee808b032c0328ee1008a29dc0b9817f2456111c1f284970b8100260c381d103fe06441198173001210ec7a7844313e108161c38381230628a48da4007806245249218007055e0adc14e8137a3f203f693e892d2305001e01881371f66490c0f080652292001410290ef10fe00f40038b9901fa625412992850e2649c42d1961d0092531c3218a77048306e40ef40fd826e3ecc018914921de00f40f09277000a245c47f94a501fa02ac8288357029207fc16c8b1e81fb43bc0b9806b0321001e8a4820521de00f409b8fb30f2e2e3c1a78005000e0b6448883d901f908169218031026e3ecc0329149000a0114120927d049a2444102834f05b202bc1ec85a31355081609b8fb3008a00c40f0806505a229dc8c1817302fe48ac223826523f2227448f8205257259d2132c3810db50936120927d026e3ecc018924324ee45244aa800705a2460c1ba9269072e1f4c36d91f8800f24ac4aa8031000a46d41a7892d05b2460c1ec800684831f2c93b4205a292093c129803915ba41420f0c065229210142588421003a43bc022817f14ee02ac1aa40fda4864524128948d049a49c493e91650842168c07e4137a4ee00c48a4807900661f448fc8137173224b48c19243159225ac389871124e24a140f0824d080a12c4210933121dd078602e914900662d8c48c41378fa247e493b80310f2e00145cc813701960e043c295dd03c241440a2924300f2001472389b083c349dc3e891f9173204dc0188381000a24b48c1805d22920a7c01995bf24e21c4c2bf924303aa022446d88dd12aa244c1ba825324d210146d484b0826f4524018892d23060a7c01991b51a2204661b59659124a238c02e80890c2e020a018c1e123f21f4485381e123f208147d9813722920ac4019805b00620d3c06280050232073404188dd1226081c5328219a4e2490c3898253084203848774119a14e07848fc82051f6604dc0028118840f2e6c128927d16fa49c2102c1e123f21f44018804303c20d3c06291f9214e)) (q (ReplayFast.packedGroup 6 0x44e076811317f632d215ec81b0df109b63c7800083234dfc43a81a3002d057628388bf088a602438e826c800b01ac00240fd917e1b12002c005117631acbc988b918d9001615e8b1f06c6057400296ef18cd0016002819118d2254462f84d519f60af458f80fd117e31b44618c6b10520d4429083b318b906460c8815d01fa0af45c48b1f117e31b44618c6b000a19ecb778c67045e31140dd85211bca2d945fd878913d603b4a92821b1002511a0c8c5290009057607e82bd163e2e2445f8c6d118631ac0028c6502ba14a46b68c5d105234a411789eb188a4ea440596dd03210af607e88bf18da230c63582bd17661a44983980f18ca18746b78c66857b0af49838c64857b12444148d29137229741b98c6681fb03f4636979318d627a415e8b1f282655e45d995cd0dcd0af607e8c6d28720d8a07ec36702560f2415e97f118ca184c1cb832d18ca21044a995cd0ece317490b80fd0322139c94a838507160e341bf919121664ac43cc91ce81fb31944a98c5d108221d46d080fc86cf0af4bf88c65163e187430894a718d61d9cae692aa857b319c1d18b1f282655e43d08bb318ca53c45318999057a281c5258c63273a0d9a1d1c12b17d10e5e09583d901ae30ba1a8c8751b420d42002c005065b4e646354005908222ec1d1832d18da22fca1c8004865b0e8c15e882b10822ff445d858d18ba0e5c1f28c6331820cb467e43e587460af4276884117fa22ec43596dd16c2282c6328971260e2e2429a439787460af4415884117fa163462e84ed11762ecc116923b188a14140c89545046e0e5cae643a3874631b441483e5188a0fbc5d984910b1a3174c658f8a87df0f946228829273a603c0c8860309ce5b7450192eb07de31741dc858d14022cec421884704664e5c4c981872ab631a21f7ca5b1acd0cb6046832c87cb08bcc668b1e874722ec42088bf28b227a49408cfd2b9a55e41964397a60e2c7a1bac3b92a050dce85d8367845a33f21b1c23717650d461178cfc865b08bc58f4321917e22cc03580e70696396c482860301aa1e2444388830d8612bcb5a984506422f1c5e28bc3016e20a433d83c90d6e2f2cb8e92bb2b0e0cb43f794250a3a275a196c7450c4a5fcc2d88bc10ab618e2190c23706410ca64b184dc86432dec0358655166620a424582ed888208ca168cfad0ba23c82166c043008e0d5a159c00922da0acc87f42bf9f2e3d242088fb8857b01ac63042ab837e06e41ff42a38dc6626214dcc0306420662148cf671f320aac7d84279866a2882136c87b098d0996194832d0001093e127831f062247a2131c0c50619093e8c9832b2351093693a91c5062e455a11ccbb916a20c747ec422583e61414262421980d62ccc5bf8bd4840f29c44774205846e2efa0f0d58b048a2d0469041d180d63cba0c8c06b18c505760358d008293245426e413b871a1c9209bc7c51f4504c60e0838b2b15047e03585d516e22e2c348980f0c062e1c6ec8cff165503f62ea8769058903965df8bc10bae2f1a06dc1f30a0a517c6c096fd022219b417740a78e0e0a849a54075a39e0c748394059803e2632004d5e523ee0a6c8a34007ae520162002c85b24910006003800500025e4c0358b331172230c943400180ea0014003800109be1114306806b16622ccc8e08a071416276c4b880090a6a1fac2488603301e02da004c001000a001c0358009163e4a0c1d883bf0c7e0e641a78257046612249214009878a47e40009283000a0a6400483d680eb49a42919242808b00e4a464007800e47e403a8045014e56f485340a7800e04ec8fc4045808a001c8fc8001250641441a981311aca429a03ac14d1f6500c61c798b4800f001c0188fb2800f001c0a09050806300c4853800700024a0c03a8d6512de0b4c1aa4075800e41440a492768063001c0979050800f00049418005000e0f54004d243071a0afa003c007230600247d98031008b185493b4031868a4524000928312b646d40028031214e011403a90b9114e49c456787b280eb169c2ce927d0fd249c2022d1490532625c368924312224594210825121de49c42ce84aa806301941c785ef115900260009283000a053c09a9277214e0e3c2f78ab4800f00049418005144a3ecc00380b5001204d485340098e7a2bcc35c8354800f00049418a25160e3eca000c00924ee4f8c000800507b2002493b800705aa4afa000c00924ee01148288149000e00c47d98001000a01d416983a280eb00249f24031801249dc03a918327c6001c19c8031236901d603a80a723f224b400492bf24ed029e00487d080eb0114828800924ee00040038797000a429c05c85db026600dc8c180751f66016c87291b506724f8a03ac243008e0b2403a4045801249dc003834527c500262988007000a002419c80451f66015e16983d8808b001c00488cb2306017419c8001000a0f6416a924324fa0754022835907020dfc6bb90a724d2249409a827911c6000c041404583220ce2004c009236900c60008007068a12e405d9050801300247d98001000e001401882d5058e490c4ff918303aa01741b58277124a238c02281350282429c82880c126450116002880715ee41446f683ca80630004003800507b20d1482881410745002600080070486001402382d300620f648288045214e01ac004404580d62c7c1178cfd07ae) (q (ReplayFast.packedGroup 6 0x7542c4432188760c82228d79316650c8619080271176112645f92488643009c341806b1422073459988b9045a139c43596dd163a51045028a0b0e8a26e44b895c526321a14a92853510020ec431f83bf17121f649db8b612fea000402986350f221e4c60f832111062e7455d975515a2375a21dc06b1422153221cc74b022510963468112884737c42678e1487370e6c1c7834c87ef01ac62943f1888a602438e88bf27ce130ca4343efaf26009a14ed255053a46221f2c06b19810eee34685aa876f0d3c0b083548767125c7c243a597da29ac0ce802a87470b8c3e0800485bf3d8c16f800486eb0fcc73a4373980a160c21c43679272009a1b1c0a502250d46302899f0f8634b2166c3d906710a3615482bb22e107ee0358cac81f31abc44640298152044a013c0290d224f74013402981f207ec0358bc5059a2dba013c60d00d6331c07c81fb00523234c07861d16622dc4117802729824cfc605402781f207ec0dd9513301e180cb7781130d2200a40358c8d198e1e8c278860d0772009c5018a0714164bac4ed8971076e00145b4823303ca1fdcba589c12f310796b728ef1084a3bb207cc0f900d60a341169439178903e60f28603005201ac646828d09de03e410585d90f4e331c45c865d16e2281c30f89991a2e044a0f2c02900d6323414680f9041617641a887a716e2181c0f24351917e01ac146822d31362f12146c02900d632343d2806b18ae0a3430380290bb2040c26892790a524962081c9af02050796014806b191a0ee42ec85b509a2331c93c920f215a17840ad815713aa3f248359307301e0dd45b6833503c90a360358029191a180c14683512eea2cc2146c60300d6315c1a8806b16620a34459941316dd0a360358029191a2664503941113aa267449d83750f12111466384f129820c0414683bb1a06329c43282e703e61404262435180d6315c0148c8d0c3e044c08185b5198e298c2118c0a842b184408941ebb012111445f871d0f5900a601481eb16dd00a60358029042a315c9838102842b01ac36e81eb8d224f74014c1eb1a061834014806b198e139c10a8bc50d224c1c1b386c70226329c30e98cb29be07ec00283f1078a2af210ac1eb1a0601ac663886b005218341a881fb045a315cc659307042a329a1a8c06b00520b3685d8bdc842b0fdc089402980d600a2102ca23038e142c6e88dd318360f2c57884d90cca0b3469d8a39259e08a2014c02716620f245b8861516de08146b3800503d6340c66384e710d61834653802917fa20b46088a03140a38444c193c512a21fdc10a96ef03f6425475f865b093a366210ac11317c601fc33c9430840b1a440f58d03198e139c30680271b2e08cc708828700522bf4a2741fb80d632fa0f5c06b042a07ac0fd8cc70a0e2dc41e691e283f7085462b81fb194e13ac102822d178a0d9c5b841fb842a2dc401381fb02ba331a0fdc1eb042a315c102802709e607ec076810f197e182c30384a927d219720f5c21518ae08140138351198e13cc1b18373194e07ac36e439789aa08ca0f5c4ff03d611ac983876707e208cc26a926686e713cc1168bc506cf1a4498386c702261874b0b8cbe86c708545b84351804e057210ad46131822dba102c06b1506057430641a389c211f491d4103917e5e4c0d181032826516445d811316ea2fc20f4c4cb0465079e248821483cb0f4400241c5879600120d1c06b02265e4c45f844528261e245e28237166242ec37795c5197e1e5c5cb8cc28227068c5e7811300d632ec11b9439177d068e089806b1976068cbc98cb8834722ec4a388bb022601ac65d9809117e111434e90bb28b2200436486cb28261e246438cb519422dd433b860306ea20aca11884c822701ac0f49399040a29cc6558cb917fe21ac27396dd17a6280c85d898b196a0d440898cb70cf607941b18bbf09222dfc1e882570c0e2fec2dc86b71d7e03b46f381e7038235e410d86670cda071436486b51a62220c76a411386a2224c035820527322ffc5e990bb1e0607a46558cb92dba281c4ed84e714e622e498c882326fe180c6bf819b03465ccc69a87930226001476a944701ba33d21a8c89300d608149cc8bff17a642ec7818cb503d232ac65c96dd140e266450289b9105222e41198d0709122cec6ae858d076232dc643868526320e9428586031942503432d958e840b0d4410281e900d632ac5e78cb710d6139c1e4867b167608cc11b8bbf03ca0d8c67f41e5917201ac00295cd03c90d8ec07869100d629cc5b4420580d60d8c4a8820486c707a40358cab179e0f241a88b3b04650d469cc8cb883d30d8c0358233273232e42448351177e08b45e9939d194213b40f486a10a0a135491d41e9a73232e41168bd30912224c0358c871bf20ee43d181e9046e13540028b2b21760f44788435186c601ac1199399197212244148875301e180c1a88bd3273a07ccc60938b2bae328464380ed0f463d0c0388a05140e0b9c9e289991df63f941ed8bad1b32569465a436380d60d8c5df8367045a2f4a1b3d399197222e40358363177e4e74650882d10ea08dc59594612176321c65a83b91e86281450389b913b64b04400888f0f1215921b1c06b06c66304643939d194229cc9cc8691301e32e40f48b6900090d8e5e9835191724e6465c808d045e2f3a102c205179d0cb640d8c250df1) (ReplayFast.packedGroup 6 0x8cc32a8af707b609bc33e81d71801017e02f85d500be4e6401382c502ba040c5ea806b1666139c02f8b1d03da21ac0389399004e5b7450193f3095a0f6cb58883d106e19bc34881bf00f608cc692849515ee2844c1993931886578c08f819700561bf408a8df280f705745ea805f163a01ac0818b33045a02dc0df9399004e2cec27c8b893066044a02fc07100d6040c59988b900be022c03d8027087601ec584802680f7017c32a8103011602dc33e807102ba2f540358b3310d6139c45c8a11108220a403d8491046608642c6944115ee1d34102800480e305745ea806b02062ccc43584e71172284426684cb046601c458480272dba20a450289b903e62c7402f808b038e02dc248849330be51dc5b0800510021d140898257040a3934114896704e257a4af38c371a6e048c170845d044107ce294815d17aa132c119806b00e22c240138103166608b405b89510caa19ec0df886b09ce22e4bd88b610e9a044cc19800480e305745ea84cb046601ac2668103166621ac27388b9164e4e6c4168a05278a01c458e81b70a52175422d939912a209bc01386550cf65ec45b082c50e8a044c12b820080e305745ea806b02062ccc45c8b27273628149e2882d099608cc26684e700be022c32a80b708f606d433e983508ae09bc1ed849d093601c423681d7836a4e6c5028903137220b4a9284932a8a20040028745087e0f2c12b818703ae0b7a038c10300d62ccc59388b902ba2f5402f8655105a21ac2738af70a2a01c4076939907c65bb4013874b0c6a36345964103820650e405b4103845a040c58e415d80d6057445c88bb08a2009a0aec15d00d607cc5998829180107ce0ae806b2f26009c4158d33164d05760f9806b06be0ba4593815d15ee16346998b3282bb01ac180815d16650c0603582e9164e13fc1af81f30642009c18081f300be63045af843b8caa02dc11981a9031a230c879432180d60ba4593835f064211ac02f98c10caa02dc5a58493087511ae27f81f306032c74279923a85d30d7c190806b14220ba4119848102ba2ccc276846b016e1a44c608b1d036e4e640138d291aba0b1436381130caa180c30c98191716425418087a1155a5c242ad8a0513aa03b49e2973304fe115c17b8d2307b63bea240c2e904660d7c19081f300d62bdc2c68b332f2652840138b4b0ca90ba61af832103e601ac17480b709022bdc2c68b332f26009cc7e92c089030ba405b806b142211ac5698b3288d70d641168b1d0a0a13b4035959501da5c2459142e986be01ac23598c1163a13ac0ae8b3308da254443a98c1163a1a441af832100d628446948113058a60c4c1980a92dde19c46a297191716371c30183bf05d2400a235c69103e601ac57b858d27ba2cca1afc06b06be2c9c23e846c86bf12341af8233090e122424280b7004e00140df9869092a2bda1afc48d090206fc24a8af708d60d7c013449581161a440358b332732009c16286c73066180c4a98112890302dc248802716be1752190c06b064212342408b32891b01acbc9802708fa12242488b2704664e3405b4481864227ac9d48f4315ee11ac236d399004d11ae035847d0912123c593843b84664d84002432193ee25c44f593a903e601ac19086550d0a017c58e93dd166613cc44b853514a6226c43283bf165a1f1cae296ef036600044438d7e864327dc4b881f300d610ec0ae8b3308d613cc276832088d727dc4b889ed131627ac9d4806b112e14d4529889b0d361a8c59687c70fa65bbc9ec811282bb01ac508815c887707cc0358af70c7e14d427484ef06432c9c9ce8b1c83e701ac19081f3155e2cca0f9c43b15ee0c8402f865500d64e7459381f30a5a14a4290852f112620b43d1933f0116280c5028a07141602dc97593c513b625c40da867d13f2115c00283db08d611b4596970901da5b5caca8efb0cda3f32236d6ef022511ae35b861103ca5ccc44a823288770c84035939d164e14842978d8128be2cb4076843b18822cca21dc87b08da36821f1c06b11264cfc0458a05016e26e4a1a8c00864314b429485210a5e01ac58e85d50d224e6401393dd10ea1b1c599860310520b141748a0115ee400c59686350cfe34a4a1289ed0f121e3c975888f05ee0f2c40083531de212bc32a42e98baa4e6401382c500d61a4458e93dd166620a4363860303ce2e2c55689eb13aa159484a87890c9e26b444742c58baa00143a682c483cf1d143a585e302250646244980c80bf52840358a110a9a009c45d819117aa1a14507862b0c66017c599808b09ce21ac41496dd016e281450381cd0d0612444dc93c513b6132c5b094412a4a044c3a48747272a0ba468e8d9d164e06d40f384570f160f8a174c19117aa022c05b81cd099608cc0358a110a9a009c599886b09ce12445b081132dba281c4ed88bb309e1e240f3c06b0a5a5bbc2b28b2c832301ac508862b03e6064457b8aaf0a9a21d4599808b05d2009c05b8c21140a4e7461c93c5164e3bec1ed81e6832363040c842e98226022c0358b33142218f42a68191004e254c57b41918a0a07cc31588751e0a064435a84c505d235e20e6c3210922009cbc983210922009c2438233103a0734b6685430baa01ac59984e706421244013847b164e20cc2438233103a1234002935d02261a043a8899b11661d14c8f81c70ba62a5cc64855b140a))))) (q (q (q (ReplayFast.packedGroup 6 0x10c06e8d311a92194c033410190aa30944298857000a002400094dd01d6092c0268db90e36040406e8d49027a05e43ee81e102b207046498a331475078691f828d1eb104f69ea8737073a1a4c005894502dd03ae002834f1592105c1198441087a012c07581e0801335ec10c8009027a287c02f816f0402001432387370c3e4ec2100c13d001208020f6c58323e504f600483490452059409e81730f5e5ad434388831d2104f63078348801300245708348801335ec09e81ed28ba02cc03480050012169c2d486c680130024159918083db00141e28163260e4e6408987af0ece07b20f9caff01d20c3c44192ba827b08646bd8005051e017c1e3908d03e604f48fa912911a907ce0f9911e851f1a440b186c6843335ec10c8229000a56f450d864711865a020f9c1f323ed08a61ec8348843335ec0aa815702b24c1c08987af15624ec439b8647000908066bd8a1b000907ce15b91e083db47d48fb857d23e506563e387c323ed06267b3917d0b0646020b9c5af1562044a0adc1c11b2902be36695790ecd019621483e8801b01941ec8da3001a05940b08d7b0b5e044c55880af016a15fc94e831f2386256c3e2929e816b01941ec800d02ca35ec68740af80ca0f64006816102ca35ec676895b089d00360328da307b2418c0068f291112059c83685c717f10036006901f119607cc808400d801a23d403283d91b46056c7f1904f05ce2e544448f2900b602f409583d306b2001407d820f20b60e141829010801b01941ec8da302b63f8c82782e7172a2224794805b18e220c47f98267080a02f411f90630a6e23f40068175207a10d48388b390c76074c22c819480cb0d141a3906d040224fc83180b500ca3ca40b385c720cd019619c8345203e01947f180bd040224fc8318537047e0d1c836904f00b600d4057903d0936525c4978931001a258c0ba8ff32f5a41c420984dc815f0d14100904f031205ccbb680ae831302d41e6834500ca3f8c1008339203e0c04537901106da30a482d417380a23fcc166904e816b0ce41a2901f00ca3f8c05e834720da080449f90630e1614dc3b6823f209e017c05a901104520da403089cd125e233c4bc81ed1e5205cc01a801300a200347f98189085610442a59071207a01fcb11844304e507b61a280b5202208a4100904f15ea02ba032c201127e0d141a3906d0672407c0ad80b520220f5c0f6821900ca3ca210cc219068a080449f815b07ae0e3c8378339203e0d1c836876d016a404483185370e1607b449a897f0fe21cbc49788cf06b208a40b9805d002609ec20083e1207908661a28201127e056c1eb838f20de0ce480f834720da1db405a901120c614dc38581ed126a25fc3f8872f125e233c1c58359097e0194794817300ba004c13d844307fd056e0af815b20ce16bc7948d83022508061a2834720da080480880b504323f8c0af83a1152a419a10cc345080a0ce480f834720da413c05e8219207a08ae24d8063292d08661a28201202202d41e68405068e41b48278339203e086482d849904550866827935f08ba1bb439e828f20de006c9b384031262125c1944201880a0ce41a2901f068e41b43b6904f040208a424b849902560f3482d904304323f8c05e836900c227344978933119e23dc07f80fb0c0e082c833851302ce110c79482a904e508661a284050452056c10c8f28840310141148339068a407c1a3906d0eda08044e68fe302b60ba2182c2a9208508a61eb8345060208a47948339203e0d1c836904f06b207b4497820100ca233c24c8fe320b601841c6906f20861cbcb26847904f50c061a2834720da413c19c901f127e0c041eb81ed12620ca419c8345203e0d1c83681ed125e233c1ac904f092e126424d905b207a0fec221838b071a3f8c83780610e5e09ea180d063079a29bc1b48fe302be056c83385af1e5215fc08942e983e63ca205ac3d9068a02d482782e9015f02bc83842e9a09e5eb47f982cd883a410a115c06306de594c83783a11fc502d61ec8345209e0b3480f822b20b6126426e895f12560dbc05a906e84570e141eb422987b208661a281f3a0860aa4002417387ae0f641a2893f20c600d429b826b0dca0b3480f823f068e41b43b6904f06b207cc24b84990936416c81e838b070a10047f1901102e602f453f41f3a09e5db4838901f1ab624c44b184dd015f107c82140659262258c1ec8345209e0b3480f834720da011c032977b015e1a540f9820115ea41c41eb84dd071e107c65842019262258c827840509b907ce82784970932126c82d903d071644c45d381de83db1db48278359118e273424c8fe30716416a0ebc1411f620c747be41cda732220c459815d804e4c1c089874b011a31d4c0297e10bda57ec1d881a30ac61dec6d3815d28c252643368e0083472f6460386110a8a2af494c861d07ed05763bd83051c92274c2c392fb1ddd048e9cc80e7260e1e24459812315fa0d9411941238226009c3a5867f00d60efcabf979c823f017c42d9041028204bc7cd96412131045684c81351f35040e20691ec816f160c089408b869a05dc4c6407b86160d52038c5670225017e035815d17aa040c038805f164e01ec04585172732068c013407b82ba2f540358103166622e402f8b272736282c4b88a05278a20b403884e7016e11ec0da822b039a1634b798457306a) (ReplayFast.packedGroup 6 0x5d403040d9829a232c0308385097e0b1c3908269002600440078387003e31d43ca829501b21fca0bac01f029a0e1c63a8795052a1fcc1f680d9adc607e201fc14d04522d2401f8f6700c20e147d585231f3101860a682c707a500fe14782291eee08fc56d8b490e4200b47d685371e42053401f8f9300c23edc38787f501b23d046e68c711bd20a647cc81731f62057c3968f33262e247c95c89b305d63f2a06ccfb70fea00b47d6870f0e4214dc01d8175083218ec06c81931be224047da876f12fd018601f8f9304de0a3c79082291eee02ec11f8b4915b600b47d68537007605346d68f411f3205d42058447052205cc552835904f60184799838b03b611a40ff85dd177509ee469892512861b6413d42919f323d04205817502be3ccc0ff85dd00c251ea01fc28f04523ddc5a48adb1e4200b40a68f951e820a4421a803f14120f3c0b9815f03b63ccc0ff85dd06d22eda148c22916922b6c7ca8f4104de0a3c3908f77005a3eb47908e0f029a3edc31d80d90b9237c47d78fb502be0dac6e487950c9a1fcc64583cf075e099c13484b500221c24b718e82851f3c8406bc0d700bd0a360768a9884530a343bd8e151e42053414696311e6602e47d8828f07b20f4c5a6812b06b20dfc7b38fab00c2083c07d88f5119e0a44114428f851a05340168173051e0f3c152c15d029a5eac52c888a851f0a340acc14d2c620562146c02d05a20002114c359070259147994221826a2a6a016c02d04d9066e1e78306831f187c089402d84521c7c3ca8221005a063c0cd80530a9e192c0898bc9004e1d2c2f6419b83361c7c016818f044208a40a68df10512370c63a871f147a28bc2a695f5079e4dd43e585ec8453066c9838f788337017c0c78a99029a0f54110802d031e08a44a8882326fe014c0cd8c25181e1752114cdeb003a15340138233091209d2110c71f04334cf40a6402d8e3e00b42a8408180fa020402f83cf000900b60c7871f029a15d4a658df10b3631d46e18795267a5accbae89571a3a1de459e8b490022004c01686b504323ffc110814100bd08867ff910f01762d24144814d0256057c5a88b5b1e2a016c04288db125623c417a80fb092e082c0fc4219829a4cf45a485ed1be215d438382b904323fbc110812b02be55e45a8888700b615cc2168d748443053499e85ed16920ae46f883d506b205641c3900f1376247c3118913110e62542b94219851217b43958b490aea3bdc18c82192372221c311421986320ae43839895123626dc685875282b32a6402f414d829a09b40ac818f809e1c7cb5a8e6f01d2030c0638c751a3a3ad20b8c5b1022505661368c7502e2529c136817302b24c1cbf0417182b209b430f939918ea044cbf083bf031d0566073814c8017013c7bc800a829b09b40ac834d029a3de40a6811302b208a437a818f0432160c110414d82e2187c0a6422982e2053430f939902b20d343908bc90f2905c60b8814c84433c841898f768433412c18991ae840331d43b241ed99ce144c4e341598ef603ac0ac817303c31c7c3ca4159829a05640aec8b30ef61b0c3ca960f3092220c45f88c302b90566075877b029a187c08987952c1e1c7c76395fb0fc2063a0a6c05f03c205340ac805e83c30f047c141cb9bda0b7a0cac19523f61f6493f418f9f0607b48fb4179a366160c8d74169829a05660a09028829f053c02f4155857628da09ec1690279051e43b8393027b051c02f41019ac634e442d40eb8e2a0dea071c0e301d63e0c15a911e81d70aec1578f5281c73e6489b82b123c1002e0e5834e8013002c0338009273204f4348940b0d8d002600580090baa019c002805f078e44a45c9967901c500267238067000a002c02f83c70012199c3368673038e4bc4071c1791afa2b22004c067000a002c02f83c70012040442a8155018203ac02680e281d70014564892d01d505560aa805e8203017c002810102ab287c1108d7d07ae0e145644101800a0304c8695bf01c65b7c2ee804d1fae2b2439b892d26e65c72033c005001600240008067020204f6894945c8203002c08082c508d90406005805f00120004002806700860f1c06a810102265d643a791f7001a0bfa080c1bb0086025cac395bd0046056a033c05f078e019c50f91f70f8604041d091fa80cf017c1ec83d7068a128c1c3838900ce1f0c7da8093826a42a2033cfb1026a4292005c00900160014049806682031f647c182ad22d9019e0048001000a019c51340938002019c0b28173168a2a82033c16302c22792005c00500120004005809300ce215c42a810102aa2b2439b87650e3204f4a368df52cf104f6b66878f01be04f20aacd7d15be4f540bc87c71f6a0a948c2413d815a105c1764101984a00140808fe70d8d0406a3684c1314a59e40dc8ac91b7234c2049c06702c6215c3634067a60e1d9a005c00900ce1bc401387670016010c0aa8161012607040c7400b80ce1d9c378800500120004080824b009a36e43b18d7d0596002c06e87331a9216940bc87dd03c1040603387670d1a001409e81590ce604045644159800a04f40338a550012491c1a78647313e040411084671146570a09ec66d0d5a39cc7078b7705623a7a033c00510ae214c03381611afa2b24080866d0d5a2dda080d2f1038e632c6ea406790aa309442988570012040445481550382)) (q (ReplayFast.packedGroup 6 0x37b40b940358e4237c2019c06b193d00be007802d029a00bc0198389006a2ed40b9403587120b3c1e94033829a003c017895b006a3a4c0198a9302ca00da019c14d001e00bc4ad80351d2600b400085c7006500de0a6800f005e256c74983e700be26041104035801e00b40e581728067450c18d91ae805f003c016803302e6072c0a6800f005a00cc0b98165039200ba019c00f005e0314016814d006a0f6414c82cf00663eb47a98fb51f323d9c020871307aa0e04799914d084203847a04033829a00d402f802f001e00b41ea838101260f541c0805f006604d483e403387b20a6416783d506b20e0402f80c5026a038401990a12106425c83c87132cb21084b504035829a003c0b2802f015e0f3caa48001006a3ed43e28fae806b00bc0a6800f02ca02bc1e7954900020a640168037006a1f149364035806a00040ab816502560b3c3e2917f214601741bb80d8806f05340078165005a49cc93c80af079e55240ba402f801e00b40a6802f006e3ed48db927300661c4c01f80e7025605940ab92791cca15fc02d80af02260a64167875f010e35d49228577230a009c46d84772f0900fe0168083001e00fc0a640378106003c016814d011200fc7bb800f01ce003c0a6812b02ca055c7d78f330bb602f40578299059e00dc7b34089805e003c016814d006602240b980e70256055c06b90a124da46bc2ed80bd015e0a64167803722f9035e0a6800f02ae04ac0168173015e0a641e782cf01ae420c84290a31342046206bc05b01ae03642bf85db02264b6c05340d9a2fe48fcb2381d51ff1035e1bb837122d102be00480ae814f01ac64440898106003c482814c810700bc007814d07ce0a9c041816500be0f54110835907b20a64019800106361c34060838715220174b23891f12262b34129842101c24322041c00106361f148d8402fa29600bc0a6800f010602166f68a9281071f14000402f805a450c7a9800f005e053201fc90502e500be0178905228900be01a910f0afe00bc83e8157029d00be02d8371017a04e40a888f511be021c3e782990012453a007c03f001e020c017808920fa04b402f816b0112003c053910f010600fc017907d025a02e402d802d22863c240a680d706b202142f689410b0643fc1c28539041e03ec47a88df1cf6021a042c14d010600fc017800f011241f409680d7014e02e402d826d005a3c24749828904ea075406c88db1ee2021459785751a9903661ac805b12aa23c46bb80fb21fe083c1c2853881af003c0538083029a00fc017808920fa04b488780b900b609b41e9829901ae0b3c13a90ff03aa0da47b888db12aa23c498b964d01fe1ca48a585d9254d035e00780a7010600fc017808920fa04b402f802d228603642f640a7810600fc017800f011241f4096805f04da029c1528083007e00bc007808920fa04b402f814d04da1dec1e7837d000a385425140a78106003c044802d228617248a24089814e001406b808904da00b40a683cf028a0a940b94145811203ac13640d784da056404440a78112003c0a6829907a60df4564408981060c6401f8089056a4692044c083007e00bc0078b51063200b48d7871304da3c2413a81d51ee223744898cd904a615cc202871d110e57149cc8570805f020c0a6802f02be035a017c00f04da0534b1880a707360a241c38359010600fc0168f092bea0514044914321fe15fc564805d005d029e136814d2c62020c01f802d001e3c241e983d50532057c0b995f5059e3a4c144827503aa0224887811921fd022618c85c9235d020e016814d01063f7c044892d070e05cc0af83d4811309b40a680831fbe58c480b802d2096003c7ff8713047614dc01f8f09201e017414f817902e6413c0af85830e5a0f544c0835920a659643b7891f124a249c3e4891312ee26cc47189b704a62d3c04480a7104e122a0bcc03f001e3ffc807829f00ba09b40a680831fbe58c480b802d20961c4c7848e9320a61cbc1b58277123e244c129903f19b2108420490551fde40ec9b184370a06221c31b85de81070a3401f802d2096003c7ff826d1e12053402f81790312187c14c805b0e26044c2c1904f0e2a3534807903f03aa020c46d88dd12aa244cb268cd904a6414c82a84090eea1cc4124903a8313003c7ff803f000a0ad481f4179a926017a0bac5c7000100be9c19658801f003c016814d005e05e40ba817315da0b540024179829a0ec4125826d0f1200bc19b8937134a00fc007900f00ba08f4016904b006a14dc39083d907aa0a6416a8359209e40fc4dd85830e5a1c1448f8925124e1e544bb88e3136e1dac5a7808931c21d4c4d986b7100619020bac26d005e00fc016904b02ea413c06cc583031d00be136800f007e053401780d905aa0f640ba814d007e003c136802f01b20b54a538dbe81b300b40a681730e42035c095815f21424294841933d1be2295c842836b215100be01f802f005a04b405c805f032605cc0c7814d005a036401f826d001e05e40c4836903f2490402d81d50552020c46d895511e2593413b827301fe49fc394844b0bb24a9c1c6926683f3016c2c182ad2c8a2494471808303aa48f20c9c03f025a017c076826d02d605d60a6872105aa187c10040d984da1c8410c406185aa1d9c59b861f0d1a4d6a007c26d029a0b1c13380d90e4209a40098011001e) (q (ReplayFast.packedGroup 6 0x9652c888f01f20f5400781191b5a0f4c16a810529d2003c52c888d11660c0c012814d066a3d1c101939901e1053628f81458a42003a08cc105060614841094105803e2c3a07cc13912b636dc3c0838310ea38041ea801f01f229a45878167001d03e61c1805d150a4cf202ec0f907aa187407c805d14b21e140828db5115d04163c28c3b0bf617f43d586691c01017607c83d50232059473481571c9e39bc02e801f009a00ac29f8e79020a21cc437856d0f75017608c80f907a60f540ab816502c2003c0a28139049a325c0a68df1043e1dd438e886f029e222c08988bd00b905360b281572e7d051609c82d5192e385474987790bf9046607c83d507a604e408c82d50c3a57d208cc0f907aa187407c83d507a604e4afa82d30232159cabe411982d6064c08940b7801e05ac05b831d1ef503e609c8119079e001407c861d294e009c3a68145031e05343b3816b82ea49d20a2c61d021e0e0cb9f40f982320f3c00280f9002204e40b08165009a06541be814502d62b5a0cac0f9009a04640b283cf000a04e45498c75029a4ec4089874f02e50536087861b0299063e09c8a2d0c36044c3a7811a82d70fac1518e1502d6223a0bfc18f24e904661ec80f90026005400881392732009c08c819506fa06c40bf960f1c3e36046cd85d482ff039c1ec817f1ff506c609c80f92732004400a801307b2009c08c819507060e0496e83eb06fa0b645e48e150612223c9678d810baa60c414d967a832b039c1ec8013002a00440ca8d370c321d742118a2c832b039c1ec819505aa2f2470a8354832b039c1ec85ed02ff0b4c12e8159872e003a08cc7451a6e10e207cc13901f20464089815907b2039c0bf8a2d06aa015c16a800f273201745ca417f81f204640ac80e7022631d40bf9399032a5f840cd85ec832b03e408c815901ce05fc9cc8dc30bbe18343db81eb301250cc5f38a9d0da505fe08c817f02264e6402e417f803e1c843ca87f30ef203e408c81591b86044c1ec9399004e19fc09c80e705aa0b4c00781750e4237c46e782c72a2e1e2414c83590bb20ec40bf8e351c72407c8318f29202241bc2bc872f2cb2249c4b287a9105222d43f7807513aa276444386c31352060c4fa81b108e60d6c2ea417f87b20b4c16a81d700bd05d6833831d238905660898139079e00143a7815918ea4ec40b98cf70bd905ce4828d7b0499056609c811b01aa059454981730019046e09c8a2d06aa015c0b98b95001d046607c81390232043c30d92d9029a03a4516411981f204e407381190c3257d208cc619023103e6123838306fe0e0411181750d521abc07c8d9f0b7a16ec509811b25ba04e473c888f032a29a43fd837f02b20f640bf86c304c21cd42ea84710555065621a8ddc82ff07247fd415982260f3c0b580051ab21d3c7fd411b82ea03e41c0838302364b740e4411b87060df41c0960f01d606542ff811b02ce0f3c0ac411b87020e0c0ca85ff02ea03e46e4837f1426367c357824704460f642ea86c308e2046c15589e102fe077a0e4c1130337230c02e4195a67a1c7c37f817501d65eacb0786af0d5239e41bf8a131b3e0e041c1837d027215bc2f2856713c2044c0bf8fe9032a49d43a781fc832b04e40c781938e96529c013418fa2ae0cbc833417587020dfc1be8383048e05d43008ded0cc619bc334856f0ace044c0c7960f2f564cf438a817910de220c42c80270c1a1d2c8b087b9250105e60bc86b4831f05d4123838107060dfc111818f10f237b410986010ace19bc33883d907e2064c96a947f25f5064e0899399004e54043a58ffa831f0e0c1c086010ada05d4123837f0446015c007861d07b206246d694170ba9062644792d51a3a097c7b541799a460eb20bac383070217f20b9d3990ecd04e609c821482d70fac44688550ece2f240cd4159ac1200120a8c6610cd2378a0a7c7951c2a34120a6c56725b637c4749871f077505161c0838325b504662b383d902320b4c16a890f0cce4e8209cc603299503e659280f882472eac1328d89209d04661ec82d305aa16ba02bc16700ad02de8308f2720ce16bc05b40ff8a360fb428c40fb91760fba071c6190225024e17d809281c3137c60c92fb266e081a06cc98d183214644e340d78d2a044a060c55d0cbd02fe37e8d1b06e9024e04980bf0ddd024e1a780c101261bcc37b86eb1a26035c31b854081af0d341a781231a2503061a6834f0eee1bcc37b86eb0dc6344c5c88daa81271bcc37586f7069e024c05f9677069a56f41d483ab04fa344c1a6804301821a5c2338465069e1bac3718b910cea611c1a680430d2e0d3c43088871e59030600286eb069e009c3c893750e9a57f2049c6eb01125fbc049939926e5024e05f834d012610f413884411e36012c37b80c119ba4aca049d7ef000a038c1a780bf0dd61b8c1a6809307f213fc0fa83a707562d0402580af883608ca049c6f30dee1bac7b58d1281130b940028975141a363c78e8f5a810f01ac626408380d62ec2005c35700160ef4193405d8e96009a005c079001e0d5c0418113001601742c18a1d010e205440d8bc916ce1d9a043c34f06ae03146d2844081070d5c98380e680bb448c19591230646455202dcfc7253500fe53d92ac806f003c1138cf2800f0274003402fa48a439c2089222805b0654000400f801e0534016802f1afa) (ReplayFast.packedGroup 6 0x2c007813d042e14844e3400b80ae00fc006960f1c6e1c843ca87f3006e0004461800b027a186406485d5314a048202cc057007e0034b07800f180a0004540805e80af00fc006805180025e5402f4037800200dca8480370002017c006960f111a5d9c1f58011019639dc0a192630c1900de006803f0bf200dc02a8af900a20d4c390800f0f2a37c4439888b273256440058d8504ba1a346df88450b6230c44b44037801a00fc1a982431cee0af4a34800b801600da01fc00101cd007e69187f3017d002e00781131ef2583c1b9400180ae007c01f800d00164c1c089819b00b2058c454800080b3003c294824e80af002c01f800d00ae2c5a005c03f003e003475c8fbb001e002c1cb4001948a279c000403f803e00fc021816301d22bfc06180590e421b1c3308e9480b3003418792bb11061b2a01fc01f1cde00fc7dd877b001a1e5438a8088807f015c01f9307003e00340748c75009a1504089800d2732066cbf095fc80af4e64082403f803e0034008803f061e07cc95d854110de18da01fc01f18ea003406180c7260e044c0078d7b2aaa1c84baa8d1d0fe6402474b83110d924e640cd8bc91ee5007e00f800d007e4c1c9cc8113004e1d2c0918dbd001e14a4779403f803e003498393990226009c3a580378e42583c3ca8bc90de900960a382de803f00341a68357273208d43068ec702ba4c640e6400d82720094006803f010a00fc00f805d08fe003a00fc139004a003400f805700b200fc01b811300ea05847bc805a80bb04e4012800d003e015c02c80370226017418f80750e9e1d2c3e18005004e47241e78e4309a101d6073803e80b34714952831f24e9015e01f804d1bee007c01b8113001a00940b2805700be4e64013874b19da04d40d5403f803e00340128139145a0d5402b800f172a00dc08984452732066c3068a74803f00dc006802502721d1400f8ded06aa0b5408d4037801a009498383d9006e0b545734037a60e0f541ec800d004a00dc01f835504860b4c163800f0d1a02847f3813100b21c9c6f580550b1e15646078d21104630cc0ad838d031219ccad14059801e090cac9977d06b65bf4078802a807f37b401bd307001a009409c80e71459007e5168d7d1525003601b800d11120562006c037003e370c63a87211a3a00fc6f88889001e009402e8139076202b4009805504ba01441ec83d3000a016408993b10e9e02dc006831d04062be437793991efa47343068027010201d40468b8d0d861b540d14059806e02b412e83d900aa222430f80590b5d02b601b87210f2a007c3f98dc318ea347401f87791be222240078789004a04e41348299058e0b54056868d01ca5acc485937f16aa22fc7ca80cf153e16cc5338671271207c423780e10a2e46f418e9058819f00dc07296b3182a370c390826905aa0b1c444861f07aa033c2ea81171865039634680370e4209a416a8dc3111216bcbbe861f07aa033e05085d5026222aa056c2692732009c16a82c7001e009402e81390762044c2aa867f15f202dc31083cf02be1d2c377860d011a1fbc0d189df0382391c9748c09130e069c2ad858b08b21824072925d03a643da050cc1518f900fe0268e78806f00dc44388831b8631d4012805d027222fc4618027007e0f6407395f50c42028416c800f0a5209d2050c3d507b217b4056823917ce14e40a280a101522e747f340ad87b2017c09a812f019e02842ce80a904ea5b340568fe7108611041128f6b20a9033e217800e807f009c06783cf000a4dd401f874d0c3e0932067c02714c22ed498381132fc21d2c1264037804a01742c88037046a298201bc025027231d4067803707b1033e1e79579007f001408993b10e9e05cc2f64037804a017409c83cf01ce304cafa402580ba00dc0a6862128d2053401b805d0c421a3401f933d0e3e5eac6bc8247004a0dfc08c83d907020df407c88830b0e033cbbe800f0b6219a40bc839717423f9a0a6c03f267a091c012837f2732009c08c803707b200fc3bd838106fa03e402e81390dc21b94390871f16ba35e40bf874b0226053c346977d02a20284362888302f10466075803e80c301acabf403780c200dca534061804a0f3c09c837d000a018401b80270e9a183c0bf826315ad00de0308025079e001401f837f06fa091c0b28167273207ac0ae860f0c1a00da030d60f007d0166a538060807f00fc7dd803f004a0e041bf80f900b20f6416982d5001e017c13c85210a3d03c612e8f6a80b300fc01283cf000a368c02c8139294e009c3a680f11b7a0182078cbf92549016601f8025079e368c002838106fe091c1d88057001e183c9cc81eb0c3e2be4013860d02261d34046800d03460cd4c6594611a424a4432b805108b100fe012837d027200fc5348059079e059c269800480b304e401f8a69004a0e041bf824700be0f649cc8027066604bc09a80591b763fec21c80cf814202a46908fe680b30ed4007403f81ce0314186802506fa04e41e78165000a183c56b402581f2017409c83d5004a0594aa48059007e1bbc52640599f760096012805914b20094078800f0f0a39fc06790091b961decb1883d501f201747008eb50cda5b5c0ac81e32bd23dbc0358027319a0fdc62487a51c7a0cbc73e4105846a1832078c7851cfe033c804934907a900961e983d5027200940b382d314d1)))) (q (q (ReplayFast.packedGroup 6 0x222c437800d04ae009c002860d0e9a497c0aa9216801b255c7bc868727c224fc171800d0e8100fe7bc872712ae090c00080251ae61a1c023802f002e002c574882305c60a1439f873d1b5e50cc3069264804b090c393895700aa3de43438047005e005c9f0800b004a2ba4411888711020b8c01f934f142a015c8f286872576299c62a93a1000236bc13e85090efa07bc257812918f1015e1a987810a1100fe005802f004a2ba41718881110e255c411886304861c9c02a8f790d0e011c00b93e10b1e015c034805d1b5e0a0c33a8d2b03864aec01f4069910e1cf450a87810efa4ccc1a980c3030201cc015405d910e017202bc88710461a1c0238057114220ec6d7805d88c23cf43e387d924b9015e171873f110e208c42e827d08c662cc79a8232804b090c39389571ef21a1c023802f002e002c0128a9f00ae223c68e873f0745015e12180010f220d2c69c861f00be2e8c08082571b5d0096005805512ae3de43938017005e1a6402b8883004a00043438243269e1ffc21995a880b7052c02cc16d00bd00964ab80550d32090c7bc858f266605ec02c806d004a00aa02cc001069600bc005813c80af1a641218687008e223c68e8569269e4ccc0bd80570d321a1c000861f321a017c006802704ae00141e290910e9a04d47c440578ad24ccc09e806d007d011e0008819105e217a017d39900020ce41a28347002e255c7bc868700aa1c9c121800b005e2ba41358699288e223c96a843316aa1abc4378d1d008e014646c879c808f15a4002802704864d3c301874d0c3e53ec05a805f07ae01440238031137e034c67a846925f6047a028c38701a60a2a023c743107a216c0a08fa0805f00041a3801712ae3de402a872727c2090c005825707a20b541e5805f005e218c448888f25aa21bc68e98b300a100be00083d107960b54163825706720d141a382430d32011c45f805f29f662cc526802f00ae19c46d794c91a56071c50a81250b7d00bec5994fb1102017c3438a4d005e015c6d79465142a4e243c386b11a2a555c262934708bd015e82381411f4900be01398b329f6204c14c802f080262041198f3b24c2497482391ab22f6427c3a38972805f62cc0178f3b046500be017823280a315a4a648daf0a2a2ae4322823112f9011e34380012d7e5b24bb38d730c1a011ca3283df1b5e14540c2840724a6270c53740478ad219ccc588742802f002c00b81da807f0d4c53b813c804b349c066401792ae25443168f790d0e310c00b401f82d23e0a00bc24312ae066443189510e4e18b47bc86870016000400b801f111e0d1c09e80c90199007e6a392ed29ba30fcaa182990486000435786b310e621bc43a88711a3a1ff468f889901c231fcabe805f175e0ce416383cb19ae034a00bc9571ef2002c97682430332218c000834506965cc496a889923c5002e005801712ae3de44a880a90c59005e0058049003e218c39194950ab216742d08cf9002e254400e809703be18ac54781b90ee20d5200fc00b003e2544882980e80430764220401f803e00740059257009200040238021004a029404b80a900be3034ac3802b000a0d54318888f288e21d42e0838306fa2e3c30a8233007e455c21492a8804b0094023c0490b3a155437292d5164208ca012d319295100860248021015e4c640d6400b8092002c2a991050b421b1a005c0250016058c98c400b8016007c012835702ce4c6201bc1ff084e59f2012c025000a0144005925700be02cca33859d00d22b0432580270e9a185401b4025803e002c0248001008e30341e58025003e002c0248555292a62f45a386e325aa01ea023c01f00020f440234051803e002c0248001004a1554a4a94a90dd206cca23862b10ea014402b83b71daa02440628d4280af3034c5e8b47079617041aa40518092155437194a9016202cc1db8453008f132498c403f916e0a848c587c3231900de14e9156804b16842ce86c6803f4e145ed98d2802f221ca5a400d88621a62005d62f0f3900060068001007e0142000c01f002e1dec18480111b96009401f800d0002220c724866b0cd205dc1e1872104d2568c1cc91e2800300040058017003e1dec18486c90d1a1a445a3401f807e00341a687210016011c1348989004a1bd471b8a8d003e00dc44380590306015c01540598fe65d5202bc057001500de01b803f001a0d340058989004a222c49c881b004d00de01f800d069a1c84005804704d200945468036803f00fc006834d0e42002c0238269004a2a3400f803790e621c444188850eb60d9a00fc03f001a0d34390800b008e09a416489891c6e005c6f897550fe603240f883a901b207b445f97ea802f0094006803f001621d401b8721002e007c71b93890f29007e0fb8721008e09a41648a8d0ef6034435a866b006a25ea00bc00b006e26240238875001a00fc546872104d2001c00b800b006e2624390804704d20094006803f151a38dc37a8f25004e24e40cd8113013231d400f40179cfe005c00085d480af02640e44037801a00fc000805f006e185426b403790ea00fc006834d0ef61e5438e888b03c20094afd808b00160004461819b01b6009c08985d50e9a16549628004804b00fc006800b1b7a03ac1a6400b8002039c006800b06ae0d343bd87950e2a0094045400b80ae00fc006960f1c6e1c843ca87f300b2) (q (ReplayFast.packedGroup 6 0x3e7a099c10712b63c7c7d1873101da02e40b5813302b22c0ca4180d30e322034029960505ba1a2440893ba827f3d447cc8429023209847d3401b80363cc47a881070e623e647058f75062e04fc0bd83550e2a1dd437d8f65016a1b4414c814d282a18d205acf511f3210142148119016a1fec7d3417b9f320c5c0838b7d02823e740a68299059e1ecc7b2413f9f323d447ba831700363cc408387311c164a9c54283550df62df40a08f651f3a053414c87b28037041c3988f9916f224b41c785ef160a00c467798a7254e1ef47ba8355002e2fbc24d801b08063e42083cf810a5a3e6202ccf9f00d604fc7c087311f4e30947cc87dd1f461c543ba8e9302f61bf406f80dd1ea201642148233088210f41f983f530fe00ac083805e82f73a4c1a5413f87923e02035cf9f0c2a3e9c7cf806b1f4604fc7a88d7d02f504fe7cf8fa700d63e8c3ed8fa91f320cc409f817b8b963c7a09fc147023e04e43bf889f111d01ae7cc8e0b13223a4c7ba8349068e3c7c7a880bb0e2210a430a806a80b3382c3be87311f3e3e9c6128f991f0205ec3ee87e51f463ea438a8e930dfa21c42fa8f31027e01641a583431ea23dd4214823317ee0fcc7b2801709323e6c1cf8e1882f73e9c7cc8f9108263e04705877d0e623e7c61287dd1f461c5437e8b8526ea041411941799e623dd49b38fa480d701acb48417780d659f20bac06b171903be03580ee82e701ac61e416f80d6195a0b6c06b0b8905ae03590e082d301acc29416780d6609a0b2c06b1905058e0358cbc82c301ac5db415f80d633120aec06b191d056e0358c8a816301ac624405b8162016a0accf9f025a426a067c0050e9e08cc46181db01ca074487192210822490205bc0b7019e05c20abc8392c0903c644380f106aa0034b6f404d809a273a0aac09f02a904c645986c881b32e843fd8e8a810322fc0409808817f109403880d8812f26144fd80e280ef04c40dd835b173a00ac6078385012e02fc03b4155812e00aa021c043139d008e0118015139e2a320a8c2f7002d04f6000850b31560812090d39d002d026e0dd835b01ae026c53581dd033a273c607813c813706ec1ad80d7013e025c04d802a81e3221c3b940e181e2005a06dc3cb254e2d647df40c5a6ca0482001c4dd12c2257c98f892b305a000ca4b40b186820b5c28440a3818a273a04dc197048100fe38083528067036c00580e0802f005c21280b10065005e058803f01464e64013809b0e9620a43068017130a27cca3b4017a732009c00b81511ad64c640aa4151a732009c01f860d0146180c0a281fb01231e842dc8068802f4e6400b403380da1b1a00bc09b039e026c0138491007e1834058801702aa35a403a4017807e005c0a8806b0c8a02c401f80a30f46026c019802709ea01b498c40178122005c2a68026806702442a64017807e028c04d8683105222d4058801702164c64019806d028a06d40ab410b82165b8a0abc86903f504d695d89ce807f528407d97931f8a00fc9174017802e026a01fc0b12f26009c01f806c816308dc04dc0b10d22026c00093dd27321b1c30680a3004e180c414806b045e0f240ad8bd70d5a06ec0ac80e303f616e43d0850d000a055c01480330cae13ec84a97091bca05442ad80ed026a1e241e586751abe511c39c8f8c82b302c404d822f17ae06ec0ad81f103de1ac434883c900d64f740519399004e20a436386030c1a024433f874b1ade35b40fd8151311600cc32b847d041250944f589ed0f124ea49759447238220043cb8ef102b1056e058869127ba028c9cc80271052183404d822f17ae06ec10d947101da137c0ad970903f5056e058809b045e2f5c9cc80270d224f7405186c701c604746b6815082b30554ba5847282af02c404d828702a22e4c6b6802882ab01ac657414f8d16053a04dd80f013601b20a8c06b1909026ec078691028a07ec9cc80271ade50e4051408f811e026c0dd810b02b5052e06b814b03b9053e0d08a6b2e01015e02b94fc81b30384b8b80d8825704ac50c4121825604820a6c12b07ad0496095812480bf05bc02f414b86c6017a0a3c3cd00bd051630e805e8287057c02f414182ca017a09cc15700bd04a60b3805e8247058c02f410f821e017a085c10b00bd047e1e8805e820f041c02f410d821a017a06ec0dd00bd037e06f805e811f023c02f409b8136017a08dc2450a1d04662078f98801f0c54007411386fa051a082c00112cd0176000805c8203000468940f98f6a5bfa078c0010d4103ae000879081d300043c940e78aea1542072c5750ecd03862d9811281b716ac08940d98b5a044a069c59b022503462ce8112819f1d6408940cd8eaa044a065c593022503262cc8112812f025c089409f813e044a05fc56b022502de2b48112816b007437e40b380d62eea058c06b177902be0358bc0815b01ac65140a980d62f1a052c06b1951028e0358cb2814301ac543409980d62902048c06b14d902360358a78811701ac545408580023342040cd3d00f7000459a9766808f1d34023407582264c1c02f40738ebe044a036c1130c3e017a034c8290aba1d2c33f89c480bb0d84584801c80af028c02f40558b7a0662028d31917b1011e0f38004807f63f44d140258002364a00bc06b045a313a006c051005e005c4ab8f790d0e1c9c121800b0002011c0128d73007e) (ReplayFast.packedGroup 6 0xdc222800d001627bca4190fd0dd2580c3918a350d0a1534459819b25aa009c60c8041046e01140b6926729fa1452022c017046e132c0b6823329fa053a020ce1724fe27642948108806f003c222800d028a047c0a08129290627bc2688a4d000a0d547af86e10dc61c8c14992d52e85003e222800d009e014c0078145023e051c0a1800509a229349cc874f01ca49fc95790b120de457c87b878d006d003e006804f06aa014c0248013002a1114007837d06fe0bdc1c083cb000a1d3c03f804101ce4dfc2a697f504664cbc30680cf057d01060298049009e003438c82c11e8a3cdc794818b1ed9003e006804f06aa004400786e30e464b54185400f80a6012400a84450762180c2a180e726fe1534bfa8233004e1834400874b29f2276470b85611e7605b403e800e80770d5c1a7804f014500e63a59619170100d611b8160805f08bc041402d86ae0d3c01681230b3e0b7a00dc701138100660dd809b0295003e000810700060d1478f83471f4617440178f9c8007000c000810700723e8c00c8fa50f861f147d08f9f001e3dd419d8b03101a520c02997f4801f00e47d180191f4a1f147cf87c31f42000c7d38f991ea210a400081070762003c7048e0d05ce0d5406a8b7d1f3a377c48889171256258c2e685c326ce13740a984a1093e23e4353401980063e9c7cc80391f463d442148001020e003c00c8f9b071a053414c9339122e258c26e849700763dd424d86151f223e7c00d8fa105c21f5422e80351f5100ee083800f00323e6c1c6814d00723e8c0998fa105c21f541ca88a51f5100660018fa71f3200e47d18f5108520004083800f0076053414c9339122e258c26e8497093213942718f7502661efc53e82e1003200441ca811b016100ee7cc8001020e0e0c1c78f751e62126403196528073000408383491e3e00e45d4800e8073003c0008107067a3dd47a880031f4e3e64214871106923c7c01c82550c2a3e7c488892b017600ec0a680411f4a17bc06d40418002041c19e8f7506923c7c05d8f9900063e9c7a884290e2200e412a8911125600ec95b8c7b0ede3e6c7b282f300de125c24d8f911aae11746aa95f2807700040838359071e0bc43b78fa4806b229428a4003820e003c00080351f42000c19e83470e3a221c07583491eea3d447d48f1f0f9200e47d2803b04921cf47b2821d05c201140a68911071e625c798403b9ea23e647c8811909360524c1640038002041c7d18003068a3c7c2e8800d1f39000e7d180351f42382c7a8803b1eea0d54020888125761f0c3eb8fa51f3e0164000800f1f32000c21389cf00963cfa02cc1071f32382c24b849909363e6c7c8813b114a0e3428a85eb0d86117a020c0351f4201047d1403b9f4600d47d0803b00831f547d4403b9c1622043808247006a3e84083800f0f861f5c7d28f9f0f020e0c185814d05c2167c39e85e71a9652c408c8232806b00d438b8001020e003c7cc8e0b007600f40208855110e2204b0280e50dd61cc439b829905aa0f2c2908fa51eca3e6c02c870106760c2c78f812f096e29342f48f3080b33d447ba835514522df448882511f3901067cc852f1f5100f643788bf2f26055a01dc0350002041c071803b088a22fcbc989e9067a0d1c9b480db1f5201ec1e58f751eca3e9445d836b157d00ee01a80e301a61c5c01d803d1f521834196880f019a0074042403d820e003c0a6803501a63e7438b80011f322154443892126e629547d187370e1614847b285d11f363c7c1bf838b2eee3dd479881791ea224bc020897921ba2b542a5403b9f3a0004083829905aa0f2c16780731ea213447b2860d04a23e947d48911110e28a4581833b1ee900d609f800f820e00f479f80351e3e00040078f751f320ce419e8f511f4600e4386803b11d64c7c03282551f4e04649b184b30a423e6a01dc0351e3e003c7ba800106723d4401c833d1f4602ac05c803a807b00d478f8001001e3dd47cc810706720cf47a88fa3084e1c340bb803b9e62172c0a18f9e806b00040078f7506760d0c19f8f811f46022409987c71f49003e7cc82e7007633c40078311062e3e047a881411afa00d47cf8fa10f963e9201dc1070076047c01e8fa300b23e84398806b0e2e2484a0a8fa90fb601b47cf406b80b23e8401e8fa3028e047c01d82e71f3201ac1aa801b02721dfc2908891114a3e6a035c7311afa1c6c78f94150ba23e74069806a80b300f47d1811f05ce3e643eb8f9f028605047988f1f06aa02f402c85d11f3a24fc202843304563e4202cc03d1f461f5c7cf81431e6202f40a08f1f0faa3ea408f803b1f323cfc00290bf0e9e239c31a892b0276594c7cd403d828e047c01d8f990eea0d241a38f1f1ea202ec01c80ab11d64c7c0328fa70e3a00f47d0948d305a087439e80b4807b5b84bc98e1a80773e9401d8f9f00b21f143e58fa31f420d1c01e405980763e7c0ac8fa480773e6401d852d1f0100ee7d282e70286050479881791e3e02f449988ed015600e401d8f511f3a0d1c46c8fa30f863e8201ec03d1f323d4418b82e71c1605640a381371e3e0d5405d871501561bec47381af1ec900f67cc8f51062e010401e80391f3a3cfc78f8b7d1f3e218c02c8fa5026e05663e98f80826f0d2409b413f8c2a3e7a099cf511f46041c398895b0f020e0c9808f1f027e04cc79885ef0b96))) (q (ReplayFast.packedGroup 6 0xb0c61a806e807300b430a8033301e4e640028027091e00243a68019029a1a441e48a0100a60104022806301da2fec05380e3175a03947544033a7320014013848f001200640168691045e4f74017c0b1227e301a00cc005005a4e64013848f1cc200241178019082a00b47308027091e22ec348800107924f74364980f180e000c029804102a200bc5ec862b2d9a03c4547974b026900be414874d0cf6083442783f7012e27ca00cc02d1cc2009c247874d11761a4400083c904160194b7d980f00a62a24001806702be006433d8805100208cc6b38061109e27cc4c289db13f601ca016c02d005e00143a6846c805f00bc236807f046e00b43a2874b006600e2017c299046e01fc0548071013200b43a2800107920f2c0178233057a059c6e88027016601843a584ed084a00cc0578de5212a1e242ad834f06ae00ec0b882f9008500be11b807f01520f249cc802716760384017407f805a5e4c013874b084a4f72038c0fb117202a2019c42501c600ca037c0e307c900b630a802d079208dc1178083024202cc070806f27320584054802709d22802016c237013601c4016800500fe009c45d80990152602422288bf00f6020440a88210f121ec40b08d2f015d026e038802d000a01fc01388bb046612242658237089202a203fc0012f2602a4544854d294e230c15e805d02be000c11981690352029405186b7099619441ee9228805b01c401697930c9101c6273886b1172224c1e48237045e020c9cc8027005a2804b6e8b3b000a0584503823313b604f43f68b750f2e05d45b08071023a038c2ff402d804e0a642478009005a21ac5b0842500a500b6013848f053222ec1e48237045e026404180a9005a14440a68aa8806b002401380050e9a00041e48691006a014c03b93190006019a03bc691045e0f2400c88010d9222fc03b815f100a08ca03bc691045e1d3445d86c9117e301c0af867b00ee01fc6b5949f130a02944f98be080ef1a4436488bf15121b1c3a688bb01c60f9403989d91372082442780a50cb2142c2fb815c80e71a4436380e30d9222fc3a688bb079234d43f78a4d0f12026ca23835c80331a443a688bb15f6604c4f689f309964bac4ed82331a6a1b2445f86c71512301c0af867b1de2556c0718187149a00645f6809f00ed019e45d96cd100233940f4981280a7009c3a688bb00025b7443586c7140a281c5b09441000626e44ed80e30cf62bec55388012d9a058a01ac22f000a1d3445d8001079248049479267029a000c265928d0466616c4a880352dba21ac5038b612882276c071867b154e058a01ac6911512301c0af958b1abe04442a2811702aa0e92004c027000a1d3445d8001079208dc11785210012138c273803524ea3b748fb928100060534033926f209e04bc8528387071e0e048c0927f23661cbc3b784a7094a02ec178893512ca17443d487ef0b9e47bc4ea403589ce137c378802d30b601f40428287180d00b61f880a880131484117823709be02f40048083024200d4059866d09da01cc054400981ca109429084df07920114004814d16e600b48fa8e9f01965ae2004c22f008a03942128005004e00040a880370d8e504ca0580e30012351c54c83f7018a16e42868053180d02f6013944d000902e606b80b8806701c401940b9805253f201bc6ab0d5a00da026c34f009a0d4a05ad2070a5a49b200bc12501de2dcc28d8a4d09a242aa003c007002d02ae73a80168147125c1fe408985fa005a042c49702dd01f624b8c1880e721b400b406f955e005a035c4972be50196c60801680c7243400b4059a5aa005a029cce3002d013e69180168093125caf84045a716005a020c875002d00de2628016806b4b2c00b4013892e1452007c4970a2d000e009800f01a60344006821d0006003c0368011006a0e140068387001e01b406980d1006e115408a4037801a003c06980d1006d00f606189ce806f14845504013800600d4007806d038a0042001c0030c565acc00a96b5001e18bc01a806d01a6034400681012732009cb88874d000a0f2c1404003a73200d401b800f00da034c068800d004e000c38f8035001e01b407180d301a200341e582812b72024c16f8d1d0025000e00281d10e9a022410e800306920e1c821812d213900d60078037006a01b407184452732009c11b803982c202bc05480f309e22fea01ac789001e01b40648131007234bc01b800f006a01b201cc037001e01b40718237015d00de01c800f01a60344064800d277a001410e94fd08ea076c6a3922d0dc200da01cc00f00da038c06980d1001a00e41e5828101260b7c01180110e3e1bf468e862f0027004c02789cf01864f4a01cc00f01a6034400682e108ea06fc0de82970dc2076c01bc1bf00a6218caaf8951024e08ca016cbeb010e13a4058401382260d32008c00d0075003e006800f0016004401d8357069e051406f948301ba00b458082df0a76167c1c885210f990046006800f0016180c2a187890e3e03ac4f780e700220054009804f00a618ac325834d2fea4dfc0138801089a221450a8233006e18348618039265e12ec25982ef0792051201bc03d106a50cc39e82de801f003c38f89ef173e039a007c00f21fa00dc1e5800f1602224446180e5000a1d3c0a3807f001a002c7d88f5b1fa610a4119895103a23e8201bc00f0762) (q (ReplayFast.packedGroup 6 0x2f641fb8351031a298c1198b09010d001e003800a80130034002846d117612443a58009045a301a006c007000a01d4308846d001a22ec248874b0012004c04580a107ca1af4572855d02ba042c070808500c20294a3b898f11622b148cf89eb13e6151c313879f0f364fb44c288d109062f3449396588027001c002846d0922003403a86110026254c09080e102ca298c053401389ce14ca007c22d000b005403880050106001c0078075015211b40068611002500560028007001e01d4c07846d0c22051400a801707ca254c05380e10216139c056847d0a65005e003980f028a11b4a098075033622cc34880171ade2934544808f29b90056003980f028a11b403a8691180e35bc1fb4005800e0014348800b0029001600080110c22003c00386c10d8e051400a94131166066c461846d0cfe00641f2808d09e620a44a980a7028e001402b80ad08fa06dc1048533288227ac4f6804102a21a9434d869f0d4624249f689a91316379c10884570ab6096407683db04fe02aa002c001000e051c00240198002001c6b78ae502ba051c00b879f0f36006402b800581ca00141e2848f23cd006604580a10aba19fc30886c1182e0294030847d036e233406088b10c4e18a407b80f50a92151c4da40179ade19fc30894f1132e26e44c18209284e541405240158022184400780a902ea01c405784f30b7213f49968069016626544ce802716122acc02e92eb12e208cc7eb8005078a0792009c091015d00460038074801f001c007842500da03f2007c8bf2826026422280eb10de03a419287970f125e4c0139809100203ec30889a30fce3f5c4ec86851046003c119400b828a001c005400f8c221224428400b80ea18440098011001e017c00580b50a8a00340284013801e0044086810f00ea02c430883b9294e009c45d8953242222fc60340118002047c0028147001e01d4917846d001a18445b9802e801f529c013980f11762e0a006c10d001a1ac40a28ea70d8d00360a2810d06f21b1a004c445301248bc37787891002180cbe54007879200040168009000e08cc00a800d0796004445988c3004e122400786b3008222042658b3b045e301cc0794712bae000c00980312d9a02e492294370069003e00382330022230c013848911660024000800d079600540078615005a1a441e48019099601f459d853512da08bc4ed8c07002e06ecc07878903be000cc3681352da500660088009000200341e58015000e08cc00e800f0c2a00b41e4801909be353c5b940199186009c45986910002310cc07804f0006006400d8745033600a461f8170803712243f689d513b24ea44dc91c110960644bf4815e803329340719437006a5b7c02a8eb4802f1fac3f7804714990046a09802c801b00b434886c9002a001c11983c91186009c008800d008222042658b3b23fa20140af400d8022001c11988c3004e1224006800f001200b400083c9111e005c74e8135007d005e1198691139e01341ab825b262a067c41287f9199606b40dc817d0cea1ad46bc85f10be6179402d4011800e00b40068011003a003c004862b2d9a5b7c440813500360d4a006c007046600b41e494131186221c0138489034a040c8f691e1001a10acb66855f21990056a1c802c800f002401686910002095c00a8023000e602422288bf01fa01ec40a882101d61ec45b3812b0051001e00a80230002002412b802d12a20cb400786910792001c5358e4705ca0b6c39b8017003200ccb0286e301d220841d98058802f0b9416d87372a3e00ac17c834f069a03a4080803d018e34749eb4007802a008c016832d004e22ec000800904ae25441e480290e9619fc00b8093003e20046a589a302be20a42eb884902c627ac07c93a92dba001a00fc009005a02540148079002a008c19680270002095c4a8800f1c9a09c4010818700560d6c9cf8f8e802f00b40048029002a008c348801f10020414c0791e316d203fa00ac02d065a009c4a8800900020f2c01c8e4d3012061c00b807900524e7c00a4017805a002401c8105301200041e5832d004e25440078e4716e603fc01286e50dda288c00b8033008e581426d4025807260240168009020a00041e58e4716e639341968027001e1a4401280e900b253f40244025b01204141e58e4701fe095c1388c2512a21a442ac8025016e1d2c26d82cf0e665ef4035804100b2022499e81bd006e1cd201cc00900020f2c0168951001e2004a1c801f005200cc72380b9002d007e016832d004e22ec4a889a3002b056c6b6815e801f00b4a1c800100120964016809d00720f2c049800f04662e8406c8b66801f00e401d800900020f2c12c8093005a027400a86910792007c9e7800f008205441a78043008a22cc30687571115011602284270852436444390d6808b44b444385b68087447c867842123c1003e04284cb001e47c200fc00900020f2c12c802d013a0f24025834d003e054201dc009005a0274723401f8996007a01cc009005a02747238009005a027430a869107922dcc117939929fa301c0588027002e011c500403582b61e8c0af403381c602fa00cca4d09a203bc09290928013185400c814d000a00b4348800107924e6401388bb0e9a123c0048033301e4f740018039007600d403380e52f5e01dc07193af149a481201dc15d0242018c0b980a501da) (ReplayFast.packedGroup 1 0x22001c0068005001222e4000874b105251dc4dc8a5d045a0fda000c001000e00140068009004e529c0019621001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37888 : (runProg 6 (evenMask 217) (s37888,get4 s37888 0) p37888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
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
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 51] [40] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 51] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h32 h38 h56 h62 h78 h92 h94 h102 h112 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2946,Z6938,(R u1 Z3 1)⟩,⟨(R u16 Z683 16),Z3881,Z7662,(R u16 Z683 16)⟩,⟨Z1305,Z4967,Z1305,Z1305⟩,⟨(R Z2048 u111 111),Z5962,(R Z2048 u111 111),(R Z2048 u111 111)⟩⟩,⟨⟨Z161,(R u126 Z3185 126),Z7079,Z161⟩,⟨Z969,(R Z4168 u78 78),(R Z7790 u94 94),Z969⟩,⟨Z1422,(R Z5102 u78 78),Z1422,Z1422⟩,⟨(R u43 Z2251 43),Z6354,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z328,Z3420,Z7403,Z328⟩,⟨Z1083,Z4728,Z1083,Z1083⟩,⟨Z1610,Z5249,Z1610,Z1610⟩,⟨(R u49 Z2523 49),Z6658,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3653,(R Z7534 u94 94),(R u65 Z443 65)⟩,⟨Z1177,Z4829,Z1177,Z1177⟩,⟨Z1851,Z5498,Z1851,Z1851⟩,⟨(R u113 Z2720 113),(R Z6819 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z2990 126),Z6967,(R u65 Z28 65)⟩,⟨(R (R Z775 u80 80) u111 111),Z3990,(R Z7692 u92 92),(R (R Z775 u80 80) u111 111)⟩,⟨Z1321,Z4996,Z1321,Z1321⟩,⟨(R (R Z2098 u102 102) u120 120),Z6034,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩⟩,⟨⟨Z183,Z3242,(R Z7138 u94 94),Z183⟩,⟨Z993,Z4278,Z7826,Z993⟩,⟨Z1475,(R Z5129 u78 78),Z1475,Z1475⟩,⟨(R u45 Z2308 45),Z6462,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z348,Z3501,Z7426,Z348⟩,⟨Z1105,(R Z4753 u78 78),Z1105,Z1105⟩,⟨(R u32 (R u16 Z1628 16) 32),Z5297,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u113 Z2555 113),(R Z6722 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z501,Z3708,Z7576,Z501⟩,⟨Z1193,Z4873,Z1193,Z1193⟩,⟨Z1878,Z5566,Z1878,Z1878⟩,⟨(R u56 Z2795 56),(R Z6843 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3052,(R Z6993 u92 92),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4050 u78 78),(R (R Z7736 u92 92) u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5046,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2178,Z6102,Z2178,Z2178⟩⟩,⟨⟨(R u65 Z221 65),(R u112 Z3296 112),Z7200,(R u65 Z221 65)⟩,⟨Z1009,Z4412,Z1009,Z1009⟩,⟨(R Z1514 u94 94),(R Z5177 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6530,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u16 Z364 16),Z3557,(R Z7453 u94 94),(R u16 Z364 16)⟩,⟨Z1128,Z4775,Z1128,Z1128⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5360,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6755 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3769,Z7612,(R u107 Z551 107)⟩,⟨(R u56 Z1217 56),(R Z4914 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z1939 u102 102),Z5637,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2838 u120 120),Z6864,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3103 u92 92),Z7016,(R u1 Z100 1)⟩,⟨Z926,(R Z4132 u78 78),(R Z7763 u92 92),Z926⟩,⟨Z1399,(R Z5076 u78 78),Z1399,Z1399⟩,⟨(R u107 Z2226 107),Z6214,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R Z294 u78 78),Z3355,(R (R Z7248 u92 92) u94 94),(R Z294 u78 78)⟩,⟨(R Z1039 u92 92),Z4528,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u32 Z1573 32),Z5216,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2506 113),(R Z6586 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z391,Z3601,Z7482,Z391⟩,⟨Z1152,Z4801,Z1152,Z1152⟩,⟨(R u43 Z1793 43),Z5437,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2675 u120 120),Z6792,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z615 u92 92),Z3842,(R (R Z7643 u92 92) u94 94),(R Z615 u92 92)⟩,⟨Z1258,Z4939,Z1258,Z1258⟩,⟨Z2020,Z5735,Z2020,Z2020⟩,⟨(R u56 Z2858 56),Z6895,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2970,Z6942,(R u1 Z9 1)⟩,⟨Z696,Z3885,Z7669,Z696⟩,⟨Z1309,Z4973,Z1309,Z1309⟩,⟨(R u38 Z2053 38),(R Z5989 u92 92),(R u38 Z2053 38),(R u38 Z2053 38)⟩⟩,⟨⟨Z165,(R u126 (R Z3205 u110 110) 126),Z7103,Z165⟩,⟨Z980,(R Z4186 u78 78),(R Z7794 u94 94),Z980⟩,⟨(R u32 Z1426 32),(R Z5108 u78 78),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u107 Z2271 107),Z6374,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z332,Z3460,Z7410,Z332⟩,⟨Z1093,Z4736,Z1093,Z1093⟩,⟨Z1614,Z5257,Z1614,Z1614⟩,⟨(R u49 Z2527 49),Z6677,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z469,Z3671,Z7552,Z469⟩,⟨Z1181,Z4838,Z1181,Z1181⟩,⟨Z1861,Z5520,Z1861,Z1861⟩,⟨Z2734,Z6824,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u43 Z3005 43),(R Z6973 u94 94),(R u65 Z32 65)⟩,⟨(R u32 (R u16 Z780 16) 32),Z4000,(R Z7698 u94 94),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1325,Z5005,Z1325,Z1325⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6058,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z187,(R Z3258 u111 111),(R Z7142 u94 94),Z187⟩,⟨Z997,Z4292,Z7835,Z997⟩,⟨Z1487,(R Z5137 u78 78),Z1487,Z1487⟩,⟨(R u109 Z2322 109),Z6474,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z352,Z3512,Z7430,Z352⟩,⟨Z1109,(R Z4757 u78 78),Z1109,Z1109⟩,⟨(R u32 (R u16 Z1637 16) 32),Z5313,(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨Z2575,Z6726,Z2575,Z2575⟩⟩,⟨⟨(R Z508 u78 78),Z3716,(R Z7593 u92 92),(R Z508 u78 78)⟩,⟨Z1197,Z4888,Z1197,Z1197⟩,⟨Z1883,Z5585,Z1883,Z1883⟩,⟨Z2813,(R Z6847 u92 92),Z2813,Z2813⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3073,(R Z7001 u94 94),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4068,(R (R Z7740 u92 92) u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1364,(R Z5059 u78 78),Z1364,Z1364⟩,⟨(R Z2203 u110 110),(R Z6130 u92 92),(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨(R u65 Z231 65),Z3319,(R Z7218 u94 94),(R u65 Z231 65)⟩,⟨Z1018,Z4458,Z1018,Z1018⟩,⟨Z1518,Z5193,Z1518,Z1518⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R Z6542 u92 92),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R u16 Z368 16),Z3569,(R Z7457 u94 94),(R u16 Z368 16)⟩,⟨Z1137,Z4783,Z1137,Z1137⟩,⟨(R u38 Z1744 38),Z5384,(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R u56 Z2639 56),Z6763,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u107 Z558 107),Z3797,Z7620,(R u107 Z558 107)⟩,⟨(R u56 (R u32 Z1221 32) 56),Z4921,(R u56 (R u32 Z1221 32) 56),(R u56 (R u32 Z1221 32) 56)⟩,⟨(R u38 Z1956 38),Z5660,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u56 Z2845 56),Z6871,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u45 Z3119 45),Z7023,(R u65 Z117 65)⟩,⟨Z932,(R Z4142 u78 78),(R Z7772 u94 94),Z932⟩,⟨(R Z1407 u92 92),(R Z5082 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2232 107),Z6230,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3373,(R Z7255 u92 92),(R (R Z298 u78 78) u102 102)⟩,⟨Z1044,Z4552,Z1044,Z1044⟩,⟨(R u32 Z1577 32),Z5224,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2510 113),(R Z6598 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3615,(R Z7492 u94 94),(R Z400 u80 80)⟩,⟨Z1160,Z4810,Z1160,Z1160⟩,⟨(R u107 Z1818 107),Z5451,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2680 u120 120),Z6798,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u45 Z627 45),Z3854,(R Z7648 u92 92),(R u45 Z627 45)⟩,⟨Z1278,Z4945,Z1278,Z1278⟩,⟨Z2026,Z5751,Z2026,Z2026⟩,⟨(R u56 Z2862 56),Z6902,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2975,Z6954,(R u65 Z20 65)⟩,⟨Z750,(R Z3978 u78 78),Z7677,Z750⟩,⟨Z1313,Z4980,Z1313,Z1313⟩,⟨(R u56 (R u38 Z2061 38) 56),Z5998,(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩⟩,⟨⟨Z173,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7113,Z173⟩,⟨Z984,Z4226,Z7808,Z984⟩,⟨(R u32 Z1432 32),(R Z5115 u78 78),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6390,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z340,Z3488,Z7415,Z340⟩,⟨Z1097,Z4740,Z1097,Z1097⟩,⟨Z1618,Z5265,Z1618,Z1618⟩,⟨(R u49 Z2531 49),Z6690,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z480,Z3677,Z7560,Z480⟩,⟨Z1185,Z4846,Z1185,Z1185⟩,⟨Z1866,Z5531,Z1866,Z1866⟩,⟨(R u126 Z2769 126),(R Z6829 u92 92),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u107 Z3033 107),Z6977,(R u1 Z37 1)⟩,⟨(R u16 Z788 16),Z4016,Z7709,(R u16 Z788 16)⟩,⟨Z1333,Z5022,Z1333,Z1333⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6074,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z191,(R Z3263 u111 111),Z7164,Z191⟩,⟨Z1001,Z4360,Z7847,Z1001⟩,⟨Z1492,(R Z5145 u78 78),Z1492,Z1492⟩,⟨(R u109 Z2326 109),(R Z6494 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z356,Z3522,(R Z7435 u94 94),Z356⟩,⟨Z1113,(R Z4765 u78 78),Z1113,Z1113⟩,⟨(R u32 (R u16 Z1642 16) 32),Z5320,(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨(R u113 Z2602 113),(R Z6738 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z512,Z3735,(R Z7599 u94 94),Z512⟩,⟨Z1201,(R Z4904 u78 78),Z1201,Z1201⟩,⟨Z1887,Z5597,Z1887,Z1887⟩,⟨Z2830,(R Z6851 u94 94),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3078,(R Z7005 u94 94),(R u65 Z69 65)⟩,⟨Z906,Z4096,(R Z7745 u92 92),Z906⟩,⟨Z1371,(R Z5064 u78 78),Z1371,Z1371⟩,⟨(R u43 Z2213 43),Z6178,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3324,Z7233,(R u65 Z239 65)⟩,⟨Z1025,Z4488,Z1025,Z1025⟩,⟨Z1525,Z5201,Z1525,Z1525⟩,⟨(R u49 Z2491 49),(R Z6558 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z372,Z3578,Z7463,Z372⟩,⟨Z1144,Z4787,Z1144,Z1144⟩,⟨(R Z1778 u102 102),Z5407,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2648,(R Z6783 u92 92),Z2648,Z2648⟩⟩,⟨⟨(R u16 Z577 16),Z3823,Z7627,(R u16 Z577 16)⟩,⟨Z1239,Z4925,Z1239,Z1239⟩,⟨(R u38 Z1962 38),Z5679,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u56 Z2849 56),Z6875,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u126 (R u109 Z3137 109) 126),Z7029,(R u65 Z127 65)⟩,⟨Z941,(R Z4153 u78 78),(R Z7778 u94 94),Z941⟩,⟨(R Z1411 u92 92),(R Z5089 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2239 107),(R Z6310 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z309,Z3382,(R Z7263 u94 94),Z309⟩,⟨Z1065,Z4620,Z1065,Z1065⟩,⟨(R u32 Z1581 32),Z5232,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2514 113),Z6614,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3619,Z7506,(R Z405 u80 80)⟩,⟨Z1164,Z4815,Z1164,Z1164⟩,⟨(R u107 Z1830 107),Z5461,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2699 49),Z6803,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u109 Z659 109),Z3861,(R Z7652 u94 94),(R u109 Z659 109)⟩,⟨Z1286,Z4954,Z1286,Z1286⟩,⟨Z2034,Z5815,Z2034,Z2034⟩,⟨Z2893,Z6910,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z2984 126),Z6963,(R u65 Z24 65)⟩,⟨Z767,Z3982,Z7682,Z767⟩,⟨Z1317,Z4990,Z1317,Z1317⟩,⟨(R u112 Z2080 112),Z6007,(R u112 Z2080 112),(R u112 Z2080 112)⟩⟩,⟨⟨Z177,Z3235,(R Z7129 u92 92),Z177⟩,⟨Z989,Z4249,Z7818,Z989⟩,⟨Z1468,(R Z5121 u78 78),Z1468,Z1468⟩,⟨(R u45 Z2298 45),(R Z6414 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z344,Z3495,Z7420,Z344⟩,⟨Z1101,Z4748,Z1101,Z1101⟩,⟨(R Z1622 u96 96),Z5282,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u113 Z2551 113),Z6716,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z489,Z3684,Z7571,Z489⟩,⟨Z1189,Z4853,Z1189,Z1189⟩,⟨Z1874,Z5541,Z1874,Z1874⟩,⟨(R u56 Z2789 56),(R (R Z6839 u92 92) u94 94),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u107 Z3042 107),Z6981,(R u1 Z41 1)⟩,⟨(R (R u16 Z799 16) u48 48),Z4038,Z7732,(R (R u16 Z799 16) u48 48)⟩,⟨Z1353,Z5036,Z1353,Z1353⟩,⟨Z2173,Z6083,Z2173,Z2173⟩⟩,⟨⟨(R u1 Z195 1),(R u56 (R u32 Z3273 32) 56),Z7191,(R u1 Z195 1)⟩,⟨Z1005,Z4380,Z1005,Z1005⟩,⟨Z1507,(R Z5162 u78 78),Z1507,Z1507⟩,⟨(R u45 Z2336 45),Z6510,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z360,Z3540,(R Z7448 u92 92),Z360⟩,⟨Z1122,Z4770,Z1122,Z1122⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5337,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2612 113),Z6744,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3756,(R Z7603 u94 94),(R u107 Z542 107)⟩,⟨(R u56 (R u32 Z1210 32) 56),(R Z4908 u78 78),(R u56 (R u32 Z1210 32) 56),(R u56 (R u32 Z1210 32) 56)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z5618,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R Z2834 u120 120),(R Z6855 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨Z88,Z3099,Z7010,Z88⟩,⟨Z921,(R Z4124 u78 78),(R Z7756 u92 92),Z921⟩,⟨Z1384,(R Z5072 u78 78),Z1384,Z1384⟩,⟨(R u43 Z2222 43),(R Z6198 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u38 Z267 38),Z3337,Z7237,(R u38 Z267 38)⟩,⟨Z1034,Z4510,Z1034,Z1034⟩,⟨(R u32 Z1533 32),Z5208,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u49 Z2496 49),(R Z6574 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z383,Z3585,Z7475,Z383⟩,⟨Z1148,Z4793,Z1148,Z1148⟩,⟨(R Z1782 u102 102),Z5424,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2664,Z6787,Z2664,Z2664⟩⟩,⟨⟨Z593,Z3828,(R Z7634 u94 94),Z593⟩,⟨(R (R Z1253 u96 96) u120 120),Z4931,(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z1996,Z5706,Z1996,Z1996⟩,⟨(R u56 Z2853 56),Z6888,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨Z141,(R u109 Z3145 109),(R Z7044 u94 94),Z141⟩,⟨Z960,(R Z4162 u78 78),(R Z7784 u94 94),Z960⟩,⟨(R u32 Z1418 32),(R Z5095 u78 78),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u43 Z2244 43),Z6330,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z320,Z3395,Z7287,Z320⟩,⟨Z1071,Z4672,Z1071,Z1071⟩,⟨Z1588,Z5240,Z1588,Z1588⟩,⟨(R u113 Z2518 113),Z6638,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3635,(R Z7527 u92 92),(R u1 Z423 1)⟩,⟨Z1172,Z4823,Z1172,Z1172⟩,⟨Z1841,Z5480,Z1841,Z1841⟩,⟨(R u113 Z2713 113),Z6811,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z665 u78 78),Z3866,(R Z7656 u94 94),(R Z665 u78 78)⟩,⟨Z1293,Z4960,Z1293,Z1293⟩,⟨(R Z2043 u111 111),Z5861,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u113 Z2921 113),Z6933,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2949,Z6939,(R u1 Z4 1)⟩,⟨(R u16 Z685 16),Z3882,Z7663,(R u16 Z685 16)⟩,⟨Z1306,Z4968,Z1306,Z1306⟩,⟨Z2049,Z5974,Z2049,Z2049⟩⟩,⟨⟨Z162,(R u126 Z3186 126),(R Z7086 u94 94),Z162⟩,⟨Z970,(R Z4178 u78 78),(R Z7791 u94 94),Z970⟩,⟨Z1423,(R Z5103 u78 78),Z1423,Z1423⟩,⟨(R u43 Z2252 43),Z6358,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z329,Z3434,Z7405,Z329⟩,⟨Z1089,(R Z4733 u78 78),Z1089,Z1089⟩,⟨Z1611,Z5251,Z1611,Z1611⟩,⟨(R u49 Z2524 49),Z6662,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3654,(R Z7535 u94 94),(R u65 Z449 65)⟩,⟨Z1178,Z4831,Z1178,Z1178⟩,⟨Z1853,Z5507,Z1853,Z1853⟩,⟨(R u113 Z2725 113),(R Z6820 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z2991 126),Z6968,(R u65 Z29 65)⟩,⟨(R Z776 u111 111),Z3992,(R Z7694 u92 92),(R Z776 u111 111)⟩,⟨Z1322,Z4999,Z1322,Z1322⟩,⟨Z2102,Z6042,Z2102,Z2102⟩⟩,⟨⟨Z184,Z3244,(R Z7139 u94 94),Z184⟩,⟨Z994,Z4280,Z7828,Z994⟩,⟨Z1477,(R Z5131 u78 78),Z1477,Z1477⟩,⟨(R u45 Z2309 45),Z6466,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z349,Z3503,Z7427,Z349⟩,⟨Z1106,(R Z4754 u78 78),Z1106,Z1106⟩,⟨(R u32 (R u16 Z1631 16) 32),Z5300,(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u113 Z2556 113),Z6723,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z505,Z3712,Z7577,Z505⟩,⟨Z1194,Z4875,Z1194,Z1194⟩,⟨Z1879,Z5569,Z1879,Z1879⟩,⟨(R u56 Z2796 56),(R Z6844 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3067,(R Z6996 u92 92),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4051 u78 78),(R (R Z7737 u92 92) u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1360,Z5055,Z1360,Z1360⟩,⟨Z2195,Z6110,Z2195,Z2195⟩⟩,⟨⟨(R u65 Z225 65),(R u126 (R u112 Z3302 112) 126),Z7201,(R u65 Z225 65)⟩,⟨Z1014,Z4418,Z1014,Z1014⟩,⟨(R Z1515 u94 94),(R Z5180 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u112 Z2478 112),(R (R Z6534 u92 92) u94 94),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z365,Z3560,(R Z7454 u94 94),Z365⟩,⟨Z1131,Z4777,Z1131,Z1131⟩,⟨Z1731,Z5367,Z1731,Z1731⟩,⟨Z2626,Z6758,Z2626,Z2626⟩⟩,⟨⟨(R u107 Z554 107),Z3773,Z7613,(R u107 Z554 107)⟩,⟨(R u32 Z1218 32),(R Z4915 u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u38 Z1949 38),Z5651,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u56 Z2841 56),Z6866,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3104 u92 92),Z7017,(R u1 Z101 1)⟩,⟨Z927,(R Z4136 u78 78),(R Z7764 u92 92),Z927⟩,⟨Z1401,(R Z5077 u78 78),Z1401,Z1401⟩,⟨(R u107 Z2228 107),Z6218,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3357,(R Z7252 u92 92),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1040 u92 92),Z4542,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u32 Z1574 32),Z5219,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2507 113),(R Z6589 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z392,Z3602,Z7483,Z392⟩,⟨Z1153,Z4802,Z1153,Z1153⟩,⟨(R u43 Z1801 43),Z5440,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2676 u120 120),Z6794,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3843,(R Z7644 u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1267,Z4940,Z1267,Z1267⟩,⟨Z2021,Z5737,Z2021,Z2021⟩,⟨(R u56 Z2859 56),Z6896,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z2971 u62 62),Z6943,(R u1 Z12 1)⟩,⟨Z724,Z3886,Z7673,Z724⟩,⟨Z1310,Z4976,Z1310,Z1310⟩,⟨(R u56 Z2055 56),(R Z5990 u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩⟩,⟨⟨Z166,(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7104,Z166⟩,⟨Z981,(R Z4187 u78 78),(R Z7796 u94 94),Z981⟩,⟨Z1429,(R Z5109 u78 78),Z1429,Z1429⟩,⟨(R u107 Z2272 107),Z6378,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z334,Z3464,Z7411,Z334⟩,⟨Z1094,Z4737,Z1094,Z1094⟩,⟨Z1615,Z5259,Z1615,Z1615⟩,⟨(R u49 Z2528 49),Z6678,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z472,Z3672,Z7553,Z472⟩,⟨Z1182,Z4840,Z1182,Z1182⟩,⟨Z1862,Z5521,Z1862,Z1862⟩,⟨(R u56 (R u38 Z2737 38) 56),Z6825,(R u56 (R u38 Z2737 38) 56),(R u56 (R u38 Z2737 38) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u43 Z3009 43),Z6974,(R u65 Z34 65)⟩,⟨(R u16 Z782 16),Z4006,(R Z7701 u94 94),(R u16 Z782 16)⟩,⟨Z1326,Z5006,Z1326,Z1326⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6062 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z188,(R Z3260 u111 111),Z7149,Z188⟩,⟨Z998,Z4302,Z7836,Z998⟩,⟨Z1488,(R Z5139 u78 78),Z1488,Z1488⟩,⟨(R u109 Z2323 109),Z6478,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z353,Z3517,Z7432,Z353⟩,⟨Z1110,(R Z4759 u78 78),Z1110,Z1110⟩,⟨(R u32 Z1638 32),Z5315,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u49 Z2576 49),Z6727,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z509,Z3719,(R Z7594 u92 92),Z509⟩,⟨Z1198,Z4891,Z1198,Z1198⟩,⟨Z1884,Z5587,Z1884,Z1884⟩,⟨Z2827,(R Z6848 u94 94),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3074,(R Z7002 u94 94),(R u65 Z66 65)⟩,⟨Z883,Z4076,(R Z7741 u92 92),Z883⟩,⟨Z1365,(R Z5060 u78 78),Z1365,Z1365⟩,⟨(R Z2204 u110 110),(R Z6134 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨(R u65 Z232 65),Z3320,Z7227,(R u65 Z232 65)⟩,⟨Z1019,Z4460,Z1019,Z1019⟩,⟨(R u32 Z1520 32),Z5196,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R Z6546 u92 92),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨Z369,Z3570,(R Z7458 u94 94),Z369⟩,⟨Z1140,Z4784,Z1140,Z1140⟩,⟨Z1755,Z5389,Z1755,Z1755⟩,⟨(R u56 Z2645 56),Z6779,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z559,Z3799,Z7623,Z559⟩,⟨Z1228,Z4922,Z1228,Z1228⟩,⟨(R u38 Z1959 38),Z5662,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u56 Z2846 56),Z6872,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u45 Z3121 45),Z7024,(R u65 Z118 65)⟩,⟨Z933,(R Z4144 u78 78),(R Z7773 u94 94),Z933⟩,⟨(R Z1408 u92 92),(R Z5085 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2233 107),Z6294,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3375,(R Z7256 u92 92),(R (R Z299 u78 78) u102 102)⟩,⟨Z1051,Z4596,Z1051,Z1051⟩,⟨(R u32 Z1578 32),Z5226,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2511 113),Z6606,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3616,(R Z7502 u92 92),(R Z401 u80 80)⟩,⟨Z1161,Z4812,Z1161,Z1161⟩,⟨(R u107 Z1819 107),Z5453,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2681,Z6800,Z2681,Z2681⟩⟩,⟨⟨(R u45 Z628 45),Z3858,(R Z7649 u92 92),(R u45 Z628 45)⟩,⟨Z1279,Z4946,Z1279,Z1279⟩,⟨Z2028,Z5801,Z2028,Z2028⟩,⟨(R u56 Z2864 56),Z6904,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z2978 126),Z6959,(R u65 Z21 65)⟩,⟨Z761,(R Z3979 u78 78),Z7678,Z761⟩,⟨Z1314,Z4982,Z1314,Z1314⟩,⟨(R u38 Z2062 38),Z6002,(R u38 Z2062 38),(R u38 Z2062 38)⟩⟩,⟨⟨Z174,Z3211,Z7115,Z174⟩,⟨Z985,Z4228,Z7809,Z985⟩,⟨Z1433,(R Z5116 u78 78),Z1433,Z1433⟩,⟨(R u107 Z2276 107),Z6394,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z341,Z3489,Z7417,Z341⟩,⟨Z1098,Z4742,Z1098,Z1098⟩,⟨(R Z1619 u96 96),Z5267,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2532 49),Z6694,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z484,Z3680,(R Z7568 u92 92),Z484⟩,⟨Z1186,Z4848,Z1186,Z1186⟩,⟨Z1869,Z5533,Z1869,Z1869⟩,⟨(R u126 Z2778 126),(R Z6830 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 Z3035 107),Z6978,(R u1 Z38 1)⟩,⟨(R u32 (R u16 Z789 16) 32),Z4024,Z7723,(R u32 (R u16 Z789 16) 32)⟩,⟨Z1341,Z5023,Z1341,Z1341⟩,⟨Z2155,Z6078,Z2155,Z2155⟩⟩,⟨⟨Z192,Z3264,Z7166,Z192⟩,⟨Z1002,Z4366,Z1002,Z1002⟩,⟨Z1503,(R Z5147 u78 78),Z1503,Z1503⟩,⟨(R u109 Z2327 109),(R Z6498 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z357,Z3524,Z7442,Z357⟩,⟨Z1114,(R Z4767 u78 78),Z1114,Z1114⟩,⟨(R u32 Z1643 32),Z5324,(R u32 Z1643 32),(R u32 Z1643 32)⟩,⟨(R u113 Z2603 113),(R Z6739 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3737,(R Z7600 u94 94),(R u43 Z519 43)⟩,⟨(R u32 Z1206 32),(R Z4905 u78 78),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1888,Z5599,Z1888,Z1888⟩,⟨Z2831,(R Z6852 u94 94),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3083,(R Z7006 u94 94),(R u65 Z70 65)⟩,⟨Z907,Z4112,(R Z7747 u92 92),Z907⟩,⟨Z1381,(R Z5066 u78 78),Z1381,Z1381⟩,⟨(R u43 Z2214 43),Z6186,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z244,Z3325,Z7234,Z244⟩,⟨Z1027,Z4490,Z1027,Z1027⟩,⟨Z1527,Z5202,Z1527,Z1527⟩,⟨(R u49 Z2492 49),(R Z6562 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z376,Z3579,Z7464,Z376⟩,⟨(R Z1145 u94 94),Z4788,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z1779 u102 102),Z5416,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2652,(R Z6784 u94 94),Z2652,Z2652⟩⟩,⟨⟨Z579,Z3825,Z7628,Z579⟩,⟨(R (R Z1249 u96 96) u120 120),Z4926,(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨(R u38 Z1964 38),Z5690,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u56 Z2850 56),Z6876,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u126 (R u109 Z3139 109) 126),Z7030,(R u65 Z128 65)⟩,⟨Z957,(R Z4154 u78 78),(R Z7779 u94 94),Z957⟩,⟨(R u32 Z1414 32),(R Z5090 u78 78),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u107 Z2240 107),(R Z6314 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z310,Z3384,(R Z7264 u94 94),Z310⟩,⟨Z1067,Z4652,Z1067,Z1067⟩,⟨(R u32 Z1582 32),Z5234,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2515 113),Z6618,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z406,Z3620,Z7507,Z406⟩,⟨Z1165,Z4817,Z1165,Z1165⟩,⟨Z1833,Z5463,Z1833,Z1833⟩,⟨(R u49 Z2700 49),Z6806,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u109 Z660 109),Z3862,(R Z7653 u94 94),(R u109 Z660 109)⟩,⟨Z1287,Z4955,Z1287,Z1287⟩,⟨Z2035,Z5840,Z2035,Z2035⟩,⟨(R u49 Z2898 49),Z6912,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z2985 126),Z6964,(R u65 Z25 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z3983,Z7683,(R (R Z772 u80 80) u111 111)⟩,⟨Z1318,Z4991,Z1318,Z1318⟩,⟨Z2082,Z6010,Z2082,Z2082⟩⟩,⟨⟨Z178,Z3236,(R Z7131 u92 92),Z178⟩,⟨Z990,Z4251,Z7819,Z990⟩,⟨Z1471,(R Z5124 u78 78),Z1471,Z1471⟩,⟨(R u45 Z2300 45),Z6450,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z345,Z3496,Z7422,Z345⟩,⟨Z1102,Z4750,Z1102,Z1102⟩,⟨(R Z1623 u96 96),Z5284,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2552 113),Z6718,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z495,Z3686,Z7572,Z495⟩,⟨Z1190,Z4856,Z1190,Z1190⟩,⟨Z1875,Z5553,Z1875,Z1875⟩,⟨(R u56 Z2790 56),(R Z6840 u92 92),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u107 Z3044 107),(R Z6983 u94 94),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4040,(R (R Z7733 u92 92) u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5039,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2175,Z6086,Z2175,Z2175⟩⟩,⟨⟨(R u1 Z200 1),(R u56 (R u32 Z3282 32) 56),(R Z7192 u92 92),(R u1 Z200 1)⟩,⟨Z1006,Z4388,Z1006,Z1006⟩,⟨Z1509,(R Z5164 u78 78),Z1509,Z1509⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6514,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩⟩,⟨⟨(R u16 Z361 16),Z3543,(R Z7449 u92 92),(R u16 Z361 16)⟩,⟨Z1124,Z4771,Z1124,Z1124⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5339,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2613 113),Z6747,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3763,(R Z7604 u94 94),(R u107 Z545 107)⟩,⟨(R u56 Z1211 56),(R Z4909 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z1930 109),Z5622,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2835 u120 120),Z6857,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3100 u92 92),Z7011,(R u1 Z89 1)⟩,⟨Z922,(R Z4126 u78 78),(R Z7759 u92 92),Z922⟩,⟨Z1385,(R Z5073 u78 78),Z1385,Z1385⟩,⟨(R u43 Z2223 43),Z6202,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z268,Z3351,(R Z7239 u94 94),Z268⟩,⟨(R Z1036 u92 92),Z4518,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1536,Z5210,Z1536,Z1536⟩,⟨(R u49 Z2499 49),(R Z6578 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z385,Z3591,Z7476,Z385⟩,⟨Z1149,Z4796,Z1149,Z1149⟩,⟨Z1784,Z5425,Z1784,Z1784⟩,⟨Z2669,Z6788,Z2669,Z2669⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3829,Z7638,(R (R Z612 u80 80) u92 92)⟩,⟨Z1254,Z4934,Z1254,Z1254⟩,⟨Z2006,Z5722,Z2006,Z2006⟩,⟨(R u56 Z2854 56),Z6889,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩⟩,⟨⟨⟨Z158,(R u109 Z3147 109),Z7069,Z158⟩,⟨Z962,(R Z4163 u78 78),(R Z7785 u94 94),Z962⟩,⟨(R u32 Z1419 32),(R Z5096 u78 78),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u43 Z2245 43),Z6334,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z321,Z3412,Z7399,Z321⟩,⟨Z1072,Z4684,Z1072,Z1072⟩,⟨Z1590,Z5244,Z1590,Z1590⟩,⟨(R u113 Z2519 113),Z6642,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3637,(R Z7528 u92 92),(R u65 Z434 65)⟩,⟨Z1173,Z4825,Z1173,Z1173⟩,⟨Z1847,Z5491,Z1847,Z1847⟩,⟨(R u113 Z2714 113),Z6812,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z676,Z3868,(R Z7657 u94 94),Z676⟩,⟨Z1301,Z4963,Z1301,Z1301⟩,⟨(R Z2044 u111 111),Z5907,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2928 113),Z6934,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2962,Z6940,(R u1 Z5 1)⟩,⟨(R u16 Z686 16),Z3883,Z7664,(R u16 Z686 16)⟩,⟨Z1307,Z4970,Z1307,Z1307⟩,⟨(R u38 Z2050 38),Z5982,(R u38 Z2050 38),(R u38 Z2050 38)⟩⟩,⟨⟨Z163,(R u126 Z3189 126),(R Z7098 u94 94),Z163⟩,⟨Z971,(R Z4180 u78 78),(R Z7792 u94 94),Z971⟩,⟨(R u32 Z1424 32),(R Z5104 u78 78),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6362 u92 92),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨Z330,Z3452,Z7406,Z330⟩,⟨Z1090,Z4734,Z1090,Z1090⟩,⟨Z1612,Z5252,Z1612,Z1612⟩,⟨(R u49 Z2525 49),Z6666,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z455,Z3656,(R Z7536 u94 94),Z455⟩,⟨Z1179,Z4835,Z1179,Z1179⟩,⟨Z1856,Z5514,Z1856,Z1856⟩,⟨(R u113 Z2726 113),Z6821,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2996,Z6970,(R u65 Z30 65)⟩,⟨(R u16 Z778 16),Z3996,(R Z7695 u92 92),(R u16 Z778 16)⟩,⟨Z1323,Z5001,Z1323,Z1323⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6046,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z185,Z3246,(R Z7140 u94 94),Z185⟩,⟨Z995,Z4286,Z7833,Z995⟩,⟨Z1480,(R Z5132 u78 78),Z1480,Z1480⟩,⟨(R u45 Z2311 45),Z6470,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z350,Z3505,Z7428,Z350⟩,⟨Z1107,(R Z4755 u78 78),Z1107,Z1107⟩,⟨(R u32 (R u16 Z1633 16) 32),Z5302,(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u113 Z2557 113),Z6724,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3713,(R (R Z7588 u92 92) u94 94),(R Z506 u78 78)⟩,⟨Z1195,Z4883,Z1195,Z1195⟩,⟨Z1880,Z5574,Z1880,Z1880⟩,⟨(R u56 Z2797 56),(R Z6845 u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3070,(R Z6997 u92 92),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4052 u78 78),(R (R Z7738 u92 92) u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1361,(R Z5057 u78 78),Z1361,Z1361⟩,⟨Z2201,Z6122,Z2201,Z2201⟩⟩,⟨⟨(R u65 Z226 65),Z3317,Z7215,(R u65 Z226 65)⟩,⟨Z1015,Z4420,Z1015,Z1015⟩,⟨(R Z1516 u94 94),(R Z5182 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R Z6537 u92 92),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩⟩,⟨⟨Z366,Z3563,(R Z7455 u94 94),Z366⟩,⟨Z1133,Z4778,Z1133,Z1133⟩,⟨(R u38 Z1742 38),Z5370,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨Z2628,Z6759,Z2628,Z2628⟩⟩,⟨⟨(R u107 Z556 107),Z3774,Z7618,(R u107 Z556 107)⟩,⟨(R u56 (R u32 Z1219 32) 56),(R Z4918 u78 78),(R u56 (R u32 Z1219 32) 56),(R u56 (R u32 Z1219 32) 56)⟩,⟨(R u38 Z1950 38),Z5654,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u56 Z2843 56),Z6869,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3105,Z7018,(R u65 Z115 65)⟩,⟨Z930,(R Z4138 u78 78),(R Z7767 u92 92),Z930⟩,⟨Z1403,(R Z5079 u78 78),Z1403,Z1403⟩,⟨(R u107 Z2229 107),Z6222,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R Z296 u102 102),Z3359,(R Z7253 u92 92),(R Z296 u102 102)⟩,⟨(R Z1041 u92 92),Z4544,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u32 Z1575 32),Z5221,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2508 113),(R Z6590 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z395,Z3613,Z7484,Z395⟩,⟨Z1154,Z4804,Z1154,Z1154⟩,⟨(R u43 Z1802 43),Z5443,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2677 u120 120),(R Z6796 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3845,(R Z7646 u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1275,Z4941,Z1275,Z1275⟩,⟨Z2023,Z5740,Z2023,Z2023⟩,⟨(R u56 Z2860 56),Z6897,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z2972 u62 62),Z6945,(R u1 Z18 1)⟩,⟨(R u16 Z729 16),Z3976,Z7674,(R u16 Z729 16)⟩,⟨Z1311,Z4978,Z1311,Z1311⟩,⟨Z2056,(R Z5991 u92 92),Z2056,Z2056⟩⟩,⟨⟨Z167,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7109 u94 94),Z167⟩,⟨Z982,(R Z4188 u78 78),Z7798,Z982⟩,⟨(R u32 Z1430 32),(R Z5112 u78 78),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6382,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨Z335,Z3467,(R Z7413 u92 92),Z335⟩,⟨Z1095,Z4738,Z1095,Z1095⟩,⟨Z1616,Z5261,Z1616,Z1616⟩,⟨(R u49 Z2529 49),Z6682,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z475,Z3674,Z7554,Z475⟩,⟨Z1183,Z4842,Z1183,Z1183⟩,⟨Z1863,Z5526,Z1863,Z1863⟩,⟨(R u56 (R u38 Z2746 38) 56),Z6826,(R u56 (R u38 Z2746 38) 56),(R u56 (R u38 Z2746 38) 56)⟩⟩⟩,⟨⟨⟨Z35,(R u43 Z3018 43),Z6975,Z35⟩,⟨(R u32 (R u16 Z783 16) 32),Z4008,(R Z7703 u94 94),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1327,Z5009,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6066 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z189,(R Z3261 u111 111),Z7160,Z189⟩,⟨Z999,Z4304,Z7837,Z999⟩,⟨Z1489,(R Z5141 u78 78),Z1489,Z1489⟩,⟨(R u109 Z2324 109),Z6482,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z354,Z3519,Z7433,Z354⟩,⟨Z1111,(R Z4761 u78 78),Z1111,Z1111⟩,⟨(R u32 (R u16 Z1639 16) 32),Z5316,(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u49 Z2579 49),Z6730,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3722,(R Z7597 u94 94),(R Z510 u78 78)⟩,⟨Z1199,Z4893,Z1199,Z1199⟩,⟨Z1885,Z5591,Z1885,Z1885⟩,⟨Z2828,(R Z6849 u94 94),Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3075,(R Z7003 u94 94),(R u65 Z67 65)⟩,⟨Z904,Z4080,(R Z7743 u92 92),Z904⟩,⟨Z1368,(R Z5061 u78 78),Z1368,Z1368⟩,⟨(R Z2206 u110 110),Z6154,(R Z2206 u110 110),(R Z2206 u110 110)⟩⟩,⟨⟨(R u65 Z233 65),Z3321,(R Z7228 u92 92),(R u65 Z233 65)⟩,⟨Z1021,Z4466,Z1021,Z1021⟩,⟨(R u32 Z1521 32),Z5197,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z6550 u92 92),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨(R u16 Z370 16),Z3572,(R Z7459 u94 94),(R u16 Z370 16)⟩,⟨(R Z1142 u94 94),Z4785,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1771,Z5397,Z1771,Z1771⟩,⟨(R u56 Z2646 56),Z6780,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z565,Z3800,Z7624,Z565⟩,⟨Z1230,Z4923,Z1230,Z1230⟩,⟨(R u38 Z1960 38),Z5673,(R u38 Z1960 38),(R u38 Z1960 38)⟩,⟨(R u56 Z2847 56),Z6873,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u45 Z3125 45),Z7027,(R u65 Z125 65)⟩,⟨Z934,(R Z4146 u78 78),(R Z7776 u94 94),Z934⟩,⟨(R Z1409 u92 92),(R Z5087 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2234 107),Z6302,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z300,Z3378,(R Z7259 u94 94),Z300⟩,⟨Z1063,Z4612,Z1063,Z1063⟩,⟨(R u32 Z1579 32),Z5228,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2512 113),Z6609,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z402,Z3617,(R Z7503 u94 94),Z402⟩,⟨Z1162,Z4813,Z1162,Z1162⟩,⟨(R u107 Z1827 107),Z5455,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),Z6801,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u45 Z634 45),Z3859,(R Z7650 u92 92),(R u45 Z634 45)⟩,⟨Z1281,Z4949,Z1281,Z1281⟩,⟨Z2029,Z5804,Z2029,Z2029⟩,⟨(R u56 Z2865 56),Z6905,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z2979 126),(R Z6961 u92 92),(R u65 Z22 65)⟩,⟨Z762,(R Z3980 u78 78),Z7679,Z762⟩,⟨Z1315,Z4984,Z1315,Z1315⟩,⟨(R u56 (R u38 Z2065 38) 56),Z6005,(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩⟩,⟨⟨Z175,Z3232,Z7117,Z175⟩,⟨Z986,Z4242,Z7811,Z986⟩,⟨Z1437,(R Z5118 u78 78),Z1437,Z1437⟩,⟨(R u107 Z2277 107),Z6398,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z342,Z3491,Z7418,Z342⟩,⟨Z1099,Z4744,Z1099,Z1099⟩,⟨(R Z1620 u96 96),Z5278,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u113 Z2549 113),Z6713,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z485,Z3682,(R Z7569 u94 94),Z485⟩,⟨Z1187,Z4850,Z1187,Z1187⟩,⟨Z1870,Z5535,Z1870,Z1870⟩,⟨(R (R Z2783 u102 102) u120 120),Z6833,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 Z3037 107),Z6979,(R u1 Z39 1)⟩,⟨(R u32 (R u16 Z791 16) 32),Z4026,Z7724,(R u32 (R u16 Z791 16) 32)⟩,⟨Z1342,Z5026,Z1342,Z1342⟩,⟨Z2170,Z6081,Z2170,Z2170⟩⟩,⟨⟨Z193,(R u56 Z3269 56),Z7189,Z193⟩,⟨Z1003,Z4368,Z1003,Z1003⟩,⟨Z1504,(R Z5158 u78 78),Z1504,Z1504⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6502,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨(R u16 Z358 16),Z3525,Z7443,(R u16 Z358 16)⟩,⟨Z1115,Z4768,Z1115,Z1115⟩,⟨(R u32 Z1647 32),Z5326,(R u32 Z1647 32),(R u32 Z1647 32)⟩,⟨(R u113 Z2604 113),Z6742,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3738,(R Z7601 u94 94),(R u43 Z522 43)⟩,⟨Z1207,(R Z4906 u78 78),Z1207,Z1207⟩,⟨Z1889,Z5601,Z1889,Z1889⟩,⟨Z2832,(R Z6853 u94 94),Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3089,(R Z7007 u94 94),(R u65 Z71 65)⟩,⟨Z908,Z4120,(R Z7754 u92 92),Z908⟩,⟨Z1382,(R Z5067 u78 78),Z1382,Z1382⟩,⟨(R u43 Z2216 43),Z6190,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z247,Z3328,Z7235,Z247⟩,⟨Z1028,Z4502,Z1028,Z1028⟩,⟨(R u32 Z1530 32),Z5205,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u49 Z2493 49),(R Z6566 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z380,Z3581,Z7470,Z380⟩,⟨(R Z1146 u94 94),Z4790,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1780 u102 102),Z5420,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2662,Z6785,Z2662,Z2662⟩⟩,⟨⟨(R u16 Z582 16),Z3826,Z7629,(R u16 Z582 16)⟩,⟨(R (R Z1251 u96 96) u120 120),Z4928,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R u38 Z1965 38),Z5695,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u56 Z2851 56),Z6877,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u126 (R u109 Z3141 109) 126),Z7032,(R u65 Z130 65)⟩,⟨Z958,(R Z4155 u78 78),(R Z7782 u94 94),Z958⟩,⟨Z1416,(R Z5091 u78 78),Z1416,Z1416⟩,⟨(R (R u107 Z2241 107) u111 111),Z6318,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z315,Z3385,Z7283,Z315⟩,⟨Z1068,Z4664,Z1068,Z1068⟩,⟨Z1585,Z5235,Z1585,Z1585⟩,⟨(R u113 Z2516 113),Z6630,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3632,(R (R Z7522 u92 92) u94 94),(R u1 Z414 1)⟩,⟨Z1166,Z4819,Z1166,Z1166⟩,⟨Z1837,Z5474,Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R Z6808 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 Z663 109),Z3863,(R Z7654 u94 94),(R u109 Z663 109)⟩,⟨Z1290,Z4957,Z1290,Z1290⟩,⟨Z2038,Z5842,Z2038,Z2038⟩,⟨(R u49 Z2902 49),Z6913,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2988,Z6965,(R u65 Z26 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z3984,Z7684,(R (R Z773 u80 80) u111 111)⟩,⟨Z1319,Z4993,Z1319,Z1319⟩,⟨(R u112 Z2084 112),Z6014,(R u112 Z2084 112),(R u112 Z2084 112)⟩⟩,⟨⟨Z181,Z3237,(R Z7132 u92 92),Z181⟩,⟨Z991,Z4252,Z7823,Z991⟩,⟨Z1472,(R Z5126 u78 78),Z1472,Z1472⟩,⟨(R u45 Z2306 45),(R Z6454 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z346,Z3498,(R Z7424 u92 92),Z346⟩,⟨Z1103,(R Z4751 u78 78),Z1103,Z1103⟩,⟨(R u32 Z1626 32),Z5292,(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨(R u113 Z2553 113),Z6719,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z499,Z3688,Z7573,Z499⟩,⟨Z1191,Z4858,Z1191,Z1191⟩,⟨Z1876,Z5556,Z1876,Z1876⟩,⟨(R u56 Z2792 56),(R Z6841 u92 92),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u107 Z3045 107),Z6987,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4046,(R (R Z7734 u92 92) u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5041,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2176,Z6090,Z2176,Z2176⟩⟩,⟨⟨(R u1 Z206 1),(R u126 Z3291 126),(R Z7193 u94 94),(R u1 Z206 1)⟩,⟨Z1007,Z4400,Z1007,Z1007⟩,⟨Z1510,(R Z5172 u78 78),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6518,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u16 Z362 16),Z3553,(R Z7450 u92 92),(R u16 Z362 16)⟩,⟨Z1125,Z4772,Z1125,Z1125⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5341,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),Z6751,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3765,Z7606,(R u107 Z547 107)⟩,⟨(R u56 Z1214 56),(R Z4910 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 Z1931 109),Z5624,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2836 u120 120),Z6858,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3101 u92 92),Z7012,(R u1 Z91 1)⟩,⟨Z923,(R Z4128 u78 78),(R Z7760 u92 92),Z923⟩,⟨Z1397,(R Z5074 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2224 43),Z6206,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z276,Z3352,Z7246,Z276⟩,⟨(R Z1037 u92 92),Z4520,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1544 u62 62),Z5213,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u49 Z2502 49),(R Z6581 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z386,Z3593,Z7479,Z386⟩,⟨Z1150,Z4798,Z1150,Z1150⟩,⟨(R u43 Z1789 43),Z5428,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2670,Z6789,Z2670,Z2670⟩⟩,⟨⟨(R Z613 u80 80),Z3830,Z7639,(R Z613 u80 80)⟩,⟨Z1255,Z4936,Z1255,Z1255⟩,⟨Z2017,Z5724,Z2017,Z2017⟩,⟨(R u56 Z2856 56),(R Z6891 u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨Z159,(R u109 Z3150 109),(R Z7073 u94 94),Z159⟩,⟨Z967,(R Z4164 u78 78),(R Z7787 u94 94),Z967⟩,⟨(R u32 Z1420 32),(R Z5099 u78 78),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u43 Z2246 43),Z6338,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z322,Z3415,(R Z7401 u92 92),Z322⟩,⟨Z1076,Z4692,Z1076,Z1076⟩,⟨Z1591,Z5246,Z1591,Z1591⟩,⟨(R u113 Z2521 113),Z6646,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3641,(R Z7532 u94 94),(R u65 Z437 65)⟩,⟨Z1175,Z4826,Z1175,Z1175⟩,⟨Z1849,Z5493,Z1849,Z1849⟩,⟨(R u113 Z2718 113),Z6813,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z677,Z3875,(R Z7658 u94 94),Z677⟩,⟨Z1302,Z4965,Z1302,Z1302⟩,⟨(R Z2046 u111 111),(R Z5915 u92 92),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u113 Z2937 113),(R Z6936 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2968 u62 62),Z6941,(R u1 Z8 1)⟩,⟨Z688,Z3884,Z7667,Z688⟩,⟨Z1308,Z4972,Z1308,Z1308⟩,⟨(R u56 (R u38 Z2052 38) 56),Z5986,(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩⟩,⟨⟨Z164,(R u126 Z3195 126),Z7102,Z164⟩,⟨Z979,(R Z4185 u78 78),(R Z7793 u94 94),Z979⟩,⟨(R u32 Z1425 32),(R Z5106 u78 78),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u107 Z2270 107),(R Z6366 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z331,Z3454,Z7407,Z331⟩,⟨Z1091,Z4735,Z1091,Z1091⟩,⟨Z1613,Z5255,Z1613,Z1613⟩,⟨(R u49 Z2526 49),Z6674,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z459,Z3658,Z7541,Z459⟩,⟨Z1180,Z4837,Z1180,Z1180⟩,⟨Z1858,Z5518,Z1858,Z1858⟩,⟨Z2731,Z6823,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u43 Z3002 43),(R Z6972 u92 92),(R u65 Z31 65)⟩,⟨(R u16 Z779 16),Z3998,(R Z7696 u92 92),(R u16 Z779 16)⟩,⟨Z1324,Z5003,Z1324,Z1324⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6054,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨Z186,Z3255,(R Z7141 u94 94),Z186⟩,⟨Z996,Z4290,Z7834,Z996⟩,⟨Z1481,(R Z5135 u78 78),Z1481,Z1481⟩,⟨(R u45 Z2312 45),Z6473,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z351,Z3506,Z7429,Z351⟩,⟨Z1108,(R Z4756 u78 78),Z1108,Z1108⟩,⟨(R u32 Z1636 32),Z5311,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2558 113),Z6725,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3715,(R Z7592 u92 92),(R Z507 u78 78)⟩,⟨Z1196,Z4886,Z1196,Z1196⟩,⟨Z1882,Z5576,Z1882,Z1882⟩,⟨Z2807,(R Z6846 u92 92),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3072,(R Z6998 u92 92),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4056,(R (R Z7739 u92 92) u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1362,(R Z5058 u78 78),Z1362,Z1362⟩,⟨(R Z2202 u110 110),Z6126,(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨(R u65 Z227 65),Z3318,(R Z7217 u92 92),(R u65 Z227 65)⟩,⟨Z1016,Z4444,Z1016,Z1016⟩,⟨(R Z1517 u94 94),(R Z5191 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R Z6538 u92 92),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R u16 Z367 16),Z3564,(R Z7456 u94 94),(R u16 Z367 16)⟩,⟨Z1134,Z4781,Z1134,Z1134⟩,⟨(R u38 Z1743 38),Z5372,(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u56 Z2633 56),Z6760,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u107 Z557 107),Z3794,Z7619,(R u107 Z557 107)⟩,⟨(R u56 Z1220 56),(R Z4920 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u38 Z1955 38),Z5657,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u56 Z2844 56),Z6870,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u45 Z3117 45),Z7022,(R u65 Z116 65)⟩,⟨Z931,(R Z4140 u78 78),(R Z7771 u94 94),Z931⟩,⟨Z1404,(R Z5081 u78 78),Z1404,Z1404⟩,⟨(R u107 Z2230 107),Z6226,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3372,(R Z7254 u92 92),(R (R Z297 u78 78) u102 102)⟩,⟨Z1042,Z4550,Z1042,Z1042⟩,⟨(R u32 Z1576 32),Z5223,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2509 113),(R Z6594 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z398,Z3614,Z7488,Z398⟩,⟨Z1155,Z4806,Z1155,Z1155⟩,⟨(R u107 Z1815 107),Z5447,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2679 u120 120),(R Z6797 u94 94),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z618,Z3847,(R Z7647 u92 92),Z618⟩,⟨Z1276,Z4943,Z1276,Z1276⟩,⟨Z2025,Z5742,Z2025,Z2025⟩,⟨(R u56 Z2861 56),Z6900,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z2973 126),(R Z6950 u94 94),(R u65 Z19 65)⟩,⟨(R u16 Z732 16),(R Z3977 u78 78),Z7675,(R u16 Z732 16)⟩,⟨Z1312,Z4979,Z1312,Z1312⟩,⟨(R u56 Z2059 56),(R Z5994 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩⟩,⟨⟨Z172,(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7112,Z172⟩,⟨Z983,Z4220,Z7803,Z983⟩,⟨(R u32 Z1431 32),(R Z5114 u78 78),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6386,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨Z336,Z3471,(R Z7414 u94 94),Z336⟩,⟨Z1096,Z4739,Z1096,Z1096⟩,⟨Z1617,Z5262,Z1617,Z1617⟩,⟨(R u49 Z2530 49),Z6685,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z478,Z3675,Z7558,Z478⟩,⟨Z1184,Z4843,Z1184,Z1184⟩,⟨Z1864,Z5529,Z1864,Z1864⟩,⟨(R u56 (R u38 Z2750 38) 56),Z6828,(R u56 (R u38 Z2750 38) 56),(R u56 (R u38 Z2750 38) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 Z3028 107),Z6976,(R u1 Z36 1)⟩,⟨(R u32 (R u16 Z785 16) 32),Z4014,(R Z7704 u94 94),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1330,Z5011,Z1330,Z1330⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6070,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z190,(R Z3262 u111 111),Z7163,Z190⟩,⟨Z1000,Z4358,Z7843,Z1000⟩,⟨Z1490,(R Z5142 u78 78),Z1490,Z1490⟩,⟨(R u109 Z2325 109),Z6486,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u16 Z355 16),Z3521,(R Z7434 u92 92),(R u16 Z355 16)⟩,⟨Z1112,(R Z4762 u78 78),Z1112,Z1112⟩,⟨(R u32 (R u16 Z1641 16) 32),Z5318,(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u49 Z2588 49),Z6736,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3733,(R Z7598 u94 94),(R Z511 u78 78)⟩,⟨Z1200,Z4902,Z1200,Z1200⟩,⟨Z1886,Z5595,Z1886,Z1886⟩,⟨Z2829,(R Z6850 u94 94),Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3077,(R Z7004 u94 94),(R u65 Z68 65)⟩,⟨Z905,Z4088,(R Z7744 u92 92),Z905⟩,⟨Z1369,(R Z5062 u78 78),Z1369,Z1369⟩,⟨(R u43 Z2212 43),Z6174,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3322,(R Z7229 u94 94),(R u65 Z237 65)⟩,⟨Z1022,Z4468,Z1022,Z1022⟩,⟨(R u32 Z1522 32),Z5199,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u49 Z2490 49),(R Z6554 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3575,(R Z7460 u94 94),(R u16 Z371 16)⟩,⟨(R Z1143 u94 94),Z4786,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1772,Z5405,Z1772,Z1772⟩,⟨(R u56 Z2647 56),Z6781,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u16 Z576 16),Z3818,Z7626,(R u16 Z576 16)⟩,⟨Z1233,Z4924,Z1233,Z1233⟩,⟨(R u38 Z1961 38),Z5677,(R u38 Z1961 38),(R u38 Z1961 38)⟩,⟨(R u56 Z2848 56),Z6874,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 (R u109 Z3134 109) 126),Z7028,(R u65 Z126 65)⟩,⟨Z936,(R Z4148 u78 78),(R Z7777 u94 94),Z936⟩,⟨(R Z1410 u92 92),(R Z5088 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2238 107),Z6306,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z308,Z3380,(R Z7261 u94 94),Z308⟩,⟨Z1064,Z4618,Z1064,Z1064⟩,⟨(R u32 Z1580 32),Z5229,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2513 113),Z6610,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3618,Z7504,(R Z404 u80 80)⟩,⟨Z1163,Z4814,Z1163,Z1163⟩,⟨(R u107 Z1828 107),Z5457,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2694 49),Z6802,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 Z657 109),Z3860,(R Z7651 u92 92),(R u109 Z657 109)⟩,⟨Z1284,Z4952,Z1284,Z1284⟩,⟨Z2032,Z5806,Z2032,Z2032⟩,⟨(R u56 Z2866 56),(R Z6908 u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z2983 126),(R Z6962 u94 94),(R u65 Z23 65)⟩,⟨Z764,Z3981,Z7681,Z764⟩,⟨Z1316,Z4988,Z1316,Z1316⟩,⟨(R u56 Z2068 56),Z6006,(R u56 Z2068 56),(R u56 Z2068 56)⟩⟩,⟨⟨Z176,Z3234,(R (R Z7128 u92 92) u94 94),Z176⟩,⟨Z988,Z4244,Z7812,Z988⟩,⟨Z1466,(R Z5120 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2278 107),(R Z6410 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z343,Z3493,Z7419,Z343⟩,⟨Z1100,Z4745,Z1100,Z1100⟩,⟨(R Z1621 u96 96),Z5279,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2550 113),Z6714,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z488,Z3683,Z7570,Z488⟩,⟨Z1188,Z4852,Z1188,Z1188⟩,⟨Z1873,Z5539,Z1873,Z1873⟩,⟨Z2787,Z6838,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u107 Z3041 107),Z6980,(R u1 Z40 1)⟩,⟨(R u32 (R u16 Z794 16) 32),Z4028,Z7727,(R u32 (R u16 Z794 16) 32)⟩,⟨Z1343,Z5028,Z1343,Z1343⟩,⟨Z2172,Z6082,Z2172,Z2172⟩⟩,⟨⟨Z194,(R u32 Z3271 32),Z7190,Z194⟩,⟨Z1004,Z4378,Z1004,Z1004⟩,⟨Z1506,(R Z5159 u78 78),Z1506,Z1506⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6506,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩⟩,⟨⟨Z359,Z3533,(R (R Z7444 u92 92) u94 94),Z359⟩,⟨Z1121,Z4769,Z1121,Z1121⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5331,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2605 113),Z6743,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3739,(R Z7602 u94 94),(R u43 Z531 43)⟩,⟨(R u56 Z1208 56),(R Z4907 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1890,Z5605,Z1890,Z1890⟩,⟨Z2833,(R Z6854 u94 94),Z2833,Z2833⟩⟩⟩,⟨⟨⟨Z87,Z3095,(R Z7008 u94 94),Z87⟩,⟨Z920,(R Z4122 u78 78),(R Z7755 u92 92),Z920⟩,⟨Z1383,(R Z5070 u78 78),Z1383,Z1383⟩,⟨(R u43 Z2217 43),(R Z6194 u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨(R u38 Z263 38),Z3333,Z7236,(R u38 Z263 38)⟩,⟨Z1031,Z4504,Z1031,Z1031⟩,⟨(R u32 Z1531 32),Z5207,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u49 Z2495 49),(R Z6570 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z382,Z3582,Z7474,Z382⟩,⟨(R Z1147 u94 94),Z4792,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1781,Z5422,Z1781,Z1781⟩,⟨Z2663,Z6786,Z2663,Z2663⟩⟩,⟨⟨Z589,Z3827,(R Z7633 u92 92),Z589⟩,⟨(R (R Z1252 u96 96) u120 120),Z4930,(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨(R u38 Z1967 38),Z5697,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u56 Z2852 56),Z6886,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨Z139,(R u109 Z3143 109),Z7033,Z139⟩,⟨Z959,(R Z4156 u78 78),(R Z7783 u94 94),Z959⟩,⟨Z1417,(R Z5093 u78 78),Z1417,Z1417⟩,⟨Z2242,Z6326,Z2242,Z2242⟩⟩,⟨⟨Z318,Z3388,Z7284,Z318⟩,⟨Z1070,Z4670,Z1070,Z1070⟩,⟨Z1587,Z5238,Z1587,Z1587⟩,⟨(R u113 Z2517 113),Z6634,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3633,(R Z7526 u92 92),(R u1 Z420 1)⟩,⟨Z1167,Z4820,Z1167,Z1167⟩,⟨Z1840,Z5478,Z1840,Z1840⟩,⟨(R u113 Z2712 113),(R Z6809 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 Z664 109),Z3864,(R Z7655 u94 94),(R u109 Z664 109)⟩,⟨Z1292,Z4959,Z1292,Z1292⟩,⟨Z2041,Z5851,Z2041,Z2041⟩,⟨(R u49 Z2911 49),Z6932,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 Z2989 126),Z6966,(R u65 Z27 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z3986,(R (R Z7688 u92 92) u94 94),(R (R Z774 u80 80) u111 111)⟩,⟨Z1320,Z4995,Z1320,Z1320⟩,⟨(R u112 Z2093 112),Z6018,(R u112 Z2093 112),(R u112 Z2093 112)⟩⟩,⟨⟨Z182,Z3239,(R Z7134 u92 92),Z182⟩,⟨Z992,Z4270,Z7824,Z992⟩,⟨Z1474,(R Z5127 u78 78),Z1474,Z1474⟩,⟨(R u45 Z2307 45),(R Z6458 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z347,Z3500,(R Z7425 u94 94),Z347⟩,⟨Z1104,(R Z4752 u78 78),Z1104,Z1104⟩,⟨(R u32 Z1627 32),Z5295,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2554 113),(R Z6721 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z500,Z3707,Z7574,Z500⟩,⟨Z1192,Z4870,Z1192,Z1192⟩,⟨Z1877,Z5558,Z1877,Z1877⟩,⟨(R u56 Z2793 56),(R Z6842 u92 92),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3047,(R (R Z6992 u92 92) u94 94),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4048,(R (R Z7735 u92 92) u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5044,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2177,Z6094,Z2177,Z2177⟩⟩,⟨⟨(R u1 Z213 1),(R u126 (R u112 Z3293 112) 126),Z7195,(R u1 Z213 1)⟩,⟨Z1008,Z4410,Z1008,Z1008⟩,⟨(R Z1513 u94 94),(R Z5175 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6522,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z363,Z3555,(R Z7451 u92 92),Z363⟩,⟨Z1127,Z4773,Z1127,Z1127⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5349,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6754 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3767,Z7607,(R u107 Z548 107)⟩,⟨(R u56 (R u32 Z1216 32) 56),(R Z4912 u78 78),(R u56 (R u32 Z1216 32) 56),(R u56 (R u32 Z1216 32) 56)⟩,⟨(R u109 Z1936 109),Z5635,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2837 u120 120),Z6863,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3102 u92 92),Z7013,(R u1 Z99 1)⟩,⟨Z924,(R Z4130 u78 78),(R Z7762 u92 92),Z924⟩,⟨Z1398,(R Z5075 u78 78),Z1398,Z1398⟩,⟨(R u43 Z2225 43),Z6210,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z285,Z3353,Z7247,Z285⟩,⟨Z1038,Z4526,Z1038,Z1038⟩,⟨Z1572,Z5215,Z1572,Z1572⟩,⟨(R u49 Z2505 49),(R Z6582 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z389,Z3598,Z7480,Z389⟩,⟨Z1151,Z4799,Z1151,Z1151⟩,⟨(R u43 Z1792 43),Z5430,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2674,Z6790,Z2674,Z2674⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3831,Z7640,(R (R Z614 u80 80) u92 92)⟩,⟨Z1257,Z4937,Z1257,Z1257⟩,⟨Z2018,Z5732,Z2018,Z2018⟩,⟨(R u56 Z2857 56),(R Z6892 u94 94),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩⟩,⟨⟨⟨Z160,(R u109 Z3151 109),Z7078,Z160⟩,⟨Z968,(R Z4166 u78 78),(R Z7788 u94 94),Z968⟩,⟨Z1421,(R Z5101 u78 78),Z1421,Z1421⟩,⟨(R u43 Z2250 43),Z6346,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z323,Z3417,(R Z7402 u94 94),Z323⟩,⟨Z1082,Z4726,Z1082,Z1082⟩,⟨Z1609,Z5247,Z1609,Z1609⟩,⟨Z2522,Z6654,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3652,(R Z7533 u94 94),(R u65 Z440 65)⟩,⟨Z1176,Z4827,Z1176,Z1176⟩,⟨Z1850,Z5496,Z1850,Z1850⟩,⟨(R u113 Z2719 113),Z6814,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z682 16),Z3880,(R Z7659 u94 94),(R u16 Z682 16)⟩,⟨Z1304,Z4966,Z1304,Z1304⟩,⟨(R Z2047 u111 111),Z5954,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2942,(R Z6937 u94 94),Z2942,Z2942⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37888 ok37888)
