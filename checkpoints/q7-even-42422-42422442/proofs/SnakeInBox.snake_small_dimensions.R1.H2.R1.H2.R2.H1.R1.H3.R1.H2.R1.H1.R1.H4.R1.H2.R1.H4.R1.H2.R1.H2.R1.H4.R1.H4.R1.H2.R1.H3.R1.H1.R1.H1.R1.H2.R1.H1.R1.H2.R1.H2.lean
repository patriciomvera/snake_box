import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s19556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 127005875314855) (lf 738678309214519308) (lf 127005875314855) (lf 127005875314855)) (lf 8560226109437932765320) (lf 15772246187)) (node (node (lf 92919001391241) (lf 123154966773776) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686315) (lf 792724804620124198) (lf 11879686315) (lf 11879686315)) (lf 62127843418129) (lf 1675407238955417700)) (node (node (lf 79724190736521) (lf 116559507521576) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 8707718976887310499876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510288969) (lf 3195139)) (node (node (lf 6789122479188201341064) (lf 138551887888456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 140200686117023) (lf 133056612319460) (lf 3277107))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061861) (lf 8707628891700623392780) (lf 31339370061861) (lf 31339370061861)) (lf 44535388872717) (lf 9298240007368016167084)) (node (node (lf 11476770955) (lf 9297996766251510611992) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446957) (lf 1044928582776586282) (lf 62126769446957) (lf 62126769446957)) (lf 114912724066449) (lf 16577781943)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 9003074061943710777406) (lf 35737953558553) (lf 35737953558553)) (lf 104576584825608356753915930) (lf 3162383)) (node (node (lf 12550627467) (lf 1004417075240370184) (lf 12550627467) (lf 12550627467)) (lf 12953526449) (lf 16443547845) (lf 3473729))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 738678309751390228) (lf 128104447402121) (lf 128104447402121)) (lf 8707854109071898132676) (lf 1144046262788341966)) (node (node (lf 81000834017446539126980612) (lf 9298239960631389061144) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080969475564830864) (lf 1044932980823097394) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 64327135043605) (lf 1711436586065756252)) (node (node (lf 117108257235091) (lf 1736788) (lf 117108257235091) (lf 117108257235091)) (lf 34638576115755) (lf 8389369933) (lf 3408153)) (node (node (lf 8191210140627843072142) (lf 134155385176180) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 954875284611965060) (lf 1908841) (lf 3457357))) (node (node (node (lf 22541666230281) (lf 116557896908816) (lf 22541666230281) (lf 22541666230281)) (node (lf 1342130966965346314) (lf 8707655917696434176020) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 8781650092566125297862) (lf 16175177961)) (node (node (lf 87420906365063) (lf 113260301500446) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443138213) (lf 1071984265401319528) (lf 16443138213) (lf 16443138213)) (lf 581655) (lf 9408965512754617893054)) (node (node (lf 10268893319) (lf 138550679928886) (lf 10268893319) (lf 10268893319)) (lf 2072769) (lf 1826975) (lf 3260709)) (node (node (lf 24741763391493) (lf 1062937482117349384) (lf 24741763391493) (lf 24741763391493)) (lf 57729796874249) (lf 1080992019110232232) (lf 3359067)))) (node (node (node (node (lf 1161938600137375748) (lf 3309929) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1035927981128999046) (lf 801728703997820940) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 5302231115) (lf 68727060930637)) (node (node (lf 6198790635083801870468) (lf 9372080975723843518480) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686309) (lf 882796797167697958) (lf 11879686309) (lf 11879686309)) (lf 62128917192721) (lf 16980549875)) (node (node (lf 97317584773263) (lf 138550008840236) (lf 97317584773263) (lf 97317584773263)) (node (lf 135802102669479) (lf 8781532975879558823974) (lf 135802102669479) (lf 135802102669479)) (lf 14564368585) (lf 3318163)) (node (node (lf 7969822190145161576584) (lf 138552156323916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 140200551833759) (lf 7047258181) (lf 3178809))) (node (node (node (lf 4630814725) (lf 3277173) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 8707718963693170966540) (lf 57727112224777) (lf 57727112224777)) (lf 100344827885064449117683724) (lf 1957999)) (node (node (lf 13624270987) (lf 8855355973274968883224) (lf 13624270987) (lf 13624270987)) (node (lf 62125695639569) (lf 801737501433020464) (lf 62125695639569) (lf 62125695639569)) (lf 123709085524113) (lf 8523833451)) (node (node (lf 10403094675) (lf 123157785346106) (lf 10403094675) (lf 10403094675)) (lf 1405154423445192728) (lf 1810587) (lf 3326223)) (node (node (lf 156136825372692) (lf 116009483894820) (lf 156136825372692) (lf 156136825372692)) (lf 12953526449) (lf 7449944167) (lf 3178821))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160357) (lf 801728704534691860) (lf 128105521160357) (lf 128105521160357)) (lf 8707854107422429315212) (lf 62129856946257)) (node (node (lf 774698310208405636) (lf 92369580261406) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1378133375436873746) (lf 882806692772347960) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 134704470204565) (lf 16980599021)) (node (node (lf 14295408773) (lf 2080894) (lf 14295408773) (lf 14295408773)) (lf 11585104749883086422042) (lf 15101305037) (lf 3440925)) (node (node (lf 123705863954585) (lf 7674485120582419595272) (lf 123705863954585) (lf 123705863954585)) (lf 1630279) (lf 13282160193960349040680) (lf 3457359))) (node (node (node (lf 79790579942186610048679940) (lf 6863008529720864587792) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578930204810) (lf 765702107344224292) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 44535523156041) (lf 16175177905)) (node (node (lf 927828394254614662) (lf 9298239963929923944478) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 2007225) (lf 6789149506826970382372) (lf 2007225) (lf 2007225)) (lf 2023641) (lf 17114734785)) (node (node (lf 10671546503) (lf 113262180548666) (lf 10671546503) (lf 10671546503)) (lf 35738356244535) (lf 1585320401457348696) (lf 3211559)) (node (node (lf 11611218085) (lf 7674611221371986198536) (lf 11611218085) (lf 11611218085)) (lf 128106595147973) (lf 7315742795) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 1044923083876270092) (lf 31338833174565) (lf 31338833174565)) (lf 13758980235) (lf 110016824881924623630630988)) (node (node (lf 7379454317793767399556) (lf 7379454317788934766616) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611185293) (lf 1071947981517602854) (lf 11611185293) (lf 11611185293)) (lf 123709085573325) (lf 2023543)) (node (node (lf 97317584773261) (lf 9371783753541599313964) (lf 97317584773261) (lf 97317584773261)) (node (lf 7010591510958326464662) (lf 8560118009296671146032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14564270233) (lf 3211529)) (node (node (lf 221203) (lf 138552290541646) (lf 221203) (lf 221203)) (lf 35738356228145) (lf 7852564549) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824421) (lf 738678309348737038) (lf 97318121824421) (lf 97318121824421)) (lf 112713566560397) (lf 13503521126143666995278)) (node (node (lf 1140957195) (lf 113259898847256) (lf 1140957195) (lf 1140957195)) (node (lf 132503030833297) (lf 936845490254381104) (lf 132503030833297) (lf 132503030833297)) (lf 8265082710607389065360) (lf 16980599019)) (node (node (lf 1220629) (lf 112163608428616) (lf 1220629) (lf 1220629)) (lf 12416639129) (lf 9224371956932425629850) (lf 3490065)) (node (node (lf 1302559) (lf 122606956314666) (lf 1302559) (lf 1302559)) (lf 11953940565910847266820) (lf 16040927463) (lf 3293509))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289417) (lf 1044923084413141012) (lf 128104984289417) (lf 128104984289417)) (lf 100949364644900102929465414) (lf 62129722695729)) (node (node (lf 918828891648401540) (lf 102265185058846) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550856883) (lf 1044939577892864062) (lf 12550856883) (lf 12550856883)) (lf 9002984002601856041108) (lf 16980484317)) (node (node (lf 2080579607) (lf 9298059833138968330294) (lf 2080579607) (lf 2080579607)) (lf 16845856947) (lf 16980353229) (lf 3359007)) (node (node (lf 123705863905425) (lf 747685508200841224) (lf 123705863905425) (lf 123705863905425)) (lf 13490512007) (lf 13282160193960214593576) (lf 3424597))) (node (node (node (lf 79791760605869320014209030) (lf 9371783738148436525072) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926672416811) (lf 855774099891798052) (lf 59926672416811) (lf 59926672416811)) (lf 62127843434569) (lf 16174948529)) (node (node (lf 26939175854089) (lf 94569274638376) (lf 26939175854089) (lf 26939175854089)) (node (lf 2007205) (lf 7010528450110397169700) (lf 2007205) (lf 2007205)) (lf 1728663) (lf 16175079617)) (node (node (lf 31337759285257) (lf 9298239979323086733370) (lf 31337759285257) (lf 31337759285257)) (lf 69823350956087) (lf 15101206689) (lf 3195179)) (node (node (lf 15369347237) (lf 7674701293364533772296) (lf 15369347237) (lf 15369347237)) (lf 128107668906181) (lf 7181262891) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 6272631652368769122316) (lf 57727649128487) (lf 57727649128487)) (lf 59928551710789) (lf 132507057823949)) (node (node (lf 5033271307) (lf 1245208) (lf 5033271307) (lf 5033271307)) (node (lf 1450033) (lf 828755800662409258) (lf 1450033) (lf 1450033)) (lf 132505178595529) (lf 17114783987)) (node (node (lf 7674638247921714299016) (lf 113261241024556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9076653869361651826838) (lf 8707800052675719594040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 680011) (lf 3178765)) (node (node (lf 10671579283) (lf 139654083887216) (lf 10671579283) (lf 10671579283)) (lf 1441187619047669808) (lf 16443580645) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222823) (lf 801728704132038670) (lf 101716705222823) (lf 101716705222823)) (lf 130306155323533) (lf 140203773452495)) (node (node (lf 5167521805) (lf 116558433779736) (lf 5167521805) (lf 5167521805)) (node (lf 864788446778294416) (lf 1098975076840013872) (lf 864788446778294416) (lf 864788446778294416)) (lf 1728659) (lf 2072701)) (node (node (lf 5704458261) (lf 116561923440716) (lf 5704458261) (lf 5704458261)) (lf 12953526425) (lf 794717) (lf 3277077)) (node (node (lf 86441664369572064459407374) (lf 122607493185586) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 112713432342661) (lf 16040911047) (lf 3424585))) (node (node (node (lf 13356032135) (lf 92368640737296) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034123400) (lf 6493992585651732906004) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 131405666967695) (lf 16175194345)) (node (node (lf 9961376916589078724614) (lf 102265185058846) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1515699) (lf 1062957274937262148) (lf 1515699) (lf 1515699)) (lf 729111) (lf 14093884496544365527102)) (node (node (lf 2080563207) (lf 9298086854736732602422) (lf 2080563207) (lf 2080563207)) (lf 1581243) (lf 778271) (lf 3490079)) (node (node (lf 1008911880453079192) (lf 828750301493657608) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1646665) (lf 1080992019110461640) (lf 3359063))) (node (node (node (lf 110511187370119) (lf 9298077826646756917264) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 1062939682751217700) (lf 26941055082509) (lf 26941055082509)) (lf 53331750395977) (lf 9224480056519836713138)) (node (node (lf 10035244958226898321416) (lf 139649252048936) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 34638441930803) (lf 8560081973902582349860) (lf 34638441930803) (lf 34638441930803)) (lf 9076798002143725928598) (lf 139654084690112)) (node (node (lf 10330573028832560988168) (lf 112163071557696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 69823216705567) (lf 1594336947366314084) (lf 3211569)) (node (node (lf 1324114369164148775) (lf 8781587002582412951560) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 128107132035209) (lf 16846282987) (lf 3539297))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 90117) (lf 90117)) (node (lf 100066833784966) (lf 747685508469276684) (lf 100066833784966) (lf 100066833784966)) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 110511187435657) (lf 131951059927056) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292621) (lf 801732003874881574) (lf 97318390292621) (lf 97318390292621)) (lf 62128917192777) (lf 1675403390463279188)) (node (node (lf 88520417992845) (lf 131952670539816) (lf 88520417992845) (lf 88520417992845)) (node (lf 101717107957927) (lf 6789194543922755797030) (lf 101717107957927) (lf 101717107957927)) (lf 6510288921) (lf 3219847)) (node (node (lf 7969714099905612644488) (lf 139651399532616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911309471) (lf 1876069) (lf 3309875))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128485) (lf 8707655913298387664908) (lf 57727649128485) (lf 57727649128485)) (lf 59928551661581) (lf 9298240007368015970476)) (node (node (lf 13624254603) (lf 9371783742546483036184) (lf 13624254603) (lf 13624254603)) (node (lf 62125695672337) (lf 1062942981286101034) (lf 62125695672337) (lf 62125695672337)) (lf 132506252353741) (lf 8523849851)) (node (node (lf 3422724115) (lf 131953610063926) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 8707908145663846449220) (lf 35737953443865) (lf 35737953443865)) (lf 1827037) (lf 3211535)) (node (node (lf 837756402512576650) (lf 116009215361044) (lf 837756402512576650) (lf 837756402512576650)) (lf 1581241) (lf 16443547813) (lf 3506497))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222821) (lf 747685509006147604) (lf 101716705222821) (lf 101716705222821)) (lf 8117504253868195217548) (lf 1144045712696983758)) (node (node (lf 112709673787531) (lf 138548666662936) (lf 112709673787531) (lf 112709673787531)) (node (lf 8855301943827363070096) (lf 1062947379332612146) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 102762974726248130400632900) (lf 1711436586065690716)) (node (node (lf 10268876933) (lf 1835104) (lf 10268876933) (lf 10268876933)) (lf 32439015923739) (lf 761933) (lf 3424537)) (node (node (lf 8191210140077751713934) (lf 720652915320127496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1026932878649892996) (lf 62129454227529) (lf 3490125))) (node (node (node (lf 40133852274697) (lf 1179664) (lf 40133852274697) (lf 40133852274697)) (node (lf 102266125508746) (lf 7674674278363839266836) (lf 102266125508746) (lf 102266125508746)) (lf 8191291231262545068174) (lf 132507057856721)) (node (node (lf 113809185431687) (lf 116558836432926) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443138197) (lf 1099005863165591656) (lf 16443138197) (lf 16443138197)) (lf 974871) (lf 17114833137)) (node (node (lf 12282175639) (lf 139650191573046) (lf 12282175639) (lf 12282175639)) (lf 2072749) (lf 1843297) (lf 3309861)) (node (node (lf 10773348923201055662084) (lf 1098966279136378888) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 99135164195684672269221896) (lf 1080992018976014504) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 126456052375686) (lf 828750301762093068) (lf 126456052375686) (lf 126456052375686)) (lf 12175328513094859710474) (lf 68727060930605)) (node (node (lf 7379382255801213173892) (lf 7600770210677578252312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 936839992696242214) (lf 97318390243469) (lf 97318390243469)) (lf 101553901350691461298487368) (lf 16443662549)) (node (node (lf 114910844559503) (lf 6863008545114027376684) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015642841255) (lf 7010555475006696325162) (lf 105015642841255) (lf 105015642841255)) (lf 14564368537) (lf 3326211)) (node (node (lf 7969822190145161560200) (lf 139651667968076) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 864796144299327646) (lf 7852630117) (lf 3211577))) (node (node (node (lf 9463472261) (lf 3309941) (lf 9463472261) (lf 9463472261)) (node (lf 57728186064937) (lf 8707745985290935238668) (lf 57728186064937) (lf 57728186064937)) (lf 100344827939109294114947084) (lf 69826572574799)) (node (node (lf 11476885643) (lf 112160387203096) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446929) (lf 828759099197292592) (lf 62126769446929) (lf 62126769446929)) (lf 132505178546321) (lf 8523833403)) (node (node (lf 12013707411) (lf 131953878499386) (lf 12013707411) (lf 12013707411)) (lf 1405158271937216536) (lf 1728667) (lf 3375377)) (node (node (lf 156136825372684) (lf 90170691674148) (lf 156136825372684) (lf 156136825372684)) (lf 1613893) (lf 7047274535) (lf 3195205))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 828750302298963988) (lf 128104447385737) (lf 128104447385737)) (lf 8707854109071898083468) (lf 62129856946225)) (node (node (lf 7527046280383705464964) (lf 92369580261406) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1378164162030911539) (lf 936849888300892216) (lf 1378164162030911539) (lf 1378164162030911539)) (lf 9003002018649834406084) (lf 2072821)) (node (node (lf 954846693886673028) (lf 139654889193596) (lf 954846693886673028) (lf 954846693886673028)) (lf 12819325107) (lf 16980386013) (lf 3473693)) (node (node (lf 106113677910161) (lf 720657313366704136) (lf 106113677910161) (lf 106113677910161)) (lf 5302198343) (lf 108807456308923179341512744) (lf 3244369))) (node (node (node (lf 79791760533807327459983364) (lf 100065222246416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 792723705108496420) (lf 1417261) (lf 1417261)) (lf 62127843434573) (lf 16175145169)) (node (node (lf 1187857) (lf 138549069316126) (lf 1187857) (lf 1187857)) (node (lf 16443187365) (lf 8560036937906308562980) (lf 16443187365) (lf 16443187365)) (lf 1777815) (lf 17114603713)) (node (node (lf 12282224791) (lf 116560715481146) (lf 12282224791) (lf 12282224791)) (lf 35738356244511) (lf 1585320401457348688) (lf 3260711)) (node (node (lf 11342749829) (lf 7674638242969750470664) (lf 11342749829) (lf 11342749829)) (lf 128107132035271) (lf 7315742763) (lf 3539291)))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1062937482385784844) (lf 22542605918217) (lf 22542605918217)) (lf 13893197963) (lf 110016382146554406048989228)) (node (node (lf 1138699) (lf 92369177608216) (lf 1138699) (lf 1138699)) (node (lf 15906218149) (lf 1098969579281874982) (lf 15906218149) (lf 15906218149)) (lf 132505178595533) (lf 8523800691)) (node (node (lf 114910844559501) (lf 109962706092076) (lf 114910844559501) (lf 114910844559501)) (node (lf 9076653869361651925158) (lf 8707691961886615994416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761931) (lf 3227913)) (node (node (lf 221195) (lf 123159530176596) (lf 221195) (lf 221195)) (lf 1441187619047669808) (lf 7852564517) (lf 3391803))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335525) (lf 747685508603494414) (lf 101716168335525) (lf 101716168335525)) (lf 130306155323589) (lf 132507192058063)) (node (node (lf 3020005387) (lf 9298086838244058185752) (lf 3020005387) (lf 3020005387)) (node (lf 106114751733905) (lf 1044931881311469616) (lf 106114751733905) (lf 106114751733905)) (lf 696403) (lf 17114816699)) (node (node (lf 1677893651) (lf 113263120072776) (lf 1677893651) (lf 1677893651)) (lf 106115288719513) (lf 6510321749) (lf 3522833)) (node (node (lf 10551960965571011592206) (lf 116010289201200) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 11953940565911115702276) (lf 16577798375) (lf 3342661))) (node (node (node (lf 11208351879) (lf 86871082516496) (lf 11208351879) (lf 11208351879)) (node (lf 6789194545579406164104) (lf 1062937482922655764) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 100948774286038799349235726) (lf 62129722499121)) (node (node (lf 1171471) (lf 105563719991326) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 1071961175657136190) (lf 12282388627) (lf 12282388627)) (lf 9003002017000365523092) (lf 2089087)) (node (node (lf 1677910023) (lf 112162400469046) (lf 1677910023) (lf 1677910023)) (lf 12550758555) (lf 794719) (lf 3408159)) (node (node (lf 123708011454617) (lf 765699906710355976) (lf 123708011454617) (lf 123708011454617)) (lf 15503843527) (lf 132506789388457) (lf 3473749))) (node (node (node (lf 79791760605869320014209028) (lf 105562780467216) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 24741897609229) (lf 882795697656070180) (lf 24741897609229) (lf 24741897609229)) (lf 44535523123217) (lf 8892402629997261095088)) (node (node (lf 44531361898505) (lf 102265856147496) (lf 44531361898505) (lf 44531361898505)) (node (lf 2007189) (lf 8707628904894762926116) (lf 2007189) (lf 2007189)) (lf 2023623) (lf 139654890127584)) (node (node (lf 10330428896601853558792) (lf 9372026955618059157562) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 69823350956063) (lf 8302034753247350751392) (lf 3244331)) (node (node (lf 1026915284316102788) (lf 7674728314962298044424) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 119310502109321) (lf 16040960235) (lf 3440993)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 6493992581253686394892) (lf 31338833174537) (lf 31338833174537)) (lf 42336231399437) (lf 132507057627309)) (node (node (lf 2885804043) (lf 139648178307096) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605737) (lf 855777398426681386) (lf 35737416605737) (lf 35737416605737)) (lf 123709085573265) (lf 16577880247)) (node (node (lf 7674638256168252850316) (lf 131952938975276) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9076653868811560468630) (lf 8707746012778725933118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1007691) (lf 3244301)) (node (node (lf 10671579275) (lf 9372081028500401651824) (lf 10671579275) (lf 10671579275)) (lf 175926222979120) (lf 15638241477) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824393) (lf 1098966279539032078) (lf 97318121824393) (lf 97318121824393)) (lf 130306960629957) (lf 9372026984762366017742)) (node (node (lf 42334217707533) (lf 9298113859841822457880) (lf 42334217707533) (lf 42334217707533)) (node (lf 1080969475564863656) (lf 828760198708920370) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1744981) (lf 68727732084845)) (node (node (lf 5704425477) (lf 1671244) (lf 5704425477) (lf 5704425477)) (lf 12416524441) (lf 6241820749) (lf 3293461)) (node (node (lf 8191075032088930599054) (lf 129756533358700) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 117111478853765) (lf 16040911015) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 94567664025616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118009301034107016) (lf 6789140490831622602772) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 113813078204559) (lf 132507192074417)) (node (node (lf 9961593089371192508422) (lf 105563719991326) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466533) (lf 1098986071956291652) (lf 1466533) (lf 1466533)) (lf 974931) (lf 14093884494345342271550)) (node (node (lf 3691241495) (lf 116560447045686) (lf 3691241495) (lf 3691241495)) (lf 1532077) (lf 1843423) (lf 3522847)) (node (node (lf 1008911880453079184) (lf 882793497022201864) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 57729796874309) (lf 1080992019110461608) (lf 3408215))) (node (node (node (lf 84122371432581) (lf 9371864802941729341456) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416805) (lf 1071946882005975076) (lf 59926672416805) (lf 59926672416805)) (lf 62127843418185) (lf 2007157)) (node (node (lf 10035389090457605750796) (lf 100066832859176) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339772796967) (lf 8707655926492527198244) (lf 31339772796967) (lf 31339772796967)) (lf 6510288981) (lf 138554573062336)) (node (node (lf 10330573028832560971784) (lf 8855392024062220468288) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 69823216672799) (lf 1892581) (lf 3162419)) (node (node (lf 1324114368224616454) (lf 9002947931467330224136) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 128107668906121) (lf 16040943819) (lf 3162467))))) (node (node (node (node (node (lf 155653) (lf 3228009) (lf 155653) (lf 155653)) (node (lf 126456052383911) (lf 765699906978791436) (lf 126456052383911) (lf 126456052383911)) (lf 8560262142083443753096) (lf 68727060930667)) (node (node (lf 110512261177481) (lf 138548129792016) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611234469) (lf 828753601639153702) (lf 11611234469) (lf 11611234469)) (lf 53331750363153) (lf 13724936101522781798484)) (node (node (lf 97316511015053) (lf 138549740404776) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015777091751) (lf 8560081975002093977638) (lf 105015777091751) (lf 105015777091751)) (lf 5973286937) (lf 3227907)) (node (node (lf 7969822190145161576596) (lf 116561923440716) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 140200551866551) (lf 7315726437) (lf 3326259))) (node (node (node (lf 2483200005) (lf 3178869) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 8707664920497642422284) (lf 31338833158153) (lf 31338833158153)) (lf 100344827939109294114947140) (lf 9298226494919463764140)) (node (node (lf 10403045515) (lf 105563317338136) (lf 10403045515) (lf 10403045515)) (node (lf 35737416572945) (lf 1071950180540858410) (lf 35737416572945) (lf 35737416572945)) (lf 123709085556881) (lf 8389615723)) (node (node (lf 3422773267) (lf 1490998) (lf 3422773267) (lf 3422773267)) (lf 11511056563710617518104) (lf 1810635) (lf 3244303)) (node (node (lf 156132396138508) (lf 122606285127700) (lf 156132396138508) (lf 156132396138508)) (lf 1581233) (lf 15369543845) (lf 3522881))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (node (lf 97318121808009) (lf 765699907515662356) (lf 97318121808009) (lf 97318121808009)) (lf 8707800064226900869260) (lf 1974385)) (node (node (lf 95117487743109) (lf 139648178307096) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 1071954578587369522) (lf 1466419) (lf 1466419)) (lf 102762089264516544363790356) (lf 1711436585663037532)) (node (node (lf 117108257235077) (lf 1966192) (lf 117108257235077) (lf 117108257235077)) (lf 11585104751532957909018) (lf 1024093) (lf 3375389)) (node (node (lf 88521357598865) (lf 7674476113383164837896) (lf 88521357598865) (lf 88521357598865)) (lf 1026937276696404100) (lf 62129453998121) (lf 3359055))) (node (node (node (lf 40134926016521) (lf 138548129792016) (lf 40134926016521) (lf 40134926016521)) (node (lf 128655344107691) (lf 8707691946493453205524) (lf 128655344107691) (lf 128655344107691)) (lf 8781650092566125297806) (lf 132507057856689)) (node (node (lf 113810124972175) (lf 123155906297886) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515685) (lf 1099008062188847212) (lf 1515685) (lf 1515685)) (lf 103367511432038938879508502) (lf 17114833121)) (node (node (lf 10671546515) (lf 109963645616186) (lf 10671546515) (lf 10671546515)) (lf 138551351525548) (lf 12986944728738600517712) (lf 3326245)) (node (node (lf 1315106069458231300) (lf 7674584199774221926408) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 99135754527527676485877768) (lf 1925227) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 882793497290637324) (lf 1384489) (lf 1384489)) (lf 13893214411) (lf 62129722466349)) (node (node (lf 7379454313395251101828) (lf 86871619387416) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686285) (lf 1044926383753330726) (lf 11879686285) (lf 11879686285)) (lf 101553901283135817486237712) (lf 16980549845)) (node (node (lf 97316510998665) (lf 100067101294636) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015642841239) (lf 8707655929791062081578) (lf 105015642841239) (lf 105015642841239)) (lf 15101272265) (lf 3350935)) (node (node (lf 1269787) (lf 9372081008709192351820) (lf 1269787) (lf 1269787)) (lf 1144019871287689398) (lf 7315693637) (lf 3227961))) (node (node (node (lf 10000343173) (lf 3342709) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 9003074034455920082956) (lf 57727649128457) (lf 57727649128457)) (lf 100344827939109294114897932) (lf 110621361578709332567834702)) (node (node (lf 13624500363) (lf 9298077831044803428376) (lf 13624500363) (lf 13624500363)) (node (lf 11216124826914660876304) (lf 855780696961564720) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 132506252353681) (lf 17114833147)) (node (node (lf 12013756563) (lf 1523770) (lf 12013756563) (lf 12013756563)) (lf 12953526455) (lf 1663131) (lf 3408145)) (node (node (lf 1279072873453092876) (lf 122606553661476) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 46734412161093) (lf 7449927719) (lf 3227973))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222793) (lf 882793497827508244) (lf 101716705222793) (lf 101716705222793)) (lf 1695823) (lf 62129856913457)) (node (node (lf 918828891648401546) (lf 94568603549726) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1378164161762451474) (lf 1044936279357980728) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 8117540287063797563540) (lf 2072813)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (lf 16845889723) (lf 14832804045) (lf 3490077)) (node (node (lf 123705863954577) (lf 7674512142180183867400) (lf 123705863954577) (lf 123705863954577)) (lf 13893181639) (lf 13282128667113555558440) (lf 3375445))) (node (node (node (lf 79791760605864921497911300) (lf 9371765723749927010320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 801730904363253796) (lf 26941055131685) (lf 26941055131685)) (lf 44535523155985) (lf 16175145137)) (node (node (lf 9346855575561) (lf 139648580960286) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443187349) (lf 8781397866791225835556) (lf 16443187349) (lf 16443187349)) (lf 1728711) (lf 16980517089)) (node (node (lf 12282159239) (lf 123157785346106) (lf 12282159239) (lf 12282159239)) (lf 69823350956091) (lf 15101272273) (lf 3326247)) (node (node (lf 15369314469) (lf 7674647250169005228040) (lf 15369314469) (lf 15369314469)) (lf 128106595147913) (lf 7449960523) (lf 3318163)))) (node (node (node (node (lf 80273610948740) (lf 3342701) (lf 80273610948740) (lf 80273610948740)) (node (lf 57727112241189) (lf 1071944681640542220) (lf 57727112241189) (lf 57727112241189)) (lf 1053955576194228362) (lf 139104396091627)) (node (node (lf 1006739467) (lf 94568200896536) (lf 1006739467) (lf 1006739467)) (node (lf 15906218125) (lf 792727003643379754) (lf 15906218125) (lf 15906218125)) (lf 114912858316945) (lf 8523800679)) (node (node (lf 114910844559497) (lf 112161729380396) (lf 114910844559497) (lf 114910844559497)) (node (lf 9076653869361651925142) (lf 8707718983484380266544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1007709) (lf 3293449)) (node (node (lf 483355) (lf 138553498501216) (lf 483355) (lf 483355)) (lf 175926223028280) (lf 6778560549) (lf 3506491))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 765699907113009166) (lf 92919941079177) (lf 92919941079177)) (lf 114912724033677) (lf 140203907735759)) (node (node (lf 1140957189) (lf 9371873814539030609944) (lf 1140957189) (lf 1140957189)) (node (lf 132503030800529) (lf 1062946279820984368) (lf 132503030800529) (lf 132503030800529)) (lf 1745107) (lf 16846315707)) (node (node (lf 5704425491) (lf 131954818023496) (lf 5704425491) (lf 5704425491)) (lf 101717107875993) (lf 6510321741) (lf 3178773)) (node (node (lf 10551960982613777399830) (lf 122607358967856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 117111747322053) (lf 15638257863) (lf 3375433))) (node (node (node (lf 13355835527) (lf 9297870661063897497616) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034123428) (lf 1071944682177413140) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 100949364644900102929465358) (lf 62129454063665)) (node (node (lf 43432789811215) (lf 1294366) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308953267) (lf 936856485370658884) (lf 16308953267) (lf 16308953267)) (lf 729159) (lf 14093884496544902529118)) (node (node (lf 3691192343) (lf 9298077847537477845046) (lf 3691192343) (lf 3691192343)) (lf 16845856939) (lf 778319) (lf 3440927)) (node (node (lf 123708011454609) (lf 792721504474628104) (lf 123708011454609) (lf 123708011454609)) (lf 13893165191) (lf 128108474212521) (lf 3490133))) (node (node (node (lf 84122371432583) (lf 109960827043856) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964965) (lf 936838893184614436) (lf 59926403964965) (lf 59926403964965)) (lf 53331750412305) (lf 8255348851)) (node (node (lf 26939175837705) (lf 105564391079976) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098979476094877844) (lf 6789194542823244169252) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 1630359) (lf 139654890127552)) (node (node (lf 10330573011789929414664) (lf 138550948364346) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 34638576148511) (lf 843877) (lf 3260715)) (node (node (lf 56628540137479) (lf 8560226073697495678984) (lf 56628540137479) (lf 56628540137479)) (lf 128106595131529) (lf 15906726091) (lf 3490145)))) (node (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 8707601870102859120652) (lf 57728185999399) (lf 57728185999399)) (lf 59928551710733) (lf 139104127590605)) (node (node (lf 9597722763) (lf 100065759117336) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672361) (lf 882798996190953514) (lf 62125695672361) (lf 62125695672361)) (lf 123709085556937) (lf 17114783975)) (node (node (lf 7674638256168252850312) (lf 139649520484396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1515577) (lf 8707800055974254477374) (lf 1515577) (lf 1515577)) (lf 614427) (lf 3293453)) (node (node (lf 12550660251) (lf 139654889193596) (lf 12550660251) (lf 12550660251)) (lf 12953575601) (lf 15638241445) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289447) (lf 6125057700878335901710) (lf 128104984289447) (lf 128104984289447)) (lf 121509793800333) (lf 1080995317913796814)) (node (node (lf 3020005381) (lf 123155503644696) (lf 3020005381) (lf 3020005381)) (node (lf 1080961228892078224) (lf 882803394237464626) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 48933972254741) (lf 14020088513050675347548)) (node (node (lf 10182981044251920580612) (lf 131955220676686) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 864792845495894168) (lf 8389369941) (lf 3326229)) (node (node (lf 8191210140627843104918) (lf 130852622024787) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125908377247941) (lf 16577781927) (lf 3375437))) (node (node (node (lf 1122313) (lf 9297933711458680799248) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 7674638249566820237332) (lf 1400875) (lf 1400875)) (lf 131405532717199) (lf 16175194321)) (node (node (lf 87420906365067) (lf 109961766567966) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466517) (lf 1098992669026058320) (lf 1466517) (lf 1466517)) (lf 679959) (lf 115457101795695841518534718)) (node (node (lf 10268893331) (lf 9298113876334496874550) (lf 10268893331) (lf 10268893331)) (lf 2072763) (lf 1827023) (lf 3178789)) (node (node (lf 1008911880453030032) (lf 936836692550746120) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 44535120437257) (lf 8855486620552901755048) (lf 3473751))) (node (node (node (lf 92918464454789) (lf 8265069165716397735952) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416781) (lf 1098968479770247204) (lf 59926672416781) (lf 59926672416781)) (lf 44535388905489) (lf 68727329415253)) (node (node (lf 10035389090457605750792) (lf 102265856147496) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638441930791) (lf 8560118002699601379364) (lf 34638441930791) (lf 34638441930791)) (lf 5973385289) (lf 3162371)) (node (node (lf 84122774184073) (lf 131954281152576) (lf 84122774184073) (lf 84122774184073)) (lf 106115691372703) (lf 1925349) (lf 3195187)) (node (node (lf 10847144912192706764806) (lf 720654015100207116) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 8560262142083443769540) (lf 16040943787) (lf 3195235))))) (node (node (node (node (node (lf 155655) (lf 3260777) (lf 155655) (lf 155655)) (node (lf 126455112851590) (lf 792721504743063564) (lf 126455112851590) (lf 126455112851590)) (lf 1663051) (lf 68726792478765)) (node (node (lf 110512261243017) (lf 139647641436176) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119232770189) (lf 855775199403425830) (lf 95119232770189) (lf 95119232770189)) (lf 62127843385361) (lf 1675407238955302996)) (node (node (lf 97316511015049) (lf 1409068) (lf 97316511015049) (lf 97316511015049)) (node (lf 101717107859607) (lf 8560118003799113007142) (lf 101717107859607) (lf 101717107859607)) (lf 15101272277) (lf 3285391)) (node (node (lf 7969822186296669536392) (lf 131955086458956) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 140200551866527) (lf 7852597349) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3195253) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999397) (lf 8707691942095406694412) (lf 57728185999397) (lf 57728185999397)) (lf 100344237589254090412032012) (lf 9298240007367613317292)) (node (node (lf 11476787339) (lf 109961363914776) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446953) (lf 1098971778305130538) (lf 62126769446953) (lf 62126769446953)) (lf 132506252353737) (lf 8389615675)) (node (node (lf 10134659219) (lf 105565599039546) (lf 10134659219) (lf 10134659219)) (lf 1405158271937331240) (lf 2056413) (lf 3293455)) (node (node (lf 1279072873453092876) (lf 90170691575844) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 1581217) (lf 1892455) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289445) (lf 792721505279934484) (lf 128104984289445) (lf 128104984289445)) (lf 8707854109071898132620) (lf 62129856946281)) (node (node (lf 112709673787525) (lf 9372080980121890029592) (lf 112709673787525) (lf 112709673787525)) (node (lf 63225878470707) (lf 855785095008075832) (lf 63225878470707) (lf 63225878470707)) (lf 102762974726248130400632852) (lf 2072827)) (node (node (lf 14295441557) (lf 2064508) (lf 14295441557) (lf 14295441557)) (lf 11585104751532957843482) (lf 15101305045) (lf 3391773)) (node (node (lf 106113677910169) (lf 720654014831771656) (lf 106113677910169) (lf 106113677910169)) (lf 1026937276964839556) (lf 13282160193960349040712) (lf 3408207))) (node (node (node (lf 40134926082057) (lf 139647641436176) (lf 40134926082057) (lf 40134926082057)) (node (lf 128654404575370) (lf 747687708834709540) (lf 128654404575370) (lf 128654404575370)) (lf 1712209) (lf 16175177937)) (node (node (lf 927820697673220230) (lf 131951999451166) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1515669) (lf 6494001601647080685604) (lf 1515669) (lf 1515669)) (lf 1777863) (lf 17114734817)) (node (node (lf 12282159251) (lf 112162668904506) (lf 12282159251) (lf 12282159251)) (lf 1564735) (lf 12986944728738600517712) (lf 3162407)) (node (node (lf 1315106069726666756) (lf 7674593206973476683784) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 99135754527527676485861384) (lf 7449976939) (lf 3473755)))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 936836692819181580) (lf 26940786663461) (lf 26940786663461)) (lf 15772262603) (lf 68726792233005)) (node (node (lf 7379454317793767399558) (lf 9297870665461944008728) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15906250925) (lf 1062940782262845478) (lf 15906250925) (lf 15906250925)) (lf 114912858317001) (lf 16443547861)) (node (node (lf 114908697043081) (lf 102266124582956) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802505322663) (lf 8707718980185845383210) (lf 135802505322663) (lf 135802505322663)) (lf 15101272217) (lf 3178761)) (node (node (lf 253979) (lf 131955220676686) (lf 253979) (lf 253979)) (lf 1581121) (lf 7315693605) (lf 3277113))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999369) (lf 720657313769357326) (lf 57728185999369) (lf 57728185999369)) (lf 130305886871749) (lf 13503584177088541573222)) (node (node (lf 1155085) (lf 9371864807339775852568) (lf 1155085) (lf 1155085)) (node (lf 97318390276241) (lf 882802294725836848) (lf 97318390276241) (lf 97318390276241)) (lf 8855446076609906966728) (lf 16980599027)) (node (node (lf 7748434236364146507923) (lf 1572928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639145) (lf 2056347) (lf 3457297)) (node (node (lf 156136825323532) (lf 116009886548010) (lf 156136825323532) (lf 156136825323532)) (lf 11953940561512800755716) (lf 6912794663) (lf 3260741))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 128105521225897) (lf 936836693356052500) (lf 128105521225897) (lf 128105521225897)) (lf 61028331806735) (lf 62129722695761)) (node (node (lf 918828891447050372) (lf 100066161770526) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1378164162030886930) (lf 1062950677867495480) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 9003002018649834406036) (lf 2072797)) (node (node (lf 1677910035) (lf 109963377180726) (lf 1677910035) (lf 1677910035)) (lf 12550824107) (lf 16980353237) (lf 3522845)) (node (node (lf 106113677861009) (lf 738678308946083848) (lf 106113677861009) (lf 106113677861009)) (lf 15503794375) (lf 13282160193960348811304) (lf 3391829))) (node (node (node (lf 79791760605869319544422404) (lf 102264245534736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131661) (lf 828752502127525924) (lf 26941055131661) (lf 26941055131661)) (lf 53331750412361) (lf 132506789224625)) (node (node (lf 26939175854093) (lf 94569274638376) (lf 26939175854093) (lf 26939175854093)) (node (lf 1351829) (lf 6494019616045590200356) (lf 1351829) (lf 1351829)) (lf 2023635) (lf 16980385985)) (node (node (lf 1253401) (lf 131953878499386) (lf 1253401) (lf 1253401)) (lf 35738356211743) (lf 15101272225) (lf 3162411)) (node (node (lf 11611185285) (lf 7674674271766769500168) (lf 11611185285) (lf 11611185285)) (lf 114912455598217) (lf 7449960491) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 31339370061863) (lf 1098966279404814348) (lf 31339370061863) (lf 31339370061863)) (lf 1679437) (lf 130307900154029)) (node (node (lf 2885787659) (lf 109961363914776) (lf 2885787659) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 801734202898137130) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 123709085573321) (lf 8523800631)) (node (node (lf 6493974569610265067656) (lf 9371864818334892130348) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9076626847213796245654) (lf 8707718987882426777656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 761883) (lf 3326217)) (node (node (lf 3959676955) (lf 138554572243056) (lf 3959676955) (lf 3959676955)) (lf 175926223028272) (lf 15906709733) (lf 3522875))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402149) (lf 792721504877281294) (lf 128104447402149) (lf 128104447402149)) (lf 121510062301325) (lf 140203773485263)) (node (node (lf 3020038157) (lf 8855392002071987912728) (lf 3020038157) (lf 3020038157)) (node (lf 132504104607889) (lf 1071953479075741744) (lf 132504104607889) (lf 132504104607889)) (lf 1990867) (lf 16846250171)) (node (node (lf 1677893637) (lf 1638472) (lf 1677893637) (lf 1677893637)) (lf 12953526441) (lf 8389402717) (lf 3195157)) (node (node (lf 10551960982613777399822) (lf 116010423418930) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 125907840344261) (lf 15638257831) (lf 3408201))) (node (node (node (lf 11208417415) (lf 9371657637358869921808) (lf 11208417415) (lf 11208417415)) (node (lf 8560081976655523119240) (lf 1098966279941685268) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 100949364644900102929432590) (lf 13577312605488510795824)) (node (node (lf 43432789794823) (lf 100066161770526) (lf 43432789794823) (lf 43432789794823)) (node (lf 12550824083) (lf 1044942876427747396) (lf 12550824083) (lf 12550824083)) (lf 974937) (lf 14093884496544902398014)) (node (node (lf 2080563219) (lf 113261912113206) (lf 2080563219) (lf 2080563219)) (lf 9224227823600260169882) (lf 1040479) (lf 3473695)) (node (node (lf 864779649745617040) (lf 801728703729385480) (lf 864779649745617040) (lf 864779649745617040)) (lf 1035941177416278150) (lf 132506789159081) (lf 3539285))) (node (node (node (lf 92918464454791) (lf 112159850332176) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 1044925284241702948) (lf 59926403964941) (lf 59926403964941)) (lf 62127843434513) (lf 7852679219)) (node (node (lf 44533509398541) (lf 1376296) (lf 44533509398541) (lf 44533509398541)) (node (lf 1499191) (lf 7010555471708161441828) (lf 1499191) (lf 1499191)) (lf 2023575) (lf 139654889996480)) (node (node (lf 10330573028832560988180) (lf 139650460008506) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 69823216705591) (lf 942183) (lf 3309867)) (node (node (lf 1324087979945549830) (lf 8707800026287440527368) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 128107668971721) (lf 15906726059) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 6494019602851450667020) (lf 57727112241161) (lf 57727112241161)) (lf 59928820162629) (lf 130307497500845)) (node (node (lf 10403029131) (lf 102264782405656) (lf 10403029131) (lf 10403029131)) (node (lf 35737416605713) (lf 936842191719497770) (lf 35737416605713) (lf 35737416605713)) (lf 132505178579145) (lf 17114783927)) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737953558569) (lf 8707908142365311565886) (lf 35737953558569) (lf 35737953558569)) (lf 1007643) (lf 3326221)) (node (node (lf 12550627475) (lf 950373879711924232) (lf 12550627475) (lf 12550627475)) (lf 1581247) (lf 15906676901) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128105521160359) (lf 8781397854696597929998) (lf 128105521160359) (lf 128105521160359)) (lf 130305886822541) (lf 1144046262788374734)) (node (node (lf 5167751181) (lf 131951596797976) (lf 5167751181) (lf 5167751181)) (node (lf 1080969475564863632) (lf 936846589766008882) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 64327672045589) (lf 1711436586065756268)) (node (node (lf 10268876947) (lf 1687630) (lf 10268876947) (lf 10268876947)) (lf 1531963) (lf 761941) (lf 3375385)) (node (node (lf 8191210140627843104910) (lf 134154579869812) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 117111747289221) (lf 15503777959) (lf 3391821))) (node (node (node (lf 22541666164743) (lf 9371720687753653223440) (lf 22541666164743) (lf 22541666164743)) (node (lf 1342130966025822218) (lf 8560081965106489327636) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 131405532684431) (lf 16175194289)) (node (node (lf 113809185431691) (lf 112160789856286) (lf 113809185431691) (lf 113809185431691)) (node (lf 2007219) (lf 1062977066146562152) (lf 2007219) (lf 2007219)) (lf 974919) (lf 17114718399)) (node (node (lf 10671562903) (lf 123157516910646) (lf 10671562903) (lf 10671562903)) (lf 1581229) (lf 2089183) (lf 3227941)) (node (node (lf 1351717) (lf 1044923083607834632) (lf 1351717) (lf 1351717)) (lf 57729259970569) (lf 1049465172316979368) (lf 3490135))) (node (node (node (lf 92919001325701) (lf 113259361976336) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403915789) (lf 765703206855852070) (lf 59926403915789) (lf 59926403915789)) (lf 53331750395921) (lf 68727329300565)) (node (node (lf 10035389090457605734408) (lf 109962437656616) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93696104730989123407855638) (lf 8707691955289546227748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5973385241) (lf 3187075)) (node (node (lf 101715094446217) (lf 131954818023496) (lf 101715094446217) (lf 101715094446217)) (lf 140200686117047) (lf 1925351) (lf 3227955)) (node (node (lf 100616656707719) (lf 720657313635139596) (lf 100616656707719) (lf 100616656707719)) (lf 7969930299079227113608) (lf 16846250155) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p19556 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13041d846c98a1213e2330c5970bb51936181820483df0164104418b83de07a40c546278e1a20b20c5c18b120d17fe41788048bef17cc31041a18342067c00a443f8bd6097a1aac6fd00110d4e17d82ca864f1c0400442658cee048c167418b864e27ac135818b0afa167c4fb827d04e227145b389e8831709ac19389eb05de273413280170042009c4e289f306a627dc138818b13d10d4e21f85f68317267c4d080a10316033a132c26b05de273419389eb04ca27dc13e8271138a27a401a80a1019e0b6c4f682f113f602844cf89a106aa13041a94355882e27dc2c580a1133e2684142826906a727cc0c5c43d0862062c2ff853106a6098a132c26b05de273413289c5006a0bc416d89fb13da0d542fb8417087e27cc2c8828504d117de17789cd006a0bc44fd8355133e268406785f70da21b2459245f785e227ec16d89ed0cee0b940f7820d064e27ac31386250be627e433089f504b2161c341864d0877209c41a880286ab12ec26089f3087e0f1a134c59109820eca132c2ef139a2ddc33d826b064e27ac13789e90bee2cd44cf89a1026209a416d89ed069e27cc21d826506a910ee1e3862516e2153c217c509099d0d5621d842f0a6109962fb835504c90d3e2c884c1050a20a2134c32713d609bc4f4826b001a00f41a7826913e627b419f8591098219dc09182cf0ef61bfc3d48829817e0eca0f7c32713d607bc1358b5f13e623c40f9800d002e00d401c89c5139a09bc13e89e913ee0d3c2fb826905e227b41ae89fb0c4a1644260882891e307bc1358b5f13e60c9c4f585830b3e168c4fb89fb04fa09c44e289e9006a028417782db139a27b406784c1004e20a620b828507651dbe419877a8dbf1b7c1c647198e1220aa383c77f105e1dca225c05909f10aa63d78293903620a20f7c32713d60b944f781ef006a0a440f9859d13ea08ac47841ef85b627b417789cd05e227ec4e2802103de2d7c4f9859109820a141d984170526108c4fb859f0bee07cc312800d06ba09a2149c9c503de2d7c4f982f113f6164417789cd09820b6c4f6867713d2112c2cf81f300162de404b82ef139a0b6c4f6812305e227ec33b82e513de1dbc3bd825f059a17bc17d89f913ce16ec10342858cee07c63d7870710521a0a0f7c2ef139a008416d89ed05e227ec33b8327050a0a4c0f781f106be27a44fb85eb012e162c12f876f0dfe1c6440688250552105c21189f3078e23d625d8682855327dc4f5861301820aac15488f496f7014c1034b6f8c2620345b0c6ff16c11df63be825e902b1c3440a476790661d9a3ffc80d0c25112e4f989c5089627da2dcc5790e1a1ffa22fc05508be16e41eb4b6b82da0c621a7c035138a003419389eb04fa27dc1a78b6a93e31b3431249c9900217223bec7690ee320d43b8432785de2734144832704622d7c4f989c913e21df40f9800b040e080c2db82f7061627d44f6858902460bc44fd84c116c719dc5bd82cc93930c9c5c18b7e8efb0bbc4e685a313f60a24193823116be16742008b6f0b0615ec5b189e913e6009c10282070082014c4e4809b16fa1df44f8830b13da048c33b80090d062e0437e4b7d85ee0bbc4e685a313f60a24193823116be16742008b6f0b062dfc4f8830b16f92d8e1188b8503e615ec2be8b62970b002c00682070afe099a5c1c23105120cfc3be89e904ca098c2be800d03e51df61a0877c970320cc4124b7f85ca27bc5bf82f90ef92dfe1778289064e08c45af89f305e20b6c4e689fb098216445bec9ed0cee0b245bdc77b16f31bfc41286828593048c16447818e0e1e02193c32716ef0bc44fd4b758ef620cc3c44b738e061c625b8c03d0b4a0f0a5b7c4bb098227cc01e8b6d8b4a0f125b5c5f704d10c9e19389e68e7704f4384c7090e750c9e193877d85b627b2381c8330edd0c9e17789cd05120b944f781230cee0bec166877b0dfe20941938b5f13e616442608682864f0a2417289ef05f619dc17789cd02460b343be87030ed21dec37f88010f12083412389f50b0e16ac20283270b92012c4ee838f0c8a272408482be96d320d43be4b65843a0bec5b24b678142099a5b2c405000e0b325b1c207001e099a225c423122a1116225852508891c763f6871c8f5b20bc3d64b618ede097a5afc03d0b4a07ca3afc82f0ebd18062c7802503cd02b630080ad04d117f62fe82668c9b08dc17889f513f619342c385a90b912d762a385070ae50a5614a86238c4615f43134b5b809607ea5acc8470ea12d5e296844296ab011c2d581fa96a723c42e289128bc7178c46e4b518ab6143425485728bc7232c2e288e68bc3178c2bd85e0969f19c41604b4d8ab612d428384f887e3156c248840d08c50fa61f883e909f11ade2fe863c8c7717e431d46b58d6e1ad42c045fb83360052202c5ab03f9100620284e7080117e62fd85f90a612d2e2888186969314440c44b478fe2174641d87ce8b9f17442ba85ce968b1f44418874896871d1c5a0c83b0fe12cfe20484268c830f342ad849708c518fe320857f0c7d2cf636b8b3b8eb21fdc4264b39832a0d1259bc6010a61062e59a826906aa14c20c0c18b09d6060259ac353015609a2599c5a90bde18c2598c1650332070a597c2ab090202e407d4b2b8ab2063c5954b2d833a06f2595c36f164d2ca62a984fb0a6615a2593c15b03692c9604f80a30a61) (ReplayFast.packedGroup 6 0x20d441347ab906a1eaa39bc8350e6d1f7641a880e8f83208c3e0472f90461cba3edc83b0fb51efe41d87be8f33211c3ee4791908e1e42205c79908151fae3cc881c8fd31e6440547b38f321eca393c7ed0e4d1c563f687148f1f206c3c7473990361ce22bcc8330af10d5641983548fcf20cc40b472190661c822bcc7fb0af11f963fe85788a431fac29047e38fce14823f0c7e50a411f7e3f485208fbb1f8429047db8fc61482272c7dd09c91eee3ef84e48e171f6c272440b8f76102a004c70b00111c1638280088907154c2414bcb82b606d62ac81b493cb140c2b3c5530acd132e284854d09951b6e2ab86da939b156c5e546b78a22305233cc561139909a60138268897316ec35b44b7896e19e2097c4b9025d15ce2ad857289a712d426944cd896a1332268c4b509a1118e2ae846288cb157423244618aba1182370c55f0dc1062e0c589e4838315840e041bb8ac206ea0dec561037906fe2b081be985314346144be987062fa2598c5611661070e2b081c2986b182456743cf879e13e2619c409084930c62068446985f00ac04445238712148a5d2c561174930b61c1816b062930ae30184449853156c2a4849d0ae5309e2a28bb69677063c59d4c2590821f0e3fb87c2971f154c5c740dd81ba308e07080149843057c2b245698aa615a260fc1c9030930760e48b9097c70cc40a38be2983715640a881b4906314fc09c8bb68d631ac435785808f7320c43dc44c5896604e45db8b4509890e4e1c98bf902f11d0e3a188310f3e0e5260cc7f9176e1d3e3d3874e982f14fc09c8173176a2eda60ac15f038a020c0c14845908e155c42286d698271c1c166477f905e1dfa1bbc6ab0aae0ddc34b86d6982306541bc8ba7974e136426b8b3c899f142c2674c0f818e0052606c4b30989302e05c81aa970704e45c14c098e8e1e72603c79b072d30160e88b5097eb0e145fa44cf8d1a133a601c4110a61300609881a8964f15641bd8b2697870f345e14bff8a22020c08f811d013a033c01b803307fe13d40c14bfd8e8e1cb23eac7f70fa91cce3d387328f8b211c3e2417b805603220b9c17b09b205ca5fdc51f0a2a06a25fccbc70f3d132e25a84ca88db02e423680fa938b12d44e24bf7879611cc1f24821904620825fac2d117dd10be25a854f0d1a10ba5eac4ff17a9133e25a854f099d2fce0af8561038a06ec0c4818501ba04fc03a47f58fea1fdc3d1839a97e304e40d449f98ab227e25f7c33113e92fb625a84ce97d72e1c3ce4b3d8aae2cf25c6c55717192fa62b0816b033a070a5f3c4f509e60c525e7c40d0a610c4e2a985370d462f3a188c31109ee0c4a5f2c74d0fee210259ecb3d03692f8e0b18be18a1606125c8c561172127de4fb83969753142c5df45238a52148c5d44b99870a2e625efc083169101d603d807500292f7628881848f2720ec3c94787908e1e1a3ecc8470fb2139234cc6990d3a16023d2c7a70f492f6e42587c990461f225ecc06313b12f5e031817897ab04e40bb4b3b8ab20dec59d4bd38172284a5e8c33903012f3e36b8b9d0ad12cb61b483948acb15841c38b2c899f051c26744838a02120c2b245dd8b6e17725c9c6a317252df6031817493d3063c3518379035227a45be4bab93d221121bec56106fa2eac4e6819900292cee3518b3b164d2f3628084850acd2ece423884517292e3e29c8b8e8ea31e6c3d188470fee1d443fa8bb30369201625a88048eb71e9c3ad4bcb8a9212942b94bc98a72140c5c781770fe62f1e418874296772cec5c949f993f206d241cc83b10721b0a5e2c6a317170dc45c58b9493ef27dc4224bc38c6a11825d6cbad0ea12e7e00980ce8eb31d645cf83969783157c35983870dc12efe25a854d099d2ef625a84ce89970ed42654bbb896a132a5dcc7f70fe92ede0ca81a8976b1d1c3a049ed831e05444f681b4812305443e7408f811e002c0484bb389b215a25d8c06307c52de609c84b316f12ebe35386c0974f155c5d34bad908e1fba5bec55716f92eae2b0837d175305ac0de4ba78ad21fbc4238b7d8ea221145be4b7f8a8a2dfa5d2c19b01ba06ea5c1c4ff09662e0a5d1cb2917430e543fa8b9f8fee1e8a5cec7ef1737211c4224b9985a20c525cbc0ed034d2e562ab869706e21b5a5c9c5570d2e0dec36b4b91870605ac5964b7f86e62dfa5c7c5030ad12e3636b8b8b908a211c3cd839493e71a5c1b889f297132d043604b87907620e23e7c55906d6065c0da43e787ce1f3c41d87b68fa320c43e849f38aae1a8c4f986d7170b20e441d88489707131c0bb8b818f9e20ec3a04b7f8aae1a8c4f9883910761d4c4248b7d836a138c36b4b79898e2dde3e888310e9206a25a0cb4110712d9e0b1818496bb19ec3604b35968606a23a3c83b0e8d27ee1b78b2b13f30e543a889f7908e1e6a4fac1630d3e0c524f9c6a30d8127be0c78b2b13db06a44f5c75113d3211c3a249e78ab62d724e6c19b0379078e01481e2938b15341da84cc8c83104c32045bf814217f22dec5bf0b7a13e20f7c5bf03dd016627c85bf00b1268601980ce87d3166c1f485de81a3041406440cd819a0034068499f8cda0aea478c02503c920b633285970b6e08f42ed430d82be0c341c548298b6e08f45bd48058a8e133a02cc059040d1ec621183b28ef71fb43d8470d8ece1d72380c0a104c51bfe1e880148dfb)) (q (ReplayFast.packedGroup 6 0x261629d8984981715044c94b7f8a86302a1f3c4fd07cd16860c78b7e899316842644d058d462e52617c23b185d32d60af8cb4850f02841434d03814e098a626c16b18991fee2af87fa8f63008c3d84ced8a0e33b2680c2c50692097416d829683a70ccc0b181d2974f1a8c1b98ba699ff1d640db46c9896a1b2267ecb590ab21a9c3e7819709ba1e6220ac531015210525ccc69f173133ee0ce81ba99f307140af818919ef2e9403a4bbb8a0e151c5dd4cf5848a07ca679c3790dae33be27181b4990b1a7c67745338a6632c46424cf1848e339a677c16309f1104e0b5831881bf037c2098462979312045e44ced8a8e1332264c4c907891ff627f87fc8d8b0a8c5d646bf8d7e14543624bad8c16195a5cecb8f173a0dda485c56b175a06da438c37b06f2242a436c87106ea21b2675c10d057130be0868c2e99d319b41614ce78b3a339601a81f299c716dc1024ce18cee0b3a182c5b7060a081266fc5990bbd336e2ce824b005e07ca120c24119b50ab613782ac99bb197c15f4cdb8b6e01441044cd986e6234266bc0510b6e081a66ac04300d92de60b7806891f31a5c5bc470d8e1a23e2669c32f062933462c986770d0130462a286a7182133360238ccc85970d0417c82ca83fb011c0fe48f980963332479c8f311f20de44644ccf86620622666c5ad03f5185e30b8580990b13ec6424ccb83f633262e58cc78fd21db25bdc5bb16f50ab604b82ac8ee30fbc5b842ad8bde0ab43b8825e998b01b43d987168c67143c0e889cc83a7143c0e9818487a718cc1e984608c33153420684930c320ef42204cc38a0211bc2b340a58252029400a4cc180a61a72426c62b105e1a5c4264cbf8a1601ec0a28182997b14e45d0856886a719dc1a94287850e00d40674cbb8a9e15441e34b5396a6246a65cc00b0022052a65bc7330ff132d60e381bc996702dc4374cb1968606aa657c27514a506be2a180bf035906960d28517035d32b622a85130acd12662eb849899570e0406e4ca98072134a653c039007a133234ec20b0d3a16ec3704c4f8ea602e42a18c4e994b0a8c50344ab8956175c20149c58a122712651c033006e133206ec16501ba17ee0b281c1037e05a42fd407d80fa01dc00a4ca1813a039a64fc2a315692f2e0ce81be8bab17545e54c9d87aa038c2314af184f62bc2189c697062505960cc8165037918e631c83ae98f7143463d4c3982d230e2417c47b08120f2c4174b838a7e05545c14c9b8c061b0a64cc18f1835264e30486a70d851f7e3ef884087ef183c36143eb87ee0fac27c45b58b6a16cc27c43e788f60f9a45cc8b90a06264a0bbc15502ed26161d68c0c8ef314f42a089848ee31dc43bc4c97832a15140d549fd93fa271c07a8a3689330f3424c840298d714e46354c958c260b144068b6106911e563a68794901f04e44074c938b6e082a5cbcb5513d32e1c3a947d7801a022a3e6c151031e13fc09c853f13d2131c3e687d716b21d3c5cb81b299231e643a247d389fa1f4a647c7b300112cd609c853f031e2cd45c74c8d96862e3a645c375101530be0288c2e991302bc643c3ab0885321629985668bab2eb459443fd96b231621dbc5d5076e0ff262ac0d518aa1152641c0d5036518e63d987648c6f18e431b8580964f063c5934c538c561a8c5cd8c530db2034c1b381c09903063c0da43d787ae13e25bcc15b16f131fe353879898fb180c1d5844898f7175c25384028f2f1e5c4214c79977215a263bc161011931d604e80c898e71acc3704c7182c60622637c3cd08c12f363a38b87179931b628d842a98d7063c0d44c6988121e62633c3551019319627b81848fff15e43ff4c638bd21e62630c0810301317e27384f5030d102e205800898bb16941e34c5b82be062262cc375032e2f2a62bc62b08ae11542708c558a3a06ca629cb9b0f8a1a8c31586d509be115a628c05104a9313e3a381a6989b0e240de484d8f92212c36d43e7875a14ec1f38c0c8f77155c0aa86970f76213436a4bdb88a22f6c36a49e993d2131a625c7b907c531262708178988f1a7c1c486e0988b10ac3e0874a96f3065c5bc469b8d461b52213c5430e8e1efc0d3851d084d12de34d82d5096d310e28d86d4988306740e144158bf2117420a4c3f8822110a61ec09d019d206e0b6881a8c83037c3204b4782a2063c0d944c3968e130a61dc5390ad2063c3f78b5903651f4e1d68c0d084a1f043e94c3982ca005261bc6a30dad30560dd819d07192f365fd86c09793182432b483d907a1b021e1c5a107852f0e206846096f31aac1ba8b3c96d714245de4b558a8a2eba4f6c33f06c927a65c08174908f07fc5b5483b8812114241ac2d10621209e41380c090671034231482f8c561142413c7050e35208e01680310999207609884d09037059c00a437d82d60df240bc54513d1203e2a98bc8901715644f647fd8a7e2de23a8c5530ea11fee24c8bc28fef154c5e641e38b2a078a3d8c58d0f611e9e10f8b54836f15640db44538aaa114a263c4b3098d130e25984c28ad7154c2b546d78aae1b5a0dcc559037106ce2ac81b28db3155c36c46d58aae1b5236ec5570db9115e2aa845688a3155422844558aaa11523cbc7a70f2d1f7e3fb87de8f771fdc3dd47318fee1cc23a6c7f70e991c1641787048e2720bc389478d905e1e323f2c8350fc90c9e41a83268fdb) (ReplayFast.packedGroup 6 0x13465041418936118a01fc0830a2215341da89c5094200fc1ff81410dfe030c61f4c77830a31dc0c042918522339a38cc123098219dc09e87190d0932b609e8cad07650126024806e8023004400980e69b3304a40d1490b831e242a5e8c1cf01062f426cbc1cd16a135a623f80bb1a3b310c65bccb701f52d765ae88049a27365c6cc41fd8ece1dbc0fe8577059933065a18c26814b06240c2804d005a02925f6c50b028a344a584c0c7023d06e60cb815b06ea06e257ec5850b560f8432785ca89c316243d383af0f561da21f2c4d909c20f9234ec69d198205a40e14af58a162fb2576c7ef0ff21e443d28345072a0b1468e48458d460dcc0c78759072e138c4224a3f8a7a360a38dc5450e8e2e1c613871b175d28f63a28837184e2d5438dc1311ad1008e172858d0846008c38d85e70c262044409875f0e3a030404a81e714791c6e2c68423004628fc38d871f0ebe20540f386130bce2bb251fcb09147e008c21180950181086657a8afd04322ba26ccca6b14de08ac53b4d979b2e088c1108acc9b2f2acc1138aaa8b7b29f452084c114e50f5e2de83d686031a5c1804c438a6a11fc2b54c158392057c60a8d928a4b1a7c370445588ae115426f8c42855b2e3c3fc87a50fe21d1c3f78b9b0f2214e428186ab06da065436c8347197a0e5c0d583230559118e0728d07039a1494294846309ea06ea6cac33317bd364e0af81c90381364600c85850846363e1ef83ae9b1b0e945554d8b86e227dc6824cf986de056c5f9c18f0eb106665f9819919f13626028823b040d361e29c85689b0b05b418a4d838272202a625c19706d606da30cc7c516b2186226ac75718961f2426a84569b031fc46bfcb871afb14dc6374d07839a341a4c2c4fd130934460808d1080f3144403c434f80460d3a5d3c537174d35ee242897e99e7065c5cd8b590d5633ca6bcc0d5127d124e31a84929a970dbc4924845908a1e6a36dcb5917361b6436d851f19dd2fae35186c291ff216403188fe9787352c34044938aba10342498beb1785347618e83148c3b187431b492b855624aa661c61b088d11962068464995b1ce43d7491f86d6247a637c6a718af182c361451780ba061a1e9c4b50aba103424983d30a2d2f3e2ae8bce899b0efc2664c5581aa315a171c9c505c6132a4f2c7ab1005186606a8c5509c2115a247c40d091e31ba28bc6191a3906ce0d98c550a2e1f143f789e498971d5c5ac87c90fde32b23fdc40d0ff511be2378c4b198501fe19d807e880713d4201803b07fd05760ae813f0305131e09c84c688a702bc2294d77803a163c0f244c9807613226bac2a1072d35ce13f8ab49ae31d441cb43c3899a0f0c5de4d6f98f21e8a6b6c79d073504be09f812e807f14440a2803e88a7045c08f80d308ce114a48fc36f123d35ae34688049ad319ec4024d67826234326b2c3cb08d20f8a6b1c0330295356e2ec85971ab5358620387989abf15143078d491abb2f943614833892a20ca646cc8d192d356e2bf86209ab3020415a811e87a30efc22140e987a203a2334c6690c45355e1cb8c090355355606680b91415046e08d81aa825f067c0974d53871e1bda6a8c081055e06246a7c25b04a60584649407f80fe050c0c04d4d894a279a6a5c579104935262a180bf0355351e1b58cbc8e77048c39d4d458bd2184a696cb871a5a1f6a6a1c2c505e935062a484a30ae52d9e1988b668e771cec3c14d3f853e0e5a68dc32f1731329e05b81aa99470e3c37a46bd85420e6a212c4251a361af201fc3bb1046328c653803e8eb31d640da4d3d8c12151405c848103562c663a5874f0f82210c58c411b815e046a69dc5490ae6128c37a4beb89da14c2360c6a717d61b0269cc2ab01aa33fa601c81b0342300a69bc4910ae534d625489e6877b0ef45dd4c4b98961fca699c5370ad1197632e86fa9a630a845d64d2f8fde1fc43a38b87035615043cc8d2d883a1b0a695c38f0df534a62a086c30a361092693cbe503553496604839a9a470a9c1cd4c45817231145bf46a18bae096a1e7c6a1079d197637b865d18e71a7c1c28c729a430cd463043f78a820fda68fc2ab0735347635a853093270dac4c949e993d2316242ec6090c1a2172402c5071009125e28683cd092e0ffa64ec49b1939346e1d5867b177534562eb867298a3126c4f345d98b2e1762039c40900e507fe2a08c5080ef01dc00a40e38ef60ec203bc81b03fe01dc07183d500b51f8e3e487e28b6b16f410445138b6a1762216c03d18b910a6214851308590b5e30482d690db13a4275831490d313ac2748d15062d0dee436837906f621a268cc379162d339668b8ace8517168c1458ce49a2f294c0b889e092e71a9c3518972853b0a7458a4c7f8ab231fa364c55d079a1b2268ac1ff0029159e2b3825a98a31a9c1fb456798a2022a261c479075a130c2b34d139046060a4c9c54113262fae5f5839690331f9440c4c6d854e0a844774b1996321b0a16bc2d7159d2c6628a8c6c8d7f182435f42d78ae22c62097c2d702ba04ba632c4e918c9100e20183ff0b360f1a688c04d00560232039c4b30a761f6a038c1471a190006038800100e5333e0b18cce98ff065c63f4d0f82c6020419a81889a1b0cec630407982c201e40c14d0b810e0cec0c04d09838206fc27585290ae5341e24d857309ce13ac231852d0375))) (q (q (ReplayFast.packedGroup 6 0x1fc00a475b831e14e46b8471d8e3a03023abc1cd172115ae29c8195016e32c42b544558eb6213c3ab87c901aa18ac22a49b5807a32a24d9c3a515592696626852f188d268e0ee81db02be3102405c53f02720dac405493d86661a7c18c493586e633cc6034453879610242298b3e88af0f2c23984568d5f063c3ac839709c61e6c3ce8b9b0e8e2fec36b44b78d5e12da335c539016e0a7c335493382723032493c151031e0dcc59e42a98aca0e1c35984f7055206fa490cc250d85247e6a4851f07ed131e29f84c6907b1f4428f883c91a70e6c5fc817291a302c41aa87a90765233e29f8139034d20ee5fe81a4905b155c29f84b3032a20c43558c908f1b063c5d347318e8a1d1c5cd87f10dae135c2b4471f833a057c0e281bc8e13057c0e28cfa8e0f097c15287730f1a0ca236dc18f06e606ac3a28b59173632042718c368cd732dc2b54517873603f418e8516830f02040c344a18e621e8a1dcc52d0a5212841dc80c70885199622c863e8507057c14145898b12363a330c66108f611a449e4661926a11ac499464d810e2d22310cba1171d18660c1824d030918062f0824f04a206022f3c2ab10c5177e05480e681db281c07689d48bb7247c467836911a116fe2af8c848b7309dc5774439924e234c1ba8920852b10e414a45b38ce20afa2cbc373031e1a8c5c684e313f1160e28781d11a1d04460888105037515fe23b86188afb0714610452586522dd43bb44df8036161c1ef84c1076227942e6448d8f8a2e6c41d846f89be1b52231c5491a6d10562a28c5687d72e1460543e98d4e2ce2196cd6f072d0c2626b8c78860f2d5409882c50cf60bd2182c6a304cd0c0e24884648553105437042838392143c1418d9281c7346c071428f8d56099a141c0a50379099e1908b8a847f0dcc36d8c06820f14041e5846e81c7149434f8b7b063501e62c882a880af107c1ee83ae804708fc011807905ca015c0718267051e16dc1028305105216dc1818307137229b451c828307d200942c78abf157a107c103800f00a2275c1ee80f3075e1dec3d687630f9618046ce810704d62a5c2fe8ac4851f0b64541426784ce0a3a154c4c10dfa0aa434341f1898207c437e43058b6e19344db42678b6e20b43268ac281c72924521830319c5015e11f802300f20b940718a411486015c4168a5280af20a451789a3134a16dc02b858f040e01444e5801d05060fa45278a4d07ba03cc20f83af0ef61eb43b187cb020e295432d81e704d60ea415d41078c920c12071c23f004601e4172810704ce16dc2cc80e2860b113c2464267865a20a42db812304ce26fc53e8a3b1382015c1f480250b1e2b6c1418add083e335c4f1804307ba0ebc3d4877b0ede0d543b1809301361804553826b04c6081419f82f705910a0e33783eb0bc1099e19688290b6e048c2c58205040e0c1417b83070016003c02887770f061dbc3bd875d06120a0c300826b04ce15f40714283935a26a44e783e9003616f453983b30f62105c5008283019d0c2633b8123061236742314309861229a202bc4eb060e015a279c1130199118e5188a7114d217ac231432d85d616dc2c1859b0b32165c56c8ae5065a29e2231c09b0682098438382ce865b13040138123040a081c17b80510eee27843c1876f0ef61c243ae83b111e2019c2c94107847e01e4083828f951e0a3c2cb86650cc215fc3668620820f041c1748a92820f08fc03c82e514ce00940838a910b1e0e840918677065a1d743b087650ede1ce43bb82f7067a05bc47884c11512166c2f3866d0bb6169c2dc432d85ca299c184c3a10c0209ac4cf41078b62041a175c5b701c719b42ed4079804608fc5238a8100f2338c1818aa90b3a16dc2ef83d9136a26cc17b830707d22abc013812305d62ae43bb85910982038c3c141ef8c4e1a0a02bc1ef0412015c27c4079948e29ac0128a810b6e26d44d98023047e0c241968209067a015c0b7807907d2177c2f085830b32165c23182d91551118e5238aaf1572130455a8123195a19ac20f8ab0865b16dc4da89b305ee0c1c18183e915522abc19682e915710cb62ca8123004a130433b87770f061e143b7877b0c4e1d7413483b10d0a079c1ec860f0bbe165c55a4309847e2a042db832d0409008e11f85b300460c241024023847e290c54080230cda274400d85b30cc22a3c27984e90bc2176c1ec85830b3a166c2cc8a6715120ffc54984c107621dec3b1860104d609fc501811307420b0a083c661151e196c2f085db07b2160c2ce859b0b32299c5448a9309820ec43bd87630c023674135827f14fe16fc5014023847e16cc5408a4308c62a240138cdf0b66118c5448661151e03ac083810d022a28cc5018a8b012a108438f86450cb60ac40118cdb04fe299a38fc58d0bc2176c1ec859d075e299c3d9827f0e3e030266fca4319be2a4432d83a90581337e2d9846315121984547858d004e0ea466f46618cca198266fc2c105721914332866f04d62a3c54585e7083e184c40887ad075e09a41ec8cdf152508fe127823f1501118e1fa84628e1b1c340f24d9d84ea18026cdc9ff0e32282261fc00f001a0232044c00f001a02225ebc0bf04d123c6091813c8eef19dc16645938b2623c2393c0db0e4e1dda0fec2fb03f92cb610881e48dff0c845964177864205da231c59b0bbd0ed62828bd6809b) (ReplayFast.packedGroup 6 0x7860808c7483bf09ac1788aa7137226dc66d8aa116be2a7416d82ef152e291433b802709820a140f8826907b6105c54f810f138105f600e8a6904d6336c5508585005e167c12285a30b4a2a9c54e8025140a0b6c17785d6804b04341a7401d84d609ec13a827f152a281400e89d3021a0094088c3a1013f093415c40878096332a012c27b04ea2a5413f8a05003a274c086802b1362180c30a81df04d6199c04f8005005200940f085f5148a0bcc16e80cd0192189454b8435001e004c33b8a9f0222161c327822907b2132c1f985cf029620040b7817d010e1d9c3b7852516ca0bdc2da8a7e8453003c61f808b047605bc53f812785f61492088c25107ea30fa04fc1df0cce09ec13a8a9504fe281400e89d3021a00ac4d8858f0c0618541358111148a0b7406680c90822027c0938aa104a230fc04483f507f60fe41f682eb02fa13e4220877b0a4e15443b18b2d14fe0904187835703cb0e941b241278c0609d40888a4505e6189416e8a970cee09fc502801d13a600ac135827b152a043406481df0cce163c11381e50eba1d843b287670ede0a4c3f48b6519a229fc305823b0b9e0f6461f411183be199c13a801d13a609fc502827b152a163c301826b0262049c3ae87630eca1d9c3bd87e90452161c11382fd07b20c3408885ca861b0f6413a801d13a6163c301860d0c9e0ebc54f83ef0be90bf6086802b0bba0bf4045800f01910bf611d8a7f021a00ac064809f013a28d4025840505ee0bec17e8a9715360d2c1ce830d03760e2a2eec10d00560d3e61f80c88453163c13a827b152a09fc502801d13a6077c33381270ec61dec086802b0c06094411482eb011a34440288a3514fe1804108870d0cb62a92175c275003a274c2c781df0c060f641fa83f90cd22a7c20f83ae845300ac135808f01120f641fa80cb0cd2089620b83ae824f043401581e5165a08341138a7f154209040288c2f02c602341fd81848223169c2d58d8914fd00760ef82290cce089430181270cd2007413a827f140a09ec54a858f04d635dc3ae87610ec61e3c149877b00ae2a7c08982eb075e16241ec8aa10cde0d3c522803305e60b743128a9702220f1c11e8a7f0b270bec192838f057d0f1e1d282c2869f09a4553859905be2a5c09181fd14fe0cf611e85dc85d709ac174c417019908a613d8275152a0e84135822905b3093c4cf42298c06077c0938669003a09d413f8a0504f62a542c7858704520f7c16c82e905d6105c1a742eb87be08a400e858f078e0eba174c0eb020a044c51a8a9f0086331402b42d984f609d454a83a104fe2814135864f0f61049e135860304f609d413f8a0505d61b440b78a95024e17940b88a9907420ba431285930eba1d943b787e905b22a5c091877705ee0cf412782390b0e29fc57e87b1953e044c2d9412784d609ec13a827f140a0bac3688037003a2a542c781df03ca1d743b0829305ce199c08882f3154d04463b7816f05ba2a5c33b87b10976052c00981210252049c0648777059e044417b82f9067e2a6c1ce838a8f6319dc34142eb952a08341148213154229fc2cd82ea8da309d413f8a0504f62a542c78037003a09ac0f287630e2a1b4403480eb006e033463a8435146a03cc54f46d1808628d4068c09d01a11b360378001008603ac63a8a348cd317d4539466794de09d454c46638f561fa41d7860d0b951896553827515c918564d78275137517d656c8275153917966578a448b0f2a8413a8ade869f11841a7826b0bca09d413580cd0b0e284a2f2c0cd1409175e5228a9709820a143d8459f805e33d22c3c6cd0cd113461d082b88963331c2e64461816e13421a7c9e1017612c41a7802f08c209bc4e980f509a302fc43b446193c202ec258846105e2285a230c9e1017612c41a7803d1382281433d8460896312c4502826d140112c613c826f14d10d3e13589c10b3e07cc10680bb13c20bc417782db069e285c5048a050cee11845b88c5d07b212ec21786230c8a175c508858713ca173a230ca1705b6282433b859f04d60bbc4ff8a0d004e13042c8828504d21bf44f883d9142e28342c889ff098209ac2f285f30bea285430a8ced09a2134c27386d10c4612c42308a0f08fa11a423c887c896319142588663089a284459985a9103118561358861053e0a8c23e8a0f0c2a199c311461586c218544bd434f938209ac16d859f05de0bc40f980bb04de2a9c5228a97069e17cc55289b5097613044df434f948a09ac2cf8625069e2a745b8842f18b926d605d826f05b62a5c4e082ef148a2a9c366867704d6188c4da8b71153a16441428bd6936b191410683d90bae2a842c385a913ca172a05dc9e1138209ac54a8a0704e629ac2cf80bb0da2188c31286450be62adc1788ab9136a2dc45af803d18ba0f642eb820d09762acc16d85870b522aa42e5867713cb200c3f68682936b09ac1398a6b0da2188c1788ab9155e16441398a6b05de291c26082db15520a1413484210cce2ac21e3c9e50b9d02ee503827314d60bc42cf82ef148e26d416d8aa901760f1c5b58b7081772ae45238aaf09a602ea4dacab9136a00f455784c1016e218205dc4c10b220a1443080bb04d1278613580cc938309ac4dc80cd136d26fe62e8a9c937326e413e8277152926e6551826f156926de5038a1304e228121f2c79f0f722f1c1f283b4909f)) (q (ReplayFast.packedGroup 6 0x454142808f076605bc3078d9a82fb130401a804900f2275c122808d011e31dc028850b03de2a0a03cc4c1004e1634135828505d20eca024c10d02262772022c4c1004e005c1ed83df0b1a00e413b82710c06281c4ea8ab11552043c14289c1082e0eca00bc03904e2007400b8a6b05e20bbc55c8079148d005e02280390092005a065c10d00a230bc104808d02c62f72024c27700920bbc17889ff00f2285a024c5c10b1a0eac14582ef05b60b94024810d020a044c0c080cb080205f404d89d91596292c55d801f00860782024c26b0091078602b8123191d05f60be8a5713c605c4117889082fb01e44e58a490cee05f2065ca3b00f228ba00bc045007209dc00e826b1402005c53381e10b82032c10385bb03e1032e1d5800b001e0144065811314ea100420f893083e308940448a3114f607c420f8a75022619c415e41f18b1a07c41d74225803e273c08680cc83e316a432385eb0f521dec3f388130c5e2ccc30886d3089e1ae41d286f50ce229d20f0c41700720074135804504ee28040448a31013616342f581e101d6043408989cf14ea007c02185890c9e1ea43bd87b30e06204c38b861100da1ae41178a6f07420d9419f826083c309ac022804881130414024c3a50571005e00e8017139e087c0f84017802e007401c827714020114135810d00921344537404984ee280401585ab04d608741248b5b18ea28c200bc5ab003a00e413b8a01008a16341358017003e009c4e78a41021a032463a8089146205fc333821d009101162c6803904ee0074135820d008a005c00f81e1047616ac1128a01139e043463a8049146108a61798a7c844b078411d85ab041a163413b8271048a012411641e1841a163413b827114d6275411a81e1150216ac024c4b116b5011601c8271003a01142bb85ab044a29ac5408233046a0bc4555804913a9089602285ab0aee007411d8225048608c454282f102fa2a4a112c01d007209c42f58277008a08942d5823b008615dc106858d04d6280453382390cce08a41d780570483105c2798a7484531ecc38b806f02e22904179817d14f908962d485ab0b1a089411d8229140228c45338a7b020a014c650844d08b229d4327841f00ae1dec3d688130f96184424586b90ac60e9432f86fa845316ac1358231140608a451942258b5615dc53581e1150208b411982f1155601260be8ab8808b083401c827704e20074148804514d6078411682f11572137c1778a46808b0a44120820d0b1a00e413b826b008a08c45018a330b9a00d404e81051006032c3d58224808b00741488241047608342c6803904ee17ac138826b140228c4533810500a608e43338ca1008a0ebc3bd88090b9619141d282be808b11345008a31013a269c4d5858d04d6105c20f860d134229d42e58a4108b22004401880902e229ec3f385790f561c5400080490c5a0ec403780fb0d2612f402287d90e550a4610682490b1a00e413b801d04d62d6c148880310121eac38a83af082e0b8411d804300da03ac1758231019a2802175c0cd14050b86106803904e200745358a81017608d40758cd513a90a46106858d0b9909a61d285b2847708ec4e88231139d08ee11d824514cd09262c687690cc61db2120c20d03e200e413b8271003a09ac11681e1048a2804518802b021a31d20f0c26b14d6281c51b802f03c108b613589cf13aa270c4e38229806a03420f8c5ab07be007c2c684e10f4e18346644079804e1634114807903e21dec30585771012171a0f7c21d120105f62c6801f045e05f41d7860f0c1a1a0421d85ce82fb1ebc3bd829310121a0430585ce807305f454e858d00720f6400e81ef14d108a601386fc83df07bc1778027148905f601c83d9003a29a413585a516be08341148a9902fa274c66d859f046a2a8454a8a7f0b0a19442d585cb10020bc416d87670ede2a9c54b867716c905f6114817d153108a600e82e514d105f600e8a69007a09ac5af820d00720f64301817d14fe08c411b89b9152a2a844db86510b9e0bbc4048a450e2a006c0b886cc82fb0074534826b16be083401c83d9008e05f4522801b02e201bc387822903bf048c0fe417d803a0bbc5344039803a29a40be89d303be00e41068231048629fc54c822d153a0bbc1208aa7148a05c416d8a97024f048c0934241807a16941e284bb09920b845228a97003605c409188f103fa1cd2116c1df003a29a401c8247154205f42c289d307be007c0f7c2ef05e207bc5224039803a29a41358b5f153a16341168aa10b3a339c0f98a0500720bc42118a45154e0904134422d803a29a4177817d13a60074534826b16be2a741ef801f0b1a077c522822d140a36445af8a9d04830bc455384c1048108b65af8a9d0b1a0a2c0f7caa70982090437e41df82fa274c00e8a690c0609ac4dc8a95136e077c1488b5f15422a7417782e507be08b45228a99030205c444841df803a29a4177801d14d2180c4dc89b7006a0bc4553858b02fa274c522801b03be2a745b684bb05b60b9454b8a99024619dc0b8813d03de1cf20efc01d14d20bc4553858b0982077c120c28504530b6c54b41df8036007453482f1154e162c37e826907be183c550824915320b6c0b88719152d05f600e8a690c0609ac0178cdb154216140be89b9152a26dc32881df041a08d453f85ab0b9220043b38b5b146a) (ReplayFast.packedGroup 6 0x16dc324844f19761ac406d8b250e461ca406787dd0fd6105c013c6310aea1842011c09b008617ac0118a7d007a011453d8025004e1c3c3818260804f011c034806d02e2009c5208a6705ba0d4c5364047800a006c52082dd19c229b2022c09b089e1c9c130403d813617ac3c0877504c1009e1ec83e114ee166c32d833c804b083411782bb0cb629da011c09b00860b7c1798a6d1482048c00d87050ee6098200fc01d007209dc0008a01000e29cc01b80130cce09c453589ad135217ac13580cd019210f40498b25003e1b1c0f2401f867e0d441a68a6d14e20be413087730efe0b2c164867704522902000c013000e00e413b827104d600045578a0d15920bc456d801f15aa044c1778a4d05b62af41d28123004619c4161820d048a14940b889da80470bec54482310571007e177826b04e22abc13b8a0d19e22b5c327803505e22b6c564858b149a007c0f982db0af62af433b81230046276c0658a890b5608740134023845e009200fc26b04ee28341388aaf19e22b5c10682450462276c00f8a888003004c01c827704e20074135803d16be0bbc178820d05b6008c5038aab1572291c554858b0cee048c0008ab1008a2acc125823713aa2a040b8801b03be011c387873500de04f41ec84bb16d9011609186770b160834327802513aa08d454085ab004f0bec2e482cd16d2200a012c67707c205c42e788011006201c3b787ed0f1e0994340832b067e1ae41c78364800300f41358b5f041a10d45b88c5d0ee202ec1ec84bb13aa03ac341817100021c54415402384d6169416d8b5f041a0bc417782770b3e08c40118027002e270c5058a1713fe28240128a02804f2b2c55f8add0316293c0128a8a804709ac5af8231048e16942cf82db041a0bc4177802314a22b8c56089df159a2a34012c171024d008e1358b5f046216942cf82db041a0bc4177827704e2193c011823b14862a4c5418a8507c2173c0b8801b0246200440188070a4a1dbc39b878f05f2099409e832b068612fc6ab40238c9e161410685ab003e27644eb80451391007e0138afc802f044c0114013800e00e413b8271003a09ac172801314d62804539801f002e29d4011c4350199005e00f80170222273a00bc64f003e0e842c283e1002e28c4011802514ce012466e8a7a809316a42e5802790021d9c3d3402584720222011c20d0111005e02e80d30136010c0798016803f1614075810d020a044c4e78a3114ea026c021864f002f007c53d844f1666005c06d401f939e28c41f0801f14ce08e41d0865f0575007e2d5821f010d004e2f5802505ca29ac5008a770742093c0098a7505ce008c0238ce901d60414518809b0576191432d8a7b0b5a113c06d8631002f1fac3944007807209c400e826b002e001c1728a6b14ee0e8416c40138cde044c16140078092017400b8039003a012c3338a7700260604520817104ee28041388a6b003e1634135800705be16645368123004e1e243d4805714ea19bc08980cd082e0ebc1ec833d14ce086c1358592804f01e4518882914ce086c0fe400784ee28041388a6b075609ac2de808d075616f453e8a4102e209dc500827114d6007c2c6826b0f5e1ecc39c8717027a001c035809f004d01ae1388a6b00d622ec305866d116d01ae3d782930d721a1a009c017003a012c53b86670072012416e82f314fa09ac1388a6b04ee280401980d11462010c00989ad1352007c2c68a6d0cee045406680c9082e028c035866f086e2c940be83b30976052c0b783c7041a08f453382fb03ee1da43b58b690f1e0d4c192833f071e04820bec6770f521dbc1658a71073a0d34090c6c706c901ae021801f0b1a0eac3018a7508820f7407980570a9a1ecc0a5871702de01aa08ac033003e1634075811314ea0f7402b87af0f660a4c38b806b02de23d40a5409f81d6044c03583dd14e9023600f858d00ae09041d940798136010c1aa4013803e16340098121019204140898a3114ea026c0218c8f00ad012e024801700960bbc1788ae3159a007c528817100f20b6c56040798982163403c404b8092007c2c6803904ee09c4177808d141627fc0b882f105b6285c50484c11b36048c025408d84d60bbc00f858d19ce0bc412382db1556291c55c8aa902e2130403cc1230e32012e3078cac8093005c01c827704e209ac024804b13aa270c67889de809709ac66d8ab314220bc40868ae305de0b6c52880791581012600e89cf003a005c53b826b007209c453582771402094408683c7002e007453b803904e219b4535402585ca29ac50089cf0742093467540178b1a00e413b85eb04e20074135801707b20f7c1ed804b004a0b945358a01139e0e84024809e80970bbc5358a01139e012401980c918ea30fc518820d0476012c2d581fb0ed21f941798a7d0cee0b745364025802e0f7c1ec803904ee09c400e80251482272c52589ff148e0914017810d011e023416d8c6500a205845248a43062e087417d88fa808b1d9c106823b0b560bec0fc4025803a00e4012801707b60f7c13b8a0114ea09ac1388a6b009209a2013c4d30a9a0332012c01707be0f6401c827704e209ac17880271572278c0128a16804f005c1ef83d9007209dc138826b004e27645558a0b004b09140178024804f130416d8027002e0f6c1ef83d90b1a00e413b804502fa270c5078a09048a)))) (q (q (q (ReplayFast.packedGroup 6 0x17c13a827f0b7109d650d8275143d0ace1598af6861f33cc3a242b3962a09d4585427184fa2bfa136c271160209b4587427184e22bc210ec409043909561d383a5156908ce1bf8232840b20d463982d10b76081211cc69f02d60c644d28b7b0381081e420874d0349081610282070d3e361211ac1cf00f606020f3c58b0ffd06c61b98c370d261a5426d86a30aae15140c785a1108a06c436d8753170e1f6c11a85e90b1609f420e87fe8363063c12a410b87d60dda05dc5830176079c37581d10a1e160c05d808103620e2a05dc10b0b060744040850f067634340c4816105de02ea0d8c33b18b5042e0e8850f036209ec6c98529021615ca0d8c2b50566160c0e886330a1e08e40d8854b0dca24ec6028573093625144a48925126e213449f41b1856606c2164c4810c120b22186c00b066e0acc0f580ba86132fec36142d98d4a318c36142738996271433d813105b1064e0ea8d4c83231acc1ab405f84822bec5868273144500660d281a902e600640c9819100c2017c41342fd8a8a120405c860905922dfa17dc95f12b614e460c8b2885db257c594895a85d725b4594896a85d30a9c152888285c326e44db42d98a8a2f32166cb4513090b2e28287b9178e31241f1423b8cbe1b82109c097042609cc11d42c98a3a147c490842a858f065469e42c3917213ec27f88bc857b0e9c56342bb832a15146938b5485731d1c60040c198160302157c7ef1b0d0a460e781631b290a2e1b48cbc82470c8431040218246008439d8776850b309c3ca83e884f7057c0e481bc825b04b43ce42698a7215a4280898084cb1e741cb42618f221e6a034c19500d109561b98cef186d09463258234849f1aac1b68395171a0c243d1424d89de13c4669424b84aa005c477424986be241a123c1e911ed091613789068487042c5a74241848209e413e826f15e509061208a1d04da2882120c27104f6286211ec55d09da116c298423b8bde1df4666412b8256052a11cc5db0871078e0e58caa805300a40f142358a8a2faa119c163127908be27f8932827b14d409e422d89fe131a115c0e51a0d089e6878d50844311dc62a421d8a761f4a10cc0850955085e5cb8c58842b11fc68e41978a86065c28e851b1aba2dfa0cbc543017210ac62287c10a3e20fc361410f831e329a064c1970a6e35c2050c02b0142043c06441e38b2a18e40f1420f88fa121c30941e7873e0e32001c80d10221c0c3af843f0006079a0dfc27b04fa280204dc54d0999005e00b809b0432085c10e8af8802f06fc00b8221044e2c120dfcae915ce08ac575409b841e085404d419b9a0606fc0cd8262845314e448542258aca13dc5e04223839a129468440d7812a035c41341a78a7e02d409d81a6830f0cec0c3421b99da0bb45dd421193462f2a0dbc18f036d082623b845483fb000455a41fb81062d2a0fcc62b0d2e1b520fbc321101d07ce09c817683e318ac2e28ae08367054406a847509aa06ca0f7c53917e107961c08cb483c30da46ab41df8a8a309c3a78843175d06c6157836480d31a9c2aa840900d1068e6338612831707346a6417d895a07344f3413d89f6130a060c6a70a8a325c61386c30042025c0608b73087d04b63a38bb682531aac31586d8824f1b0c163809704ee17ac2c5868316c22092090c18f189e320208ac0bf016e21ea089c4890ad504461bb8924821b2e6c51e410581de270a032c06100ca225a06cc14717c1011e2aa804681a3302c49d404788d20f2c259853b075a1c2c3ec84e50f7e1ed43e4804681971bbc4a340bb84a6324c12d40a397361d1c5fd8b94813f018c28283210725026e1088b1081271a2425b408d898e24cc2c88bc281131aac0244087895a279a012c025188501e61998c7080df15a426c87ce80db034c5f4406b8cf62bd202bcd3500ad01a63ef8c0a80af30a428784a917fe020c1d4818908060602025c2ab1a3e0e5c18e8367050501264fb86d8806700cc5cf814a808f359402e8452808b14145be40438a7e2fc201ec44b07ad00e61908b82804f063c63589eb036900965a18b7e80472cdc1ab401f8642055400ec83100372ed45ea4017960e088c5814013938a2452003c54d07a5001629f8d828003007401c8277000228040038a73006e004c333827114d617ac135801714ea007c075810d020a273c518809b074a008c19f83650d7200940028a770b0a193c1f086cf0036033c20b8611102217fc2e7401b935a26a400d40058bd6005c53a80eb021a273c0828a31013600dc011833f06ca00944d689a90b3632ec00280cf00371b1c5924005806e166c65d810d139e04145188043067e026c07589ad1352105c21880c3000a1c5c39480db01b2113422781b114f6196c2d8801a800b1ae419f809b008626b44d485eb004e29ec32d85b1000a1c4439180db01b211340d8801b807a36645208171003601a201ec5310d5a18ea002c5eb0d72009c53d8627067e026c02189ad13522da401e86c70d9614c453e8045000a006c52082dd14da0d043bb8a7105ee1b7a022ca7d0086011452082dd1b3204a453681b10cee0364342872509761c4c5bc814a808b010c098817105ea01a4096870f03461c840d880d8807b162c53e82df05e629b4520812300360c9a013c7eb102a19242278026804b1ae40218037135a26a4117821b004a29dc5338a7b0b36) (ReplayFast.packedGroup 6 0x2d645e38821120e2d1c0ba80f31a6100a6639862910a600a43a4874b178e20840228bc911ba30a446f4029834a02dc014402d800600b446a880b125901de09c853f106206a40c788d8805b251400e82d10006006418e8385040a14fc0fb813900ee1d243e8822d0cf60d6c41a8c730d72031401682f503da08dc1188a5f148e040c32785f714c101de0d281a9031e0d6c4668077017e237a016c003003a0064062831d1732059c0a682d1070a2f9c436820518e618a409c84ff03ee14fc25d814b007600b4006807701be06340d487490e960d6c5e387d1104205d411780ff08ce0f741ff893681ff2eb432b86091229037e639838505a20d6c1a940c5872228fc46a4019827214fc062814d02a2346c47388cb07620e6c3ce879f0e8e17445c38bc717f6069411786c3082a108c00c40c5827214fc5ea8741178e1d1c5c3879f17f606940d4839b0d86063c13e802986b62332001c1f7041e031400e81f701c605ac1c4813909fe1a7c29f8029063a0c8c18a82c510c60a1449681951062131435381df0e8a1d3c1d585910f22210c4a288f718de302c3618847120e24ec301860501be07a4222828d0005037e0b583890ae219e417d4029825603141c7801d03ee1b9407183890d3e05ac09c84ff0a7e05cc106832f062a292c16a856f0ae20d9416d8a6304d6296c43180df098a305c1ee894501fe00a206fc96f01fe11dc243896712d2037c4b2412b897632e4062801d03ee038c0b583890d3e14fc161831d062a0b4c0958d63001a00ec43182fb125a20c4353874f128a210c16386c3185624ea17dc16b071215c44d281c108b2039a142c92b07220a12161c173065e0a2a0b9c13905860ba41cd879d0f3e1d1c5e3883102e6018447e42e985560ba448142c390de216441882e91a4903161c7801d03ee1b9407183890d3e05ac09c855f0a7e07346268523134a2d440e0818d0a5614b422f80dd035213e43a487470ada1f443ce822f0756031422182c3149e27fc210893a85870e2434f816b01ba00b408f829907360c74145c2dd06290316062836481c70e24071420f8dca251a00ec899003a05de37381f6803b05dc4928155064200744964003858a0b741a48a4714b2040c001820f005105de0fb86e5128e249409c84ff06422e0c0bb83090e821aec5c38945082a08ee1ad890683871a7c35983850475042634f838902d608ec2978c4d0212070a0fbc28b05860e1c1c481f68587226425d82c305f6038c29f89430ad21fc43a3883112590bee09c84bb058614fc4a185690fe62f1c0bb892485db04e425d82fb02aa0c8417642fb85f62532176c80f07150a2e44c88d5166a250a0fbc1f70516226425d813906420bea145c4bb05860bb445e828b11390f5e29f8bd5170208ba071c16b01c62fa21e6c7a317720f321e9c7f1079b2ca44a142ed906200743a381550fe20bb2084c10903b90f1e1b48924878b1a7c1c4841283ef253444f81f712d90ee61c7835d0df50ede29f81a5042204e444f421f95022acc10f89d487672e2469943b1854e232217ecb8705f90ea63a38793170e0c1a1d0c53f0966264c2058c7e86df0dbc0ad875881831a9c0ca83970f361e743c88747170e0d1c63780c0873b0c7c691439386d20bf21c5c01d125103960728832861304e427f853f02ee1d043a38b87061107de0aa81f686170c843a18176860f07a417ec3e9060e309a172c4a319850a5e172829684b3018c23980fc849b0c8c030839b094203e209fc18f06d6355a02dc1c51a1e139c69083350102058c5d2807f027e037443480150616038402d41e1832a0782108c195035507ae1c38210820715c452e40ff9a3e302417e40df891e0f341db863680fb121c07f40779a3613ac4e682d1094a152463983850d66346c197824d09ea059c0b683110402064420680df07e22f3c03b807d0212040c1dc81eb088e176412d4191897218f40c8840f0be609621abc38902d61a7c2af849d0ae231344d281c10a56117c2b684f886ab0e9451143538bfa064211ac14304690d4658c81ac861f0c3c64b422783d2089a02bc35f00ad0cce19989f4869f26f43f141978c1212040cb434d970e1d1c48f434b832a35221a1c19b00010d062a2841517ca329a130c261068908a605b829f1aad03de0ca853906d61d441cb806f035603dc077822880df1d143a38b590fe201ba19ec7f1000220e219bc71d0f050c9e0ca8ca680431fbc3f887910e8e2e1c01042cb82be19e44274267893e3452071c2d10d66038a12cc1a1018e111a061c0c3181d095e12c82e504ad053e1b88503072a053c1334193816e06920a7c5151add03fe68f87a10e5e1e7c5e382ab00c6064c1da817301fe0b2c2e1814f02a604dc468402187d22d546138021192d064e03183e50735032e378894501961bac4a440cb866e064c0ea89e708ce032c193893a866f07544f3849b127d0cae5ed85190f750c9e31586a30a821824204848d0f7a20dc212432586f204a20c1c50f0392057c0c1423d8a922f3a08bc05509da14c411e85de819f045c681805e8017002c00780ce8037063c0a8801b119d01ce2aa807285670a8c6c6426d84da0aca120c47b075a10a20ddc0af037506fe4368bbe837706ec0df8a7904f2284a0ddca6b1ae6281a02fc24100bd02ae1318d03015606ea13fc54f09a509d61bc800480bf)) (q (ReplayFast.packedGroup 6 0x2e6c1b8813d172a2e8c5fd831d026222640e2815f025e33dc0c0403980fe036a00fc01f0071055e0018948811b02e404640938be21c1a046c2cd034900e62ab84ff096600e40aa809306421a5c1b883d70e7e1d045e387d90b221e1c5cd85d10602023417f414f891203f2046c5af011901be0ca86ab06da01ba044c62b0111035e3c88b9b0fa20d1c06b8344827f0dcc357413d8642053a05dc2d9017504ee0e48462816b1a8c3a2874f01690496114890681e714fc079408d8cee13fc2ab853f0966023434086a9104a1b743b785ed059e04943f0412d86e2241c1cb82290f36147c5d941198326241a07bc0b7040e1052079c7fd107a08b2030c32300c2234a06dc38d01b9035e2f8867709fe14fc36b80c98d2a023205dc6950832079a05acb9b1086094436c40b196ee2612049c4ff03e5016e05c883b165d000e02d86e50005007605c893a800709740ca809301d6016c29f86e70206000c1b5813f128e25141cb8759016a02c43538d390f3605640ab879119fa0e842f883468007016c001801d066202ec46a409380b61b9c001801d17ea0cc402d80930176143c0b1853f10c6160c0e880c1030a04c446a836b025a0e5a05dc3890505024e287816310de1b9c319858303a225bc4b388fd030a06245ef813100ba25942e283e680b7024c02d825d032a250c079893a8127024c02d853f12862ca43f8874704ba0c9c04ac363120d024e001801d082e016c29f84b304ba06544a1855309f603dc2b487ef0fe21e443a38b87064e08440588d2b0c8a251c46a86a7175e0b6436183890cfe32545f7406f84c20e5a02dc86301761b8c05d809300b609741b58003003a0cc40b182f702de14fc4a184fb165201bc6a3832d0fde2edc108829916b204c405787cf189607ec0ac80d3012a03041068081065204643c484af0e42113406d40c18182251202dc003003a016c5fa853f11be239446c84fb0ad206543f887471a920d8c46640938176000c00e85510dc6105c049853f019208dc1b583d30e8e2edc1088135027602bc4a184fb16520cb43f78b591896034c09e8c4b128a24fc15080d6827b1254618861d08c90326001801d00b6235205dc0bb01920a14001801d17ea08c44a38003003a058c5fa83310ab2063c09e853f02ee000c00e816317ea0cc42ac818f027a1a9c29f84b303560f4c696893a850b02ec20b88d5031e007417b853f04ba0dac1e989470e8e06ac0d4813502761a9c0c785590a7e12cc3c98b870fb60fa41a38baf0d8602643bb8277066d0976001801d046f2fd4496413d8a7e12ec259896d05d625d44b387f10e8e1efc5c381ab035204c40fd8965027a11e41d68d29083a1aec3ed42318a7e12cc47288eb11b2237c2a984fb0ad21a9c0ca8d2e819302ec001801d06622fd429f8881110a214c43784fb0ad201bc1b587ef0fe203243c88b87005a0c1c014417780de250a05dc01d0006218c02dc3890662071402d8238803b007437280ba81bf239c0818cf881a324b40688946817724940bb801d017608c411b835b018a037a11bc01d02ee02ec11885e703ed08c6001850f0dce074411382370462239a123c31f13f508de0fb80c1854e23da05dc17704d6000c00e853f03be031405d80c1046e24b40ca824703c202e4058825d0dce265a12ec3970f3a2e1c3cd87910d4e1b041a386c30cfe17ac5b742478dce040a11bc6e71105030605d8003003a077c06281c902be05dc29f89470bce0e5c3ce8b870e8e1e6c3c886450a1e0e3c49681950d4e2edc0f083470d8604c4057825d0c06061419d82c1052d02ee001801d03be1b9c4a2800301d602ec4a380c50a7e030449642278676089a05dc2a7017623da06fc0df046e33e437388e6846f000c373896f132e239c1748b2b067607a43a987470f260bf206fc5db10de214c4428b2b13f61d4c18e83a901bd08c64fd831f1205083e15388fa83db187c30b4177924a0074373801d0a7e07b40628907125a251c0bb894483db000c29f81df128a07b401481f799f223520f6c1d111aa063c4f789fb06de04c418e8c6118d9077e0e48c2082ef065411482a1018105ce1d688dc803b00740b3c53f128613ec2b487ef16b204ae4928b2b11a903ce23f80b90a6500764a1801d01e61b8c09580c509f614fc081832c82571b8c00181c509f614fc2b487f90f4a1fc43a38925125a25141ce8bb71ace23da079c35b01e5040e2f38944803b00744a340f3803a250c07980c509f614fc2b487f10e8e000c1968ba300520c740e2892d176e04c4630890701ff0a6c47b40f386ba251a06fc86b063e216200ec01d01be031429f894309f615a45d187ef0fe21e443a38b87063a2494496831f048e0e4a06fc0c5000614fc06f83cd072d037e0af8029038a02ac4a1892d120e13ec2b486a7067903161e3892c803b0d6c001857d003a0e1c03b886302be31040698943120e35a4335893b08ea121449f87fb126d01de1ad8028805b218c15288f68053218c14f8906803b1ae46954003913205dc0014019800a2352001c003041e07da001c00303ee14fc016801900ee1d143a48b59178e1f4411783ab11aa04e427f815110162d1c0ba886f01aa01740318969092e259200cc01d000600b400c8945003a0c745cc814d18e618a41c781d7027213fc0fb853f018a00a40c781a910c61d143a4874b06b6) (ReplayFast.packedGroup 6 0xd9c4a18003128202a40ce869d113224942818b8f02aa1fc43f98bc702f2017411d86b3033a0a642af84b505360d3447b893b04ae15342e98531081e196434c8bc0824f1a9c0ca85450642000c1ca879b0f3a1e443a38b87068a0d1c1088127175d04d606b8924825f0dac46a40a980062504054838f099e1bea088c18703d202046a740a981520ee44a1810791322e3c3f78b5911aa024449640e58a720cb404b894881530e3c37c889912860e3c001894101ca07740548103171e1fe43d28107124a05ac1c48c4d03821bec0c680d3128a2e3c3fc87330f4a1fc43a3853902222edc1cd886302e2053a088c86f194e0442083c2f7064203141cc40a98ac212d40ce81eb0d6608942b286fb02d2153c29880a908ba039a072cd2b0772250c496889900062504346854f0a722e3c3f88747176e04c4217827f177a0eac27389450a722e3c3f88747176e1fe43d2893706c6241c1a586bd127605c40728107127d04b63cb83e882532e6c0d840238d6a008c2c0412583a2314205ac373016a211208cc145013503ce49180ef864227ea070c0d5124500460088b3081b715144f940d786e2028c1cb40d581720b2469e40c986da14e43558731176d028e3cd80a30f3902c63a387bf170e023635f867b0c121b0c6948bfb07562072030c29b069a35b201cc3690615006629f80b0800b0eac0c94003800a03ac01c8003003202344a380610dda040a046c35d0032251a030c15706e6063c00280390a7e24d411f8cff1aae18a406980d5017225a418189668033055c0018373031e00640b780050aae14fc25986a316761b6c2cb85a1108a08a405c80ef0cfe0aac15281b706521d4c3c58b870fb61f746a28bea800723540028061011a000c01c80190a1e072403a8b670262055c04b853f01ad000e00c803902ae018404b800501d6000c29f838f071a032413d818d06c60492046c8d5003201840ab86b9012e00e4287800501d6000c29f815f039203241988b670262023406bc3970f3a1d1c5db892c811b00e428780eb020600b46a0864d1276023449b40c98392143c1c7838d04f614a437a85730ce22ab4141833b005902ee1b8836d129901d607580750205022609881a480c30d6c00c800501d6055c01c853f00520184096835d11d630744b04061807200640308c1d11a9018600280eb0052055c6c589248033006444c815706e6063c002853f02721f340a88c99147e04843a987550e8e17445e381a7045e01142c883af0f5e0a4c34086750d26249a00cc89900c200640ab80970d7224b40ca86ab106220b43fe874501ae1d2203fc9070232302469f4061913200640ab85570a7e12cc27f808901e619f404b80bb04d601fc322892d032a20c4262882d0e8a1d3c03040bb82ae025c00280eb00520e5c3ce874710620edc659890e812f0db4496408989fe055c29f8975032a1aac1b688310ffa1d143a4879117361f441a383450dae1b642f78677019101865cd8843186e02ec5f5401986ba235400c892500fe0e0c5f480d311320b4400280eb00ee0d6c09c800500c200e409c853f11ee241c19780b717ce06943a4874b0fa21cbc11780fb01f20f7402e8c7b126d01fe0018ca280eb1bb44a3401f91ee24dc0f8893e8033055c00f8898800b001400c886302ae0dcc0c780390a1e14fc31981d1011212b4376807f00ea2494198816316ce2f7c09881a90e8a1d245ac87d1036a136460680971275022601c81d102ae143c04480c119f204fc0988b671249022601c81d10a7e160c686813113de249203ac9fb16760c7c4824019800a218c03a88d5007207442878003071e006425685730a5209ec070838c803300e40a0850f03a2036c0ab8019011203861988198811303140444019807207440ab8003071e0bdc1b8838d02ca006203ac07511a901fe1138081056a01fc6ac8c3d023901d609780390e1203840e8815f174a05da00cc0390a1e074406d815f174a055c06083970f3a1d1c00c8bfb026201d40c140198032249206dc33b0102316a044c923129a04d4044895680332e2c18e8198800b055c00c8373000a226200cc89910c6006406d88d5007212b40a086ed128e13fc0ab8557007214fc259892d127e065441884c5105a1d143a783ab0812210c0f3893a81b723540ab801f00721d5c492401990c6081c44c8157007204a40a080db003104a64a28157125a04a449f420782ae226401c801f124a1d5c46a401f860a007a0f3c54903cd04a61b68831175604a20f9c55518d1079e35386c30f32180c0c9c407088105de03a80150286060a0b3c909016e221209ac20f1245025e1d689368073055c01c82f71286025c0bb8166812f2ca43f887470fde2e6c3c884fb0a7e0654355836d04220d1c1a28bb70dae1b6419680970bde09bc12f81350d26304a0bbc35d1259059e0018d5282b323543c68946827b0dcc46a40db86da3362049c18f032a236201cc0db0072250c0ab8b290fe21d1c3f7879109f6155c29f84b305da04f44a6886b032a1aac1b6824f064e08441a38799065a0264049413d96521fbc5cd84fb0a7e0dc41898377065a25d4437829f02230d8c48740db924a00e44a1815709f614fc1b88077065900e60b3894302ae2ca43f78b9b01b60bb40888003071e253444f8371038a2e8c18f803911f9036e492894302ae2ca43f887470fde))) (q (q (ReplayFast.packedGroup 6 0x218c25a87b70f8e1cb4044802904b224dc26583cf0d1e1a2c16880228053218c14c802d0052186c0304089927e18a42fc84570c860f3c49b40618ce6099c2e089370a0a018c5fb4045803e251c00980590dce25243518557004a062c43185450a8e24b404b81950e3628f411480451092241c0578c3705ca136c6b04059803e251c2a280250026141c1c788d5031e01fc4a28ca300b2218c0818089125a31cc3148061127e35e423b857f0f361cac3a28d1f01fa06a409881711132058c28b40618d66141c25a846303ae16fc08c806081130dac38d826480b3007c0098025128e01fc65186331132022402c892c81131c6c3a9809080ff063c2a280130c8a1b9c4a485a1036219ec42482b9100901de34f86b3022e2d32037c71b113d018611e83d5034101663598061070a12942a38507096a156c02c816d00de081410d83bf180501be1688c73070a0cbc41a82010321016616883850d3e346c02c831a80c312942a384b5081a08f464e819f01860f440d040258026151c00f8025128e252449d85450d3e018446a816b0dce2d344a2806f01aa218a030c02512921a7c00f89470a8a24ec00985470a0e1b9c4a280d510c601841b5892d18e618a403b807f08f611ac49b893f0c821b2440d88230776125a03fc6090a8a195c058881e80ef00944a4893b00261b9c030836b00ee24b2030c01f128e15144a280d510c6004c2a3850700c224b403b8bf3072e05443ce88990e8e1efc5c38125180a19840464077928a0a8411d4061803e251c4a2801313261c6c030875319322262037c38902d607346cb89a508be0702012c01f002600944a388d500db15140c785a10cf6201409881a90e8a02d4094405d8a3e016a012c6d3003e0e3c49d86f5003e251c3518025113205ac009850702fa218c05c805b0e5a01141b380971882034c03b80b908da03ec12680f9127e11f447b805d093224da022c013003e251c351805b10921d043ce817d10c6009444c8d3f072e0e5461b8907053200b418e869109c6135c0f480450262201433d82bb125a0b44616404582ea011402e86a1126d016e2a28747170e02245ae4025802607245f1401f8006007c4a04021812606a200fc06f003e004c37680211132251409e88d5031e306c5ac879b1aea0252010c013004201d40c5886306ba025c1b1807e8043004c00f8021027a226446a893b031e306c2a187530e8e01d40d44021802635ac01086d30aae004c2a58025128a218c49d81cd0456365c3ab85430c7e24fc49b892d0c5620bc20481950d560d3a012c1310042251449d80eb0206016c036802480eb04c46b5401f802635ac00f806f80261b944a4401f803e0084098801300c204f435788d4803f004c01085070a9607243728573002630740e48061026201d4248849d094a18fc4a4801300c2058c28384b50ab60e3c04b892d072e1aac037879b058a2e6c36b8691007a0c5c19a817f0bc20b0400f821f120501d64a48025812e24b4012839680c3040c2c180c0804b1e743a3893b0a862eda00ec01300ea252404b83970f3a1d1c00e81a480431bb4009c94300062504009892d0152026401080c910c606542858539004a251c49d8bbf138a19ec03089368193051c04c4061975e2d043fb4021800625040098021018a026403081c502be051c06c86b7063a32f4280893680c30184010c003128202640b18021038a32fc064838901b90326009892d013200840e2850b02c614e40648131030a0c741278948819303244a44021802624b409780990152058c17b816f00060cc40a381fb128e24dc01081068153133c04c40138132038c26780a9002605644a140a99292250c04c80e300262fd403080a9005a07dc49240a980260e3c04c80e312862fd403081db028e342c084406180c2026405482b101ca249446a824711ed03960a3850b06760442030c099028e133c054838f021227140308d0b0236076a030c0e501fe018446b8d4b0eb5018667c88eb1196018446f40e581ca243208dc083028e142c19d8c5f04310426095893716b2140415741078a0234ca072c8cd048e23ba009c099071e004c36980e3099e1bda009c943020e25241ad80990afa0e1c054819d0d66057c62080d301c6051c29c8029072e0cb43d185011772039442d89131886004a083c94312920d6c04c83670e3e057c62080d301c602a40ce86b3120e00a4072c863016e19ac10a8475127624fc2a6849281c7000c4a04061863e018204cc89901c6041c04c80a90c8a250c281894902120ab407280eb06c600a2084c92d020f0d74071cd53013302644a18107071e02640ec8123128614e40548c7303861b8c32e86290c6a226446a893f0a062e3c0c78151187606cc3f880d310c61d1c08d4099871e048c054810912861b8c0b583890d3e14e42a9855f0006250432289471132140c5c787ef0fe21fcc3fc87910e8e2e1c5e387a501c624b40ca86a7176e084457686c3026e04cc057860301320e6c18e8315058a34041a48277120d026635386c30c062ebc2c580af0f2212d41c8827d120e340418a831b065e23dc02c8509126e019c0bc84dd02a60b643cc8099083a068a091c1231286249444c8b8f06421fd2091c13f12860f1c091413f829e04fc6a588d4827f02a4496813f0289053e4a181239132048c49241458dc6251a09fc6b30722) (ReplayFast.packedGroup 6 0x19c428404d82020132007c00f0fad0306286849701d20ffa023c4fd008d02ee46f817311c502a60b5831106fa014c0e04045885a0bbc178826b0c4602a40578287008a02341358623027201bc44788a106f22c842608b1a808b09ac311808d008a04e40378beb10821d3405d40a984d6188c054826b0c4604e403788ab017e28b42608a2a8177024c0d540b98d46024c05c81ad0e9e210c1fb8415130d02e605f88df12ce261c1bc860b162a09e458040a98152294c13e8a46816b032c1ac826b05de02d40148d93033630f402f40b582ca09ac0a58033001a02c6131805e815b02dc05f8878815327fc50684c1142d028e29f86a317d620dc4208b9b0e9a06b409c88b1113a07e445f407f8d4614fc25988b10126229c45f862b08e201fa04fc88d113e22fc1bc812d0091025e04b8bba8137214444f888d016e0c3a01ec2a306f200f204ccced012f10cc4f3409586b2066a048c26b089202b4170408d8002294a039c6ab00e62124192400589660074002852080ab151430480b900a9022609c84b3032a1514605883710821e643a687d5035a106c00e4087896615143a287490e9e1e643e88843080e007463e86c280fb143c03e407f8aae1f6c3e3884908de114203ec15f183d01de13c827080eb1834038c0b705460d52037c06f1182183c454406f8c161834456406d8c1a0872035c3a5052a281a030c0a5038101766798a3c80b708243158c830442138c3e4884b0d35016635186a712ed015e28286970c560f2c195405589020b241a8404b800624ba024c6a30829011629f8543127100f61d389b280730e2411c402d86fe0cca014c3390469007629f822e80271514087401183aa015a003c9fd01da03c4082400381c6000c00986ed071e001c0168011071a00f401c8045018a000c35c80eb0026141c0248103005207240af8c1513ce0074556824302621862024c039005a000c01e800700260124025806d05561a346b58bbb02620eac06b80548093001c4a98963129a248c2a180b9017606541558d56807300b4001803d01d6004c2838007071e1bb4062810300220e3401c8049072e00a43d081c902be305439789e708c62ab433c80d301ce199423382bf05120a0407d80fd00a62b4c5388a9b04262a1a01cc011007a03ac00980030dda040c01680070d1a35ac2658131026a00e44b1404992c6253449180bb0d560aac02489350c56235c09d8956807300e44bb40559316266446280b909020c84213879d073100b61ae80028053040c0fb401180061b940094003928e004400180130a8e141c1c78029005a057c0e480588053151402a8011007a03ac009800700521b9c02d810301720784496405b802224ea014c6e70051015600880030026151c283838f00aa057c0e481df00b32fb44f386f5094e018202ac947005b00b444c8045060a2522016c545002200f400986e7005a22ac06a88be805b001c01e801100261b9c01480eb02060c841cd879d0e8e00b44c380b900ba2dfa016c03d0022151406a893a805315140708952804b0b7416f88048023000c01e80eb0026141c0038011018a00940e48d4102060e5c3ce892d0e36251a012c011008a00f40758013004a040c3738029128d00960038011018a011401e83970f3a00944618155013e26044e282f309950096009802500dd00a60098029118a227c0868d048053001c0258305024e25da012c03d00260c840aa839b0f3a1e7c38d8bc7076a09cc4b240118006004c283838f002207240ef8d3a8023251c009803d01d6000c022801100b22f144a44011833a151c25a86b3070e2f3c008855b0a8e12d40ce86b30a62103c20883870a0e007c61c8015188201545a6869900471a3c1de400380460114001803d01d6004c06f86e7004a01fc4a340258026151c47588ed00d6036a011c045007a0aac0fb4003807a011400980eb071e075c4f38003004600b4373802480470aac0148cf90a8a035446f40038026128c01282ab002603ac1c781d71852105c001802319f22234190807c807b00f4267803d00261b94022807100b6252403a80a280e30dc44a4406d917e2664147896e8073004c46289830a0a01d401c404b86d202ec4bb403d807a012c43180130392151c0af8bed0a0e18cc6cb8061828e0f0a025c03d10c6004c2a384b50ab60e3c0c5817d039a1bd4022804b00c225bc4cb88bf0e361e7437f4061800e031402d879d170e034202dc39500b30c8444c404b833a0aa201ec0130096016401e886280b3012c46a886300260744003892519f201c4060404b91aa01140778898808b001c492403d83a2021a016c007002600a4016800711ae223418288ec805b01b44b180ef118900a6003896111d603bc4614025800e239c07988be8047229c003894f01de237200fc1490135001e0018941004a004c2a3801f0ab60e3c02c816b0316001c011819d17d201dc37a40238026009402c818b000e040c00f894510c605ac4a385470a0e12d42ad892d032a1a9c38d83410f3a1edc483804b1a3e0e5c44c831d06460d9c1b688f712920d5c34f83c5169a0c5410083c905aa07b401182e30079008e20686c9088224dc1d58505090e2ec2003c013004a01640c5886302d6007c4a385470a0e156c37384a31a8225240e486a3113201141c1819d17d2034c003805b016e08ea003c007127e)) (q (ReplayFast.packedGroup 6 0x1bbc1d283a7073e006c18e800b004a22fc01280cb128214fc2598359006a039c461403580e20372005c6eb06be0d6400380cb12821bbc1d283a7073e006c18e80c50076002c010835f0c460d640c0813105de241c4cb853f01722662005c0c50dde1bac1af801b063a001c1cf83a7074a0d6401d80cb1282002c06d80170952047c08e809d187a00dc060401791862314453889500de012442087c3115602fc120400b818a006c18e8007073e0e9c1d286eb06b20d7c01d80cb128214fc25986ef008e047c08e800b187a00a401b8017092e241c01a888f115a228446388b3031e01ca01ac035114622bc03488b4806b1a8c0248837173622740fc8b931115005e08f803506be188c1ac830d0e02080c2f08017049623cc136404780360c7406284670ada126c254804711862314311807f0a3a241c30580450376028a023c6230302062409882ef029a241c00c806d133a260434b8989008e264200cc53f0172260c0498019131500ee06589410dd61bbc25289cd0c6601c408e80d30076008201ec4eb09d221b418c82d300a6030a01dc0651185001e003804a804b143c62d400786be0d6400380670dde1bac1d283a7073e006c062889900761514012891d110e25dc4cc8c6f17ca0c9a01dc907132e22140b382a313aa281c03180cd18522602012c35f06b2151402c803d0076009448d896f11060c9c3a7884306861b0a012c31d10c600942a2835f06b2035403c805d121d01e62838195147a0d045cd891506ee007c054890c807b15141af8359128200f448d896f11060c9c3a788430d86017e04a8000807b04e4431835f01ee241a003c6ef0dd60e7c062835906be001c00ac907132e25d444288eb007a2672003c0c5000e0d7c1ac801480bb182c1518254802b1bac00a899912de0174473401580b2005402f805d123a031c443405f921e031c437401590a6031c4664007874e03144a0800706b20054010c6eb133225bc45f827511cd005637786eb0a1e01e44918015133623a447c8970802b1bac4cc8b3b11cd001e4a086ef0dd60e941d3839f003603141ac835f0042188c04b835f019a0d6418e850f00f205740c0818902860bbc16e814d02c20244483805f002a029c003885510f202b41bd885d1451024618e818102620334048860b08c2327c5128a2905f221aa048c85b119a0244090891480430d7c1ac89410dde1bac1d3801b0042025e04b88c312ea23ac13a899c812f016404c80970136031e04983408137221c429827510dd0266466891d121e225409c8816812f026c46240218a1e01e423180211322258444288eb133a08245934021863a06041af83590a7a241c305813100b21b0c420874d00410156070888c8077188c04c82f3012d006e001892f003603141cf836106b20d7c1d383a507461bac4cb8975120e267401d88850196250402a88c3027209d447580dd00e22624311860d016a2992038c4a51611015648389970c66019c4c4862311d6183468c403b86be0acc483401b818a0154038804b073e0d641af83a7074a0e8c375803b019618cc25289cd023e250408e80c701a6019429e80c7015e006c09c80dd01cb024c47688cd035a2f940244065918a227c44a80dd0092027c4468837058a2d6443681b9113900ee01d805500960e9c61486eb07460d7c1ac839f00e21ae40628d8d057a0394565856d0a8a01940338ccf0302024c09881a90e9e210c04882a30092221a048c8cd10e22472032c8510546225201dc07100960d7c1d283a300aa0e9c61486eb06b20e7c2a486b9018a363415e89d901ca2b2c2b6803b00ca0244443837910dd0246151890680cb2374031885280770d7c1ac81650076007c0cd85fb18ea2a641228a0a807727640b7806511fe0d7c1ac89410272292c177814b1ac6096c129803b141616dc2ec809101ea216a072c6530caa2b3c6ad8acc80e301542a48003018a25f41cf835906be0e9c1d283a30dd625cc4b7891b185226644bf855700e2220c0658633094a250445f811f000a031c06e88e680e3031405b830f11ce019c5ec88be80ab1ae4062805500e2012c1cf835906be0e9c1d186eb0c4630d44c58967122a0de43058b1681c323141bc889e80e3015435c8003018a25f44c3839f06b20d7c1d186eb12de188c48d899906f2183c58b405580060314070807101ca0d641af83a707461bac02a80cb12821de425980e7111a23b446f88d901b6042c46b40e780ce0504455889f00d222c202ac6b90c46039c033818110a6237c098805481cf2144455848105ad039646d8067114901c607086b9018a05bc038804b073e0d641af83a7074a0e8c37580cb0c4625043bc813901c623b446680450171038e1af80e5122a182c07140e586be18246728077816a241a038c6b900060314072835f074e0e941d18623019a01dc43b89150c1601c203bc60917a633945898a2710b60bbc03b40e592f2065c43940e18d72000c06288e700ce22fc07081cd12fa261c1cf835f074a0e8c311891b0c1e038e05a8ce481c30314001897d130e220c1af83a70746355206dc50f01b5037e173828a81b7074466740d791c202ec61940d18c5611dc36240c992d2259c417896480db25744aa895100da2562062c6f10095001609c8545031e06a43a4874f0fa2210c64d800480cf0724287818305ce316a032c06510ea) (q (ReplayFast.packedGroup 6 0x162c3a387ef0f220cfc00b8195191a006c00c80b3017a09dc13e8133068e0d241b383a300120c9c006837b10ad002633b82b70d06189c4128785001215e43bb80410b4e07d417b82f904162c0a006c5370d4e140c69987f1170e1b0c0ff87470fde1e44009867b10f606546468019002209dc098800d001d008619f802104d60d92010c01f0d4e0cfc29b80071136140c69987f10e8e2e1c3618021064e219a010c1cb073e0082012c26b13d9008e003801f113500861358342800309ac000401f8d4e14dc0ca88990a0632345c78b9d0036004c00c87ef0fe204cc3c88b8717d6162c13b8b630691007660888d4803713ec00d40018156000200dc139003333046994017800e0014379401582be0362003c003000e24ba009c537076500464a0819503dd001e124800706b20014008899512ea004c47586e9132e044c442802903c5004e008801312c20d644ba8005132a14e40038c5902b60dd43a98b59004e1d1c3f78131064e22145e88268802700441ac8975000a2654003833906fe00b434f816301be1ba416d8997002a073c1488d0d0bc2004c482401582262212009c3a51a2500463748359125a001c0058011002600540e7802911aa0e040af8ba50382059461140158d4e06546af80171246261c0ad8375042e009c2ea8014802f06543538d5f0a8a35f441b884116b22ee462c8b290906254c4a0803f129d004e0e78339052200b45f182dd05b625041d28d0d0bc22ca468987f11afe240a008c00b0a8a001c19c8013002e004400c888310a635f41c081e502be070442080a51772144424188748033044c00c88e70a220e040f2815f00c1005e0e3801111ce044c42940118022220c43589e91af9004e005800706720dfc016823302c60b7416983a717c606140c089410a2201440098019002e214a00cc1131af615aa009c54516521fc43a38b87002631bc4414017859600e200ac67b02622ea44a040118d4e063c00983410e8a0ff4491400f9a860d22003c35f120e22640038946801b0bc417782db037d001e00586e906b224b40038944801700144a140079b022e3a002c003125e0d7c1ac80050de21bbc37583a7073e001c4cc899712de246c02c8545032a002c0658941096600344c383f7106e21045cd81f30e9a0ddc4c781af1246050409881d30041003606589410de218cc0078020801700141ac86f112de1bbc4cb85450dd60d7c48d8999074e0e7c44180b7061e239c193874f1086017c5f54005800a0d7c1ac800b0196250437586ef133a01644bb891d082a065430588410e9a1f0c006898b017e06bc120813913060044462400d8c66010c46240058dde251c37886ef06be001c1cf83a707461bac0058359000a188c06589410a7e0e9400a800d0132005c3058045010a02e409c8055053a224a006c0dd120e0034017802b0161005e00b81390031005637886ef06be001c1cf83a707461bac0058359000a188c0658941074a020403d80830782005403b807c802b17843518093002a006c00e8379119a02ec2f1860b164500764b38d5f121d006e2f0801b0c162c7458f86551629006e2f08b5315a1005629f84670936241c3058049106e21043e287c3019233cc06b88de800b032c4a08549094a18cc4e6800f000a25d4461827511d5003e4e684eb094a15240a0822301ba06f4026803116ad0016351853f0aae12cc0498099009220dc4208b9b0f321f542038005113e027c1bb82c510da2272002c01d19120012005c00b06be1bc437786eb002a241c444800f0c46033403a898c801f0d7c00a89070dd61bbc0058889016e0a8c1d283a7000e30a400d800f02f6281a00dc54906be005448386eb0dde002c44480b705461bc41d283a7000e143c2b9802319490056005835f06b21bc437786eb074e005431180cd0036182c08a8a128037244442f82c7122d0056005835f06b21bc437583a3074a0e9c1cf80071852005400f8941120e221c4628059027203da00ac283120e221c02c80c680170d7c37886ef074a0e9c0058623019a005448380ad194a21e442e8a12802b0d7c00586f10dde0e9c124860b019a188c2308a1280170d7c1ac86f10dde0e8c1d283a7000e30a4005800f003e05ec00a890710ca0a8c05b8a06802b250437786eb012e1a8c61485490aae226409c8015009203dc41b884110ea1f5400d801d0922103464340158272243c0ca8087184d002e1af83590de21bbc37583a3073e0a0c0058014804701ac05081fc80170e9c287846307460e7c141835f06b2024c0118049106e002c024883f104221043a6801301a22382011c8cd10b6016c48c401b8d4621fc2388057003621aa00fc08f0ab612d42838023003e022c02785130ace0bc41778804803705ac629400b90a633cc43740078096001c00d831d018a0e7c1d383a50dde0d7c005802501ba01c431180331212038c48d403380e2032c4a0813906be0d6405a819b01190096005816f0dd60d7c1ac80070196250437783a5074e0e7c00d80c50042009401a894b120e188c0b78989008a183468b8033019d00d60128623027205bc01a801911da25dc02c898b0ab2022200cc6230132011400c403582de12a4483811f0c1600cc68b4025827214fc18e8549094a273408f811d015e00f400288eb12c2322c4ba4005827214fc02c80e50ab20012005c007018a) (ReplayFast.packedGroup 2 0x300020d844974001928e002c003800500020d6437b4001925a001c00286f704920cfc13583650002001c4a44001803a002419c833f0a6e057c0e3801512822ca43f88b8700022faa004c0250a6e1a9c00f80070042008c2818d330fe22e1c36186070026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19556 : (runProg 6 (evenMask 217) (s19556,get4 s19556 0) p19556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h64 h78 h87 h90 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4409 u23 23) u60 60) u87 87) u124 124)
  have u81 := (R (R (R (R Z4410 u23 23) u60 60) u87 87) u124 124)
  have u33 := (R (R (R (R Z4411 u23 23) u60 60) u87 87) u124 124)
  have u97 := (R (R (R (R Z4412 u23 23) u60 60) u87 87) u124 124)
  have u14 := (R (R (R (R (R Z5112 u23 23) u60 60) u78 78) u87 87) u124 124)
  have good : Claims4 f s19556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z971,(R Z6917 u16 16),Z971,Z971⟩,Z1886,(R u113 Z2726 113)⟩,⟨⟨Z184,(R (R Z4895 u60 60) u124 124),Z184,Z184⟩,⟨(R u94 Z1123 94),(R Z7308 u16 16),(R u94 Z1123 94),(R u94 Z1123 94)⟩,Z2065,(R (R Z2968 u26 26) u60 60)⟩,⟨⟨Z380,(R (R Z5405 u60 60) u124 124),Z380,Z380⟩,⟨Z1385,Z7464,Z1385,Z1385⟩,(R u43 Z2247 43),Z3319⟩,⟨⟨Z612,(R (R Z5814 u60 60) u124 124),Z612,Z612⟩,Z1608,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3559⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1000,Z6967,Z1000,Z1000⟩,Z1956,Z2782⟩,⟨⟨(R u65 Z226 65),Z5010,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1216,(R Z7327 u16 16),Z1216,Z1216⟩,Z2088,(R u107 Z3045 107)⟩,⟨⟨Z406,(R (R Z5522 u23 23) u87 87),Z406,Z406⟩,⟨Z1419,Z7813,Z1419,Z1419⟩,(R u45 Z2312 45),Z3382⟩,⟨⟨(R u109 Z664 109),Z6008,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u94 Z1662 94),(R u113 Z2556 113),Z3617⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨Z1025,(R Z7173 u16 16),Z1025,Z1025⟩,Z1990,(R Z2838 u87 87)⟩,⟨⟨Z270,Z5052,Z270,Z270⟩,⟨(R Z1252 u87 87),(R Z7348 u16 16),(R Z1252 u87 87),(R Z1252 u87 87)⟩,Z2175,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z489,(R (R (R (R Z5574 u23 23) u60 60) u87 87) u124 124),Z489,Z489⟩,Z1477,(R u45 Z2337 45),Z3433⟩,⟨⟨Z775,(R Z6288 u16 16),Z775,Z775⟩,(R Z1779 u97 97),Z2628,Z3675⟩⟩,⟨⟨⟨Z158,(R (R Z4820 u23 23) u87 87),Z158,Z158⟩,⟨(R (R Z1068 u17 17) u23 23),Z7234,(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,Z2043,(R u128 Z2877 128)⟩,⟨⟨Z331,(R (R Z5295 u60 60) u124 124),Z331,Z331⟩,⟨(R u90 Z1342 90),(R Z7389 u16 16),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u43 Z2223 43),Z3263⟩,⟨⟨(R u107 Z547 107),(R (R Z5705 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u94 (R u90 Z1558 90) 94),(R u109 (R u107 Z2421 107) 109),Z3493⟩,⟨⟨Z895,(R Z6775 u16 16),Z895,Z895⟩,Z1856,(R Z2679 u124 124),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3799,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z986 u81 81),(R Z6921 u16 16),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u45 Z1892 45),Z2748⟩,⟨⟨Z188,Z4903,Z188,Z188⟩,⟨(R u94 Z1132 94),(R Z7313 u16 16),(R u94 Z1132 94),(R u94 Z1132 94)⟩,Z2069,(R u90 Z2979 90)⟩,⟨⟨Z387,(R (R Z5429 u23 23) u87 87),Z387,Z387⟩,⟨Z1395,Z7549,Z1395,Z1395⟩,(R u107 Z2270 107),Z3326⟩,⟨⟨Z616,(R (R Z5835 u60 60) u124 124),Z616,Z616⟩,Z1617,(R u49 Z2525 49),Z3581⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,Z7012,Z1005,Z1005⟩,Z1966,Z2787⟩,⟨⟨(R u65 Z233 65),Z5032,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1220,(R Z7332 u16 16),Z1220,Z1220⟩,Z2093,(R u45 Z3119 45)⟩,⟨⟨(R u65 Z437 65),(R (R Z5537 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1437 u26 26) u60 60),(R u109 Z2317 109),Z3390⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R Z6234 u16 16),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,(R u128 Z1669 128),(R u49 Z2576 49),Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1030,(R Z7177 u16 16),Z1030,Z1030⟩,Z1994,Z2843⟩,⟨⟨(R Z294 u78 78),(R (R Z5194 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1275 u17 17) u26 26),(R Z7355 u16 16),(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,Z2201,(R u94 Z3193 94)⟩,⟨⟨(R u90 Z505 90),(R (R (R (R Z5585 u23 23) u60 60) u87 87) u124 124),(R u90 Z505 90),(R u90 Z505 90)⟩,(R Z1491 u30 30),(R u109 Z2357 109),Z3454⟩,⟨⟨Z810,Z6742,Z810,Z810⟩,Z1784,(R Z2650 u60 60),Z3684⟩⟩,⟨⟨⟨Z162,Z4838,Z162,Z162⟩,⟨(R Z1093 u81 81),(R Z7294 u16 16),(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2050,(R u128 Z2881 128)⟩,⟨⟨(R Z352 u87 87),Z5308,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z7401,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,(R u107 Z2229 107),(R u128 Z3299 128)⟩,⟨⟨(R u107 Z556 107),(R (R Z5735 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1573,(R (R Z2458 u16 16) u64 64),Z3500⟩,⟨⟨(R u90 Z920 90),Z6812,(R u90 Z920 90),(R u90 Z920 90)⟩,Z1866,(R u49 Z2687 49),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,(R Z6927 u16 16),Z991,Z991⟩,(R u109 Z1925 109),Z2755⟩,⟨⟨Z193,Z4943,Z193,Z193⟩,⟨(R u94 Z1138 94),(R Z7317 u16 16),(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z2077,Z2999⟩,⟨⟨Z393,Z5463,Z393,Z393⟩,⟨Z1407,Z7647,Z1407,Z1407⟩,(R u107 Z2277 107),Z3352⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z5850 u60 60) u124 124),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,Z1630,(R u49 Z2530 49),Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1016,(R Z7053 u16 16),Z1016,Z1016⟩,Z1976,(R Z2810 u23 23)⟩,⟨⟨(R u14 Z249 14),(R (R Z5039 u60 60) u124 124),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1243,(R Z7337 u16 16),Z1243,Z1243⟩,Z2097,(R u109 Z3139 109)⟩,⟨⟨Z459,(R (R Z5551 u23 23) u87 87),Z459,Z459⟩,(R u90 Z1442 90),(R u109 Z2328 109),Z3397⟩,⟨⟨Z724,(R Z6244 u16 16),Z724,Z724⟩,(R Z1755 u33 33),(R u113 Z2602 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4748 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1034,(R Z7183 u16 16),Z1034,Z1034⟩,Z2017,Z2853⟩,⟨⟨(R Z299 u78 78),(R (R Z5224 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u90 Z1281 90),(R Z7372 u16 16),(R u90 Z1281 90),(R u90 Z1281 90)⟩,Z2205,(R u94 Z3204 94)⟩,⟨⟨(R u43 Z519 43),Z5678,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u94 Z1499 94),(R u109 Z2363 109),Z3460⟩,⟨⟨Z821,(R Z6765 u16 16),Z821,Z821⟩,(R u107 Z1819 107),(R Z2654 u60 60),Z3710⟩⟩,⟨⟨⟨Z166,Z4858,Z166,Z166⟩,⟨Z1099,(R Z7299 u16 16),Z1099,Z1099⟩,Z2055,(R u128 Z2886 128)⟩,⟨⟨Z359,(R (R Z5324 u60 60) u124 124),Z359,Z359⟩,⟨(R u94 (R u90 Z1351 90) 94),Z7415,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,(R u107 Z2234 107),(R u128 Z3310 128)⟩,⟨⟨Z579,Z5748,Z579,Z579⟩,Z1579,(R u128 Z2481 128),Z3519⟩,⟨⟨(R u90 Z927 90),Z6857,(R u90 Z927 90),(R u90 Z927 90)⟩,Z1877,(R u49 Z2700 49),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z996,Z6933,Z996,Z996⟩,Z1949,Z2772⟩,⟨⟨(R u1 Z201 1),(R (R (R (R Z4976 u23 23) u60 60) u87 87) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1201,(R Z7322 u16 16),Z1201,Z1201⟩,Z2081,(R u107 Z3037 107)⟩,⟨⟨Z402,(R (R Z5491 u60 60) u124 124),Z402,Z402⟩,⟨Z1411,Z7755,Z1411,Z1411⟩,(R u45 Z2306 45),Z3372⟩,⟨⟨(R u109 Z657 109),(R (R Z5870 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,(R (R Z1650 u16 16) u64 64),(R u113 Z2550 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1020,(R Z7057 u16 16),Z1020,Z1020⟩,Z1985,Z2830⟩,⟨⟨(R u14 Z262 14),(R (R Z5044 u60 60) u124 124),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1248 u87 87),(R Z7341 u16 16),(R Z1248 u87 87),(R Z1248 u87 87)⟩,(R u109 (R u107 Z2141 107) 109),Z3158⟩,⟨⟨(R u14 Z472 14),(R (R Z5560 u23 23) u87 87),(R u14 Z472 14),(R u14 Z472 14)⟩,(R u90 Z1451 90),(R u45 (R u14 Z2333 14) 45),Z3417⟩,⟨⟨Z750,(R Z6252 u16 16),Z750,Z750⟩,Z1770,(R u113 Z2613 113),Z3654⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4796 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1040,Z7190,Z1040,Z1040⟩,Z2032,(R u128 Z2871 128)⟩,⟨⟨(R Z321 u23 23),(R (R Z5265 u60 60) u124 124),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z7379 u16 16),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,(R u43 Z2214 43),(R Z3235 u64 64)⟩,⟨⟨(R u43 Z530 43),Z5691,(R u43 Z530 43),(R u43 Z530 43)⟩,(R u94 (R u90 Z1546 90) 94),(R u45 (R u43 Z2395 43) 45),Z3465⟩,⟨⟨(R Z826 u78 78),(R Z6769 u16 16),(R Z826 u78 78),(R Z826 u78 78)⟩,Z1837,(R Z2675 u124 124),Z3716⟩⟩,⟨⟨⟨Z176,Z4881,Z176,Z176⟩,⟨Z1107,(R Z7303 u16 16),Z1107,Z1107⟩,Z2060,Z2942⟩,⟨⟨(R Z374 u16 16),(R (R Z5339 u23 23) u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1361,Z7429,Z1361,Z1361⟩,(R u107 Z2241 107),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R Z590 u16 16),(R (R Z5765 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1588,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3546⟩,⟨⟨(R (R Z958 u17 17) u23 23),Z6871,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,Z1882,(R u113 Z2718 113),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z983 u81 81) u87 87),(R Z6918 u16 16),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,Z1888,Z2734⟩,⟨⟨Z185,(R (R Z4898 u60 60) u124 124),Z185,Z185⟩,⟨Z1124,(R Z7309 u16 16),Z1124,Z1124⟩,Z2066,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨Z381,(R (R Z5412 u60 60) u124 124),Z381,Z381⟩,⟨Z1388,Z7502,Z1388,Z1388⟩,(R u43 Z2249 43),Z3320⟩,⟨⟨Z613,(R (R Z5815 u60 60) u124 124),Z613,Z613⟩,Z1610,Z2522,Z3560⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1002,Z6978,Z1002,Z1002⟩,Z1962,Z2784⟩,⟨⟨(R u65 Z227 65),Z5011,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1217,(R Z7328 u16 16),Z1217,Z1217⟩,Z2089,(R u45 Z3108 45)⟩,⟨⟨(R u1 Z414 1),(R (R Z5528 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,Z7823,Z1430,Z1430⟩,(R u109 Z2313 109),Z3384⟩,⟨⟨(R Z665 u78 78),(R Z6170 u16 16),(R Z665 u78 78),(R Z665 u78 78)⟩,(R u128 (R u94 Z1664 94) 128),(R u113 Z2557 113),Z3618⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1026,(R Z7174 u16 16),Z1026,Z1026⟩,Z1991,(R Z2839 u87 87)⟩,⟨⟨Z277,(R (R Z5054 u60 60) u124 124),Z277,Z277⟩,⟨Z1253,(R Z7349 u16 16),Z1253,Z1253⟩,Z2176,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u90 Z499 90),(R (R (R (R Z5578 u23 23) u60 60) u87 87) u124 124),(R u90 Z499 90),(R u90 Z499 90)⟩,Z1483,(R u45 (R u14 Z2338 14) 45),Z3434⟩,⟨⟨Z776,(R Z6715 u16 16),Z776,Z776⟩,(R Z1780 u97 97),Z2640,Z3677⟩⟩,⟨⟨⟨Z159,(R (R (R (R Z4823 u23 23) u60 60) u87 87) u124 124),Z159,Z159⟩,⟨(R (R Z1089 u81 81) u87 87),Z7251,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,Z2044,Z2878⟩,⟨⟨Z333,(R (R Z5300 u60 60) u124 124),Z333,Z333⟩,⟨(R u90 Z1343 90),(R Z7390 u16 16),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u43 Z2224 43),(R u128 Z3292 128)⟩,⟨⟨(R u107 Z548 107),(R (R Z5706 u60 60) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u94 (R u90 Z1563 90) 94),Z2435,Z3495⟩,⟨⟨(R Z906 u17 17),(R Z6777 u16 16),(R Z906 u17 17),(R Z906 u17 17)⟩,Z1859,(R Z2680 u124 124),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R Z6922 u16 16),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,(R Z1913 u33 33),Z2749⟩,⟨⟨Z189,Z4930,Z189,Z189⟩,⟨Z1133,(R Z7314 u16 16),Z1133,Z1133⟩,Z2070,(R u90 Z2982 90)⟩,⟨⟨Z389,Z5443,Z389,Z389⟩,⟨Z1397,Z7570,Z1397,Z1397⟩,(R u107 Z2272 107),Z3327⟩,⟨⟨Z617,(R (R Z5836 u60 60) u124 124),Z617,Z617⟩,(R Z1619 u87 87),(R u49 Z2527 49),Z3582⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1007,Z7018,Z1007,Z1007⟩,Z1967,Z2795⟩,⟨⟨(R u65 Z237 65),(R (R Z5033 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1221,(R Z7333 u16 16),Z1221,Z1221⟩,Z2094,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z440 65),(R (R Z5538 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1439 u26 26) u60 60),(R u109 Z2324 109),Z3392⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z6235 u16 16),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,Z1731,(R u49 Z2579 49),Z3633⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1031,(R Z7178 u16 16),Z1031,Z1031⟩,Z1995,Z2844⟩,⟨⟨Z296,(R (R Z5205 u60 60) u124 124),Z296,Z296⟩,⟨(R (R Z1276 u17 17) u26 26),(R Z7356 u16 16),(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,Z2202,(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨(R Z507 u78 78),(R (R Z5586 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u94 Z1493 94),(R u109 Z2358 109),Z3455⟩,⟨⟨Z811,(R Z6748 u16 16),Z811,Z811⟩,(R u43 Z1789 43),Z2651,Z3691⟩⟩,⟨⟨⟨Z163,(R (R Z4846 u60 60) u124 124),Z163,Z163⟩,⟨Z1095,(R Z7295 u16 16),Z1095,Z1095⟩,Z2052,(R u128 Z2883 128)⟩,⟨⟨Z353,(R (R Z5310 u60 60) u124 124),Z353,Z353⟩,⟨(R u90 Z1348 90),Z7406,(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u107 Z2230 107),(R u128 Z3300 128)⟩,⟨⟨(R u107 Z557 107),(R (R Z5740 u60 60) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1575,(R (R Z2459 u16 16) u64 64),Z3503⟩,⟨⟨(R u90 Z923 90),Z6823,(R u90 Z923 90),(R u90 Z923 90)⟩,Z1869,(R u49 Z2688 49),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,(R Z6928 u16 16),Z992,Z992⟩,(R u109 Z1931 109),Z2757⟩,⟨⟨Z194,(R (R Z4949 u60 60) u124 124),Z194,Z194⟩,⟨(R u94 Z1139 94),(R Z7318 u16 16),(R u94 Z1139 94),(R u94 Z1139 94)⟩,Z2078,(R u43 Z3011 43)⟩,⟨⟨Z395,(R (R Z5478 u60 60) u124 124),Z395,Z395⟩,⟨Z1408,Z7648,Z1408,Z1408⟩,(R u45 Z2299 45),Z3353⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z5854 u60 60) u124 124),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,(R (R Z1646 u16 16) u30 30),(R u49 Z2531 49),Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1017,(R Z7054 u16 16),Z1017,Z1017⟩,Z1981,Z2819⟩,⟨⟨(R u14 Z255 14),Z5040,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1244,(R Z7338 u16 16),Z1244,Z1244⟩,(R u45 (R u43 Z2103 43) 45),(R u109 Z3147 109)⟩,⟨⟨(R u14 Z460 14),(R (R Z5552 u23 23) u87 87),(R u14 Z460 14),(R u14 Z460 14)⟩,Z1445,(R u45 Z2330 45),Z3399⟩,⟨⟨(R Z746 u16 16),(R Z6246 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1756 u33 33),(R u113 Z2603 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4781 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1036,(R Z7184 u16 16),Z1036,Z1036⟩,Z2018,Z2856⟩,⟨⟨Z300,(R (R Z5225 u23 23) u87 87),Z300,Z300⟩,⟨(R u90 Z1283 90),(R Z7374 u16 16),(R u90 Z1283 90),(R u90 Z1283 90)⟩,Z2206,Z3211⟩,⟨⟨(R u43 Z521 43),(R (R Z5684 u60 60) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,(R u94 Z1500 94),(R u45 (R u43 Z2383 43) 45),Z3462⟩,⟨⟨Z822,(R Z6766 u16 16),Z822,Z822⟩,(R u107 Z1827 107),Z2667,Z3712⟩⟩,⟨⟨⟨Z167,(R (R Z4865 u60 60) u124 124),Z167,Z167⟩,⟨Z1101,(R Z7300 u16 16),Z1101,Z1101⟩,Z2056,Z2889⟩,⟨⟨Z360,(R (R Z5329 u23 23) u87 87),Z360,Z360⟩,⟨(R u94 (R u90 Z1352 90) 94),Z7419,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,(R u107 Z2238 107),(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R Z586 u16 16),Z5749,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1582,Z2483,Z3521⟩,⟨⟨(R Z932 u81 81),Z6863,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1878,(R u113 Z2708 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,Z6934,Z997,Z997⟩,Z1950,Z2776⟩,⟨⟨(R u1 Z206 1),(R (R Z4978 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1212,(R Z7324 u16 16),Z1212,Z1212⟩,Z2084,(R u107 Z3041 107)⟩,⟨⟨Z403,(R (R Z5503 u60 60) u124 124),Z403,Z403⟩,⟨Z1412,Z7799,Z1412,Z1412⟩,(R u45 Z2309 45),Z3375⟩,⟨⟨(R u109 Z659 109),Z5871,(R u109 Z659 109),(R u109 Z659 109)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u113 Z2551 113),Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1021,(R Z7066 u16 16),Z1021,Z1021⟩,Z1986,Z2834⟩,⟨⟨Z263,Z5045,Z263,Z263⟩,⟨(R Z1249 u87 87),(R Z7343 u16 16),(R Z1249 u87 87),(R Z1249 u87 87)⟩,Z2155,Z3163⟩,⟨⟨(R u14 Z477 14),(R (R (R (R Z5563 u23 23) u60 60) u87 87) u124 124),(R u14 Z477 14),(R u14 Z477 14)⟩,(R u90 Z1453 90),(R u45 Z2334 45),Z3418⟩,⟨⟨Z772,(R Z6278 u16 16),Z772,Z772⟩,Z1772,(R u113 Z2614 113),Z3670⟩⟩,⟨⟨⟨Z139,(R (R Z4810 u60 60) u124 124),Z139,Z139⟩,⟨Z1041,Z7192,Z1041,Z1041⟩,Z2035,Z2873⟩,⟨⟨(R Z323 u23 23),(R (R Z5274 u60 60) u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z7381 u16 16),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,(R u43 Z2217 43),(R Z3236 u64 64)⟩,⟨⟨(R u43 Z531 43),(R (R Z5695 u60 60) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u94 (R u90 Z1550 90) 94),(R u109 (R u107 Z2409 107) 109),Z3467⟩,⟨⟨(R Z827 u78 78),(R Z6772 u16 16),(R Z827 u78 78),(R Z827 u78 78)⟩,Z1849,(R Z2676 u124 124),Z3718⟩⟩,⟨⟨⟨Z178,Z4882,Z178,Z178⟩,⟨Z1108,(R Z7304 u16 16),Z1108,Z1108⟩,Z2061,Z2946⟩,⟨⟨(R Z377 u16 16),(R (R Z5360 u60 60) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1362,Z7430,Z1362,Z1362⟩,(R u43 Z2243 43),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R Z591 u16 16),Z5775,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1591,(R u113 Z2506 113),Z3553⟩,⟨⟨(R (R Z959 u17 17) u23 23),Z6872,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,Z1883,(R u113 Z2719 113),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3795,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z984 u81 81) u87 87),(R Z6919 u16 16),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,Z1889,Z2736⟩,⟨⟨Z186,(R (R Z4901 u60 60) u124 124),Z186,Z186⟩,⟨(R u94 Z1126 94),(R Z7310 u16 16),(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z2067,(R Z2971 u26 26)⟩,⟨⟨Z382,(R (R Z5415 u60 60) u124 124),Z382,Z382⟩,⟨Z1391,Z7507,Z1391,Z1391⟩,(R u43 Z2251 43),Z3321⟩,⟨⟨Z614,(R (R Z5825 u60 60) u124 124),Z614,Z614⟩,Z1611,(R u49 Z2523 49),Z3561⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3842,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1003,Z6988,Z1003,Z1003⟩,Z1964,Z2785⟩,⟨⟨(R u65 Z231 65),(R (R Z5018 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1218,(R Z7329 u16 16),Z1218,Z1218⟩,Z2090,(R u45 Z3113 45)⟩,⟨⟨(R u1 Z423 1),(R (R (R (R Z5529 u23 23) u60 60) u87 87) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1434 u26 26),(R u109 Z2315 109),Z3385⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R Z6172 u16 16),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,(R u128 (R u94 Z1666 94) 128),(R u113 Z2558 113),Z3619⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1027,(R Z7175 u16 16),Z1027,Z1027⟩,Z1992,Z2840⟩,⟨⟨Z285,(R (R Z5055 u60 60) u124 124),Z285,Z285⟩,⟨Z1254,(R Z7350 u16 16),Z1254,Z1254⟩,Z2177,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z500,(R (R (R (R Z5581 u23 23) u60 60) u87 87) u124 124),Z500,Z500⟩,(R Z1489 u30 30),(R u45 (R u14 Z2339 14) 45),Z3451⟩,⟨⟨Z808,Z6725,Z808,Z808⟩,(R Z1781 u97 97),Z2647,Z3680⟩⟩,⟨⟨⟨Z160,(R (R Z4824 u23 23) u87 87),Z160,Z160⟩,⟨(R (R Z1090 u81 81) u87 87),Z7253,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,Z2046,Z2879⟩,⟨⟨Z335,(R (R Z5304 u60 60) u124 124),Z335,Z335⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z7393 u16 16),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,(R u43 Z2225 43),(R u128 Z3293 128)⟩,⟨⟨(R u107 Z551 107),(R (R Z5722 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u94 (R Z1569 u78 78) 94),(R Z2456 u64 64),Z3496⟩,⟨⟨(R (R Z907 u17 17) u26 26),Z6787,(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,Z1862,Z2681,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,(R Z6925 u16 16),Z989,Z989⟩,(R u109 Z1918 109),Z2750⟩,⟨⟨Z190,(R (R Z4934 u60 60) u124 124),Z190,Z190⟩,⟨(R u94 Z1135 94),(R Z7315 u16 16),(R u94 Z1135 94),(R u94 Z1135 94)⟩,Z2072,(R u90 Z2991 90)⟩,⟨⟨Z391,(R (R Z5451 u60 60) u124 124),Z391,Z391⟩,⟨Z1398,Z7574,Z1398,Z1398⟩,(R u107 Z2273 107),Z3328⟩,⟨⟨Z618,Z5837,Z618,Z618⟩,(R Z1620 u87 87),(R u49 Z2528 49),Z3583⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1008,Z7032,Z1008,Z1008⟩,Z1969,Z2808⟩,⟨⟨(R u65 Z239 65),Z5034,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1224 u23 23),(R Z7335 u16 16),(R Z1224 u23 23),(R Z1224 u23 23)⟩,Z2095,(R u109 Z3134 109)⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5539 u23 23) u60 60) u87 87) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u90 Z1440 90),(R u109 Z2326 109),Z3393⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R Z6236 u16 16),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,Z1742,(R u49 Z2588 49),Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1032,(R Z7181 u16 16),Z1032,Z1032⟩,Z1996,Z2847⟩,⟨⟨(R Z297 u78 78),(R (R Z5219 u60 60) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1278 u17 17) u26 26),(R Z7357 u16 16),(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,Z2203,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨Z512,(R (R Z5660 u60 60) u124 124),Z512,Z512⟩,(R u94 Z1496 94),(R u109 Z2360 109),Z3456⟩,⟨⟨Z812,Z6758,Z812,Z812⟩,(R u107 Z1815 107),(R Z2652 u60 60),Z3707⟩⟩,⟨⟨⟨Z164,Z4848,Z164,Z164⟩,⟨Z1096,(R Z7296 u16 16),Z1096,Z1096⟩,Z2053,(R u128 Z2884 128)⟩,⟨⟨Z354,(R (R Z5311 u60 60) u124 124),Z354,Z354⟩,⟨(R u90 Z1349 90),Z7408,(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u107 Z2232 107),(R u128 Z3304 128)⟩,⟨⟨(R u107 Z558 107),(R (R Z5744 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1576,(R u128 Z2478 128),Z3506⟩,⟨⟨(R u90 Z924 90),Z6833,(R u90 Z924 90),(R u90 Z924 90)⟩,Z1873,(R u49 Z2693 49),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3817,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z993,(R Z6929 u16 16),Z993,Z993⟩,(R Z1939 u97 97),Z2762⟩,⟨⟨(R u1 Z195 1),(R (R Z4963 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 Z1141 94),(R Z7320 u16 16),(R u94 Z1141 94),(R u94 Z1141 94)⟩,Z2079,(R u43 Z3016 43)⟩,⟨⟨Z398,(R (R Z5485 u60 60) u124 124),Z398,Z398⟩,⟨Z1409,Z7663,Z1409,Z1409⟩,(R u45 Z2300 45),Z3357⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z5866 u60 60) u124 124),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u49 Z2532 49),Z3595⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,(R Z7055 u16 16),Z1018,Z1018⟩,Z1982,Z2821⟩,⟨⟨(R u14 Z258 14),Z5041,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1246,(R Z7339 u16 16),Z1246,Z1246⟩,(R u109 (R u107 Z2129 107) 109),(R u109 Z3150 109)⟩,⟨⟨(R u14 Z466 14),(R (R Z5555 u23 23) u87 87),(R u14 Z466 14),(R u14 Z466 14)⟩,Z1447,(R u45 Z2331 45),Z3412⟩,⟨⟨(R Z747 u16 16),(R Z6248 u16 16),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1768,(R u113 Z2604 113),Z3652⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4782,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1037,(R Z7185 u16 16),Z1037,Z1037⟩,Z2020,Z2859⟩,⟨⟨Z309,(R (R (R (R Z5232 u23 23) u60 60) u87 87) u124 124),Z309,Z309⟩,⟨(R u90 Z1284 90),(R Z7377 u16 16),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u43 Z2212 43),(R Z3232 u64 64)⟩,⟨⟨(R u43 Z522 43),Z5685,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u94 Z1501 94),(R u45 (R u43 Z2393 43) 45),Z3463⟩,⟨⟨Z823,(R Z6767 u16 16),Z823,Z823⟩,(R u107 Z1828 107),Z2670,Z3713⟩⟩,⟨⟨⟨Z172,(R (R Z4873 u60 60) u124 124),Z172,Z172⟩,⟨Z1102,(R Z7301 u16 16),Z1102,Z1102⟩,Z2058,(R u49 Z2898 49)⟩,⟨⟨Z365,(R (R Z5330 u23 23) u87 87),Z365,Z365⟩,⟨(R u90 Z1357 90),Z7424,(R u90 Z1357 90),(R u90 Z1357 90)⟩,(R u107 Z2239 107),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R Z587 u16 16),(R (R Z5750 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1584,(R u49 Z2490 49),Z3522⟩,⟨⟨Z956,Z6869,Z956,Z956⟩,Z1879,(R u113 Z2713 113),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,Z6942,Z998,Z998⟩,Z1953,Z2777⟩,⟨⟨(R u65 Z221 65),(R (R Z4999 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1214,(R Z7325 u16 16),Z1214,Z1214⟩,Z2086,(R u107 Z3042 107)⟩,⟨⟨Z404,(R (R Z5507 u60 60) u124 124),Z404,Z404⟩,⟨Z1413,Z7804,Z1413,Z1413⟩,(R u45 Z2310 45),Z3378⟩,⟨⟨(R u109 Z660 109),(R (R Z5872 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u94 Z1653 94),(R u113 Z2552 113),Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1022,Z7068,Z1022,Z1022⟩,Z1987,(R Z2836 u87 87)⟩,⟨⟨(R u14 Z264 14),(R (R Z5048 u60 60) u124 124),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1250 u87 87),(R Z7346 u16 16),(R Z1250 u87 87),(R Z1250 u87 87)⟩,Z2170,(R Z3179 u64 64)⟩,⟨⟨(R Z483 u26 26),(R (R Z5568 u23 23) u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,(R Z1464 u124 124),(R u45 Z2335 45),Z3420⟩,⟨⟨Z773,(R Z6281 u16 16),Z773,Z773⟩,Z1774,(R u113 Z2616 113),Z3671⟩⟩,⟨⟨⟨Z141,Z4811,Z141,Z141⟩,⟨Z1042,Z7232,Z1042,Z1042⟩,Z2038,(R u128 Z2874 128)⟩,⟨⟨Z328,(R (R Z5282 u60 60) u124 124),Z328,Z328⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z7386 u16 16),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,(R u43 Z2218 43),Z3237⟩,⟨⟨(R u107 Z542 107),Z5696,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u94 (R u90 Z1552 90) 94),(R u109 (R u107 Z2419 107) 109),Z3488⟩,⟨⟨(R Z829 u78 78),(R Z6773 u16 16),(R Z829 u78 78),(R Z829 u78 78)⟩,Z1850,Z2677,Z3721⟩⟩,⟨⟨⟨Z179,Z4884,Z179,Z179⟩,⟨Z1111,(R Z7305 u16 16),Z1111,Z1111⟩,Z2062,Z2952⟩,⟨⟨(R Z378 u16 16),(R (R Z5370 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1365,Z7448,Z1365,Z1365⟩,(R u43 Z2244 43),Z3317⟩,⟨⟨Z593,(R (R Z5783 u60 60) u124 124),Z593,Z593⟩,Z1604,(R u113 Z2507 113),Z3555⟩,⟨⟨(R Z960 u17 17),(R Z6885 u16 16),(R Z960 u17 17),(R Z960 u17 17)⟩,Z1884,(R u113 Z2720 113),Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3797,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z985 u81 81) u87 87),(R Z6920 u16 16),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,Z1890,Z2743⟩,⟨⟨Z187,(R (R Z4902 u60 60) u124 124),Z187,Z187⟩,⟨Z1127,(R Z7312 u16 16),Z1127,Z1127⟩,Z2068,(R (R Z2972 u26 26) u60 60)⟩,⟨⟨Z385,(R (R (R (R Z5428 u23 23) u60 60) u87 87) u124 124),Z385,Z385⟩,⟨Z1394,Z7526,Z1394,Z1394⟩,(R u107 Z2269 107),Z3324⟩,⟨⟨Z615,(R (R Z5832 u60 60) u124 124),Z615,Z615⟩,Z1614,(R u49 Z2524 49),Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1004,Z6997,Z1004,Z1004⟩,Z1965,Z2786⟩,⟨⟨(R u65 Z232 65),(R (R Z5026 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1219,(R Z7330 u16 16),Z1219,Z1219⟩,Z2092,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z434 65),(R (R Z5532 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1435 u26 26) u60 60),(R u109 Z2316 109),Z3388⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z6233 u16 16),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,(R u128 (R u94 Z1667 94) 128),Z2575,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1028,(R Z7176 u16 16),Z1028,Z1028⟩,Z1993,Z2841⟩,⟨⟨Z286,Z5056,Z286,Z286⟩,⟨Z1267,(R Z7354 u16 16),Z1267,Z1267⟩,Z2178,(R u128 (R u94 Z3188 94) 128)⟩,⟨⟨(R u90 Z501 90),(R (R (R (R Z5584 u23 23) u60 60) u87 87) u124 124),(R u90 Z501 90),(R u90 Z501 90)⟩,(R Z1490 u30 30),(R u109 Z2356 109),Z3452⟩,⟨⟨Z809,(R Z6732 u16 16),Z809,Z809⟩,(R Z1782 u97 97),(R Z2649 u60 60),Z3682⟩⟩,⟨⟨⟨Z161,(R (R Z4825 u23 23) u87 87),Z161,Z161⟩,⟨(R (R Z1091 u81 81) u87 87),(R Z7293 u16 16),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,Z2049,(R u128 Z2880 128)⟩,⟨⟨(R Z349 u87 87),(R (R Z5307 u60 60) u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u94 (R u90 Z1345 90) 94),Z7399,(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,(R u107 Z2228 107),(R u128 Z3298 128)⟩,⟨⟨(R u107 Z554 107),(R (R Z5729 u60 60) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1572,(R Z2457 u16 16),Z3498⟩,⟨⟨(R (R Z908 u17 17) u26 26),Z6800,(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,Z1863,(R u49 Z2682 49),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,(R Z6926 u16 16),Z990,Z990⟩,(R u109 Z1924 109),Z2754⟩,⟨⟨Z192,Z4935,Z192,Z192⟩,⟨(R u94 Z1136 94),(R Z7316 u16 16),(R u94 Z1136 94),(R u94 Z1136 94)⟩,Z2076,(R u90 Z2992 90)⟩,⟨⟨Z392,(R (R Z5461 u60 60) u124 124),Z392,Z392⟩,⟨Z1404,Z7608,Z1404,Z1404⟩,(R u107 Z2275 107),Z3351⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5847 u60 60) u124 124),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z1625,(R u49 Z2529 49),Z3585⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1009,(R Z7037 u16 16),Z1009,Z1009⟩,Z1975,(R Z2809 u23 23)⟩,⟨⟨Z247,Z5035,Z247,Z247⟩,⟨Z1239,(R Z7336 u16 16),Z1239,Z1239⟩,Z2096,(R u109 Z3137 109)⟩,⟨⟨Z455,(R (R (R (R Z5548 u23 23) u60 60) u87 87) u124 124),Z455,Z455⟩,(R u90 Z1441 90),(R u109 Z2327 109),Z3395⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z6242 u16 16),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,(R Z1754 u33 33),(R u49 Z2591 49),Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1033,(R Z7182 u16 16),Z1033,Z1033⟩,Z2006,Z2852⟩,⟨⟨(R Z298 u78 78),(R (R Z5223 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1279 u17 17) u26 26),(R Z7358 u16 16),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,Z2204,(R u128 (R u94 Z3200 94) 128)⟩,⟨⟨(R u43 Z516 43),(R (R Z5677 u60 60) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,(R u94 Z1497 94),(R u109 Z2361 109),Z3458⟩,⟨⟨Z820,(R Z6764 u16 16),Z820,Z820⟩,(R u107 Z1818 107),(R Z2653 u60 60),Z3708⟩⟩,⟨⟨⟨Z165,(R (R Z4856 u60 60) u124 124),Z165,Z165⟩,⟨Z1098,(R Z7297 u16 16),Z1098,Z1098⟩,Z2054,Z2885⟩,⟨⟨Z356,(R (R Z5313 u23 23) u87 87),Z356,Z356⟩,⟨(R u94 (R u90 Z1350 90) 94),Z7411,(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,(R u107 Z2233 107),(R u128 Z3306 128)⟩,⟨⟨Z565,(R (R Z5747 u60 60) u124 124),Z565,Z565⟩,Z1578,(R u128 Z2480 128),Z3517⟩,⟨⟨(R u90 Z926 90),Z6842,(R u90 Z926 90),(R u90 Z926 90)⟩,Z1876,(R u49 Z2694 49),Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨Z994,(R Z6930 u16 16),Z994,Z994⟩,Z1943,Z2770⟩,⟨⟨(R u1 Z200 1),(R (R Z4970 u23 23) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1144,(R Z7321 u16 16),Z1144,Z1144⟩,Z2080,(R u43 Z3018 43)⟩,⟨⟨Z400,Z5487,Z400,Z400⟩,⟨Z1410,Z7744,Z1410,Z1410⟩,(R u45 Z2301 45),Z3359⟩,⟨⟨(R u45 Z634 45),(R (R Z5869 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u113 Z2549 113),Z3596⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1019,(R Z7056 u16 16),Z1019,Z1019⟩,Z1984,Z2827⟩,⟨⟨(R u14 Z261 14),Z5043,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1247,(R Z7340 u16 16),Z1247,Z1247⟩,(R u109 (R u107 Z2140 107) 109),(R u109 Z3151 109)⟩,⟨⟨(R u14 Z470 14),(R (R (R (R Z5556 u23 23) u60 60) u87 87) u124 124),(R u14 Z470 14),(R u14 Z470 14)⟩,(R u90 Z1450 90),(R u45 Z2332 45),Z3413⟩,⟨⟨(R Z748 u16 16),(R Z6250 u16 16),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1769,(R u113 Z2605 113),Z3653⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4783,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,(R Z7186 u16 16),Z1038,Z1038⟩,Z2021,(R Z2864 u64 64)⟩,⟨⟨Z318,(R (R Z5255 u60 60) u124 124),Z318,Z318⟩,⟨(R u90 Z1286 90),(R Z7378 u16 16),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u43 Z2213 43),(R Z3234 u64 64)⟩,⟨⟨(R u43 Z525 43),(R (R Z5690 u60 60) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1518,(R u45 (R u43 Z2394 43) 45),Z3464⟩,⟨⟨(R Z824 u78 78),(R Z6768 u16 16),(R Z824 u78 78),(R Z824 u78 78)⟩,(R Z1833 u97 97),Z2673,Z3715⟩⟩,⟨⟨⟨Z173,(R (R Z4880 u60 60) u124 124),Z173,Z173⟩,⟨Z1105,(R Z7302 u16 16),Z1105,Z1105⟩,Z2059,(R u49 Z2902 49)⟩,⟨⟨Z369,(R (R (R (R Z5337 u23 23) u60 60) u87 87) u124 124),Z369,Z369⟩,⟨Z1360,Z7426,Z1360,Z1360⟩,(R u107 Z2240 107),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z5751 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1585,(R u49 Z2496 49),Z3524⟩,⟨⟨(R (R Z957 u17 17) u23 23),Z6870,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,Z1880,(R u113 Z2714 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,Z6959,Z999,Z999⟩,Z1955,Z2779⟩,⟨⟨(R u65 Z225 65),(R (R Z5009 u60 60) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1215,(R Z7326 u16 16),Z1215,Z1215⟩,Z2087,(R u107 Z3044 107)⟩,⟨⟨Z405,(R (R Z5521 u23 23) u87 87),Z405,Z405⟩,⟨Z1418,Z7808,Z1418,Z1418⟩,(R u45 Z2311 45),Z3380⟩,⟨⟨(R u109 Z663 109),Z6006,(R u109 Z663 109),(R u109 Z663 109)⟩,(R u128 (R u94 Z1655 94) 128),(R u113 Z2555 113),Z3616⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,⟨Z1024,Z7092,Z1024,Z1024⟩,Z1988,(R Z2837 u87 87)⟩,⟨⟨(R u14 Z267 14),(R (R Z5051 u60 60) u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1251 u87 87),(R Z7347 u16 16),(R Z1251 u87 87),(R Z1251 u87 87)⟩,Z2174,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u90 Z488 90),(R (R (R (R Z5569 u23 23) u60 60) u87 87) u124 124),(R u90 Z488 90),(R u90 Z488 90)⟩,Z1466,(R u45 (R u14 Z2336 14) 45),Z3432⟩,⟨⟨Z774,(R Z6286 u16 16),Z774,Z774⟩,Z1775,(R u113 Z2617 113),Z3672⟩⟩,⟨⟨⟨Z149,Z4812,Z149,Z149⟩,⟨(R (R Z1065 u17 17) u23 23),Z7233,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,Z2041,(R u128 Z2875 128)⟩,⟨⟨Z330,(R (R Z5289 u60 60) u124 124),Z330,Z330⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z7388 u16 16),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,(R u43 Z2222 43),(R u128 Z3246 128)⟩,⟨⟨(R u107 Z545 107),(R (R Z5699 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u94 (R u90 Z1556 90) 94),(R u109 (R u107 Z2420 107) 109),Z3491⟩,⟨⟨Z883,(R Z6774 u16 16),Z883,Z883⟩,Z1853,(R Z2678 u124 124),Z3722⟩⟩,⟨⟨⟨Z181,(R (R Z4886 u60 60) u124 124),Z181,Z181⟩,⟨Z1114,(R Z7307 u16 16),Z1114,Z1114⟩,Z2064,Z2963⟩,⟨⟨(R Z379 u16 16),(R (R Z5387 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1383,Z7449,Z1383,Z1383⟩,(R u43 Z2246 43),Z3318⟩,⟨⟨Z605,(R (R Z5811 u60 60) u124 124),Z605,Z605⟩,Z1605,(R u113 Z2511 113),Z3557⟩,⟨⟨Z970,(R Z6901 u16 16),Z970,Z970⟩,Z1885,(R u113 Z2725 113),Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19556 ok19556)
