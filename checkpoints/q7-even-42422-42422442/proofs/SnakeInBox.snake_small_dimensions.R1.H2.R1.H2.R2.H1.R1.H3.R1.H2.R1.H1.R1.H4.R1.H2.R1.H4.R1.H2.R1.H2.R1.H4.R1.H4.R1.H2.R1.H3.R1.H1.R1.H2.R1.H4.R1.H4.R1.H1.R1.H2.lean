import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s33671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 134152767569976) (lf 57349)) (node (lf 57727112241161) (lf 8855446045267516456984) (lf 57727112241161) (lf 57727112241161)) (node (lf 581699) (lf 8265060184905422045248) (lf 581699) (lf 581699)) (node (lf 132506789388489) (lf 6789167508031340363788) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 92919001325701) (lf 927848736225869854) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068532865974057385996) (lf 9150666011339979096094) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 130305886871749) (lf 9150666041026793046100) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211053) (lf 104463537258516) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268876947) (lf 918839888039215168) (lf 10268876947) (lf 10268876947)) (node (lf 16443023509) (lf 918836583665713198) (lf 16443023509) (lf 16443023509)) (node (lf 1777815) (lf 950367285863284792) (lf 1777815) (lf 1777815)) (node (lf 113643491687329514818043960) (lf 6494001601647080685604) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10738679956) (lf 8264852997332330070040) (lf 10738679956) (lf 10738679956)) (node (lf 33539064487963) (lf 9298059833138968330294) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990885) (lf 6494019600652427411464) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 96768432144426) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3162479) (lf 130855037943876) (lf 1597587)) (node (lf 97318121824393) (lf 918821190502826014) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172896167502018) (lf 9298239982621621616704) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449976939) (lf 828739301277106188) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403045515) (lf 1008913530189774888) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 7822239234749645635624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130855776862350) (lf 950349690724188172) (lf 130855776862350) (lf 130855776862350)) (node (lf 7852679219) (lf 792724804620124198) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080563219) (lf 927851485340483656) (lf 2080563219) (lf 2080563219)) (node (lf 105015777091735) (lf 927851479636181038) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901705) (lf 14161526846) (lf 8120901705) (lf 8120901705)) (node (lf 16980599019) (lf 7010555471708161441828) (lf 16980599019) (lf 16980599019))) (node (node (lf 855771900802187406) (lf 1008889885857529880) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1126004372998078618) (lf 9150666024534118629430) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258181) (lf 8560090965708674318344) (lf 7047258181) (lf 7047258181)) (node (lf 3260711) (lf 8560172049193664806954) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 7600896314765679738910) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 8855446071655795523656) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389533805) (lf 134149814779916) (lf 8389533805) (lf 8389533805))) (node (node (lf 25840603750407) (lf 900819991971561526) (lf 25840603750407) (lf 25840603750407)) (node (lf 62126769446953) (lf 7527172394363048755240) (lf 62126769446953) (lf 62126769446953)) (node (lf 7584096329) (lf 116009483894820) (lf 7584096329) (lf 7584096329)) (node (lf 139104664576213) (lf 1098971778305130538) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330573028832560988180) (lf 927853678659469379) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 1008922871206674478) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 6493884492663606050824) (lf 761883) (lf 761883)) (node (lf 16980590836) (lf 104464611000356) (lf 16980590836) (lf 16980590836))) (node (node (lf 1400995) (lf 7822257240352062128152) (lf 1400995) (lf 1400995)) (node (lf 34638576148527) (lf 9150485882748046737466) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 127552476479496) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 1071953475719888944) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 1008889885857439768) (lf 11208351879) (lf 11208351879)) (node (lf 7315218469) (lf 9150485867354883948574) (lf 7315218469) (lf 7315218469)) (node (lf 5302231115) (lf 9150593979034708475980) (lf 5302231115) (lf 5302231115)) (node (lf 1135039063399416012) (lf 96766553096206) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 401421) (lf 918836589504331834) (lf 401421) (lf 401421)) (node (lf 12282388627) (lf 8265096200508301541416) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 1044951123167608870) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 104464342564924) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595987) (lf 1008922877850550356) (lf 2080595987) (lf 2080595987)) (node (lf 136901614297241) (lf 9150422830154240180278) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389369941) (lf 828750301493657608) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 8560118003799113007142) (lf 3293443) (lf 3293443))) (node (node (lf 127004935774343) (lf 9150485864056349065240) (lf 127004935774343) (lf 127004935774343)) (node (lf 11806208975238779568176) (lf 9298113878533520130106) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 66528037642313) (lf 855771899526365196) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 1062947375842558002) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 13153894460) (lf 1106053)) (node (lf 31338833158153) (lf 9298239960631389061144) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 7822347334334842257472) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 8781415867995595816972) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 756688309476966532) (lf 1008893184392585246) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026184060971) (lf 837761893560336424) (lf 61026184060971) (lf 61026184060971)) (node (lf 129756131049668) (lf 9298240000213807661152) (lf 129756131049668) (lf 129756131049668)) (node (lf 7584194665) (lf 747687708834709540) (lf 7584194665) (lf 7584194665))) (node (node (lf 1253525) (lf 954868685058244672) (lf 1253525) (lf 1253525)) (node (lf 134152365310100) (lf 1080966172666970158) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023623) (lf 12348710968) (lf 2023623) (lf 2023623)) (node (lf 1121531563521933528) (lf 8560036937906308562980) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302559) (lf 7084306412609045069848) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 8855355989767643299894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990887) (lf 7231889363602151653384) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 97867943788586) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 134156257230956) (lf 2483101701)) (node (lf 97318121808009) (lf 1116979577059917854) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172895966150788) (lf 8855355999663247949896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846266603) (lf 1044912086343712780) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 102265520603182) (lf 13624500363) (lf 13624500363)) (node (lf 401455) (lf 9297978760649094119464) (lf 401455) (lf 401455)) (node (lf 647245) (lf 950360685840629772) (lf 647245) (lf 647245)) (node (lf 9224480056519836713138) (lf 1044926383753330726) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893319) (lf 1008916274136809507) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 1117002666804314158) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 14161576004) (lf 14564368585) (lf 14564368585)) (node (lf 2056379) (lf 96768029491236) (lf 2056379) (lf 2056379))) (node (node (lf 15100813471) (lf 7084369463003828371480) (lf 15100813471) (lf 15100813471)) (node (lf 4362575931) (lf 7527136375461634375738) (lf 4362575931) (lf 4362575931)) (node (lf 7852564549) (lf 101164197019656) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 9003074050948594499626) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 32438747488267) (lf 9150422816960100646942) (lf 32438747488267) (lf 32438747488267)) (node (lf 7047028745) (lf 9298239987019668127816) (lf 7047028745) (lf 7047028745)) (node (lf 8389501005) (lf 792721504877281294) (lf 8389501005) (lf 8389501005))) (node (node (lf 86871016292486) (lf 954870335600754742) (lf 86871016292486) (lf 86871016292486)) (node (lf 12886352040) (lf 8855337967672552390696) (lf 12886352040) (lf 12886352040)) (node (lf 696403) (lf 116011228725310) (lf 696403) (lf 696403)) (node (lf 139104933028053) (lf 882802294725836848) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 101715094462601) (lf 1008918477656555596) (lf 101715094462601) (lf 101715094462601)) (node (lf 11511056563710617518104) (lf 1117015860944044078) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 104576584825608356753915930) (lf 8707493781512778776584) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846348479) (lf 8781713118765142343716) (lf 16846348479) (lf 16846348479))) (node (node (lf 11342749829) (lf 9297996766251510611992) (lf 11342749829) (lf 11342749829)) (node (lf 106115691405495) (lf 8265060181606887161914) (lf 106115691405495) (lf 106115691405495)) (node (lf 7449927719) (lf 720654015100207116) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 104465416306736) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 1080953530968047640) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094042149) (lf 8265060166213724373022) (lf 4094042149) (lf 4094042149)) (node (lf 13758980235) (lf 8265096221399022469198) (lf 13758980235) (lf 13758980235)) (node (lf 62129856700463) (lf 9529950222) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3422724115) (lf 1008908577555300387) (lf 3422724115) (lf 3422724115)) (node (lf 16308920467) (lf 9150666016837537234984) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 116010288382000) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130743) (lf 1310780) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269907) (lf 1080987066810892384) (lf 1269907) (lf 1269907)) (node (lf 12416524441) (lf 7600923349557583544374) (lf 12416524441) (lf 12416524441)) (node (lf 778271) (lf 1062937482117349384) (lf 778271) (lf 778271)) (node (lf 3547567) (lf 107763280150566) (lf 3547567) (lf 3547567))) (node (node (lf 1035920284480454790) (lf 8265060162915189489688) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1441187619047669808) (lf 9150666026733141884986) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 108807751488355205487820840) (lf 6125057699778824273932) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375445) (lf 104465550524466) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1071986461069115452) (lf 1597573)) (node (lf 57728186064937) (lf 7379454321087469649950) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115941660810297348) (lf 9298086860234290741312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835670185) (lf 792710504258076684) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 900812294652502150) (lf 1135014319085289502) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026184060943) (lf 1008898681950552104) (lf 61026184060943) (lf 61026184060943)) (node (lf 129756131000460) (lf 950350789967396872) (lf 129756131000460) (lf 129756131000460)) (node (lf 132507192107185) (lf 828752502127525924) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295441557) (lf 1008911876090257472) (lf 14295441557) (lf 14295441557)) (node (lf 31339772796967) (lf 918839882200645678) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 127557509644348) (lf 1777753) (lf 1777753)) (node (lf 1121531562716496056) (lf 6789167521225479897124) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10551960982613777367054) (lf 9150341748868272947224) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911276699) (lf 9150512902146787754038) (lf 105015911276699) (lf 105015911276699)) (node (lf 1925283) (lf 93467615510536) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 101166478721066) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3309941) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 7379517371482252951582) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 8265069196502723313736) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 8707718963693170966540) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758472331) (lf 113262784528430) (lf 13758472331) (lf 13758472331)) (node (lf 4362477615) (lf 8855274917277769089064) (lf 4362477615) (lf 4362477615)) (node (lf 7584096335) (lf 1062965519932293132) (lf 7584096335) (lf 7584096335)) (node (lf 68727597867109) (lf 792727003643379754) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10671546503) (lf 1080973872671359048) (lf 10671546503) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 1008918473160097838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 1099008065611399276) (lf 16711950553) (lf 16711950553)) (node (lf 68727329366077) (lf 828752495416639524) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15101075617) (lf 8264961083723387158552) (lf 15101075617) (lf 15101075617)) (node (lf 1423205656265465914) (lf 8855301948771138011194) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15638241477) (lf 9127297032) (lf 15638241477) (lf 15638241477)) (node (lf 3277107) (lf 828759092486406192) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 2617368583) (lf 2617368583)) (node (lf 1053944578863022218) (lf 7600923336363444011038) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668906121) (lf 8855365009061525962828) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639757) (lf 1071944681774759950) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113260302033030) (lf 1080971125167358006) (lf 113260302033030) (lf 113260302033030)) (node (lf 131954281685160) (lf 8265060171711282511912) (lf 131954281685160) (lf 131954281685160)) (node (lf 1728659) (lf 130856044986478) (lf 1728659) (lf 1728659)) (node (lf 139104664461525) (lf 11812470832) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119307817394313) (lf 1135019269370642508) (lf 119307817394313) (lf 119307817394313)) (node (lf 12416639145) (lf 1135043453861691438) (lf 12416639145) (lf 12416639145)) (node (lf 2056395) (lf 8559928836122088685576) (lf 2056395) (lf 2056395)) (node (lf 16779231422) (lf 7010528451209908797478) (lf 16779231422) (lf 16779231422))) (node (node (lf 30239724216359) (lf 8265006119719660945432) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 7822347331036307374138) (lf 12953575607) (lf 12953575607)) (node (lf 15638257863) (lf 78074720927756) (lf 15638257863) (lf 15638257863)) (node (lf 3506497) (lf 8707908134668730171440) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2751668233) (lf 819744752982736926) (lf 2751668233) (lf 2751668233)) (node (lf 7315365937) (lf 8265069173412979130398) (lf 7315365937) (lf 7315365937)) (node (lf 1679437) (lf 8855446074954330406990) (lf 1679437) (lf 1679437)) (node (lf 16175194343) (lf 1062937482922655764) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 1080966176089964602) (lf 1220629) (lf 1220629)) (node (lf 12416606357) (lf 900819985864507438) (lf 12416606357) (lf 12416606357)) (node (lf 729111) (lf 1071972721602969648) (lf 729111) (lf 729111)) (node (lf 2023607) (lf 13154648132) (lf 2023607) (lf 2023607))) (node (node (lf 10671579275) (lf 1135030264486920288) (lf 10671579275) (lf 10671579275)) (node (lf 136902151184553) (lf 9150449851752004452406) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101264032) (lf 8560027915313891016712) (lf 15101264032) (lf 15101264032)) (node (lf 3326217) (lf 6789194546121779052586) (lf 3326217) (lf 3326217))) (node (node (lf 26940786663461) (lf 8265069170114444247064) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691323553) (lf 7600959383852160712768) (lf 106115691323553) (lf 106115691323553)) (node (lf 108807751488355205353373736) (lf 6789140486433576091660) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3539285) (lf 1044936275599523896) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597575) (lf 3260777) (lf 16375513148) (lf 1597575)) (node (lf 101716168335525) (lf 819741997224280094) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377215173) (lf 8855446067257749012544) (lf 125908377215173) (lf 125908377215173)) (node (lf 9150634525732254580904) (lf 8781442889593360089100) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9597722763) (lf 878304193193394216) (lf 9597722763) (lf 9597722763)) (node (lf 61027123585067) (lf 7084369471799921393704) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717199) (lf 1044951121154342920) (lf 131405532717199) (lf 131405532717199)) (node (lf 1085498367919587504) (lf 1044925284241702948) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14295408773) (lf 1116999922857476160) (lf 14295408773) (lf 14295408773)) (node (lf 93696104703966975552176150) (lf 1080969471201902638) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385241) (lf 679996) (lf 5973385241) (lf 5973385241)) (node (lf 8389615675) (lf 93469494558756) (lf 8389615675) (lf 8389615675))) (node (node (lf 105014166282391) (lf 900803493190025240) (lf 105014166282391) (lf 105014166282391)) (node (lf 102816351084699) (lf 9298113876334496874550) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 8560081958509419560968) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 1098971775351881770) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 9297978755151535980574) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503777927) (lf 8265096218100487585864) (lf 15503777927) (lf 15503777927)) (node (lf 9224444023324234301610) (lf 127552744914956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154370575) (lf 837769597188259894) (lf 3154370575) (lf 3154370575)) (node (lf 532529) (lf 7600923341861002149928) (lf 532529) (lf 532529)) (node (lf 630857) (lf 1062965520066510862) (lf 630857) (lf 630857)) (node (lf 13724936101522781798484) (lf 855777398426681386) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1253401) (lf 1135017068199903304) (lf 1253401) (lf 1253401)) (node (lf 66524816023607) (lf 1008919572671741998) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711884953) (lf 5239505895649074839560) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050138345532) (lf 1044925280483246116) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 352291) (lf 7084387477402337886232) (lf 352291) (lf 352291)) (node (lf 35738356244511) (lf 7600959380553625829434) (lf 35738356244511) (lf 35738356244511)) (node (lf 15906676901) (lf 8707745983091911983112) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 855780690384879664) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 878307490654584856) (lf 10134560903) (lf 10134560903)) (node (lf 3288686605) (lf 7600959365160463040542) (lf 3288686605) (lf 3288686605)) (node (lf 8560262138234951729288) (lf 8855392030659290234956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590605) (lf 6789167509130851991566) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 122889) (lf 864793393975787578) (lf 122889) (lf 122889)) (node (lf 11289920815357227327522) (lf 8265069178910537269288) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102762089264516544363790356) (lf 1062965521542905892) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618513108) (lf 101165807665208) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7969822186296669536392) (lf 1117005970372755534) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719513) (lf 7600896327959819272246) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321749) (lf 738678308946083848) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 8560081975002093977638) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120682653817520134) (lf 7600959361861928157208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819325087) (lf 9298086856935755857978) (lf 12819325087) (lf 12819325087)) (node (lf 16577781927) (lf 738678309214519308) (lf 16577781927) (lf 16577781927)) (node (lf 3195205) (lf 9003074054247129382960) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869319544422404) (lf 878307491057238046) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7315169293) (lf 8855392005370522796062) (lf 7315169293) (lf 7315169293)) (node (lf 7315497029) (lf 9298276019115222040654) (lf 7315497029) (lf 7315497029)) (node (lf 16040911055) (lf 93468420816916) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981044251920580612) (lf 1135009371618508858) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443138197) (lf 1080963973643681838) (lf 16443138197) (lf 16443138197)) (node (lf 103367511432038938879508502) (lf 1044951123972915250) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306077753) (lf 15839002732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805797005) (lf 6862900447727854010392) (lf 10805797005) (lf 10805797005)) (node (lf 1531963) (lf 7822320307239519846454) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 747672308961034248) (lf 942183) (lf 942183)) (node (lf 3195157) (lf 8560081977201117233194) (lf 3195157) (lf 3195157))) (node (node (lf 31339370061863) (lf 8265096191712208519192) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115624272032) (lf 9150485886046581620800) (lf 106115624272032) (lf 106115624272032)) (node (lf 136904835915977) (lf 90169349013516) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391835) (lf 12348522552) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 1044939574134423612) (lf 155653)) (node (lf 31339370061861) (lf 9150593950447406153752) (lf 31339370061861) (lf 31339370061861)) (node (lf 1614019) (lf 8855355995265201438784) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 765688906493804556) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 110511187370117) (lf 954870333990141982) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189349415) (lf 9298239963929923944478) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 9298239993616737894484) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211049) (lf 107762072190996) (lf 7584211049) (lf 7584211049))) (node (node (lf 1220755) (lf 918841539252813888) (lf 1220755) (lf 1220755)) (node (lf 101167016476820) (lf 927843783054671918) (lf 101167016476820) (lf 101167016476820)) (node (lf 1728711) (lf 1044951124375568440) (lf 1728711) (lf 1728711)) (node (lf 13872496543862660726840) (lf 6567788577942053109796) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10738679948) (lf 8855148807692109463576) (lf 10738679948) (lf 10738679948)) (node (lf 67624059232307) (lf 7600977392753112088630) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876163) (lf 6567806576947399835656) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 801734196187250730) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 8781713156148537688168) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 927828389891784734) (lf 128104984289447) (lf 128104984289447)) (node (lf 7822338331541218279556) (lf 7600977402648716738632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742763) (lf 8707691942095406694412) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 1080971124227833896) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 8264961092519480180776) (lf 1450033) (lf 1450033)) (node (lf 1071970524325265550) (lf 950350790235832332) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16846332147) (lf 801732003874881574) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691241495) (lf 927851487487967304) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 954873077803057198) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973286937) (lf 1044951125180874820) (lf 5973286937) (lf 5973286937)) (node (lf 16980598971) (lf 7231916400593078714404) (lf 16980598971) (lf 16980598971))) (node (node (lf 855771350710796430) (lf 1080947480969199640) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1126004372998013082) (lf 9298239977124063477814) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258149) (lf 97865662087176) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 107763548586026) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 3959808043) (lf 7822257243650597011486) (lf 3959808043) (lf 3959808043)) (node (lf 7047028805) (lf 9150593976835685220424) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 6789068429939049660430) (lf 7584194637) (lf 7584194637))) (node (node (lf 43433863667727) (lf 900827140072210486) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703081) (lf 7600959370658021179432) (lf 7583703081) (lf 7583703081)) (node (lf 794697) (lf 116010289201200) (lf 794697) (lf 794697)) (node (lf 16980549875) (lf 11409817642) (lf 16980549875) (lf 16980549875))) (node (node (lf 84628054252196339615170568) (lf 927853686511222860) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524816023593) (lf 1080980466318344238) (lf 66524816023593) (lf 66524816023593)) (node (lf 680011) (lf 6567671468958578475016) (lf 680011) (lf 680011)) (node (lf 16980590828) (lf 8560172045895129923620) (lf 16980590828) (lf 16980590828))) (node (node (lf 1466531) (lf 8264979098121896673304) (lf 1466531) (lf 1466531)) (node (lf 34638576148511) (lf 9298059835337991585850) (lf 34638576148511) (lf 34638576148511)) (node (lf 7449944167) (lf 129751499767816) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 1098975073886765104) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 1008895936929988632) (lf 13355835527) (lf 13355835527)) (node (lf 4093992973) (lf 9298059819944828796958) (lf 4093992973) (lf 4093992973)) (node (lf 7181279307) (lf 9298167931624653324364) (lf 7181279307) (lf 7181279307)) (node (lf 1135037413930598604) (lf 7231952417295469838350) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 401417) (lf 918841538850160698) (lf 401417) (lf 401417)) (node (lf 16308953267) (lf 8855392010868080934952) (lf 16308953267) (lf 16308953267)) (node (lf 1098997070630109380) (lf 1062965521677123622) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130803) (lf 107762877497404) (lf 16712130803) (lf 16712130803))) (node (node (lf 2080595979) (lf 1117009266760155220) (lf 2080595979) (lf 2080595979)) (node (lf 12953526441) (lf 9297996782744185028662) (lf 12953526441) (lf 12953526441)) (node (lf 8389369933) (lf 87970057519112) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 8707691956389057855526) (lf 3318163) (lf 3318163))) (node (node (lf 127005875298439) (lf 9298059816646293913624) (lf 127005875298439) (lf 127005875298439)) (node (lf 11806208975238779568176) (lf 8855446063959214129210) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 66528037642281) (lf 1044923083876270092) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293511) (lf 11945869362) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1062977062656868412) (lf 1138821)) (node (lf 57728185999397) (lf 9298275989428408090648) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 8265069192104676802624) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803273) (lf 93467883945996) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 900803497552822404) (lf 1008913529518686238) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189316623) (lf 864783491727212584) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713499443340) (lf 9298276029010826690656) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584194609) (lf 765702107344224292) (lf 7584194609) (lf 7584194609))) (node (node (lf 14295441557) (lf 954870336271843392) (lf 14295441557) (lf 14295441557)) (node (lf 134152767963284) (lf 1116994970222805038) (lf 134152767963284) (lf 134152767963284)) (node (lf 1630359) (lf 14161477688) (lf 1630359) (lf 1630359)) (node (lf 1121531563521933496) (lf 8707610890496253411364) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960965571011592206) (lf 7527028270378879615000) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124558541550665754) (lf 9298077847537477845046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 8560054936911655288840) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 828755793951522858) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289445) (lf 1134993975837835294) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 9150503904843137646664) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1062926485121630220) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 107214866432046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 7084387486198430908456) (lf 7583703087) (lf 7583703087)) (node (lf 6510207049) (lf 116007872462860) (lf 6510207049) (lf 6510207049)) (node (lf 2007157) (lf 1062940782262845478) (lf 2007157) (lf 2007157))) (node (node (lf 12282175639) (lf 1008916278633300040) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 1135017065582231598) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 1062977069569114216) (lf 16711885013) (lf 16711885013)) (node (lf 16846315707) (lf 801730897652367396) (lf 16846315707) (lf 16846315707))) (node (node (lf 123708011454623) (lf 7379517368183718068248) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311931) (lf 7600923351756606799930) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 855758700152324104) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 129753781469226) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 102266058326154) (lf 9297996769550045495326) (lf 102266058326154) (lf 102266058326154)) (node (lf 110514274869385) (lf 9298276015816687157320) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824881924623630630988) (lf 828750301896310798) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 927828394254614662) (lf 1008906383028650038) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16107577512) (lf 9150485872852442087464) (lf 16107577512) (lf 16107577512)) (node (lf 1745107) (lf 116011631378500) (lf 1745107) (lf 1745107)) (node (lf 16980582645) (lf 1044931881311469616) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520954912905) (lf 1008918479804039244) (lf 88520954912905) (lf 88520954912905)) (node (lf 11511308769138242404392) (lf 1135030259721961518) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1728715) (lf 76974940848136) (lf 1728715) (lf 1728715)) (node (lf 16846282943) (lf 129753378816036) (lf 16846282943) (lf 16846282943))) (node (node (lf 15369314469) (lf 7379562404179991855128) (lf 15369314469) (lf 15369314469)) (node (lf 106115691405471) (lf 8855355991966666555450) (lf 106115691405471) (lf 106115691405471)) (node (lf 6912794663) (lf 6272532573176966791180) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 8560172052492199690288) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 1080971123154092056) (lf 1122313) (lf 1122313)) (node (lf 3288637453) (lf 8855355976573503766558) (lf 3288637453) (lf 3288637453)) (node (lf 15772278987) (lf 8855392031758801862734) (lf 15772278987) (lf 15772278987)) (node (lf 110620845065368920025317422) (lf 107761669537806) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 1008908582051905594) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 9298239969427482083368) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098995421161226388) (lf 950367285326413872) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023667) (lf 1062953976402378814) (lf 2023667) (lf 2023667))) (node (node (lf 1269899) (lf 1080987068958376032) (lf 1269899) (lf 1269899)) (node (lf 16711622825) (lf 7822284278442500816950) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 10738532360) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 127554489745446) (lf 3178761) (lf 3178761))) (node (node (lf 8486322021408760414342) (lf 8855355973274968883224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187618913452080) (lf 9298239979323086733370) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 108807456308923179341512744) (lf 6272631652368769122316) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391829) (lf 129754318340146) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1099008059235991612) (lf 1138823)) (node (lf 57727649128457) (lf 8264898036627138740254) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115943859833552900) (lf 8265096213702441074752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9150666052579048063176) (lf 7010555458514021908492) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 900812294652502148) (lf 92369915854888) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 34637770743847) (lf 1080956277062221864) (lf 34637770743847) (lf 34637770743847)) (node (lf 7449731087) (lf 950357387037261832) (lf 7449731087) (lf 7449731087)) (node (lf 132507192074417) (lf 90170691387428) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220741) (lf 1008913531800387648) (lf 1220741) (lf 1220741)) (node (lf 34638441930791) (lf 927847081589604398) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288981) (lf 129756532932668) (lf 6510288981) (lf 6510288981)) (node (lf 1121530463204868280) (lf 765702100633337892) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 86441664369572064459407374) (lf 819738698689396760) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001528610995) (lf 9298086854736732602422) (lf 138001528610995) (lf 138001528610995)) (node (lf 1990851) (lf 792708305234821128) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 855777391849996330) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 101716705222793) (lf 7527091324072197799966) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512007) (lf 8855365006862502707272) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 104463000387596) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758472325) (lf 123156241842222) (lf 13758472325) (lf 13758472325)) (node (lf 62126769446959) (lf 9297996775047603634216) (lf 62126769446959) (lf 62126769446959)) (node (lf 794703) (lf 1098994316951322636) (lf 794703) (lf 794703)) (node (lf 68727597867093) (lf 801734202898137130) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282224791) (lf 1080973874818842696) (lf 12282224791) (lf 12282224791)) (node (lf 1515577) (lf 1080976068271767598) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 15839420524) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050675347548) (lf 8560118002699601379364) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1008911880453079192) (lf 8855256894083166552088) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1564735) (lf 9150449853951027707962) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 8781505937789120135176) (lf 15638241445) (lf 15638241445)) (node (lf 3309875) (lf 8560118009296671146032) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 1053944578863022218) (lf 8265006123018195828766) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1044953874296258756) (lf 9150512914241415659596) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104396091621) (lf 10738581518) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739465) (lf 1116999922186387510) (lf 1006739465) (lf 1006739465)) (node (lf 1466419) (lf 8855355982071061905448) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1728672) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 1044932980823097394) (lf 16980549861) (lf 16980549861))) (node (node (lf 6789122479188201341064) (lf 954876381639639118) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 7084387493895012302902) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 78074452492296) (lf 1663131) (lf 1663131)) (node (lf 16779165886) (lf 93469628776486) (lf 16779165886) (lf 16779165886))) (node (node (lf 56628540203047) (lf 8855301930079440338968) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575583) (lf 8265069188806141919290) (lf 12953575583) (lf 12953575583)) (node (lf 15638257831) (lf 6272559594774731063308) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 8781695110963702595632) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899151881) (lf 878301993499017246) (lf 4899151881) (lf 4899151881)) (node (lf 7315267597) (lf 9150512888952648220702) (lf 7315267597) (lf 7315267597)) (node (lf 5167996997) (lf 9298167932724164952142) (lf 5167996997) (lf 5167996997)) (node (lf 132507192058063) (lf 10738630676) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46730922074131) (lf 1080971125435793466) (lf 46730922074131) (lf 46730922074131)) (node (lf 16443187379) (lf 918834384642424878) (lf 16443187379) (lf 16443187379)) (node (lf 974931) (lf 14161412144) (lf 974931) (lf 974931)) (node (lf 16577781943) (lf 1062977066146562152) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550660251) (lf 1135039060579942512) (lf 12550660251) (lf 12550660251)) (node (lf 136902151184537) (lf 9298023804341949300790) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101264032) (lf 8707601867903835865096) (lf 15101264032) (lf 15101264032)) (node (lf 3457297) (lf 792726996932493354) (lf 3457297) (lf 3457297))) (node (node (lf 31338833174565) (lf 8855364980474223640600) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115288670369) (lf 7822320312737077985344) (lf 106115288670369) (lf 106115288670369)) (node (lf 136905372803303) (lf 738667308729532428) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359063) (lf 1062950674377441336) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 129755123646526) (lf 1204363)) (node (lf 92919941079177) (lf 837756396002197534) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111478853765) (lf 9150593972437638709312) (lf 117111478853765) (lf 117111478853765)) (node (lf 9150666052579047833768) (lf 96766418878476) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10403029131) (lf 900827139132686376) (lf 10403029131) (lf 10403029131)) (node (lf 61026049810447) (lf 7379517376979811090472) (lf 61026049810447) (lf 61026049810447)) (node (lf 130855776895174) (lf 1062965519663857672) (lf 130855776895174) (lf 130855776895174)) (node (lf 132507124990128) (lf 1062939682751217700) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1237015) (lf 1135012670153392192) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 1116998268757737518) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 1728572) (lf 6510288969) (lf 6510288969)) (node (lf 8255332411) (lf 6567833613938326896676) (lf 8255332411) (lf 8255332411))) (node (node (lf 105014166282383) (lf 918817891967942680) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001260109995) (lf 8855446061760190873654) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 8707655911099364409352) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 11408998442) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 8560081976655523119240) (lf 7084387480700872769566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 8855392028460266979400) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 8781713105571002810380) (lf 1941613) (lf 1941613))) (node (node (lf 5301854223) (lf 878304194132918326) (lf 5301854223) (lf 5301854223)) (node (lf 7583834161) (lf 8265006128515753967656) (lf 7583834161) (lf 7583834161)) (node (lf 7584096333) (lf 116008409333780) (lf 7584096333) (lf 7584096333)) (node (lf 13724936103172250566740) (lf 882798996190953514) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 31337759285257) (lf 1135017070347386952) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772715033) (lf 1080977167783411758) (lf 31339772715033) (lf 31339772715033)) (node (lf 9150593986187708924056) (lf 5460866824533992112136) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 14020088509751603462204) (lf 1062939679261163556) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 417827) (lf 7379535382582227583000) (lf 417827) (lf 417827)) (node (lf 35738356211759) (lf 7822320309438543102010) (lf 35738356211759) (lf 35738356211759)) (node (lf 16443547845) (lf 107761266884616) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 882802288551755824) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 900809545872900120) (lf 11208302727) (lf 11208302727)) (node (lf 7315267627) (lf 7822320294045380313118) (lf 7315267627) (lf 7315267627)) (node (lf 1044953874296258696) (lf 9150539935839179931724) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9298240007368016167116) (lf 765690006005432334) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 401423) (lf 878307492936286266) (lf 401423) (lf 401423)) (node (lf 11289920813158002606098) (lf 8855364989270316662824) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762974726248130400632852) (lf 14161313828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1044936279357980728) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576584) (lf 1135020366734786638) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136902151184567) (lf 7822257256844736544822) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321741) (lf 765699906710355976) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 6789203551122010554406) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952352403462) (lf 7822320290746845429784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 8265096210403906191418) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 765699906978791436) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 129754184122416) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92919001325703) (lf 900809546275553310) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315365901) (lf 8855446048566051340318) (lf 7315365901) (lf 7315365901)) (node (lf 5167947789) (lf 8855446078252865290324) (lf 5167947789) (lf 5167947789)) (node (lf 1080995317913796814) (lf 96766955749396) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1243039678052057092) (lf 1135014320964337722) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12416491669) (lf 1135007169977434158) (lf 12416491669) (lf 12416491669)) (node (lf 1777875) (lf 1062965522482430002) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466164312) (lf 15973220462) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094669) (lf 7379409281792660979736) (lf 10403094669) (lf 10403094669)) (node (lf 34638710399027) (lf 8265042165009354391606) (lf 34638710399027) (lf 34638710399027)) (node (lf 106994141370981130044981282) (lf 8707610875103090622472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 8707655929791062081578) (lf 3277077) (lf 3277077))) (node (node (lf 57727649128487) (lf 8855392002071987912728) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115624206496) (lf 9298059838636526469184) (lf 106115624206496) (lf 106115624206496)) (node (lf 136904835915945) (lf 91268860657676) (lf 136904835915945) (lf 136904835915945)) (node (lf 3539291) (lf 104465953177656) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 1062953972912341052) (lf 155655)) (node (lf 26940786647049) (lf 9298167903037351002136) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 9150503900445091135552) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 8560054939110678544396) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 110512261111941) (lf 1008893184392323102) (lf 110512261111941) (lf 110512261111941)) (node (lf 34637904994347) (lf 9298275992726942973982) (lf 34637904994347) (lf 34637904994347)) (node (lf 130305886871693) (lf 9298276022413756923988) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913457) (lf 127553281785876) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295408787) (lf 927847087293972544) (lf 14295408787) (lf 14295408787)) (node (lf 134152768077988) (lf 954865381221548078) (lf 134152768077988) (lf 134152768077988)) (node (lf 2023635) (lf 1062965522885083192) (lf 2023635) (lf 2023635)) (node (lf 13872496542763149099064) (lf 6789149506826970382372) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10335977612) (lf 756688303369289752) (lf 10335977612) (lf 10335977612)) (node (lf 34638576115755) (lf 7822338321638029361206) (lf 34638576115755) (lf 34638576115755)) (node (lf 1876131) (lf 6789167505832317108232) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 8560090984400371990570) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3285391) (lf 129757942218856) (lf 872488965)) (node (lf 128104447402121) (lf 1008893184392413214) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 7822338331533634011208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960491) (lf 101164465455116) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624270987) (lf 1116999921246863400) (lf 13624270987) (lf 13624270987)) (node (lf 3288719401) (lf 8855256902879259574312) (lf 3288719401) (lf 3288719401)) (node (lf 5302231113) (lf 950356287794053132) (lf 5302231113) (lf 5302231113)) (node (lf 16443662515) (lf 828753601639153702) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893331) (lf 954873083104755784) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322675) (lf 1008916274136809518) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901657) (lf 1062965523690389572) (lf 8120901657) (lf 8120901657)) (node (lf 2056435) (lf 8560081973902582349860) (lf 2056435) (lf 2056435))) (node (node (lf 10805829785) (lf 1134990677302951960) (lf 10805829785) (lf 10805829785)) (node (lf 1126002723126591642) (lf 9298276005921082507318) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852630117) (lf 828737102253850632) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 8707908131370195288106) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 3154468875) (lf 8264979101420431556638) (lf 3154468875) (lf 3154468875)) (node (lf 4899512329) (lf 9298167929425630068808) (lf 4899512329) (lf 4899512329)) (node (lf 68726792429645) (lf 747685508603494414) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 113810124955787) (lf 927848737836482614) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583834161) (lf 7822320299542938452008) (lf 7583834161) (lf 7583834161)) (node (lf 925769) (lf 116010826072120) (lf 925769) (lf 925769)) (node (lf 16443662549) (lf 828759099197292592) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573028832560988168) (lf 954875282128011340) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524816023577) (lf 1135023662652096558) (lf 66524816023577) (lf 66524816023577)) (node (lf 679963) (lf 6789032397843495747592) (lf 679963) (lf 679963)) (node (lf 139105000128748) (lf 8707908128071660404772) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1351717) (lf 8855274908481676066840) (lf 1351717) (lf 1351717)) (node (lf 34638576082975) (lf 7600977394952135344186) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047274567) (lf 130851011411976) (lf 7047274567) (lf 7047274567)) (node (lf 3522875) (lf 11811651632) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208417415) (lf 1008889885857701912) (lf 11208417415) (lf 11208417415)) (node (lf 7315365931) (lf 7600977379558972555294) (lf 7315365931) (lf 7315365931)) (node (lf 13893214411) (lf 9298239989218691383372) (lf 13893214411) (lf 13893214411)) (node (lf 1135039063399366860) (lf 8560117990604973473806) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1225005487863463944) (lf 927843788759089210) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 12550824083) (lf 8855446054063609479208) (lf 12550824083) (lf 12550824083)) (node (lf 972894631594852500) (lf 14161362986) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2040055) (lf 127554087092284) (lf 2040055) (lf 2040055))) (node (node (lf 3959676955) (lf 1117009268907638868) (lf 3959676955) (lf 3959676955)) (node (lf 12953526425) (lf 7379562420672666271798) (lf 12953526425) (lf 12953526425)) (node (lf 794719) (lf 882793497022201864) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 855775192826740774) (lf 3326211) (lf 3326211))) (node (node (lf 819747502366670982) (lf 7600977376260437671960) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1441187619047702584) (lf 9150593969139103825978) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 62129453998121) (lf 1062937482385784844) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342663) (lf 8560145031993947045938) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1071984262045827132) (lf 1204357)) (node (lf 57727112224777) (lf 6715371534432717832222) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412128261) (lf 8855365002464456196160) (lf 46734412128261) (lf 46734412128261)) (node (lf 136905372803241) (lf 6567833600744187363340) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 900812293645844612) (lf 1080971123556745246) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026184060967) (lf 900812289283047464) (lf 61026184060967) (lf 61026184060967)) (node (lf 129756131049612) (lf 9298276037806919712880) (lf 129756131049612) (lf 129756131049612)) (node (lf 7584161841) (lf 792723705108496420) (lf 7584161841) (lf 7584161841))) (node (node (lf 10268876933) (lf 1008911876090232867) (lf 10268876933) (lf 10268876933)) (node (lf 1499191) (lf 1135009369000722478) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 12348809272) (lf 2023575) (lf 2023575)) (node (lf 1121531563521802424) (lf 6494019616045590200356) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10551960982613777399830) (lf 7822176175558769311768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558541550600218) (lf 8265069186607118663734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 8781415865796572561416) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 8560118005998136262698) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3195253) (lf 2483134469) (lf 2483134469)) (node (lf 101716168319113) (lf 6863008537417445982238) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217785703672605851654) (lf 9298077857433082495048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 1071933684510588940) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 105564055535662) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 7379535391378320605224) (lf 35737416622121) (lf 35737416622121)) (node (lf 7583948873) (lf 950367282910494732) (lf 7583948873) (lf 7583948873)) (node (lf 68727597867123) (lf 1071947981517602854) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671546515) (lf 1008916274136809539) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 927853678659469358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368537) (lf 1099005866588143720) (lf 14564368537) (lf 14564368537)) (node (lf 16846250171) (lf 7010564478907416199204) (lf 16846250171) (lf 16846250171))) (node (node (lf 12953329817) (lf 7527091320773662916632) (lf 12953329817) (lf 12953329817)) (node (lf 8389107771) (lf 7822284280641524072506) (lf 8389107771) (lf 8389107771)) (node (lf 15906709733) (lf 1044909887320457224) (lf 15906709733) (lf 15906709733)) (node (lf 3162419) (lf 134151828045866) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (node (lf 128655344099490) (lf 7379562407478526738462) (lf 128655344099490) (lf 128655344099490)) (node (lf 128106595147913) (lf 7822347340931912024140) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091627) (lf 855771899660582926) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113259295359110) (lf 1008913531129298998) (lf 113259295359110) (lf 113259295359110)) (node (lf 16107700401) (lf 9298059825442386935848) (lf 16107700401) (lf 16107700401)) (node (lf 1728707) (lf 127557510103144) (lf 1728707) (lf 1728707)) (node (lf 16712114405) (lf 1062946279820984368) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715631349909) (lf 1080976073842098252) (lf 101715631349909) (lf 101715631349909)) (node (lf 11511308765289750265880) (lf 1117024657037197358) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2056403) (lf 6789041405042750504968) (lf 2056403) (lf 2056403)) (node (lf 16577847487) (lf 6494019617145101828134) (lf 16577847487) (lf 16577847487))) (node (node (lf 1026913085091496068) (lf 7527136356769936703512) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575611) (lf 9150503897146556252218) (lf 12953575611) (lf 12953575611)) (node (lf 16040927463) (lf 6493893502061884063756) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 8707746005082144538672) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1677795335) (lf 1116999920173121560) (lf 1677795335) (lf 1677795335)) (node (lf 7315267621) (lf 9150503881753393463326) (lf 7315267621) (lf 7315267621)) (node (lf 13893197963) (lf 9150539936938691559502) (lf 13893197963) (lf 13893197963)) (node (lf 16175194347) (lf 127552879132686) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 1008908577555374138) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 837769590141796398) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778329) (lf 1044951123838697520) (lf 778329) (lf 778329)) (node (lf 16577880247) (lf 12751994942) (lf 16577880247) (lf 16577880247))) (node (node (lf 1532059) (lf 1117015865977405536) (lf 1532059) (lf 1532059)) (node (lf 16711622809) (lf 8265006136212335362102) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401457348696) (lf 738665109706276872) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211529) (lf 129753513033766) (lf 3211529) (lf 3211529))) (node (node (lf 1035927981061849222) (lf 9150503878454858579992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691389105) (lf 9298276008120105762874) (lf 106115691389105) (lf 106115691389105)) (node (lf 108807751456828358694338600) (lf 6493992581253686394892) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424597) (lf 855785088431390776) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 15838576700) (lf 1204359)) (node (lf 57728185999369) (lf 8855193846986918133790) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747322053) (lf 8855392024062220468288) (lf 117111747322053) (lf 117111747322053)) (node (lf 9150666052579048063144) (lf 8560081960708442816524) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1006739467) (lf 819747502097350696) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 1134999473395974184) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 950360685572194312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057856689) (lf 855774099891798052) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295408773) (lf 1080969474624847936) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 954868679756480558) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385289) (lf 130856044576828) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 8560054952304818077732) (lf 2056315) (lf 2056315))) (node (node (lf 88521357615247) (lf 837753097467314200) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911211163) (lf 8265096208204882935862) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990819) (lf 7010555456314998652936) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 1044928579018129450) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 128105521225897) (lf 8264961087021922041886) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503843527) (lf 9150512912042392404040) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 107761535320076) (lf 16846250155) (lf 16846250155))) (node (node (lf 112159649513604) (lf 123158389325870) (lf 112159649513604) (lf 112159649513604)) (node (lf 7583703087) (lf 7379562412976084877352) (lf 7583703087) (lf 7583703087)) (node (lf 925775) (lf 14161117196) (lf 925775) (lf 925775)) (node (lf 66528306045013) (lf 828755800662409258) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282159239) (lf 1117002669690388552) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 1117004865827602478) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711885001) (lf 1099009165123027054) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675347516) (lf 8707691955289546227748) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 303139) (lf 9150404799263056248856) (lf 303139) (lf 303139)) (node (lf 35738356244535) (lf 9298023806540972556346) (lf 35738356244535) (lf 35738356244535)) (node (lf 16443613413) (lf 9002866866674037407752) (lf 16443613413) (lf 16443613413)) (node (lf 3326259) (lf 8707691961886615994416) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4765048839) (lf 878288798956634136) (lf 4765048839) (lf 4765048839)) (node (lf 3288686629) (lf 8855301933377975222302) (lf 3288686629) (lf 3288686629)) (node (lf 972888033719779464) (lf 9298086866831360507980) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057823949) (lf 6789149494732342476814) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 122893) (lf 1135007172595253302) (lf 122893) (lf 122893)) (node (lf 63225878470707) (lf 9150503887250951602216) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 950356289404665892) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 1062947379332612146) (lf 16980549845) (lf 16980549845))) (node (node (lf 7969714099905612644488) (lf 954876383787122766) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622839) (lf 7379535399074901999670) (lf 16711622839) (lf 16711622839)) (node (lf 2056347) (lf 6272559592575707807752) (lf 2056347) (lf 2056347)) (node (lf 16510730430) (lf 6789194543922755797030) (lf 16510730430) (lf 16510730430))) (node (node (lf 88858040197222780681601030) (lf 9150449835259330035736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911309471) (lf 8855364999165921312826) (lf 105015911309471) (lf 105015911309471)) (node (lf 16577847527) (lf 6493920523659648335884) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 127555160834096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899282953) (lf 837756396002107422) (lf 4899282953) (lf 4899282953)) (node (lf 4093943821) (lf 9298086841542593069086) (lf 4093943821) (lf 4093943821)) (node (lf 7315497035) (lf 9150666037728258162766) (lf 7315497035) (lf 7315497035)) (node (lf 16175194319) (lf 91269397528596) (lf 16175194319) (lf 16175194319))) (node (node (lf 46730922074117) (lf 1116994973108994106) (lf 46730922074117) (lf 46730922074117)) (node (lf 12013838485) (lf 927841584031383598) (lf 12013838485) (lf 12013838485)) (node (lf 581655) (lf 116010422599730) (lf 581655) (lf 581655)) (node (lf 2039929) (lf 15570567272) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 1135043458626453624) (lf 12550627475) (lf 12550627475)) (node (lf 136901614182553) (lf 7527172402059630149686) (lf 136901614182553) (lf 136901614182553)) (node (lf 1843360) (lf 6272640657369000624136) (lf 1843360) (lf 1843360)) (node (lf 3522833) (lf 7010555475006696325162) (lf 3522833) (lf 3522833))) (node (node (lf 22542605918217) (lf 9150512885654113337368) (lf 22542605918217) (lf 22542605918217)) (node (lf 869299194036617376) (lf 8265042170506912530496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 132506789404873) (lf 8560027917512914272268) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424599) (lf 1071957873766400056) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 8707908145663846449220) (lf 1335435)) (node (lf 128104447402149) (lf 864777994169073694) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377247941) (lf 9298167925027583557696) (lf 125908377247941) (lf 125908377247941)) (node (lf 9150666052578913616040) (lf 801717703512834060) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11476770955) (lf 927848736896958504) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 7527091329569755938856) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813011087502) (lf 1098994316682887176) (lf 113813011087502) (lf 113813011087502)) (node (lf 132507124957360) (lf 11007164452) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 2080579607) (lf 918844288233209928) (lf 2080579607) (lf 2080579607)) (node (lf 101717107957927) (lf 1135012667535654958) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 778300) (lf 8120967257) (lf 8120967257)) (node (lf 2072827) (lf 6789194542823244169252) (lf 2072827) (lf 2072827))) (node (node (lf 720663361889681550) (lf 927825091356901400) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 855786745484361882) (lf 9150593966940080570422) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315726437) (lf 8781442887394336833544) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 8707718980185845383210) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 7379535385880762466334) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 9150539933640156676168) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389501035) (lf 9003074034455920082956) (lf 8389501035) (lf 8389501035))) (node (node (lf 5301985295) (lf 864791194952532022) (lf 5301985295) (lf 5301985295)) (node (lf 925745) (lf 8855301938875533361192) (lf 925745) (lf 925745)) (node (lf 794701) (lf 1062965520469164052) (lf 794701) (lf 794701)) (node (lf 139104933028083) (lf 1044928582776586282) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428896601853558792) (lf 927853678659469347) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136297) (lf 1117005965339246638) (lf 66524279136297) (lf 66524279136297)) (node (lf 778333) (lf 6051162634893771505672) (lf 778333) (lf 778333)) (node (lf 139105067245805) (lf 11006345252) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1351843) (lf 7527109335172172431384) (lf 1351843) (lf 1351843)) (node (lf 35738356211743) (lf 8265042167208377647162) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443547813) (lf 8707908112678497615880) (lf 16443547813) (lf 16443547813)) (node (lf 3178809) (lf 1044931877553012784) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355786375) (lf 900827138058944536) (lf 13355786375) (lf 13355786375)) (node (lf 4093992997) (lf 8265042151815214858270) (lf 4093992997) (lf 4093992997)) (node (lf 1044953874296242312) (lf 9298113888429124780108) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1135039063399416036) (lf 6789194530728616263694) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3288440841) (lf 900822190994817082) (lf 3288440841) (lf 3288440841)) (node (lf 11289920815357025861650) (lf 9150512894450206359592) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762974708232082422267924) (lf 116009617293350) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147507) (lf 1062950677867495480) (lf 8121147507) (lf 8121147507))) (node (node (lf 7969822190145161560200) (lf 1135020368882270286) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107875993) (lf 8264979114614571089974) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389402717) (lf 792721504474628104) (lf 8389402717) (lf 8389402717)) (node (lf 3260675) (lf 8560090982201348735014) (lf 3260675) (lf 3260675))) (node (node (lf 100616656707719) (lf 8265042148516679974936) (lf 100616656707719) (lf 100616656707719)) (node (lf 864796144299327646) (lf 8855392020763685584954) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9076870068535266164902) (lf 792721504743063564) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293509) (lf 134152230699056) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110511187370119) (lf 900827138461597726) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068316686594471133196) (lf 9150593953745941037086) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 7315496973) (lf 9150593983432754987092) (lf 7315496973) (lf 7315496973)) (node (lf 1974385) (lf 101165002326036) (lf 1974385) (lf 1974385))) (node (node (lf 1243039678253408260) (lf 900825489529700416) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16443187365) (lf 864793387331960878) (lf 16443187365) (lf 16443187365)) (node (lf 1777863) (lf 14161428530) (lf 1777863) (lf 1777863)) (node (lf 13872496543863466164280) (lf 16375873652) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805747853) (lf 7526983234382605828120) (lf 10805747853) (lf 10805747853)) (node (lf 34638710399019) (lf 8855337975369133785142) (lf 34638710399019) (lf 34638710399019)) (node (lf 1892581) (lf 9002758780282980319240) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 8781442906086034505770) (lf 3293461) (lf 3293461))) (node (node (lf 31338833174537) (lf 9150539907251877609496) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115221553312) (lf 7600977398250670227520) (lf 106115221553312) (lf 106115221553312)) (node (lf 128108608430249) (lf 6494019602851450667020) (lf 128108608430249) (lf 128108608430249)) (node (lf 3318163) (lf 107764488110136) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 12751192124) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 9150666008041444212760) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663171) (lf 9298077853035035983936) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 8707628891700623392780) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 110512261243017) (lf 1008895937332641822) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349391) (lf 819747494782418984) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886822541) (lf 9150666047623862812768) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210993) (lf 129752305074196) (lf 7584210993) (lf 7584210993))) (node (node (lf 10268876933) (lf 927848738507571264) (lf 10268876933) (lf 10268876933)) (node (lf 134152768077972) (lf 1008908577555300398) (lf 134152768077972) (lf 134152768077972)) (node (lf 1728663) (lf 1071972722139840568) (lf 1728663) (lf 1728663)) (node (lf 136905775456441) (lf 747687702123823140) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10738630796) (lf 6715371531134182948888) (lf 10738630796) (lf 10738630796)) (node (lf 94902964506261946789871642) (lf 8265060179407863906358) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925351) (lf 7010528434717234380808) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 8707664936990316838954) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 130857453863016) (lf 1409359877)) (node (lf 101716705222821) (lf 1080950779504082974) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670170696942895236) (lf 8265060189303468556360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 855760899175579660) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 107214597963822) (lf 11476885643) (lf 11476885643)) (node (lf 4362477615) (lf 9150404808059149271080) (lf 4362477615) (lf 4362477615)) (node (lf 7583948877) (lf 950357387305697292) (lf 7583948877) (lf 7583948877)) (node (lf 16846315699) (lf 91270203015206) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671562903) (lf 954873085252239432) (lf 10671562903) (lf 10671562903)) (node (lf 7010591510958326464662) (lf 1080973869248479278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 1098994320709419076) (lf 15101272277) (lf 15101272277)) (node (lf 2056427) (lf 8707655926492527198244) (lf 2056427) (lf 2056427))) (node (node (lf 12953329823) (lf 6863008534118911098904) (lf 12953329823) (lf 12953329823)) (node (lf 9224227823600260169882) (lf 7379562422871689527354) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 8707691939896383438856) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 127554758180906) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7181131819) (lf 8855274911780210950174) (lf 7181131819) (lf 7181131819)) (node (lf 57729259970569) (lf 9150666034429723279432) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389501029) (lf 765699907113009166) (lf 8389501029) (lf 8389501029))) (node (node (lf 113810124955783) (lf 954863187500105782) (lf 113810124955783) (lf 113810124955783)) (node (lf 132504104607913) (lf 8265042157312772997160) (lf 132504104607913) (lf 132504104607913)) (node (lf 925793) (lf 14161281084) (lf 925793) (lf 925793)) (node (lf 139104933028069) (lf 96767761154096) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573028832560971784) (lf 954875284275494988) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524279021593) (lf 1080987063388209198) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007643) (lf 7010393326728413020168) (lf 1007643) (lf 1007643)) (node (lf 16980541676) (lf 127554355527716) (lf 16980541676) (lf 16980541676))) (node (node (lf 10773348921001831055364) (lf 9150422813661565763608) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 34638307647519) (lf 7822338323837052616762) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047274535) (lf 134149546344456) (lf 7047274535) (lf 7047274535)) (node (lf 3178813) (lf 8707718983484380266544) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13356032135) (lf 1008913529116033048) (lf 13356032135) (lf 13356032135)) (node (lf 7315218445) (lf 7822338308443889827870) (lf 7315218445) (lf 7315218445)) (node (lf 15772262603) (lf 9298276018015710412876) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 101164599672846) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 927848738104918074) (lf 1204243) (lf 1204243)) (node (lf 16308986035) (lf 9298167911833444024360) (lf 16308986035) (lf 16308986035)) (node (lf 1098997070630109332) (lf 950360688256548912) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712130791) (lf 129753110380604) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302683) (lf 1135023667417153620) (lf 1302683) (lf 1302683)) (node (lf 16711688377) (lf 7527136373262611120182) (lf 16711688377) (lf 16711688377)) (node (lf 778319) (lf 1044923083607834632) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 11140562982) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981128999074) (lf 7822338305145354944536) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1441187619047702576) (lf 9298167921729048674362) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66527500509225) (lf 10738565132) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408207) (lf 8707718984583891894322) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 15570108476) (lf 1335429)) (node (lf 31339370061833) (lf 6862945487022662680606) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681079912863791333380) (lf 9150512907644345892928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789159081) (lf 6789194529629104635916) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793297612932) (lf 1116999920575774750) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61027123601455) (lf 918826688060964904) (lf 61027123601455) (lf 61027123601455)) (node (lf 1062962225558880396) (lf 116009215262728) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192107241) (lf 801730904363253796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108257235077) (lf 1008911880586788928) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930803) (lf 900825483422728238) (lf 34638441930803) (lf 34638441930803)) (node (lf 1108004269683425430) (lf 116011630624828) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9187586568371679461560) (lf 6567806592340562624548) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10551960982613777399822) (lf 8264898033328603856920) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911276715) (lf 8855364996966898057270) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925315) (lf 9002776794681489833992) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 8707691958588081111082) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160357) (lf 7084369466302363254814) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893181639) (lf 7822347338732888768584) (lf 13893181639) (lf 13893181639)) (node (lf 16846282987) (lf 9395732492) (lf 16846282987) (lf 16846282987))) (node (node (lf 630797) (lf 109962102112302) (lf 630797) (lf 630797)) (node (lf 3288719401) (lf 8264979106917989695528) (lf 3288719401) (lf 3288719401)) (node (lf 647241) (lf 1044951121422778380) (lf 647241) (lf 647241)) (node (lf 66528306159701) (lf 11141382182) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282159251) (lf 1008916280780783688) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 954875276826345518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 1071986467847127148) (lf 15101272265) (lf 15101272265)) (node (lf 2072701) (lf 8707664933691781955620) (lf 2072701) (lf 2072701))) (node (node (lf 15100813465) (lf 7822239225953552613400) (lf 15100813465) (lf 15100813465)) (node (lf 8389140541) (lf 8265006138411358617658) (lf 8389140541) (lf 8389140541)) (node (lf 16443580645) (lf 1098953083654209544) (lf 16443580645) (lf 16443580645)) (node (lf 3195187) (lf 8707664940288851722288) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (node (lf 128654337392778) (lf 7527136360068471586846) (lf 128654337392778) (lf 128654337392778)) (node (lf 128106595131529) (lf 8265069198701746569292) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873101) (lf 1062937482520002574) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113260302033034) (lf 1080963977066709046) (lf 113260302033034) (lf 113260302033034)) (node (lf 131954281685160) (lf 7822338313941447966760) (lf 131954281685160) (lf 131954281685160)) (node (lf 1990867) (lf 129756533358700) (lf 1990867) (lf 1990867)) (node (lf 16712114389) (lf 1071953479075741744) (lf 16712114389) (lf 16712114389))) (node (node (lf 101715631349897) (lf 1135019267223158860) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526455) (lf 1135039055815114798) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 7010402333927667777544) (lf 1728667) (lf 1728667)) (node (lf 16779231470) (lf 765703200144965670) (lf 16779231470) (lf 16779231470))) (node (node (lf 1368103) (lf 7600923333064909127704) (lf 1368103) (lf 1368103)) (node (lf 106115691372703) (lf 9298077849736501100602) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577798375) (lf 639588116927201292) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 107763951239216) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1677795333) (lf 107212987285534) (lf 1677795333) (lf 1677795333)) (node (lf 4094042125) (lf 9298077834343338311710) (lf 4094042125) (lf 4094042125)) (node (lf 8634004080183119200394) (lf 9298113889528636407886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090831) (lf 765699907515662356) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7748434236364146507923) (lf 1008913531397734458) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606373) (lf 864791188308672558) (lf 12416606373) (lf 12416606373)) (node (lf 974937) (lf 1062965522348212272) (lf 974937) (lf 974937)) (node (lf 2023655) (lf 1062957274937262148) (lf 2023655) (lf 2023655))) (node (node (lf 10671579283) (lf 1135030262339436640) (lf 10671579283) (lf 10671579283)) (node (lf 106115288604825) (lf 8855301946572114755638) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843416) (lf 7231862342004387381256) (lf 1843416) (lf 1843416)) (node (lf 3293449) (lf 6567833617236861780010) (lf 3293449) (lf 3293449))) (node (node (lf 1384489) (lf 9298077831044803428376) (lf 1384489) (lf 1384489)) (node (lf 106115691389089) (lf 7527172407557188288576) (lf 106115691389089) (lf 106115691389089)) (node (lf 108807751488355205487591464) (lf 6567779557548658819084) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490133) (lf 882806686598266936) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 15972810812) (lf 1335431)) (node (lf 97318121824421) (lf 9150341752166807830558) (lf 97318121824421) (lf 97318121824421)) (node (lf 125907840344261) (lf 9298113881832055013440) (lf 125907840344261) (lf 125907840344261)) (node (lf 8855486620552901755048) (lf 8707655913298387664908) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885787659) (lf 837761900606865448) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 6863008542915004121128) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 116007604027400) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507124990184) (lf 882795697656070180) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1745045) (lf 1080971125838446656) (lf 1745045) (lf 1745045)) (node (lf 93696104730989123407855638) (lf 1008911876090232878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 134154579509308) (lf 8120901717) (lf 8120901717)) (node (lf 8389615723) (lf 8707628904894762926116) (lf 8389615723) (lf 8389615723))) (node (node (lf 88521357582479) (lf 864774695634190360) (lf 88521357582479) (lf 88521357582479)) (node (lf 138001528610987) (lf 8855392018564662329398) (lf 138001528610987) (lf 138001528610987)) (node (lf 1597603) (lf 7231916385199915925512) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 1062942977796046890) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289417) (lf 8855256897381701435422) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893165191) (lf 9298086864632337252424) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 8707908114877520871436) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 131954482479150) (lf 1171471) (lf 1171471)) (node (lf 401449) (lf 7527136365566029725736) (lf 401449) (lf 401449)) (node (lf 6510190665) (lf 950356287928270862) (lf 6510190665) (lf 6510190665)) (node (lf 13724936103172250681444) (lf 93469226270762) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 6715326495144419672198) (lf 1117002671837872200) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 1135019264605519918) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 16376291444) (lf 14564270233) (lf 14564270233)) (node (lf 14020088513050675216444) (lf 855774093315112996) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 319523) (lf 9297978751853001097240) (lf 319523) (lf 319523)) (node (lf 35738356244527) (lf 7527172404258653405242) (lf 35738356244527) (lf 35738356244527)) (node (lf 15906676933) (lf 104462731952136) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 101166881374256) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 878304192119652376) (lf 9597689991) (lf 9597689991)) (node (lf 4094042155) (lf 7527172388865490616350) (lf 4094042155) (lf 4094042155)) (node (lf 1044945627757707400) (lf 8265096220299510841420) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091597) (lf 6494019603950962294798) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3288457225) (lf 1135014320695902262) (lf 3288457225) (lf 3288457225)) (node (lf 11289668611578869858322) (lf 9298077839840896450600) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102762974726248130400632900) (lf 116009483075620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 11946688562) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822190145161576596) (lf 1008919579315667022) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288719529) (lf 7527109351664846848054) (lf 106115288719529) (lf 106115288719529)) (node (lf 137453047988378) (lf 81372987424776) (lf 137453047988378) (lf 137453047988378)) (node (lf 137455464202430) (lf 792724797909237798) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 88859811084653856798556166) (lf 7527172385566955733016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819325111) (lf 9150512904345811009594) (lf 12819325111) (lf 12819325111)) (node (lf 16040911015) (lf 81373255860236) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 8781713125362212110384) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40134926082057) (lf 837759151492251678) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315365925) (lf 8265096195010743402526) (lf 7315365925) (lf 7315365925)) (node (lf 59928551710789) (lf 9298239990318203011150) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 6494019607249497178132) (lf 16040943823) (lf 16040943823))) (node (node (lf 1243006692703223812) (lf 1116999922454822970) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16443138213) (lf 1008906378532012078) (lf 16443138213) (lf 16443138213)) (node (lf 974871) (lf 950367285460631602) (lf 974871) (lf 974871)) (node (lf 66528440393785) (lf 1071986464424575084) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12550627467) (lf 711652307095502872) (lf 12550627467) (lf 12550627467)) (node (lf 9150449853405433495704) (lf 7600959378354602573878) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 843877) (lf 6567788562548890320904) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 7231916403891613597738) (lf 3178773) (lf 3178773))) (node (node (lf 57727112241189) (lf 9298086838244058185752) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624272048) (lf 8855337980866691924032) (lf 106115624272048) (lf 106115624272048)) (node (lf 132506789404841) (lf 8707601870102859120652) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359067) (lf 1098979471933276216) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597579) (lf 3195245) (lf 129755526299716) (lf 1597579)) (node (lf 101716705222823) (lf 900806791724908574) (lf 101716705222823) (lf 101716705222823)) (node (lf 117111747289221) (lf 9150666030031676768320) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 97865930522636) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 1008898686447255592) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 7600878305864728363048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130855776895118) (lf 14161084424) (lf 130855776895118) (lf 130855776895118)) (node (lf 132506990739632) (lf 765703206855852070) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 3691192343) (lf 927851479636181027) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091751) (lf 918844280247222318) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288921) (lf 12751364158) (lf 6510288921) (lf 6510288921)) (node (lf 16980599027) (lf 792723698397610020) (lf 16980599027) (lf 16980599027))) (node (node (lf 855771900802187414) (lf 954846689523777560) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1126004372998078634) (lf 9298167919530025418806) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852597349) (lf 96766150443016) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 104465013653546) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034123400) (lf 7527109338470707314718) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 40136939708425) (lf 9298113886230101524552) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 129751768203276) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 25840603750411) (lf 878307492667850806) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362477609) (lf 9150449844055423057960) (lf 4362477609) (lf 4362477609)) (node (lf 925773) (lf 14161182740) (lf 925773) (lf 925773)) (node (lf 16712114419) (lf 1062942981286101034) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330573011789929414664) (lf 927853684363739212) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524279136281) (lf 1135020364117164078) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007709) (lf 6272523563778688778248) (lf 1007709) (lf 1007709)) (node (lf 139105000128748) (lf 8707718976887310499876) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1368227) (lf 7600896311467144855576) (lf 1368227) (lf 1368227)) (node (lf 35738356146207) (lf 8855337977568157040698) (lf 35738356146207) (lf 35738356146207)) (node (lf 15369543845) (lf 9003056017858387312648) (lf 15369543845) (lf 15369543845)) (node (lf 3277113) (lf 1062946276330930224) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134610055) (lf 927848735823216664) (lf 10134610055) (lf 10134610055)) (node (lf 2885984269) (lf 8855337962174994251806) (lf 2885984269) (lf 2885984269)) (node (lf 1663051) (lf 8855446073854818779212) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152652) (lf 792711603769704462) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 106505) (lf 900827140340645946) (lf 106505) (lf 106505)) (node (lf 12550856883) (lf 9298086847040151207976) (lf 12550856883) (lf 12550856883)) (node (lf 134704738771141) (lf 950367284655325222) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147495) (lf 12349341752) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1008922875703066708) (lf 1269787) (lf 1269787)) (node (lf 136901614297257) (lf 8855274924974350483510) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241820749) (lf 801728703729385480) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 828753594928267302) (lf 3285391) (lf 3285391))) (node (node (lf 127005875314855) (lf 8855337958876459368472) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581121) (lf 9150539925943575281722) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 87970325954572) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 1044932977064640562) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110512261111943) (lf 918841536971112478) (lf 110512261111943) (lf 110512261111943)) (node (lf 11068532865974057386020) (lf 9298167906335885885470) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 59928551661581) (lf 9298167936022699835476) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 9932603412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268876947) (lf 900827140743299136) (lf 10268876947) (lf 10268876947)) (node (lf 16443187349) (lf 900822184887795758) (lf 16443187349) (lf 16443187349)) (node (lf 2023641) (lf 116010825252920) (lf 2023641) (lf 2023641)) (node (lf 13872496543863466033208) (lf 6272640672762163413028) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 87971266199692) (lf 7600770210677578252312) (lf 87971266199692) (lf 87971266199692)) (node (lf 33539064487979) (lf 9150485880549023481910) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 9002803834970951778346) (lf 3326229) (lf 3326229))) (node (node (lf 57728185999399) (lf 9298113859841822457880) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 7822338327135587500096) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 6567806579146423091212) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375457) (lf 129754720993336) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p33671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4a402c805075645f28d4c2b107d1469e38e8750a34b01cc0a251a38daa1d028d0c0731b51467e1b28152a33b119424d519b86ca0ff26cacd95074540e61ec9038a26f059c89b5199899e155a8cbc5d30c2d46568158022a3271c7c3a05191822607328c7c10902ad4636374870ca31717fc2cc864d0e421cfa8a6c7cb0fa2214c403878b100a45340c6511ba2360474404818d0f2b1f543ca51898aaa1d028c3c78f062e1ee641d87b8a30b200c8c1c83b0f09460637386e30b3145fe0828022a1df43bc0c6517da25a0f928bdc849108e1ce28bcc7230e8145de3e587d110a6201c3c58805031a15042b6517588ca45ce33a849aa2db047c1e1916ca2e3069c8b7c3d3205d44e689c878aa2db147c2b2816522aa06328b5c7270e4a16628b4c793225a0f9a8b3c72907b21d5a8b2c4cb09cd138e20a84e2a2c7048c88851618fa243cc0c7515f8b5a19728aec45f091d456e26584e2a2b3201c40251578216139a8aad0450281454e08e9110a2a3059c0d140938866143a048c0910012024a87fc5ff21fd453e19b83e8906717342d68832a29b13c42b6514b8d7e1b342cc514985660fa28a3c6e50d7a1b1c38e913ea28b1afc366913ca2871c641d58736a2830b7c1d0513f8e9e44f633686710b3144ee29c8156a273214c3ff5137879e04cc0cf51358a7243ea3f5c51909921faa899d03122630f94897c805225b201c3e8512b8a6a182c38851298a624472893c6570e8544963ff9030a24704240c051218216060288fc08908b144760d88572a237147c2b6511990a61f2c1f240ff820e03fc0115117885e116a88ad0610e6d444e4248846a22315a41dc816503191fb641d87eca21f132428984db221b17c481847eb89b605043c1c7eb10921e0a885c7290dca44261e68750a20f14c42b95105824e055a881c5cd0e9d440639b856d20c3418442350ff8dca17cc2cc872721fb19b43a750fb8256055a87cc3d721ef0b7c19550f58d7a1b1c2cc50f3900e1e4a878c805100e20f2877c3e521db1e2c42987caa1d704ac378832aa1d314a427250e7882a1392872c3450a4a05122edc09d1b1917662ed85d90a1d438e39490e18de21d42389c1bf0bb61c4a86fc83d21bb201c3c350db8b5a185286cc5ad0cbd435e01d8022a1ab029c2ab50d38a6a143a868c6292185433e316824ca19b1a542d685d304461852865c5d30446204230ec4fd09fe1872864c71d0e81431e29a86110e1d4316051824e8fbb1ff43ee47978f3a1e5a861c4850aad4306218845aa17f087c0f550bd8906155a85dc5c70bd9094e04e8252a17310cc01150b787fe135420850b58cfa1852859c5290a1d20ce34786168e27019c0f5470b8e1613fc38948179066205a858c6270cb942be0bb817500451d663ac800685b306dc18882d88eb71d6c00350ad8b721972855c6350aad10a620184870851104e1ff85a909aa104a854c4810aad1eb642087ac8f1305143b4c7690f11429e2a8848ca14b1ae407d876310611f1e3e387aca147100c21450a180ce143a84fc7db105f209441747c790821f1a408c06103d11e76420879c8ecf15ec3b38810a13b18a484dc62b0aad42662cc802303c6166401186f3212f04d41975091842e06f484b81cd0afa15fc84850978012002c0f48587049d1ec6316824e85af03a416b475f8ebe1ec284ac16d0741424e3d688410f791ebe20180450b7e10923bec403008a16fc21347638ec61df222ec79f10861eba002c1bb03fe0c4422e800505b542460f48013049d423e280832ea11b11a4246508b8a6e116a844d0670309421e29484e69b6706f402285bf0399367631b80a904a136560518d8d8c66093a332c5270ae11986330857f0cc9308e0dc8051052a075a068c8530f15033e067801301a12ba65748c23185212a46194c23897e12d46114aeb86860ce41a2898693530cf41a389a895d3131425c84af18a10a6602685c703ad0a3e5758ae90d662b8a142c28f050a365414c8d9c850b0a241428db2851f36046c6828f1b0d42160b590838152155a840c1b106c60ff283fc5990ce6197a83ec0a50aad41ee3138407090a166433c846e84a718b41294a1787d2285641c883b0f9d18763a78551093517962f28a1114c2178c52f45e58bca285c2f08a148bcb17942f38a808c3718742be861aa0f30b1415889a2a0ef059c0ce50758c6619ea839c38f05da163412950718c6a093a837c3a520831cb4395859882e341040d18171004511762e381d888af117427e8456a0db02e483446318c6218bc2ab506b8a6e0562834c977017a25fa833c16902d6008a832c53702b517c640085ef90921faa2bbc5f10aee17ba831c171015541864248800a0bf11b4251505d837a06fc11e47498a1e1d242ab505b8a5e15ba82cc3690222056282bc42f20ab119424e5053885e1282828c42f0939413e3948752a09b1c8c3a2504b88ca1222824c5690a4a04741a28191208f0514822c78b10a61e021cfc53902b50576125824f02da18d431b855682a705742808152873b0e7c2aa839ca087170c312866aa08304b40b781a2a07f16bc309503d8ca240ee32c8598a07305cc0cf5037810e116281ac525067e1bfa816c3bd205940ce28684ff010e042429ec36902b113b626484ed0a7a136a818c5650a2615642b6502f82ce067a816c123031940ae04d809f0aad) (ReplayFast.packedGroup 6 0xf6c378832ea4fb14a48e7527b8e3a155a93cc6e50e2149de234848aa4eb047c19f8144a4e700e421152718b6a1972937c409092949b62338556908704d4421526b8a6215ba934c0d10ffe15b22f8c5590d6640c42f8849489b31364933c5ef100215b2932c1170db1498e09d8d6aa4c304b401151b785c203ba8c5c5bb084945de1ed819e8fd71464359856109ae1fac2f784f7236d4536370851909921acc2b09035106a20dc3f985ef087e1252887c12d01dd433e318867aa17f13ac3d7830a87070e0c3e447838e3a1d4a09fc783027d425e0ee9096a0ff1aac81a47598eb21dda83dc6b3206941ce33a90598e3a1d3a4d4c2df064d214e01a803909c9212609a884780ba143a421c12f004521062f9918a9077189c83f48398aba211a416c56522ed20a62b2914c904f027c83d415d83820572412c559221d20860d6917c903f070c839481d837e433a407c1c1219d1f560df90be8acf0d0c4d442d783760b5a14cc201053113762969058831f15a40c741d5836e075216dc1bb05b50b760dd82dc83af06dc0eb41db836e076a207c3ff081d10461ff841089b7132426e44d78992136a24ac4c909ad064e2b48192831715a40c541918ad206420e3c567092906d60da81c68f8b1f543e247f590861fd23adc8430eb52036421882c8fb3210c3ec477990861de2405c843103d1e9e41487a68ee720a43b944f9907613e23f2c83b10711f8e42487e28f4b21243d247c990a61f923e0c8530f811ea642987a88ecb1f243b247fd8f92209a3fdc7c910391f7e3e487de885b1ff4216476f8ffa1dba3dfc8250f7d1dee412877a8af721042bd475990821d623fcc841104115ee405857a8fef203c2bd47f5901a15ea2a4c7fb0a911f963fb85488fc71fe42a444f98fea13e2216c7e308591f863f0842c8ecb1f9421640078eca001a3aec75d000d497e2e381d9836e076292ec123031b15a40c644e38a52138a92dc167034a049c0cf50358dc240d2816c5692059496629c9216a38f06bc8e3513586c244d2874c4cb21d1104e0178412a18b07048624811837e20422edc1c10bb541c60e090708843100c21044278806109a354c4cf0d5103be26880ee839b06f40e641eb837e07aa0f6c1bf03d9092e0e0824a83d306fc0f441e7837e079a0f2c1bf03c913ae26584ea89cb132c27244e9899613a2237c40708dd108e2018422884b100c212424d83820932128c1c104a1093e0e0824e85db070c17652578a5e15c28f2c3d523c944de0d39136a4ab1c748f7525387a24752129c1c104a5432e0df90ca9b3b07046ce5251804603fc0928154a49f1c9c392867121fe452c385524d82ce0f6c09981a289cf14ac273524b8a6a1b2c386870b0e821b9c302921c89cf132c08b86cf09cd492628f90310f131e2440452478c161c22922c6cb219149062659240a48700cc04452418d56045c2735103823e0c6a368c6ef22051b0636886c1227948fe38e920ea47b48dc91c8742a4771b0c89e51cf8996045c8e752398c9a46c291bc6530da61d1a91ac42f0a1d48ce3e1878ca463102422a522f8f62213a916c12b02b148ae0e88f66a4531c3438886bf21fd489e09390388adb15942b648478a3a211a912c33d0dc21bfa423c8470e6d474e1a991d2a44715a408e818ca44328541f1521f81e245923c5c4f10f154876390871f0b31486e2aa8744a433461409e512d8ca648623c2c78510761f3c1f247938f2644b41f052198c9a166290bc6e906c21c428aec63b22b9485619e92138dc21c0a908c5df0e0148162969204a41f0f6c87044d9899213628e2c56923891e2e2b483e90f961f3c429883b0f1620e40c684f70e05483631391b0a4171e440e880b90f5720a43d582a08d9314ac3645209837a0c12903c6e50e1946461829191060d1d863d980070ffa1d828f9c3d723e5446e2b4911aa40b1b548ab4d8d83823632901c11d028148060388144900f10bc8b947ef8a1605523d8c8070fdd1dd63ea8774828f07043d8413d828e13c409e51ff8f6e1f2a8fed1830f9d1b2626586c8a3f713c4277831a89c7132c27150e78996439a8fcc80923ef1f4c1f551f58a02143438651f385be43aa8f8c6d30e8947be37287509b2b1bc46ca91668d931b2427351578996455a8f6c1d1063547ae41487aaa1df15a487750eb86a643aa423c6ff06530ca442351e9877204741f290ed222145862b482b1017245841f351e7a2261f326cac72907ae05cc6ca91e4a3b314948ec51bfa37e1bfa8bfc11922fd479609991e382e6068a8f0c4650aad477e185831d061145063919140a3bb02cc0c251db869e0fe28ecc14121be1bfa8ebd02b218602d2194c849106d0c9e193850d0651475637891a6a3a7042c095852d02ad474626486b309b5473e36a84e6a39b0eac1f251cb87ae438a8e4c13307b640ba8e3c533231f04ac1a9918ea38b06348e1d0ed07d1470616f8353060d46fe2f78836a203159428e855d2201421e2659086a2df45bc8dec5010ae51f0e42487c2a377132420584d6a37300cc05a47b790a61eda8dbc8370dfd1e1e2b28835107a214c403878b0f0e064406c8144a36b04248d9c16d03011fce42987f309f146c637586ef0b3146be0d3916f07a6458e2868750a2330ef488c9162a35b132c085852d09cd46ae35586fea2331e2c1d59118a2fb14cc2b947d38faa)) (q (ReplayFast.packedGroup 6 0x12b64b5892f095a255a9f1c01f23614f86163836307ed4f7e1c2837b1f354f76717825f1f354f6e313865f0d224f3c94a8440a7b34d6430a53d79bb609746ec53d584863e6a9e9c2791e254f461c28ec2a79f18cc1264faf81023cbe03d80229e374f3c78d8faf04aa3cba78dc25b04c23c6a9e7cf871ede09b478753cd801e00448d852d98bae4b629e5c4bd098e27aa9e4c1a7275d4f1e3a987550dde45aa9e2c60f222d4f0e06380c500454f0620085c5085a206c2f5521f80820114272475983da1bbc2eb87568097009c91181910a8a058c0b0804b09f203ec2008758a3b31f948c1921ea1cf14a427190e70d5603c48ec53bf836e06ec18c53bd873a0e840bb824ea77714940a0532d8a4a4cb29dcc16d0305487e2929035243e05028ecc6e123b146ae3708525258a05943c791550fca03c48d553b788da008a9dac52921cd4ece294845a9d5b0a2c75653b1807600fc27253af82ce060a9d6d1b10ea904b6817812d02ce140409881a102fe139404c803f00454eae38c8736a753026406645438cea1a72231c54308c2118c3f987f7009e10b29d3c51f0ad944263949108a74b06d42f587fb0f354e8e307869ca7431e34962539f8aa212229cec17303414ce699c925ca7371d7c16e52678ab2499a9ccc1a72729443e0e7831a82df05bc88753978dfe0ca439d412d825a40ba9cac167030140ee313903aa72715443a95261826249829c8c5170a42276a9c7c3d30ea146fe35991bea71b18fc38c8738a717102c8dfd1bf09294e262c6865ea2ab048c8aa925ca70f1b849ba53858e4e1d5a9a0c24b08811fc63248738888311049a087f11ee609d46fe534184aa09ac1348e028fe3097412f8e108883110478f8ded04c63c32220c4411bd609bc78944ed84aa09b41348f9689b709741308fbe8883096412b8df2887f14749c24143899210fc3f487f10bde1fcc3b4883702861104380443f899213b426d843f02861e043b487f3107e4d0221fc43f088e1fcc41a8700a70b145c29289f88ba3157c26b45cf8ba2173c28753838a26146428a89dc93fb27f428f8c7ca6b316bc9ac538184ba09a47c0537f8cae02d29bec11f02814dee1d0907107394de6005824ea6ef02ec73453758a2e1acc2b092c0a3b3047c8ec5373877a048c9b8c82d07c94dbe043835d025641929b6c16d2625045620d811521d14dae2058e34a6d30d6c374912aa6cf17cc38553658cae12229b1c80320614d8635986fea49f1b943a8924f0ea94d7e005808aa31b0d6c8c646c78a621b1a9aec7df000d4d6e0518022a6b316b43a3457b8af61f5a9abc62d215948061a39200a6ab1aac3f29034a6a70274127535180b6490a9a7c6950e1548ee91d874ea27f48e489f534da1921c743a185b502da0f3482783a3234e189c0e0850523624d2e2038556a69316f436c534786c608fa9a2c35726870b1c1fb5341887a1c0299fc465100d4cf683d90f120614cee366870aa67344e4818531b86ce44aa363c71d0dca49543a783ef240e1c443a186c70d7a173498d53378bf6487299ac6070e154cce3599284a6630344962532f8b9a45aa996c0730bc24a32995c30706160b840e49311a622008a994c3c7264f02e40c85325a2d61d3a991d031078605943ff80d124b94c8631b80a9049d43de28084ff079243da98fc3c5031d45060b991408c1317f43048598a41b432438e87430b6a469c9068752a63b1aac864531b8c4e166298cc7f70fba103a98bc00b26214c5616f93138e520e82987c071261e0d1c41e90dd02894c460589088a61f0d1c2f18704a61b02b40c2530b8c221c42984c0bb03154c1e40191830ffe1edc08f8141028a03c40358307047e0b4c0e78318a1a3119c245848902f24342982cfcf09aa39ea981c6790cee1662980c5b708494bfe38c87c8a5fb03440c747c58f8a214297dc0b91cc14be63ca883ea5ef419c01180b102fd4bd68ac856ca5e70da40a952f18e521d5a977d2bb03094bb6284845aa5d710bc24d52e980f604a40aa52e78cea1d3a91cc65324714b9627f850d02a94b8e01f8422a5c314340ab52df8166008a96ec55309190dd629c860d06ea1c42933d26709ad4b6e21385b709194b6603081eca5af451c96b52158bce485296bc657257d4b568338180a5a714e41b686e524514b46234863b091d4b3e38e92cd8dca1d3a175c2eb0d514b2e27e850b02b14b263038598a58f16fc851508d8cae02c484652c58786059492e525182524942961c6270cbd4b068df84d6a57f1c743a252bda186060a95dc03f08494ae624a922fa45e1cca95bc09901694ace30692b2a56b0dac93c52b386d61c2a8bbc13322ed04fe09f84d6a5630bfc0c052af822e0612956c1df0de61772955c03901154aa637883db0ead46ae8d59164a53f05b4391929ea54f1b2c38552a580ae022a951c3d925431ca43a8409380be024a94fc7430e82155c2da862b0cbd4a7627b86fea537177c22c52998cae449c91b8551091a122401f8426a52f1bb417186a8a52b40ac05a52938a4e473a948c5270add19be235866f09354a3e1cd8556a51b49d486f9212806b00d4045528b8e52155a944c033091546de2c486d8825f04bc8db5277816249da943c0a31b194a1693a90df20694a0e8d8874ea50300cc05a80130115487e355921e893318c424c846ea4270cfc909527f8266) (ReplayFast.packedGroup 6 0x190c4b9494d8c9219044a6545782da0f3498954558806101c244545386e61b9478d545188061f52a27c3730a72481aa26c109030d512e11481cca893032425154478aaa1d0aa22c86d0bc22172a21c36328830b1c1fe543f838a3c8413b88f2872b0e542ab543d8e461d0aa1dc537080610143079036a873133420294238de2508aa1bc407099a50d60b687230aad50ce201840726c91f5629687d4a8631c74a17c407099a50b60b38556a857101c2029172a85308ac8c8542784564ff2a12c539099a101437494238256143aa10c6cb0a720db4903541f813a0942a0ec3452775506e82083a0a45f3c0c32d86290e9d13862b0922f09ad0e262708426870f0e242a38386a59317ec964473b8b9a18bc2cc47358e6a14fc39d51ab87860cfc8d554198012004c05a4429807e16dc214541789722fd2a0ac0bb1671504e11581cca823092c126800b2801503e05e8a74a81b070c0e083a4a81702740a34299836e0a62852c0e9004e1a8485254098b0e093aa03c82d07d150160e082510b1e008aa01c03d114550062bf81cca7ff027412553fd8b664fee01e81cca7f347e481853f78ba6079a9fac6a105b94fce009824ea7e3059491142318b6608c49f5c0370399089611293eaa7df161c32f53ed85fa1d029f5c5d327d3016c0f553e78bae079a9f1c06103c94f7e05d8b12a7bb124c82153db80b607a29ecc05b03c91e5e2e981e887071e5c7b2438187020e0a9e9c6a10d6d4ef608481b2a41b0bd40c250db83d200642cc503b809a3d727f2c22100b63f7e2eb81e89f0b01340ec46858d0a3e0e2e185ea9ecb014414e8f5d8b92075a7adc0bb16052b6e25984c715b53d4617d81849e5b0ecc1d14a9f81762a7a795c7fb0f4520462eb88109e3714e4388406780ce018424e4f158c5a4312787c1ad030d3c0e313865a9da719cc21a849a883b119432a841d0911387606290629bdf113c2d88039084d35de0d79256915316b42da8708913701843ac48939c223c7c13c8fbe85b31a8416c40a18e3a02843a147d582161392050c7d5112648348d380210dd6494c9a682ed1136224c9068407234e141438e85570022163c00f858301421d4c34893e1049e0fec0e681791bdd226e2c785830cbd225e38e91a28fab224c906858f003e093c38e8893241a101c8d385050aae1d0420187d505fa0fe40bc848a8fab1c748938893241a101c8d385050aae1d0400c80a10dde142427f925524a6225c0bc83f907f61f54179836306ca4f6470e889b1da5225e449920d234e008405086eb24a637bc9a682ec912707040de81c30142469c377871d0ea649544498897032a4f643498f1a912f07040e181bd0142225c6f748998876184a44bc00f003a225c05a489391264f842c885850e3a226432f87429133224c0e081bd038602846f788978e3a1d0c8d3850521860d8c0bc83f8912702840e081c3073a06f40df88931aee3c3c7958f2d1e060a4c44c88a8912707040e1839d24a6225444b8893038602847f448938782224a6bbcf15001e06fc0e1801703ee35dc105808906ca3d6a78ac1c103860e740df8f5d1fbe3f947c2837d052622a2751cea31f8a3ca413a8e1a9d473a8c79e826b1c5d3a8e134826f1bf13a3e7478f951e7209547de4e8f9d1e095c1348f149d1f3c9412e8f789b4319643a14d779b4208340fb8d769b433d740fa8da09c3b3a3c75181f71da537be6f78e1d1f0609d46ff4e1d84ba097c70e4def9e1e3cac1318dee9e8f3d1c78c8e0b04ea3e6a7a3cf4704c609746fc4f47a7ba3cf27a0c30b1e7f03b41764f219e423cfc70182611be53cfe13393d29e4338ac79d825f1f2d23ce479826304ea3c5a479ce0704ba37da44ccf2d06fa3c3a152c5b90e8d02868d392531eca3c84050871d0ea60b4c8d786271e810286169839d24aa1c743a991a70dde46bc7b281950c4e3cfc7a380a12076226447b88ab054a23cc3488f4d1eae097478048f39ea223ca81dd0c905a60e7492a871d0ea6469c37791af1eca06543138f3f1e8e028428286d3279a46c444b88f527b6449c7a888f09ecb3d1c38e8753235e189c16991a70dde1bac27f836327c24f9c7a0839d0cf615bc7b2930311e2131c4754f6591e6131c4774f478e3a1d4c8d786270142469c92983791eca3cdc9de87591e8d3d962c1858524193d462f18f6a9e8f3d947a8837b1e9d3c8637781e681431c743a191a70dde141438e875324aa189c79093590d1e184c0ca8f370cbe0d8c1fc867b08ca415c05085569e431c743a986271e420c5416991a70dde1bac9298f4706c64f849f38f41073a197c9ef88b9117640ea7a3d1a70e3a1d4c3138f3f1e420b4c92a92531e820e7486d900f1f4e09747a350db862a4f7c54b88b911762d8491c85e316bd065634790da8143065405080c8a77b070431993e304a146be38e87429e431c743a191a70e3a1d4c7908691235e4ef29f3c1cb0da60c129dec6ef0c4e19ec28485050e3a4324369865f1e6e11942ab816b223f032424e4f41a77a4f3a44dc5df00320044201889a9e6f005c00c91b09e43469c1fb83630e3a3c843a986271e6e3cfe2dc93cd03993cde7e48f4104d2401a790c74705fa3c8488f8f3f04e23cda88fc26904da4012790cf211f8e09dc7dc48a5806e228e2dc81cc9137228c45285e1223e226a7b2c37f070a3d929f2c37f1f3d))) (q (q (ReplayFast.packedGroup 6 0x114a20cc4bd0e0a0ccc1a384190d561acc8438307172a0b7c8744419868e0ccc25e87050fc21064874c3d10de2537c9a1875515222abc34883c50c92406a20cc3470666158c2b488cd11962a8c5ae8779058e059438c878d222611dc3998b950c76421c87484190d8a536a3f0c347066612f4382847129a62a8c16392c08ef3533c5514543900e150c2a8846b0c024a0a2e8c3cd209d103626485d1092a1fcc074840d00aa172c07b87790fc153961e293f0a9c701cc5c054e1869e537e1e883f6a9bb53541d687c584861f12a6dd13d0d35535638c94d4a9b30f34394904f299a155c336867508dd535e0b4812ea93352647d247c58f8a0e32a6ac3ad0fe1534e1a783c902da0b7c1ce8303030a4c7604e931ca47b19d438e923d0e9d533e163934325820ecc9f894cea27f432438e92370d8644fc3a154d185ee3f8aa67ca2d134e2bb4993c11d264d4b061e683f68e0b1c1496094c9834a531e0b39122a663049c8b8531d807a02d2960c705266212f450092c118f6045c4b4896b034e0f4c09652c1a26e2e6c370833f0a4a157c9cc80f1299e4b0498e8c88a93b43245d1547182ce40bc0d0809928e152163ff80d1262a2c62382c705266312f460c519f8a5247628c3d27d0852115a781c4ff25411c169988f030e0a12f453d5097835a04248cf43598de20f440958359035a3c3c0a9815707eb14dc1fa4705835a04241b28f0f02a64b84382812b231e14dc1e883f580660fd4197822100b60232382c1091e1e06b41b28153006615a423894c7230e25ac4b48b9b17c6059438c870518f6145c3598477106e4894572948503011c16084909688ef444c2f785630a2e1acc24a84770e09461e28e94c702123c3c0d6836502a600cc2b1856d0ffe03448c392c5270b4c545845187821211c446788d116be53245cb90978a5a521c890948120cd3c0e7818983212e28dc53d93310a4a158c2b688012226472c5238719069e158c3978471270a29e408b90bf0d56461a9c2d1130ac61cbc3599187a93a1cca84bca7b13064cc42b18471023e0cfc29286f50ada4cf44018a790fca045c81a921323b21aac29490bf06c61792781c4bd1e050d5e1ab90969e074cc48c391cb29a22f8a32dcf03270a196aa68c3d10e5e11c43308649075a40141e28b46a30f28048c39330a99f03c408b937518f5461e5cd833f0dc2047429294cf230e2f8c96283c30f1e1f948c187b90dfe484c3b2831706361aac1698201060e0d8c57254cf81e2045c3f58c7aa30f2e6c0b683cd0e520e84169833f0dc204745a39315078e461aa66c72921060e8aa65c6490e6953262b1851d0ada13242f886b3299142fe85f9164a993200488987ff0ad2158c0b287190f9211de23b8732a17f14a485f54c593664c544d15331a6625312a63c3cd02da1ca41d181ad02120d9478792e1013a363497854c5897a3222a5fc7af09d54cc68dc9330a97706f418151b988e206b4084912306ca3c3c0b591b8a6634cc453d855b130652ec9298a36a97714942b694bb10054cc692994bf1402156c500851d136615b49a687ff26622712a5fd253269a52faa61c525028a1c0c03585df047d5306121838ca97f12f45f18b9b297b4b143c794bba6aa4322971c3290df93f869718fe1084552e60b283ab22c152de1d591e8a96b479c1f354b38012002c06454b181720efc8e181908f1705941dc878b294d52be1f491ff062d52ae1de811d068a4a1481a8835107e03443e994aaa95b04741a287bb0f6e437487987cb21ca52ae0c880d707d152a61d491e8a94f05941dc91c4a94b0ee408e93f1208a4392a51c6430c922faaa30c52728c1528629283450e05527e0b283b9075251aaa4ec6490c862a0aa4dc5f70c0645aaa3fcf2709b63dea7f3c10928fd3f8608981869f0f3e1c7ce8fe706fe40127c3cfe11f2e0dec7c34fe1870a0df47f054999f1e1be47d45497880a133428754958faa14b48c59156a4a31404928549385ca524609280eea91f13ec2838156a5c313fc970548d825201a27fec1c3037e0cb23f7c4fd0fdd39f68008e7d09aa3ff2a45c43300d1522602b80330119521e08487d50a5a455c2dd84252762061aa42c16b02120da48dcd1b902a5520e0b481c305da164c83347058992157c3f146fd8dfa13bc38252ff82ca4bfa439c30b06061a94176487190e221cc0115481825201f40aa547f810e4bca86bc1810206435c0c1547d82da51ee08b8180a8f31aac3a054778ac6102c8df54758a4e51ce08b916487c70ae41d483e2a8e304c40758022a1b706fc86d538d8ac64e32900c52524014a162929284a51b14949465161877e4582380c5250e014ca6316865e89b7095426d49fd887e27f298ac123265117c628985f0a4eb0f5c98a52138a4a484a3b2c52524e9100620087648fc310043f0442d880210b21c4c5bb07114d461109350832b17340ca4e1d88da38729c8c525272151be051824aa1ef0d3c87b546d8a62481a8a0c3d5228145f629384e4a2df06bc8be41ab835645ba363c6c7220d51ae8b4818ea8d3128424f8437276d519e0b381a5030142ce37786eb22d644f43a94499899642ca052c557014a126287cc6f121f144160d29104a8cb0c2c18186a50db11c06370833f0e01518e2019461822e1392a2fc4cd080a14e4372850ea8bb0eac9c6545b8d961d1aa2cc94d12a2) (ReplayFast.packedGroup 6 0x46cc9dc8113252a0b54a738cc491d30aec1538b468d5f1d0c027d2391221012ea928345023a14942b49535160e2d7447688e9054e1b848e283e92a5215140b081630f961f3ca0e90e509f203443db87e5004e013c0258317206a1d74357939aaa6b0d14a545533a396091c1a2811d295248eaa98c2dd08ba0a62a97c11712193b668e58be68557091c1a2811d0fc206241558ed9036651f4a93952d15ee2d0435994aaaa5b0d14a95c11d2a41549ea908b4aa8cb0c2c2da9464aa371acc39b4ed9848e0aaca928345023a48dc8f483e521de2f9c3e685412a4d0aae8e58247068a04743f08ed9055648eea908b069db306240d983511db248de1d794a917cd45ee3e6854722f50aae08e94b7294e2d2c1568ae6848f1f841558247067e2db4489890f0de224441c0c4bf0e090aae3f08247067e53745b64247848e04743f08189162e472c5b681b323664c540788380848f091c3f08baf055652f45b642ab8fc21494123951b175e04740c493f10f1e460c0a080f1121e244c37889110e0a2c5c5d782430556190c0d982cd030e3ac41298ecca21f154c0c249118e3a48dc91d8740848f1f8460e94dd16da091c5d78189162e244460986b3221e40d2488c1b328f9243636b9164848f1b842b187e11222243408e852502ca1c641e183ad0c9253549cb884510961aac35986b10d5a03443db87c10fca304c0c9831b071a484c08b85c7048e421c3b38bf50f46179c61154dda3961f8460e87e1175e0594a898b170e32158ca6e5529877a1e048c180d10f6e1f3c0c8831b05160fa2a93c5470c9245eaa92c3bf077a2bdaa91c1dd0bee1bcc21c85dcaa430ac4a58551f82d6155aa8ec3bd16b9546e3f09512aa33304c1dc8bdaaa2f27441dc89c2aa2b15540c25513aa260efc1dc8b06aa272ebc1e28b16aa230d14a5b550f83da10d42eb84a2a373160c2c586128fc346e43f0550da7b6056aa85c0992a0554261148fc8aa0f04ac1975505824a008a23bc56902ca1c6423b550380ae03224c6c07513194b1e02292c6aa0301cc6b554ff812235aa994c5b5265153f621b8022a9f70be41d254f987e202827a0cf41060953de04c80c8a9eb00fc0c252ef89d6421c27a92eea9e705741d154f1822e42faa77c1e503ce01942ec518b8a4e45948c5917ca9db045c0c354eb82f6155aa74c43309314e262c09388a5f340d497c92c49e070f347818572a9cf0bc41d254d983623bf2a69c51723a1533e0b693098e520e8a97fc7dd0f3206d2874c62d04a12b1603980711589438602b8088a1bb1f041c54edd87a2438268fcd1f1db91f8623087e0a08b15fc2c686d89f9316f49fd4e7183620fe268fce71027635a2686c1b107f9342612182809113097475f488580660b523f3c11d26111f861ef8189097e071a3bcc6f10ea919160b5824a8a931c9c12844f58b6a16dc2754463875a270a230c1b10ae9117e2b492fe8833145c2908c38838f12f47e481c6870341149dd41c7897a071a16ac09d0169071e2b4870505aa26c48e583d10de2494c4e187550ea228140b289a10cce19d438a8563078a27c468f846101861f8c3c687e7032613d40e342d585aa1c14238838102da533a1c0c38108be0d3c3bc4381822e10641c08b5c88330d3c20c43818e3205942b48af7172a0f141c044198fc215221c0c4770f1a4fc216ac705097a1064a6c898129a6222c44382d5227e29fa16aca4529b60b541b18a13144a047c19f86e103a20c6c3dd90dd24010b5619f86e10ac61494a6d8719023e222444284711ff23424a6190e91a1a212c81a8733106a20f432287b70fe6437418b831b0b960b541c0814500e6118aa6dc3c11449536620c84bd1f931c147e494d382da11c4a67d1090a0a5362a5fd087297d443e41a80d126293f267e4910f10ce218c89f8a04a21f443c5f388ef11d644fa887d10f07860cfc29281230dc24b143c787e523061ee49099035028a0c6c355820121922b9aa61c33f0dc21f943dc9035062e1aac1698306a21f0f0c19f81230dc20b1c1b192c50f1e1f948c187b9221e530a2a1c6750a854a0e7cd8f8104d23c62800c78f230648027e4cfc913860f0c7fdc1650e32158c1d694d5108a1f048004fc9a5060cfc09186e11f920ecc58393150f1e1f948c187b924020c6c55781cf058e0d8ca614fc9867e2c1c1e382a91ff63bb41f98fc8a5070cfca6783ad2505533e1e183ad200d4a0e7fc879587de3ba220cc4bd0e0a11c420c8a3529a626041e88794a1d31aac35990bf14ed1e561a7854926860d1c5094419897a10643ca89b0a0030e3412189a08f2b1c141e886f10eaa19d425489f0883312f4382841920021e543e450018f9211c4a69834f0a9211c4a6987e1869e0d1c87447c989722dea20cc4bd0e0a106422f8795869e11c4a6987798a920d3c1a383d124a64d0c573445f973e232c466923d09522e3220cc4bd0e0a11c420c845f0d561acc8438b95069e534c2a4445f8fc2117c1a7854987a21bc4a6f87551ff24f3c34884f39f2209947ff445f8ac60474292856916ba059438c845f0a920d8c55192010f021da43e4883f09e61bfa2a4cb5d02ca04742b48d090a921e543b492010ef1117e22f8461100e2e323f0c11d0a4a11c4a6987e106c62a8c9008769107e1bfc36d91088fc3232c46692c1079a44242e890010d2613fc28490b30b76)) (q (ReplayFast.packedGroup 6 0x1dcc025853703121e2c1df94b1097e0fa427884f702462e6c3e787e509521c0c5c685df0cea201c23691172a06414a3c5c04b0f161aac8d68b410f161ca435988b3116a2d2c35784bf168d1e2e394816d009614dc3c58517116622d45a084a909960454085890d29262ce42ab846d08d6008c8d8812929d11e2e1c082bf0ee6549457b86e1142d1dce0258537070204aca1c86f12a9e1e2c19983431ffa555405c82b1077e23ac0b2818f0f221dcc084812b20d601ac041807d01ca02b4844478baa9e0e04025878b2aaa02e415894ad11d75514557478b80962b8435591ad2a9e0e0415f88eb17b652b43c580b7017202ec2f18c692a0a414a475c381057e2b84aa786f1009614dca1c86b3246a02e4a5688eb17ce12fc4888be2a46b1acc15f86f10a6e50e40958b070f16178c1a98ffd168e24445a54ae18096554491a81092a8654dc570523587020afc91a9417a82e13c4a535235aaa2553c378804b0a6e04ac5ed84cb246a554e2548bd2aaa30e0402585172aa655541589550aaab0424a9b8a90aaa70e04aa78517057e505c5839551877e4ede9db94b0a82f0ee4a0b554fa3e6012aa82cb470cea2ce2a7ac40b172953763ea9495021653d2730ce1b1b3e034c73044a1894230e29e2c0872789505ea5393b789ee285a9d0c4f1142d47063559157821247023f0c34306722a8a23bc2b1057e2a42206c31b062e02ec206438188ee1f84489890f0e3a1abc1c044a18a5a042ca4a93b12a6111de02587e108ee2ebc084816d29263074a0b94dd16da128460986b30a2e132409186e10a6e158c489890f0ad2455c55d833d244a46fc41a84090fe612fc21584a9183211546058807010601f49db5157983a128460981090a6e158c043836925962c5c98a878d0bde48c424a44778fc23074025941729ba2db42508c1308ee4e82250c1090a6e244c48784cb22ae045448684a1175e05b439495312926155c8158023025201f4a74906b23620bcc31b83a4894314dc8ab86c50d56042448681150996158c489890f0e324b14254878d1816444c21793030e6618fc60c880708d611b425091b101265414aa755438212550c3ea554f899648d4aa6c4a91815505e3f09416aa9714b4a4a954990a60562aa3c6f107ae4bc2aa2c1092a6d550e09586f106a61264225906a884316dc210435d82560d740ac5541a5e254fe2ed83a2aa7b1c74a9dc3dd0ea14e5e3709396aa732d74a998b9eaa6f04ac043835d20d51fc62b183af0fe154ce2b19142aa6305b40c2551d8216245e095835302b1012e3f089170095267605c899caa2f0ae450b54e78da61b0c2cc54cb858a17843c5499d81762672a56c1650772470c0c754ab831e02e44d2546ba2c22692946c5e30df9285e50b86fea3170eac1dc914323ce0f92872c63708dd42e616283ea922f416c48b4ffba082155a48bc04f0972245c30e84bf13bd265e1588339024652c248bc4a913b124563f2929c920b1f4c3d9c2b907cd1e0605c8996809f416c0274613a2f21ca43a185b50cbe4a7c313842d8a0a1d3a027c04f2396184c1bc8345023a54843c094ab097210b23c0c4b915e115162939164885b0d1408e95210a4a15a437083bd11da51aca56878f06360c5c816819100a21a842a281610176035c16e90e5251a1ecc3c085c7085a1fca432c40521711ec61d794ca8c27416c25f804f02da1ca4a0688650f620cfc25c861290cb1ca48e594370d5e45e45fb8b6f0d5601cc94247b18a4a11c4027816d0f62219425c8bfb0c261acc37086ff106a034498a8b0e90cb12e45f947b1822e06143b0c5272762462a309d1cb16c9013e3b0804f0f62416c432871d0e821aac1a2811d2a42184a432c345023a5484584861d10c91ec6a9a804f809e416c3d8404f8ec2013c19f84bf0e3a1d0436186d3122a12a438e8c0d120a241c35749158c3a2dbc48b89150de21d72027c761097e1c743a086ab0e8604742928ffb028a01cc82d804e9ff714943c0876901a220fc9f886ff07661b6c8d3404f91fe23f40278bf68ec304743b083451ff654d4a6a546b868a0474a3554d5aa422c32841c2c5169d3fee3b08ffb210551ae37083bd11da437e3e783e8a1070d1408e9521296e12fc5844ffb868a52dc82d861d1ff521961a2811d2a4221927fdc4b909522ee2432c4a91605184e3098afe90c702ec6a94861877e2c223b0c7610972416c5fd4761a522416c3b087b189722e9a30ec6750c3a15ba3b0d39b108a03449f883c50ec21acc58a4761a736211406893f1078a213c3d885630a4a2c5424a840b161d1d76981874e8e371bc43a746138a4a01cc2f0814521be1bf21c3c60f0d3102fe12a8f3c809702fc02587e113a2472c4d88339024654844d04163a1060572029c05302c2058c3ae877b01ed0a0637083390dfd09fe4d883392232270a060c5ad0c2502fe02589c302ca1f84a8b89d1075202fc4d88339024643ba05fc04b0fc2270ca8b8ffb140a219c431871d0d5e2804321830d13a2219c431871d0d5e280415d89c307520594a8b886510c22684121946b07ce02fc06087cb0f9a03443e087a522220e341c3827f0502048438d802d0ec20b6a9cdc56329a923b61a287e523061ee49099035283a439418b831b0d4203a4a9842ab87725472123d52115ed012ea9982ab048e0d143f0818908e2012c0b687230366) (q (ReplayFast.packedGroup 6 0x20403d92f7166111768f991d30ee62f6a16ec27f21f614448f991d3051615d41ef82dd0ac21acc8c58b072a260a9c9db42dd87be2f6ca8c816507561c644af87cb0f8253045a0428b84fe26541454161aac214749c488090fa6200c3f287ff0f6e0344370833902c10a2e8da88ea82c30ef409187bb282e40b418d870307d20644356816100a2171c0fd828b05ba11740eb48ebaac20424475833306860ce40a98a97010e130c5aa48eb875e14749c488090fa623aa4cac27f23e609fc1d7918f0a6e042437895610a3a4e2440487d31002444c2ba89950d6655a439a864105720f9c1d9938b07660efc3ab93a115fd26568e98b0505720efc1f3427f932a15d413f899f240626c4029947d13f1480e08e834528fa480c37091b301e21fac9dd95291681480ea3e95591729267e901851d271220042f7855d04fe2654a3e899f135e555ca69499f8a3a4e2440487d30ffe1edc0688053133d480e13f83450a3a4e2440191832aae480a13fc9950aea556c13f857505560d1408e94b716ba48dc1f287cf2a4248eaaadd5712ab655844d3555b8a3a4e243ff80d100a640b4aad815f28f555c628e811d2712200c1a294b72a4248ec57648eb91d60f94ab7c3bf15d948ee08e86e1077a23b24cac995247655b62928345271247de8fb8808aacf0ebc15c83eaa477472c1a294b7023a15d491d4995a39615d4ab3851d271220243e99561132a55ae1df82b1075e0f9aab4c5550301558628e938910121f4c40091130ffe1f042ae816507720eacab05567938652e44d05565868a558e08e952115f1267e4d786e106720ef4091831b03220fa4145899eaac31c641c683e704b61ce29dfc2c507cd014e35985610a2e13242b486e106720ef40918281237e4dd441a83ff005e03443db87f3205a06449df8052a1f70d4c87d555f875e1eca8fbc3af057247daaaed4b91345556e4d79119138155663f5955781e246ca237d02b08dd55560789374a2d345a40c65551a0f20f9aaa7c51d2711551607895398ac2534aa8bc4150fa953a62818556a99715848a154b1868a47a288cc339223152b61d58719296a1cdaa0ad12f27111eee37081230f7543ce47583e5173220b48d6811d136d1eee18b87bb22b243cca0a548d877a0a0450a83e4922b0f943e789151059505e1408835107a03448ac9415a05a15042b653a18cea12ac581538b97c61d4438a9100a71315742b652fda5fa1f2a9b9c7cf0fca1bf2965c3bf077a2bea94ed1f7107d48d625a84c513b148c64ef84af13e54706278929ca0670ee476cc3bf16192456278891495c30ce41a289b692bf0ee48e6491186860afc1f448eb8a3a0ce49b944a18cea551a206c34306722a82123c3bd16bd012e123916f00950e060d791b4848f012c1c0840d0d5646b412384a106722e548e08bdb0f922d02250c40d0d564324123804b081a1aac8d684a117b60e0463f8773a9722d02123c40d07021acc123833911d623344658b9f0e3a1dca475c40d0d5643241c0840d0d6622ce76c8b4b0f9302e4158949e848f1f2420686b30d56091c1c088b311d6048c8648be70572529a475cb7b119a232c5cf8b5d0e3a532c3578b9a9167103435986ab070243245a58ed901720ac4a5647c9881a1acc1c0804b0e52128419c91c1119a232c5cf87738d5e22ca250c2470702128425c81232a422c92250d54f0e5223ac206c2470702012c09c84710ee61b8419c83bd081a12843e48521142e1bfc162883512be034492e815f29b91f2619c8c39177a44649028c44894312842909516894311c4250440d877a0ce437085170abe4e2c20647738ee6091c3e44773848e0e043b98381048e553c25c8b25177a1e2e05c949e8ee70ac425c8b24848f0e0402584710ee6091c1998343067223344658aa3010e04248358507025204943c586ab246a1ca418581c9004640aca98478b848e0ccc025838106861dcc19c8aa3010e0424835811b2066232c466878b16ba44443c691132a722444459c4bf17351e2e025824706660e041a1877306722a8c043810920d60494094850702364b2c46588cd0a6e1ca4a928af7017206443c685ef24621e2c5ca8115004640ac844478b8a2e157c24a42478ee60e0402584710f16091c5709235024654845838a91116622d488c94a72a4e0b148198911168d48d635591ad119a232c5518b95010e1acc5cf810920660da438e891120d61d14183812527120bb2570c2470ee60e045708123246a5484a0b8b06a46b0ae41c0495f97b625844af8c7b223244fc63f440d82461b842b485170abe1bfc41a883701a21edc2f7840d03212b865ae82b9282d091e3c587730702012c0b68729048e1aac47581232a422a4445988b5010e0424a4983692a6241ac1858507025207248ca48eb80961aac8d688cd11962e5425f86b317361abc5cf42478e5205b43c5877300960e04570952511d6091c091952115222d0404384cb022a042c2ab82b90246548445a88b307d21f2c06887b70952064418d8317167202dc0e782d3085e11b4a4694910045091e475952515ee091c15893a095c31e2c3b9804b0a6e0e0428b952511d6285c37f82b1058a20d45488af7168e034404381230c1e445ca0a819091d713dc37082468f171dcc1c082bf0f160aac1f487cb01a223ac05c9315295a2d72475caf7258a2c1a3c5c381057e) (ReplayFast.packedGroup 6 0x41fc5c453a3a4de05941ab81ad07be15ac0c489f9078a131c0e38b32a70b040ca6b526f86ae06b4937530781722c32937c3df0ad6062426381c7179544e61b194f086af131c1ab45df8bbe4c1a3c3c11709d50d5e3c381ad0a3a062425984c3227227145f58bd5177e04742ae93890ffe200440180d10bde460c27c926f24021bc41e88357156144e628e938508ca44e408e938b01a21ffc9c4903118924e84641538b82ca062c98f80b7271544e64d18a09263e44e49c4538582ca31dc4f98b3b078a27e2937c46520ae4e840648bdd24ee1acc937531f82ca4c7a8b6c46525d513e627c938516bd13e627c92c51ff70f1457c4787898e1c743a180a1101e0ecc86486ab24a606b428e84b309864e8c2328ffb138a2d7c08e9035067e1e1a7fdc0a107e20fbc1d990c90d56494c0d684f901a21ffc818916d25f23fec9d08b96a74727cc5ea92f9171d4e2e82b8b269e6f1e448f5878d0bde415c2178f37092a135c20480b102f2430ca8184fb08a945b644b89fa9ff72df4593833f0552090c7b84f3788ca4e849758bdd1686199c9c54f2d858e4e8a4a0c16d0172058c7968190927f53eca98493d878a4e2a360c243078a10060c7829f23d61e42003c4bd01421c74893874324a6062420092e70e9e27945968b83127a25044a1893f0cce1b0405c8007189913e60b292c527e2063c05c899288031934329871d0a0a14243a693cd1e6e4a541249239003e101ca248942849306f422040f3a62a2bf2003c11d02ca062c3c891eb0f1e1ee48c183c50992130c28e85690dc20cfc3b284f922da0c6c036806f01c603cc0e9829f08020924003441d883a3feaa00c4651da610bc33791990caa105c82551998b3241048cc53b78de20f443aa53938cea150c40383f127254e8620a93b502fa122a9c5c2a904860a7a4d2c11d13494556259915480c745d42848062a2ab14745ec89f70986059461b93b517260f0c19f80f122a9018e03192e6a67f12cc2618b93267e2e02031c5510cea127c8ba8ed3100e50ac3aa806307e2032434d869d003a1954a4d8618a68f0cfc3708bd909864b141e18c370f1e460c3dc876524020c6c0358adf039e183c1639346a63f02e498f5371822e54c226bc49509ae1024078936fa21e122a9b1c3df0312071c632477386d21dca0bfc55302fd4656283812923294d861a9810902a54bde5b792c517614bd638e88ff11fa1aba96dc71d224d42ce8598750a47716dc85152378e0a300a90ac16d281940fe1308eb68e7f03c48b640c18da2030481f873e93630ce41a289b0a4070efc57c438980860e228f6c3a9277d474e41483e68ffb1ff43d14175a5ea1f42080c10102e9471609183bd0321462e0e181bf0661446e1de956e93af012c4eb51198ae613fc8d34cc982da3324a7941dd83ba522a87dc1c303820e72879d1cb170943be36a8744a1bb0efc8a4508382460f1c8f6502d8b6e16d48ad4fe78b6e197276ccbb5078a2c725edc5870cb92e660848f0e907b20f48ac954e972b154c0c14b458b221972570c3c5166127fe1d6873893f3157488d499f96ae4cf45e3499596ca4b145d3438da4660e324afc0570045245628b93608a431484a3b43298a2e158435982810652450a475c521242905d60ba949291674b6c24547bb8562420a029c57500a51dce040810d02a511761de812323890f8e15c83e885570474a6a405385560f8c0298b9f02460ce4a9343e380a622cc155c2ab07c61174029877306860ce45548fe709862e023b9c05307520ee40b2851d07ca245441486ab0ab243ca22ec3e300a64b2c22e8339236a2d8a22ec51d00a6117439487730f76505c16986ab021205b40c3830706120e941b488cb807a0274a00824e8ee72beca3e8b9911d640c222ec51d00a62d8c09187bb282e042441682d30d560c1c1f48369057e2aca1f1c05315c211741dc877301a21f2c1f147738772059481693f1136d11760298ae108ba1dcc46580d10f9646a2465c51d00a6232c0298ae111d720243e991a8919715b42a09223205a26da3b9c053134a2c3457d947d24764d8c5a2445d80a64b2a155c2ab0212014c22e83430ee60ee40b291d321f614dc3e290310ffe03440c780b909862caa3e2c4c3187d1dce8f98ab326de130c5e1445d86a63b7a16ec0bb167d0aae8e582ab00a60b741a289c913fe05941dc90310ffe0344a5542dd8556014c16e83b902ca52a44ff855910520f8a16ec51d00a60b72155c11700a60aac22e83450752272222ec2ab0a3a014c1d482dd9392047476c882d23522c32155c05305560d144e4816528d50aae28e80530556147402983b923d2245435590870986278a155c9c9023a3b649b8428b8ac209fe359914280a709fc08482dd051609fc2ba91b50556014c19983430672054c46588cd16ba2a8c040807b009605941d5871920ce2e1c0bf80b10572008c1f394910f960b4c86e4053827211743b985610d66014c8c58b5c8ee72e5488c8bda88bb0aac22e81650756257c87787cf235a1f9435591c088bb2d7402587d5235a2f2420a86ab177a14841d7948c85bb09fc084827f06a604ac3788ffd23e60a2c2ba815305ba0d0c3b9845d010201ec02594d7297223bc97b8bc888bb0d4c09586f11ffa1dcc1ef91f32a2611743598561155e05941d587190f8a450a3b9c35302a622d4548804b29ae))))) (q (q (q (ReplayFast.packedGroup 6 0x47b2206c40d0aad25065af95611745243628e8b7316de2d4c463c55d2712200488987190c8227fa45ec723081a430a37dc16d04fa1ca415c840d0df51e9632090148df7155c23286f7898e12cc5c746c19fb609947c0440d859a33ca13ec4c716dd07161d487b281ef4b6c0c4856b000e06cc07b86e1267e14749c4840d2ac2071428e938910121f4c1d782b922360f9a0e2c1092a6202c445e851d271220243e99567021254c4056816d06661bdc28e938910121f4c40087a50dea0ebc15c910107ce1c541d983a3048209f40e293cb061510363ff80d10dc213dc46387ff01a21ca457789410a0612cc8ba8b6881ef06242b580070366042428e80f7081a1b04486933e8d831b049da84c317f5103607b81890ad6001c0d981090a3a54c420686fb121b048c3bfc339077a0f8e41683e28df705b446b88d50966130c5c99401170110360b681890ad6001c0d98b730e52103460b90310ffe034498a8b1c881b132c85e87d481ef06242b580070366253c33e84710a3a15a42ae93891002200c2f787e5081a2654ab08161121a2d6c8e885f10d6600bc37f86fb068616844df81210efe03da486c1612ac222ec45c81090a5a46b448686ab0d8a44f428e938910121f4c1d782b922020f9c38a84b307662d643ab850922e9265628e93890ffe0344084867d08e215a44de8123134e4b145d693b5098626524dec51d27121ffc06888c796a610f698f8aee881b14749c488090fa606242b58007036604244a781012a6202c4059843d117a559c0b08471118e0484547811b066610344de8a9f810e41aa547c51d2712200c3f288010bde15748e885f10d6600bc37d80f70b421dfe3bf87df1383110c20748c786860ccc33e84710ad226fc46388c9081a26f40118087025241aa4dfc51d2712200c3f288010bde1ffc3598a9e937b130c5bc48bd82da22f221ec007031215ac0d9851d27121ffc068894f0cfa11c42b4843d0246269c4d79315162926be0b68109117f54c445ec4cb0faa120c945443d821214749c488030fca20042f787ff0aba11c44d78b6b23a217c4359802f0df6168421e812101ee1dfc3ef84c3081d10f645e88bf02da19f42388569087a179c2598b6528022da24d7d3b509862d924a7c0070ad6062409c81b28d832dcc60b932317690d5e3078452838f119424f4007929e1b042b581ad07be06241ab867d038e1c749a690c901421d0c96d89bd07e2203c003494f8d8215ac0d683df03120d5c33e81c70a3a253c4f793890ffe034483f91cb137a4c7c4cd494f8d82253a20ec4cb08ca3b4c20e49a78a3a4e2440187e5100217bc3ff86b31ccd253e4a7899f82da1ca41e69108929f253c0d6835703121bd4031851d133e45549c487ff01a2270425989be933f253c0d6835703121bd4031856b07be19f40e3851d0ad2267c9c487ff1002200c06885ef0fca26bc3598a8f134e048c3708e67a44a2a7e21e86fa951f14749c487ff01a206b44e0d2c5263e264a4d7c9af258a27024cfc4b313ed253e1ab88e187a21bc43aa86710ea20d3c9f094df0d224e8a279c4f31ff11cfe2328ed32096195432791988d8315ac0d683df03120d5c33e81c70d821c749a690c901421d0c96d83f10c9a093400388e311c21aba003c4b3000d1b06360811d0ad606b41ef818906ae19f40e3851d0e7e253c54782c706c64b045ab8bcf09860cfc9c4899f176e467c4014a8f823a147454f93890ffe200c068918324022a3c98a8a9c953f04745c58b3715ae400498a494f835a0d5c2b583df031219f40e386c10e7e047428e86f500c6253c9c487ff100603448c19201153e0ecc1e6819101723d6a54fd3e1268a2a5c98a8a88929f06240d683570ad60f7c33e81c70d821bd403180cf0e7e253c1e683ef161a2d8c05c833f1ccd253e9a28c548e7f059439f894f13f20f141e18af2929f130c4a7473f82ca0de408e86f50312018c54f836326860ecc9f884b313f21e3c5c994c3067e1cfa62ac4b317b1253e4a8894f185a4e4c2598c54953f059408e851d0dea06240319347271227e43ff8803078603448c1818b24022a7a9a3c11d09664d1c99f534582da1ca4884d109074614140b146c186ae0f4437887550cea19c43338751239615ac0d683df031219f40e3834f268a537c151869127461b042598bc48d8305942598b2d01721b029d1c551091212342018db302fa0c2c18185bb038645aa9b1c465274149be01787d9081d41d639186d527452b4e2a98179091d0d5e1ab816d0e520f341d1856b035a2b4c263907524dd10f62ae851d099247442f887f3005e16842e2843d227317ac20787f78fb220523b1c7630fed41fe4d6931513352b4e28e907f2712200c3f28357035a0f7c2b5818926c62b4c81a84c7038e472c5c44ad3a6c6147483f93891006460c08e9201035a0f7c2b581890d561acc26381c715a644e462c536386ae05b439483cd074641d63a987510a0a1bbc8f09074a0ff0d5c9a681ad20fe131c504507f8ad606b41ab934d20fe4d8a873d031190541fe1ab84c7269a41fc5d184c3067e312487393cd990640c43ff80d1262a2d3a9e5d045049d4e8e0b684cb26e2045c85e84eaa0ff472c1abc1ad06ae41fc9e5526f87be06240e389eaa0ff49bc1ab81ad0ad64e8c83f93f1076602849b1c4c726c541fe3c787e5097a131c63292532192) (ReplayFast.packedGroup 6 0x412c45d88b90d5e12fc5af48e3897a41fc47192052212156488dc4c31849238e084911b06a61dfc38e88e3176e1abc2608bcaa23741fc90290eb16b215648844b598e3a2d644a389450d5d44260b290f990520712875cbc716ae412c818507f877e0ee4580506181e6058407b87230976472c0b6940d286e1abc25e8b592062412c2638b8896b32e145ac8c58a09b0da4043811b02b1412e40487d313ff0ae458244bb82da045c36a92ef209903ce003816101ee15ac83089ff209603cc83f84bb246d41fe1a986f102563ff438e907f0d5e429629b943881e7001c830851d01ee05844ff904b0ab615b43ff80d101e5423638e86af0e860074007937ea09748145ff90310ffe0344825507f896e4bd2830c00702c203dc4ff856b0e4650dc0b6940d0d5e48dc25d91f3240a2ffc81887ff01a241820b0c00702c215ac0c493bc97bb0efc0c847c9878a2d4a21ec72902da0e8c0b185db0a0a4bc20b0c0f7000e15ac0c481b3087a05843e4907f097a472c5e7931f17ba03448928c5ca0ff12f459b4af38ab649a498f47c98f92265c25e8b8a8f934b2c28e8afb02460f8e19c83e282c310f40b0851d271220243e9956b2ac212f45804161a39614749c488090fa610f4ab58161097a2bca21ec51d0f921ffc068907f097a412a079c0f3258a10f2079c0f316a541fe8e5851d0f921ffc06884bd20c32c4498a8b66a0972c4498f8ba89f030d0c15f855910520fa25eec3530256550caa54b0586720ef41f447c9a71215b42ad8c068f8b4e248188be08e671bc41eb85f18e52236c97840f781ee17c43e28733000e15ac0c481b3240a2c1481887c9098e2d0a582c0f711561cca581c3a911f522ae1dc835d90121f4c0e240f78be21c743e280f723961bc439980070ad606240d9810906a648147c08bdd20621ffc40480d10fa61dd41ae815f031e02e4582435d82563ff40c280ad016202cc095903707d212cc1a1835d0172039426384c300d641ac5df435d91562c0c544846506ba155a81bc2c505622c225eec4c717b93e0607b87c523961ccc1df8b05898e2c22424c4cd269517c63e2873301ee27fc2f888492ac2305c40487d307721eec1d483e68be303dc8e585f10f8a1cde2638bea8e2b098c7c045f18a3a4e2440091130aba03dc4ff83530de21bd442481090f8a472c3998b050d6617c420487150e6e06142aa8ad30e9e189c85694648e6f14749c488090fa6200488980b104960ebc1f3873504b63e6a38ac6f107661d4438a83af0e6d2c1628e938910121f4c582955ea00304741a294a68f8b4b6c3e248fb854e0f9a3e2c73301ee001c2b5818903661f1481887ff01a223ec0b283b92ac24c7c259818f016e2cfc0e3c675038d23ee00380f70e6606242b581b30f8a40c440487d3100217bc42483530212147481b88fb209610244df86ab06160114800504ba096418247dd03110121f4c09586f106a63ff408491cb0a3a193c32a907f0d561acc18388fb05c60ae489e859907d20d0c5599523265541868e59060a0ff40c440487d3100217bc2ac812b0de20d4c7fe91cb270a135c05880b320c250aca7e9174a0c3557c62a5037800e03dc39981890ad606cc3e291cb077e40dc3598b0ca06f001c07b8733031215ac0d987c50a3a40c440085ef137e10241df83b30ab240dc82583bf0966472c58150378caa193c87582e302561bc41a98ffd23964e1426b80b1016622ac84c47c59092472c28e8b05206e55842598c6f08ca201c3e2503797c24e24809c8090fa6557a582c3bf07722c12424c12b0de20d4c7fe8109270a132c29687d528a2056420f8849262140066d985bf2a6e109a7adc3432519305e81884c7190530269a4830296e712cc5f84b6b898e305258ac4c3098e2fda485c4b318110d7627d84d106ba008a484d0131f32096c7e1435d80f60d7246dc16d2a7d1cce26187328eff070ca5d473381ee27fc1a9812b02124e14003851d0e664e2481884c70efe4ed48358c17182a2424485807d01064234011477f97f648145f94733898e1ffc06880f713fe0d4c0849385000e1dfc39988db263e2c7246dd2db263e2c62399c7ff01a2236c5b58733263e2c52399c7190aba200488987ff09921acc2f8845f0e6610248ae4b6b8256132c29687d5276a51440ac841f11fa1bc4424908891b71c6409580b101660eb437891011ffa1aac35991ad12162dcc5f9477f81ee27fc1a9812b02124e14003877f1eb654c45d88ba7176a4234835808311b51dfe400810916d63d6ca98877f17593d6e1a9812b02124e1405880b321f2236e46d88d916e62e9a733c07d20d52dce835807d00452dae08493b523962e9a3bfc5590bde147437dc6b309ad03de37d81230a3a1dfc07b4b598672147409183bd105a22fe15d83e881ef1bec07b800713fe131c45f4a8f8a6e40da206c465081922fe28e88bf182a521481848bf8212481461093890ffe034497b816d117d27fe003856b031206ca4cad0312149250608e941c921b1c642ae938920c21ce237dc1890ad6001c0d980f70df624344a0920501ee0ae426389948ef71dec3ed49bf8ab212524dec3b92235269e26884cf05d926565af8b97132a05941dc855923a526561d48b5e928324340c4856b000e06cc90280f70df62d4c5b590310ffe034421e490d800e03dc37d890d0df6131c4a0494f8772)) (q (ReplayFast.packedGroup 6 0x545c305890b224a14e406892c5242e2da2206c40d12aa254c96b8c6a91c30f7492a460586c23ff22fcc6050bf245aa3d5c09300c615ac0c481b30966130c26389d911ea27ca049c0f30f5623840b28093035a03cc2598c0f18f20ee42ae88292abd267e1e28b1a91c3053407989ae882f0efc585409380c603cc25989f480c715ac0c481390366018c37280930e3a49543a09127259a1d0c1f786270966105c232867911c2130c2638ce7126243d2470c46520ae339c87a841d802e007406444178cf61734388853518ed024e09c856b031206cc03186e5023a147c470846515b6107482b916d26c614d405b867919ce024c3a883b3182e0642049c54d0126032400e9277082e45aa20ec1890ad604e40d9806311c22b6c3728465023a147c0a684c3098e10746738b2712624e2c3c78791230647ac56e83d107de2df461e8ac90d921d3c8ce87250e4e13f449ed2c90e211b2605c918a89f302e449e40638ad6062409c81b30a3e053407980630e3a494c050874107661d0c89386ab0d921194263899f2742320427c8b4d0ab202e479b46c981e604e4364507582da520a25dd075097526fe28989be85d71bb417544198a3a10628e8c5372901453619f91d88287148c0a151458a4a4c3a847c11f22993f9e28b9332827f146409f4af58ac6517256dc6e522ea071c33a92e709fa101421b87550e4a03241f7801d21fe1c42470c0630dca06242b581b30a3e04744708af50f1e460c7f38535211e0f441f787110c222b6c61e86f6a11f14d437287550ea21c9c33d85f906ce1c427f3c8e11e5b12cc63b4af591c2018c37281890ad606cc08e814d0d7a059498f92c527e2062c1d980bb0eaa1d443938af498ef131c2618c3295eb2bd433d835b0b9a175c847871098eb3f9c24548e1831215ac0d980630a3e04740a688f511c21e3c3c8918323d609f425984c31242248c63a83d107de0fc45bb8c3d1586183438591450d3931d65908add81721b948c5875491c306242b581b300c623d408e814d04fa059498f92c5031602ec4708af491eb1b9498d40638a3e04740c4856b036623d40b28c7715ba4d8c82b8063016e062c60bc0d10ffe305a56ec0f30d931b2407988f518ea1e448f5878f230631dc28f811d031215ac0d984b311c22e4459e8733187a2b74796918b8cce24f263ac165023a31d263bc1890ad606cc0798c7700c6267a63bc4b3098630d263ac7330315267e26384c3188d23d60c4856b03660534079899f135e23dc47a939318db131c5f449af89662f5a4cfc14d01e6130c5e048bdaa2a1d0235ec4c709662f5220ec4c709862efa13ec4b309862ee20a6c27d133e10744d7943725b605b4391940d035a1b948bc87430d7a40f43688f1b029a0ae445e9530935f09f4a1b816d0e46503407987ab23c2133c4d78679260640f48f849af82da09f439180f311c61eae96d86c9898e1b22399c0bb01722cf2364c4b318e9107613e899f035a03cc364943725b605b4391940d03124b348bc8da10d7a12cc98182cd083a033c58982bd25f51b2696d87aa883b12cc606440d82161b2213ec27d083a267c4d780f3035a103463686790cee05b439491e10a0e11943728c7707ae1ccc8c5910898ef05b439491e10996131c9e68ba2935f107413e84c7135d2d0e8e8951718dd26be2598c7684fb472c263827d23da0ef44d78ab9a62a03443e5955e935f26bc0b6872904fa47b409183bd23c2132c20e8ab9168547b60b68729135e4784265827d083a131c57c8b97077e404c8184c6d82da1ca447149af81e6267c0d6841d135e10325b5c1092a6126be25986f7098e2cec98a80d10ffe40c42738c6a84fb472c4cf81ad083a1ca40b68c6d23c2132c13e80d10ffe40c45b5427d933e06b420e827d262a26ba636c4b3098e30324d7c4c7163109f64cf81ad083a09f2206c40d098e3232206c72902da12cc3d589af081a048c1de8c6d23c20ebc68d4c6d98da2ae6289882d2abd10368e5872902da2e845c882c508191eae2638c1e883b1ca44cf81ad02da03cc4b1841d15721b9496683752396199c3a883b309661eac5c98b3f15be0ac49059314957305b43948963096631e23d5c751076612cc5898ab916d24c5405c82af03a21eac3c8441d82da1ca4424899f083a1b9429c810906da1dfc914441d933e03cc8e5816d0e52258c25989af172210743ff80d1262a2cf24b1c67511c51076818938912ca258c636851b083947462618c36a33f18343884df384e637ca8aec6e70e2145560678e68a23f0ebc9df51098e522124246848b0b6e4662875c33507d141ae3659178971f2e3c0618af897bb030c5ee5061a2b24e224cfc1890ad6267c0d9504d879a10f261ec0711879412e2959164982f4e2460b4c3d8676051220ed401083a30f2673c019003e101488f4b59823a0642488c51f2711238e23294e9233922ee27d816281ef044c0c240f382c21c7483080f3000e03dc2b5818903660424471853711764e1409583532a6e50e43bf906b0d5e01f404190890046026481582d112220ae41d48ce892230ae465b8ce701720d0c54448bb91c622ec1dc8165021214745ac855b0ada20a43ff904b12220344888931f02362a1c54fc369153d2d661dc81650a6e48140848b590ab240c441487ff209624440688a9d209a444245dd2050e3a1474875855b0ada) (q (ReplayFast.packedGroup 6 0x31c5b783ab0f6606a40d28b9b1366157428f89058ada241440447b38f6628da63bc11d0682411a3d9c165025a031c5b783ab18ee26cc0d78b9b0aba20a43d94c7782ca031c5b783ab023a0ae48b4412d825a2e8463b8eeda20e2e6a63bc12d1742139c5cb8561018e2dbc1d585130ada20243e98c7715f30edc57c4c77818e2dbc63b83e6825b031c5b783ab0e3204b44d9916f1736440435586b328a104b60638b6f068a04b45cb86b3299621443e980c71dda2dba096c0c716de0d143978053146e0eac46788d1022e04b41d98665173644c4aa74eeda6322be2278c4f127111d76919932282af05944fc40c788c22e6c2618b7d119e23440638ba10dee0d9c29a86e5240e1c4436686bf0bf21d72063c4611736517451b815713663bb41d983cd16be4fc406887ff097a2e243c891eb15f202e446788d12a9e2e8c8c580c69ddb517451b9449173606c47818b5f1ff63bb2a24d449171202845d1945d146e055c4d9851f00c64e243ff80d115f253945af816d087a060aa24d44928bb2344467932a82af055c4108b9a82af055c25e8b88a89328dc25e945c82af233c46894492a2e055aa24c1ad172e4cc451b8821173640c43ff80d1021246cca24545d973644a40258ba0a8a346b45cb544996be4c7c57c444d8a1e11340ad541b838606fc19349af8b4226ba813c1730e520f641d145cf89fa142c28185cf046e113430b5021834a41da2f4c1d71e5617a26e2cdc5204e111c810541787b24952a00c0f300954bee97d8696a7a3405c7cd82971ecd4196043906496070edc5815219a43215b29e6c6cb25650fd60d683f4a797048ca5353bd8cd2287a9d1cc1f056a2c6a9d0c2b1169931de1588c76a727300c52a938b8096307a50cc10925e526f64de938b145a0edc50c538b876a0eec50d42478772091a5edc57d17b54df6822927095df2bf450e83c315dd4d8e1c28293062a2bb29a5c16d072e058a869c07329493cee8e58c17279e1d3a789c6170c2a1ba486944db9e2613b426d8f729e273c7c79d825b1e250fd60958365231e425c5cc84ff07e94d1e7fc8f3d03e63d9a9a2c69325f5411e0388519208e4fc29a1c1091732425ca848302a67f003417643cf87960f3c1765333a0321be480750f7841207f478348e591ca16bca2750938336033a1a6c34d21260b6a208c0270b3e111c26a84110fee17b2830c71d02ce06a42b984fb09fe14043a780a520ed26a61e4836713521ba416f90f7231a1c44366816d0ba6506a427d061109d1e5e1118796a6570f4c0d3816703024f248cac11323294c8e38c83ad298105d60ba83e6a6370694913531987560edc1f24239a59208e2936d26d0b314c46298930ea5af0f6c96b530f835215ca061c3bb07c243b40615225823a489297dd0ff0e4a4b32945c55d0a3e05d494552f785660edc1f352f5829a46d2413c8270aad44ee093810906da44ea978c16100a50f561ea925aa5af04cc56e52bd82ce4af20a0c11f067e0502965d0151e7a36861308f9a818f1c7406386510e85031e38e8da123624162062c1670e3a4784232850309a2133c24d849d2606031c0628659004602cc246453d8a0e13ec29e509fa96a2bd2756c6550b31394636685ad0e152b161ff9318931b1b943aa44f589ea13ac8b284870a524aea2d8c5a90b612226562898d13b516c626a90b7213e1aea227c8891dcd0e0e22785b0836b0e0c0da4e459c8a3b3c7568e509c8b3914148829d1d413916724828d1c894b06009800b01193c8606a8ddc9bd7004c005808891e73c84479827b04ca37aa07cc0e901f10b6e35082daa51b168c0da4579862215e2945c337115549a619b937c8187030c09181908b6316c430c51a58a46469291bc07329fd48a61e980a09fc3015c9d44d6588e2134c2058fe11ac948960b29168a42f3bb49e88ed6a41736c42239008a3e3007c00880b4a3db007400780b48b7716ec95d4ded857e0b0c58c4c6b98d637b28ecc3d902e64a84827850d250e068a2bcc79d0f5a3e142bc82daa39b3f5437c8fdc8327059409183c3032546560be9470a29316742e384490d1217aa893c5a10532449620787d90f3d43e605182509e6f002c0664c77858a2be2449c89318ed226e0b9872922ce4a1c1d147598eb2226c09881a29e67069c3d5c16728f51abe29283450dfd107e38e8365035a1eac35782cb2335055e3ea852d021606b4a4383651732060420f81570aaa05a48ca4f1d8cea4b3a78dc49b093e10dc0644df78a721c326f9cf1d1e6607ec7824ded9d1a3a441088e989903059c0d048939902224c134826b1c55224e6408e1704ea224a640c27704f209b47084c7798ee32046f6827b112532061388df298ef3c9c6fb826f1e7531ae635820704063b6a635cecb04163b1260bc63504993026a8a874297a30eec8a44b438dc20cf48414add835240ba56dc7290e9d26be223840e92a70dc4a20490b962a2fd42628c1891cb0dcc78d48ab876a47321bac6e506e91eae079912302121dcc0a9807b20cd1af6604830686b304241ac4605826a0caa206c1650772063a13ec12b0dd21812049c14d01261eac25984c3098e242c35e827d206222ac2068b4291570ee40b2855d21f109f6259827d2a2e40c45e846bd81261eac25984c3098e242c455814d09661eac35e809311ca239c969490b835a05345d58bf1181a) (ReplayFast.packedGroup 6 0xf46ed47778b4a3aec07c843b207e3a2c0f78eb704e23ac411482171ab63a7c015804d27ea40fc7458eb704e23ac41158ebd042e3a7c2e385a51d7608a46ad81ef101a3b0235dc02f216d169681f8e8b0b7e16946ad9241266d169635d8eb5207e3a2c6d981ef01f210ec2d28ec106020bdc7378eb71d66009c09d827101d23ac410b8e9f009a4f4a35dd03f1d1636cc11393368b4b40fc7458db30b4a3a7c10b93368b4b169481f8e8b1b6607bc07c843b009a1aec7378027027601e43b887fb1d6e09c4758822b1d7a1be485d457981d215e235dc5a5207e3a2c6d981ef01f210ec17a8eb71d6609c41888eb104563af437c85c72316497a07cd03f1d164bc46ad933726fe07bc1158217044e3af474f8eb50b3a171ca0e8ebb0b7e011421384d301f23b0437c877705ea3adc759873106221aec7c2879d10551dde02285bf01f23b0437c8427235a39bc825813b0892278207cc0450b7e109c269838905ee39bc7598027027603a407c85790eed507699b903f1d164dfc1158ebd042e3a7c2e392f11ab601341138eb503de00ac2238eb7101a3b049fac30105ee39bc759813b01d24f4e03c85790ed52036223859d0df21cc420885ed1cde205417a880d27a63aca9bfd03f1d1618ec9bf8ebd27fa376a9bfd2f11ab640fc7458db31d7618ec223937f06023b0417d8eb71d6a1cc410a874715994dfe9788d5b207e3a2c6d98ebb088e00ac31d8e6f0d72376a3edc04d0b8e08040ec46b99b663aec2d38fc91d82135485b87db105e3adc39886bb0d721be43508eb505de3aca978d2f1266f3ac41388eb6a5e340fc74580370c76490411485bd0b7e3b0475d8ddb2582024405a8139021211c473792bd882600bc26a80fc829301640a48088a32f088c8cb528f81d24fd2863c7df0ee201e23b6c0790eda1dc43ec87fb081e190c2f54ddba18e377c6ed82651bc9499e7458e9b04ca3a4a843c03f084a421c851444f889e40fe13b903ea1b31a5486c45e98b8e17a2920c0372895480e9018e8b04ea3ada901c26304be3a4a8dec2fb030d462e79585eca29b3b0c1318ee8a277089c3855119822e52fa875cebd04c63b92863d0c71d7e098c77350c784f6099c75b4efd9dfa3bd437c8edea137096475b4fc39bbe095c6ed4eed8fee15da3bdc58d0cc503f63bd80fc974710ec0454ba18cc2197c390902a97372e6c5d08ebf04ae3b9a5d0c27104b63ada5cdceb11d9a09947634b97857e43aa476c6e111d92e3e119809097131cbc978483d8dc20ce441e891496fb047c8a64b6fa3fa0f825afc3a929812be6a4a8422954b14d4374835f261528de930850e936705941d591688f270ee419c87932589250604c937e91a30eaca0a83e6919f0ce445548278e3e4a5a37bc6b324cd0e0637292a0869b0e6494741c5868a4704a0e41afa3fa04f20b0c6e525450486090834c825b14e41b68158818f02040ac40c5818a1b945d080c722de2e6c0968a37038a05845cb412da992031e06284ff035e28dc98780c50dca2e840638b6f173626cc1a28525025a2e8c38e86db09fe473c5cb903110061f94a3c86fe835f031c5b789b3018a1b94ab28ba0833f05b484d943c818b06bc51b819f173604b45d188cf11a212f437b80c51711091e0d2913a84731b2c3a387411ca24cdc38541af825a2e8c0d78897172d07160969205174506be0cf8b9b02c22e8409692451745058607980c716de40c440487d302c246cc5af8247038905860638b6f2062200c8c180f1128205820cfc19f22de26ca0cfc12d1746067c3658ba1018e2dbc1a281af047228dc0b392b1198a1c7483092bd0e8508e60d7812d1746067c36186d3018e233c0c491190e3a15cc3a1874f09f60f740b68827277106be0968ba3033e1b2c5d086c30da6031c5b788cf11a206a451b871d234e0ecc3a79303171e4124039905b16f9067e096949c82c304244d9412d818e2dbc0cf8239066606bc55283811742067c0968b5f0e5e2e6c0b092a3146d2a961c08ba104720ccc27f86db154a2e6c57c851d10061f9448a86ff24822e5a552c0c716de08e4199819f035f06a40d78a372ac626ca1c0c23907020dac55242399dda26cc0638b6f218e2e6c57c88090fa608e45d087b3868a559a11cc6e5033e431c5cd8af910121f4c0638eed036604b45af89b307022a940b68b6f119e234415c83af2ace557c1d982cd0e52459c81387b326da1d643198fc305ce0bdc11c50c7825a2d7c77689b3033e0e04552816d018e2dbc0d48a37075e233c4689563068a2e8429886e528da346c3888adb0d7e18c49644eed833e06bc5cd81a5218e28da0cfceed025a2d7c0cf850d07b2437e44d8c80833f031c5b790df17362be440487d31dda04b45af816d033e44c61d9955ea1bf3bb40968b5f237a40e2776c72f018e2dbc51b805317423bb4863c0c716de2be440487d32406557a1c0c0c716de0ebc1c04ffba306437a1c0c0c716de0afc0968b5f1ff62e6c1c089b3068201c41f587cf230604f407890c7172e14640a291b3023a06a451b50c783de031c5b782bf13660d0416784e706ee3ec21c0c12d07022d7a7fdc0c716de0afc57c88090fa60f9c1f583b3068226cc92d9203146d2be69c49031097a130c28f8b9717122df4a8b89b2825b031c5b78af902591ece35580c716de0d145d086e5218e130c5be412d825a)))) (q (q (ReplayFast.packedGroup 6 0x1dc0a1931110cd2316453888b00ee45bc42a48b18a72133420286e5284654f2453c4b3000d050e093945e80ef01dc0a188a7000e007c00c80cb07564dda453c0770286229c935888a914f147c9c488090fa6229c1db886e914f0eac1f382b110dd22060b293388287491403b8891023a444406887ff09ce259c818926b12e101de0a1807728621eac46b485f87b6495241cc3b7116901de0a19311000e01dc28c87ab119a229ca0a8b028f570f6c00f80190266250a0a1c00700ee0cdc988814325161464201801f003222ac3e687cf2226460ca65926909aa033445a80bd1cd5050e1da83372622001c03b943112e20ea48994077a62201dc0a1943112cd050e4b086e52516232499b85350956249a03bc52b28c5001e0a180770f56256429886e51072239c9bf811b000e241c201930f110204dc88892450f1a2574889946106aa255490386ab29951eae03b814310be001c4838403068a22c4440884911ce50c40d4895d2392231437094610f5522c60a1885f000e241c1a28d7d12ba52dc491489d819a41da03bcdbf286236fc0a1885f000e241c44e8959068a255c28f895d271220243e980771162239a03bc72900ed22c698c88b09b7f22744ac8957000e241c4408d7d171225726bec14310be001c48394372a6a239a44ec957113a248e47388498e5205b4424489d8286217c0038907003e006444e88811246257494588c502660f6c4a1c0cd22a1248e44e9431110122760a1885f000e241c0b283b913f2499a41cd1cb254604da3d5c9550def245435988372226532a0a1c14322de255a0a1c4030faa25540a1895d286250dc44088e720621ffc068931f1161050e0a1895908061f544aa8007120e1acc5c48881034a496c0038907171222041ec91c911ce23141d587190dc20ce441c414388061f544aa8007120e1334202853928be508c08d8127118a22041de90310ffe0344997819080ef05cc424400780ee001c9a6895c800f050c4ab894312b2001c03b947d00ee05b40a189571286256400386f701e2060237bc94312b225540a189570bcf147437b414380ee06c47814077a34625744a18959230a231437080210b260bb40a1885f067e01dc44081a70f562554aaa85e680ef250c0108593230a0bb48d1814310be257446288e70786059403b89f912ad179e8d1895d128625644aa86b30b26160c36c9185118a0084176814310be00442c580190d7a0d8c44e81eb011201c49cb8d7c8287100c2c983650faa042435e4077a34625744a18959080651844aa86b30b26160c36c81b1230a231409185690dc2008417680110b1600648b7885f24ae0cfc491814301e21af41b1889d0c32023c2f380771b7d468e4a18959230a231447391a312ae208442f833f023e06ac050888107664fc40d8878f24ae460c8d28922a347461446288e72452028438e88810766468c0b2933912a946161ac885f230a255c473913711020594929895d269627e2088c52d022146161e89184a72f0744458537f8a62525a810c0cd2041250e4a19267a48a25724a1c9432216239a227c44f24cd250e1b389431102069c9a1c3d307f1250e1bc912912ae0d9c2c9802102ca250c46282ed07864dfca2781ad26860ff29bfc9f910bd250e894895706ce0f441fc8093097a250a9a5c3c511614cde0999496800f001c0d38880a65f02e445852fd8a9a143a79bd09d22bd358e02081cc9abf356c6af837f1ac52a360048f36930b4bf44c2807315194bf6038807513310a9617e82a5039946469049190a5e306dc2e48766a5330d9c1fe5273866e2f428edd34b0749148e08f8522a33f416c2b78527253123b647687cea3170fa48fe91a48a4701cc29183371ff73fec0a240c18e3a03027d9c1f31f65209e3618826a1771ba41af90baa30b06c48ed45f98aa612221adc3d10de20d6c2fc8750a20b0b4c370831689d3042c8d6852d034a059c95891048223044427450e3879a438a85dc531233d0e9eaa383d70e5205cc8f2928705be0e9a7c6c12720413d8628b86b3272d1de61ed87788847108c93981529ccb3d8473282951f1942de9ac8616a09704ac17c832c9d133aa41058e88a07f04aca864f3f8dce17cc3884f2b9e7e0bb4185800d28253b06a148304935f00ac4d741378032008409b949696df0cdc5b791a48bf31b9429a85f90e213ace7b082071ea93a7e87b8d789bb704243bf4c3d8dca2634997875098474f9ca77854d259920c618f93e68847010c211482f8a3e20ae08f8c3c90334bf41f0480da30a49a23bbc5ad0d1e19723b8c6270d2249c235cc6270d22197a35bcf1b019d169609d802700f115de2e385768533170c2f588130f3a0a5c14c45778bd63cac61142db807e42f494a40f98f3a206c3b88f850bda0cfc03c40058ff617aa001c00304ca3ba2001d03f0c763a2c07c843b0b4a3aec0018eb51bb63adc1388eb1044e1ae417d8e6e800718ec81f8e8b01f210ec2d28ebb0b4e1ddc4068ec11bb63adc01e93fd0e62073475e857d0df21ae473782f51d661a8435b882b10621e743d687dd000a3a7c2bb840f000600ac16d8d5b061a4fa22bbc63b207e3a2c07c843b0b4a3aec2d38777101a3b046ed93fd1d7a1be475b8731007a1ae473782f51d661a8435b882f103211c43218577042a02d46ad81091bd51ae69fe8ebd005e1ae2406c5bd039a) (ReplayFast.packedGroup 6 0x16c601785b0918b26f4577489b87b2226a458c02b224d222e2b0888a828314940a048a78de23cea43fc6e511c921c600f887e8eef189c3bb46bb8b521aea0eec40710e104d609a81dc80a71cbc02940a981524392450d42b000d227639495409123047ca61488da8364262445c517237d222691a9230910705dca66487f803a4c5a438cce7000d077603f81dc80cb07b403290a090df059498f875d878a1d72436c1650aba0eac8e942eb8e560baa435c03f0852121c9d9930084074c147ee41f1840607c46f981f903fe3c92101c86b1d66080c1058f5890d73c1478082111e1107c60f881f71f6521767758ed51d7e4d8c75548499df61a0477c483994ee29fc3598a7c895b40e4286916680ef12b44b84007909201dc453800711de416c25788de904314bc88e47c38dc2047c3f944eb85ea0bdc27547ab8dca2b6a3a4c2b102870eec8a7408f8766496a03bc08f00ee050c453896c828711840a144ad8d662582047c14308c2023a13fc5550305032e08e9046811f12b4453886701960594047897104fe488c3c687c3264622d2047c8a7011e032c0a1804b08c24b6c4a545e18d56100c359878712c1023e0478007096a12cc4b5408f828601dc1ab84ad0b26160c3a486d90bc20d5c2c985830db206c4201801100323bc492b91b91dfa3bd41b1808f1ad6222422386b312751d260a181b10b1e162c2b984ff0f551786a6c8142895b050c0d683790042160c1ac8109212e466c920836510e509fe1e288b4826f000c72740cb826e09fc0a18379000e00442c784cd003e006406584ad11224b6c38e887f252a094443780af017a090c6e544ad875a12b4230888a895b1c6420191010d561acc441427f828609fc0d5888d00ee050c13f81b1000e004400f80191042215492b887d23721784065808b00e6354405e886e84ff001c09b888b0962223209bc1370287229c256814304fe1d240c483b920b642944504749895a416c3a447ab8cf641623a4c27f114e1eac445427f914e09fc3a484ad0286001c41c8403080a02ec206878f01a21f943e5885d018a25ac3708339119e14bc8b7897310d61c7429294a50e8201ac355921108b1217605d840d01a21f2c4a74839914e12b40088021003e006441c887110ba233241cc8a704fe12b441c888d10ba25aa41cc143095a1d2445383b506721b8445f87cf0fca460c41c885d286225c443689150a2223ca42ec52f261d20e62018405111614bc8b78855242621743b247e1858a0c8619c83e8862b0edc8d4427f914e12b444e8315028620e4256889d062a1f84190852912c2050c4338749068a228491f8971075615841f291e704fd228625683210a5225840a188670e920d14003801f0032222c0d980cb017631dc725835111410c860a188670e920d14003801f00321bc499b9497111606cc06583b90176392c1908e4c913b1f8485284ac8fc31d242568143114e22746bb943b119a1f8445082bf118a4f2c445489d862a233443389b10a4a100c203886d12e24d944a5852510da25c40259431111521b63708403119e1f3c3f28281122a1aac4b0852922b50c562018011080a0064297831511ad2176035929a8e9301dc0a1885d12da12b43a4886d1162259481887ff01a2454c447943112ea4a2c3d588d28e9322c44b2853712da101c26684052872234c431888f02ce049c3a4925a90c70ed4440485da0b612b600384b310ba2474256485d923a050c03b916f10c624dc499885d113a50c443e8927858a400244ed16f10ba24dc29283571276249ca8886b3299621f442581a923921f9414088c290c7247400f8019113a45bc00c8077000e007c06580110032022c8dc886310aa21ac05d94451cd9218e4aa807310c52556447888d00e617846e0491d800e12bc48e4923835215d248ec923028601dc49b856b12aa21f4025891d286624ec8b7951110b9255600f8019113b06a498785011139248e0038923096624ba441c7871105250e7cd8fc504b64052491c4af000d241e1db8b5e91e7518c4b048d781121152458c52928c50d5e2939462862b100c20283148287229c0a18912862b14bc1ab4143800e416c25788fe80ef001c2598076826f0f4c00c801f11ad033629a890680ef1b94458814300ee0de400380110b26008400c891310ce04dc1e9938f0aaa23cc17680cd0a6a0c54044890786e24c2a18ac535119a100c202858b0032116430888a103d601c46bf8db7062a368a066c1430dca01dc4898007116204dc1e9938f0aaa23cc46688670022007c00c808b125e01cc06688b5017a0f046a748f3803e006409980cd034504de3728137095e24bc9b484b512d504de09b8535095e24ba473d13728b9235e0d380cd19012326a1f88f2918b049c46448b1918a22c446b8109035a0dcc1bc80210b260c34176815304620c0a46bd4531189232600f8019204123160a18077000e12cc48948b18a72050c26684052846001c25988cc90f30dcc29c86e9226a40fc825918c828745bc03b814322524c4443c4143831201dc0038011003e006405d80cb2252216482d808b11fe01cc6a94077a4d601dc45388670286231400388c912d602ec29c816507720f7c1bc84cd080a0dd44589423114225c44668335057e0eac40c48c9914e01dc4338143118a5094466812302ca0ee4a10897107560b148b44143914e)) (q (ReplayFast.packedGroup 6 0x12ac9678c590962313433c867721ea4322363c1ad1dd102964a78bff0d8e2f1c4a3894515d6316405283ab227e3172575c1ab1eed253e4a3894526551b1e1ec86c724b6279a363c3d90d8e20868b881a70a1a437a363d0f317fe058462d83450dc2047c1ec936d05a628bc59741ab929e06ac5ff882114ce1b1c62e8add178e0eac0524adda0721434951494f904206a453341ab904206ac53348219eaa2ffc3638c5d104231640d886610c823be2410c8210c3a3132410cf5517fe12bc4108c248d8f1b1c8b789e68d8f251c4a2894f03561b1c929934d14ce316c5c294bd178d253e5ff8f3920c2299a052cf3914ce2cbc15880a5178e0edc4a78c5722de06a44f391c9170a0cdc08f918b24ae30924a7cb2f014a2f1c1db82b107ce1f2c3e687d10f82444c8ac894f15ba31745758c5b0a3a15b42a0853f16bd2bae4a3894515d63d6256ec94f0aba450caa784c70d56316c7158c58814b3ce453380a51f2e315a052c3d90e52059c0d48add095a320428380a49f2f3e5c62e8f3914ce0f6492d89e70a3e4e2440487d311f60eec8794f979e72299c4a3894520c244fc7ac8c569ef705948b04f399e7231647aa8f77898e315a7a2d42118b53ce67aa8c571e72316c7a28b8918b93d167a28b850de23d5462b90730966313279ccf3913ce25144a392d28957251c4a28f1d15d631342558c249e733d5462b8947128a3ce428f8c5b1ef603443ff938918ba2bac7bb8c249ef73ce462d811d22a62f1c3d58b2f0cea2f746264f779eaa315c79c8c5b1e3a12ac6264f559eaa49ac62d4f559eaa3ce44f34f559e8a471c5c24f4f858a26ca7a2cf4513ce0cdc0918f4e9e8b45bc62b8f4518b63d547acc4c718b13d560918375159e0cd47a7d521165d3d164cb8b2e9e730d14a958b2e9c6f45644884df59c6e3d1479c827b1be93d1613b82791c5138de71b8f4504ea402a7a6d3ff11253cee6d88f3d041a403a794ce2f202a3c9e1338f9a9cbb3c9c72e82951ea93c9e14182871ca93c9628f92189e2f0d8ca014f0d84ba3dda707c4fd09fe17726eacdd51a8204ec707471592ae3f1438a8e1a92af255c7cd826f1c153a2e7868e8b04ba09a47584e8b9d1a095c7454f0d9d263adc12a8ec6817f4a0c78680bf1f893c369c082571e5113b620284070936001a26dc4db09da3c3412b82711e2d3c3679382651e1913b626d84ed04ee51fa784c22f27f93c1e04e82530a9315243a14f058e46305a780c49b250e4c8424e4eff86ce4a9a2afd379039914562af85149df7203c60b87429de73bfc78082571e0d3bae7758f4f04aa3d5a775c26904ba3d32703c11d2491380e365936692af096412b8e2e92ab25547018e0704b2255a703ce031f2e09bc7034e0384e209cc12d8e029dc30274a024ebf80063afa76ac24b28de029c0ce4eb988ca3b4a759c6e923ea0cba74ac6e9065d0e360b2838d25893a4677984431ddd37862be91b699934d341e6872919923bac74881bd0b7237849ab862d2166007c1274de1879a3ae48268de104c63b82748c3cd1d2a3a4475c825d1dc13a461e68e9519923baca058de104ea3b82664c3cd00061ca4770827b1bc202746644e8982da0e8a736ce6d1d123a92736ce6d1db607cc74c4e6d83ee07fc7484e6b80e62842302c3270bae181200ac30310e6060400a90748c0b079c0f486f10c09399e0948e669c9b0b9c3544aeba28e38aa1b7c36f1f5e054a517c2b1077652ba4ded183112203c40a049b58d021a1c7664177849e4c8412681770aad23169a6824c8f9326f446287c907820f1c51d47c98f9228ba1b4c99115d60d0419a89b4818f0da40634e4b82ca0ee441483e49c5714d437292469bfb539c90e8740957f0dc4964870a91af0f6446b4991957e26245758990957f37f454c833f157d37f619b8aeb154d37ce2be93ee93fb16cc11586168c2b16cc1158614887f27f421f85130a32280a1c2d007070a3f8a6e0c7250e4e44f49d64385870a3e6a6dfc67f0e7122de20288b7000d36de1e28b509b4714742898c8480cb17640324d7da5b23d9a6bbc3b9077a2d8a63acc750cc1354e282854d0ead10b62a6842c9a5b32f469884d51a4920c63988d2c899b070426784cd0c5a16e42cc4219843220c26a8c7bf0f41353e3988c9699cf1fdc2f547c78f8e0b5a0adc50709f605640be815a98ef168c0fb85c70bd52bbe21d80909163111c458496589f615ba4b0c54f0309257e34886270cf5257601984cd09a202644af4959997604ec64b47fd89f6155a335c5c91eca1ff4335495784ae38aa4aac95512ae37f41328e1092af09ec1338f7292ab385c7bd82631f7d253e25e911a8e9b2cc43a68c00926f4c7c59b49338986131c614491d8996155a064c019003e03223a6ca6918c652e45e445158a2a46ea24bc4bf098e309a23ec5090e9a126a00ec19b29660fc4849847d0366042424b85510e96007478d4497892e0da416444978212125c3a784ff0a1a247224bc675059911f684983f10c3a0b3223cc4791c6a11f480f447b8a06125c2ab447988f211ec71f491da966056400e950291e754ac59448ef8e360f72472c3f105990e5e73c8d9102763e4200ec013003a007c04c9088872b0e5c1ca48d782e64c4a16ec0b905b922de00f8019019219d425148b5914222d42ba88b50352077245ac8b5098e22da469c6950cc1) (q (ReplayFast.packedGroup 6 0x11d660d8be51ef62d22239cefb1f360d6e5f2824316910b0e5128a45101e4f520c7c2c30d8e063a161c18f058645bc53484bf14f50b0e0c7916f0e9a012c1618c1917c63224a5c8b4685870b0c1ad901508e6322c5f282c50772427a239c53917090d6e31f8be702ca45845a542c3983a2ebc1ad8c1a831f3ba4161818f036229fc8dd865a8587063c1618ee888bf19848c5901486b734642b1863f271a4054422835b08bd0b0e0d882c3191212fc63142c39a3234741618c5f17c6158c0b28719168e4c7c3c691130fc611d439c42c3858612fc5e442c39a320b0c02585630c7e4e3480a884501a2117c1ad931f16910d6e372922f0b6e11cc80442c393d21e041618c6106b614c62988b8686b70f4457090068587252c4a486e506b603345c38ad107860b0c4a34781898a309a298c3c3067e1e5220bc6b325c5063e77491b9031e105c2988a8314d6260c5238781076e289a3c0d26b15020d141f287cd222654cc14586ab28ea29e232dc661202914c625f8a3f0a620edc510453192fa46e42988a6d098a416c50a4531a00e0b147e283dd237214c437282cf06be2a9438891e7046e36c220bc65b0096105c3c08beb02ca45845a747818f0221861dc88608f031e049358be88f03557408e91e922a626cc199878d222654cc85986ab28d9105e32d84172066401c3c082c51f8a00749838e688f0305941629161134a45a220bc63f202a1e044cf83b9082d267e2b1863f133e271c08e82c5277e45ec8b4499f95ea211442880d10fa64fc4aa8465b8cb62f2c63294b91665196e83f865b13de2f3c16292248cb7401c32d82c51f8a007473480b91601196e0b2865b22c2266a32dc11d1e9d063e0c78a55097e293a0c7d1b923fa012c0c7926b183d063e0c78ed9076618fc80a865b133e2eca32dc5310dca22a432d418fa0b6063c2628bfa831f18fc80a818f17661e06372853116bd063e0b2938d108a03449f88781031d47f660191b920b613145f751fb812203746d851e794ae01cc4be51d383623ba28e3cd9d215546fe7fc8f3d268e08247f28db0a37729ec31f8a68a317462c644864318c546e60d98ee8a36f012c501485d800621728d4c5810b1a19728d1cbad17661acc5da519b84d63a4a756cee71d5a3a4a8c5c6410c92317a816d02d1e7d1dee2c0877aa30b4614504864913d54616320864313dd45c68b886410c86301a8b8cc210c92300a3cacff90f2a401a8adc2931ee52ad603980711569453e88d83b716b9452615383eaa28f317c1598b30a27b047c1a288ed07c935f680b8d7d1cd144d637083390e05411e8238a38a24f29fc41c94aca23b02e405d9504a2370ed41dd8b06a22b2cc41218bc8a1ff1be47de50df8016437a87cc3dd200d2a4e1588a92a1e71b8419c8a169eb74bc43d142c185823d6a878c33924420a02872d37307d5437e23488b29bc33784822867a9eb70d0c94e8f5aa19f224424446ff8dc20ce494e86fe942b2edca588a568d5f0f9450a86ae90db0ee443650b39b824e8a852d437227d4286276946886d30f7c1b4504d8d06413284cc201229139363958e4c90e3004c43850938ce219b433a80070b31113629b844c9acb10ec6b25075887648da7b0c5611ec10a66100829884730dac11c505d89da4bea3e1c5250f8515e60fe8578a09b0a6c9ee419f8e5a067a825c997169d411e1dd8a2a94531ccc1c5ca29017a29ca0b7c2e502dd0486090838a883f1014203841ea07f47848675021877245a2800c44b01193efe0388d609f6701c41a081449f5f1aac7cbc2b1076e52b27bbc67525993d66820926c9eab1ba41aa870e9e8b47fc8fd4f3fa13a197279cc40b20113b5615381749d6f14dc9e24ead84f2377a715c67520a5370616293a098bb3b5475b4c5b8a2605d2063c10d018d316611a822324fd315e39390f892af255c7e24c4d87b2413a0a7c14f1dd122de20388b6987b0d5438585f30bfe43fc8b59296984b44549c44bff802e003c045905c97a34c0c0674bc794960ed451c4785a4d247f45e8431b866e1e149344005856214941a283bb023e1b8429183e9145e285c3e587cf0f6e1f948c1831b294249a441581d30b3e4a3c00287b48bc70ce45e8423b84764fb411f44f78bc6480427b94a08ddb1bb41954b858dca2d7e454922e968715442a983a0965f15443a04aeb8b9a1c42567c6831f79299e1b99453268a0ff24f3c3f31ff1253e6e090b2928f3f141f89006928b0edc47d4879a4b218341b985391e7e21e2448c64f1d5921fe8788280908316cc2de870e89633a8c255d40b017d107e25180068357210438540a58356315c0528a671e722ffc20f8bc72216316c07980a514ce3ce45ff841f178e33240528a67083e2f1c8e58b2f078e2e1220fc41f18ba0eb40528a671e722ffc2588c5b0956279ca298947128a21fc61e83d1170a513c35581ab18ae107c62e855d258a1e3488993aa8957029453381ab18ae107c62e8165095627e2258c41f18ba06ac62b80a514ce553c3ff80d10962279ca728b2e896302945338f3917fe107c62e81ab18ae553c3ff80d1258a0d645c244ab878a2cba20fc4ab13ce3d1425589e7014a299c79c8bff0356315c4a38945083d12ae0528a6702ca3ce45ff9253170a02841d9925d0f1e1ee48c18b2f0956316c0a08b4301e22b3c1b18890895706ac62b8947128a) (ReplayFast.packedGroup 6 0x36c41e5c0df1c5d0ad62db92ba831f36c479e8f3b03ea16b48cb8f66819b0c4c92f4065819a019482d82b51f8a0f040c7940b280602fa0c7d16f031d0f067e28d1b202a250c13982c382ba027471742b5a3a60b2213ec0d71cd1063e8fd8e2e80cb033403282b504fa063c1e090810c3a0b0a1e0c18f03310e360708e2e831f3ba40c7816d2612346c441815c831f416c8b7801d031e39a215ac0cd071a42041c68fc5019a09f41e0926b0796287415a8a548797267c15a897c87830e347e28065019a45bc83c872924d637041a28ff902da346c94f81630cc20e9417784da871b03348e982cc871708a411585628587033c23a8e6883a70e2c4bd40cd80ca472c1618065019a049e1e58820819b03341618065024e2db458b81d30cb62aec7348f8d03a202f41e08f6718164f9c82941d382c22c5c98d8c1b16da19f44e8833f1ff210840f78235043e08cc113900f1ece36c479e85a303a600a403993a4824f0b0c0328161019a0b0c032812708ee0b247e2412782da117c7fc8437024e06948909065084640241c683391365117e33e819903de08cc1138235043e36c479e900f1ece00a42d185c7251a1e6c3fd84490bd501562e5805503ad10de4d88a03066e2e721f3cf151cd10b0e03282c301990e365c394f516f50dd6019818485870dd47e2838d086e46e40b688b70e520f9c90a8e692966033c2a1867529ba2be43d5900905860ac43634437944a0ac4529438da3960dd421b83cd200e442c1c683c71662012c5a44437944a10861548fc486eb0a8c2108ee9086e00748e58e6906ea0f9e05c867d1662012c88e87ab16910dd621b88b70e52485489f83b3237205b453489a514a6117c71583e706ea537452e87cd14ee20e42f7851488430a8c1638ee9035a0fcc1f889471ff243ec21091cb09460f1c885838c894727a44c04421916a2a4421089a106762bda22fca13144a346c51a81d11ece4f9ca7784ff15b503360668064886f401c21b91cb2a4a0e041614437944a294c1dd91cb146910865128b31009626a45a440cd9a364a7c22f4065819a09f403243c18e6602446d8837380e20dca148c03321c1063e06a80d91c5e4a046d84065831e19f40668065226e0f6c3bc90070cea0a2414883b72aa62f22148cb3109525412144d54d180101960c780cd1dd206940d3829100ca066c803911b229e2bda032c1a5034e0a44032819985723f12032c291054601947348199229e02f414489f1171a148c61842899cd219d480b829b053a3e6c7b38d9d094610dca874199960e2c9457b85311341019673482911c560f048a780bd200e27c45e98b8d03320cdc7fc8065043e3d9c121829d1f364f3c80b4065971a346c1448ad90dca14d40e880651ecd0f0659884a916710a464e88b17175e2db41e09007033639a405e8c0b0cea38ac80b8bf508420a4414e80731f8a3d9c1108db08e6702444c783711b611b1e5988b2508162d0232dcb6d162e4f8c9158aba8ac7482c8074531876a148a0c7c0cd031e09f60d48ee8831f03340c7827d183223a431f427d831e12fc60091470c7d063e0d38ee8819b063c066827c8717275c4f0427d8cb609f482d916f0c3a033c7348475071614c485d80911b6202e44c24531817202ec399804b16590e2e0678e6920d20e2c85d80911b6201c4735438b819e39a4834838b068a3fe429880bd09522882298c0cf1cd241a45118a59056201cc7e28b8f1b6111d623a80b927bd11d652880bd143911ce1de913c8843024455a8db085130da41bb8ff884fb0a248dc83750842196c13e942524b211dc9a28fc4884346e4487891325a50a26774847505110e365c3804b17390b0e600804b18350a268dc8ee914a62914534865b0de228944d283b7056219d483990071f8a1c6c53f801d0aa215542b1905129ba449a066c2892252063c14480cd116e0b0c33e8ee911ea0e340678e6908421834163911d0d39108604880d91b610e3645b86e51e3a19d4973898d0e4a1c9c1d983ef07e2251c3ca838d0c1a2ffc55f869f0b6a198a1c6c0911b62083c4c7837380e62b1a1b8c07513b90b0e0d6887906ea14e41b982c3184606f49a3889e819b063c14488b7110e289c161898114d21b944f4860d06e2033416392790d3e297429584211e7229da161c1ad14cd0a268e98289058611cc77d804b222a3e6a144c18f0d8e28543a68781148e3ba42988c8b173a1c641e1838d128e0a245a44a478cfa4edc33a80cf223a39a2298c04b0a612856363898114fa2854513d3b70cea26965128a71019e269250aca35067e3fe41b189e9942601c46d88a13146a28949ec922a9367318463e840b1885269605e8e68908b0594810463f859a3f120c7c18f0c7e21124cfd38b180525f6588804b1635211638e8743219216d432d92c30e351f8e06a8e2e8f032f240258be48e9b46dc4f4473984be38ba31fd1d30c7d0a261418287051235f231fc18f0c7e0b0c92290c90d56494c39c8bc913d2318497c8b868e73012c23942c3858646ba31fd16f0c7d196e3e490f88c7f063c31f8539259e1b9438e874311524b0a31fc6c7031e1c7468d87430e821aac2da865f258642743a9871b076618fc77481791c5e196c0578c608cb750046008bc918be2e1c15d87928c7f294c53d8a7d146a0aec44b90f10a2e29da23ac475280230045e48f7b1661)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ac04a40678c4e203c016c72902ed00a679e8025029e0254017806b00ce3d9c14d8f9b079600a43488471090e40242d58445081e1f5c3ce80d91cd23ba4166802d13cd019e79e8029004a02540a7802f0bae257c232806703d207b411191cb201e20747cd825f1c5e0a343ee87992519025628a802f029e009480a80fd201e02540698db1045236cc24840d381fa403c017814f004a405404a8e2f01a6053c012802f202a03f480780951c5e4a1c79340958b3a11c42ed8f9b0372188c04a8f3d036a07bc7e48db3203240241ff81d51b623f947b385c7050507560f78db32012080410a89af1ece3fe43eb821905f60bbc3d68e7f1fc60e1494741b5812a3cf401e85db1f3616740da8db11fca08a47b38db320120b24165867d088615dc734950b266243820dac0951e7a11c40da8f672132075440a8ff90fb2089c4d78db32011075602685c721321124409881b0f3a1dbc7c285a5062239fc17a8fe2836b085c408854281fb053c01280fd1c5e40540da8f3d0b6608ac79381b78c66157a0dac14f004a03f4088ce2f04f2405207ed015284e3cf404ac5db1b4100b60268ee9003a401c149831303a900960a7802f202e03f401684771b62009480780951ece08041e585c31b6211c4243900924161a0c2d08ce7135d02560a780fd005a11dc6d8821728060f2a012c14f01fa00b423b8db10b72405c0178471284e08ac71781cd1b6602540128041201239fc1ff81b71f3606e431281111ece4f442e4804d036a1e7c81d81fd1ff20bf417790191fc616a40eb41b583720ffc3ec875b082603a4a689018822300b40a794271c5e432c21b402d81fa405c0178f3d0222403c1128f67005a39a478a8f9b04be38bc243828d20121f743418443103631da016cf3d0222403c1128f6703ee168c07e9017005e3d943cf87d9051a38bc01681b4851b168c2388487201200c44e04225a02e044480785c31e7a168c07e814f005e11c40db8f9b04be38bc24390090d0600c4221840f0fae1f743fc881b209a17ac734828d1e7507ae78a8e6928161f8a088cf3d01fa405c0a7802f08e21a540888f67036e3e6c9e8825f1c5e121c80481eb1b6208dc16541eb8b5600c40fa804d088a44947ae41b781fa3c5473487e3281603f2088c5ad0d2a346c86582230ba6465c734916d000e04447cd825f1c5e03646d885cf044a4d440958f12822343342e98223037e16b434a862d103a457c86d93f721ea0baa07ed017029e00bc23890150c4203f40db8f9b0372099c1308e2f1e7a00f4a1395090452490480790191b6615f42cd85c320120ffc08893db05063d9a088d00907fe405480b900f0cfe1d1c80c847102223d9c9e882b5009201440468e6922da4ea2088c05b26a207ac92c81110d2e0a3a0dbd0150c4211c414c8229046249048488db3201e15fc2cd85bd1ece40242e190c5203206dc1ff8e6900a20a7415a828383fe3fe417d82ef050639fa15ac1b70cfe170c3108f5d0bd21e7c40587f50d5a192a14cd0151a363cf413c82c281fb405c80a8621029e00bc2388db10a2a0a6c7cd81b904ce38bca13900f0b3a170c33f82992012482c07e802b158a07bc10a8fc91ff2406417786a11fc50a66a13900f1b66085c7b3844905310a6e6d8829b1c5e034c68d845e8537346c25140fd9b6203f4804428d8442015c9d4916d29110a0e7f181d788261a842bd414f9f8a0a6c80782b5051a0f040a7802f071a3f143468471090e500c80481ef043616842218f670bb6171c7cd85eb0506000640988150f3a1f640eb8001081d0a6e14d82b589620f02146c3c1029e3f140178471202e13b434384b1037a00dc2dc8231039a403c0f7821b1ece0a341f38f9b12ae189424382b5201239a42d0844300ae02643428023020620549378e7e87cf502c1c6429b8462053a13ed0570cf5053e7e280e31b6103f690589af0fee0a1a032c72f045627f430a81cd1b6610ec37a86cb0082402480c85b11cfd00be0328423005e03f413e814f1e7a08a4a01414f9a3609f407e8033016a0f9c807809f013205ac16a8f9b029e1a4493d8660829f168c73490170d06124c312829b2086208c40b853103de082c6f5814f1ff114c62e1866b0bd63d9c21d822125810f9e34a85ad174109f607e8fc5006602d404c80db1cd103f607e827d2806509c2dc81ef042e403c35c90170d06405c7b3803d05aa02d47cd93d10132189473482b5892619aa13ecf3d04fa403c2d18f3b1b6203f468d91f123da0ad422b803f0b6e21ac94a84310c52487433142b5889215ac32d82b5092e1a4480490170b8617ac40a87d9097a26ba13ec0fd1a36436484e81791dd103f607e803d1f8a36c405a809904f903f66d88fc501ae0f9c05f402f8846172c01985310d8e08a4a8480b51b6640649608deb201210ec09c81091cfe135435d802f01f91b1e79e901500660b546d0465b897a24ca2e5c4230a2a36c401e80b50132150e06c8e688a63108c28a803d05aa250a28ac4231e7a405468d82611f36128e04e815c850f19fc7c14283850e0a0c7348f6704362042069c0d31cd1117e051815c8847108c1c68fc48847108c210845f202a11de2dc924088bf108c2108e2f04ce49047cd857f218a10da211ce2f0846405479e825f1f363c5421bc0d51cd1108e13c8f3c812f46240c14095812e02541f38f9a8843) (ReplayFast.packedGroup 6 0x11ba087c10f2a9127a63738aea93cf397472c482b8806122232dd1931e810b0e32d82c2883b10740648bd085870b0c62084b918bd18962898af2868f0d1c8e09200822b045489044ef867620ac277851921062d0206ec4bd09862dd206bce610c4a035c06e8dd093670f1c4d9931493af471c12849c78d123ef24e0c5fb22b926f669b8d2909aa32fa4d9c9bd0f1d267e18580ed0609177e370880326aa177a30dc61b24fd20464cf8a45133e2c1c1e38b5c8c37551c40891e4889b113430d49b183fe3a824d2c55b0ab2029208ac10b022a26924d4c9c701e625e2065c3c3019526968e89066933f267c51a83c515ed267e1e194da841b4f947f44205841a08146ac82131d3126566e38dbb09aa355a4c9d1b12541081e53f8c630096322a102c20d040e08146b3498f80e2147c08e8789274d262617a916489bb1224a05848a871b0d3c1c640c78a5a13740638f2e930b1b34185498189862dca4bec77d07120c124afc1c32411256676f8ed706223aba4abcd4b1c4a085471c46ed89964782171c2e30dd9251e2598ade928338e471286f91c8124ce9998ff88e6736cc27544ad895a1ccc81345df90061f9419f85df2425166e4d8859a844700f41114707867e1c1a2b3c3410acd168e26885a2850f16741434015a3660052476c11f11d9244e09c9074920f3bac77948f59c9a4b24387410d8a6e04323f1c71d0fc523be5f680f3149522a69dd89950ec9227e3598822910f12cc5fe45418a3e0cdc8fc93888a7f150429f890690f31d745a3483386d61b3499a4149a5a61b941b5883325661834a9d86cd24f2253c3a5814890d70ed41db8992909f0cdc9fc40c3866e030a419c60d1065048615f8120908f1aac411417183824d6c0b848458aba3092411c55d104520e61aa86f1187a47d47fe483386a21bc4959912b17fe49e435f86cd116e424c0a492cc9047213c9d5482187b6496a40ec5410a7e1f04483479385721e4a40bc4c3097a2fba405d1f72a9d1fe619f8f908fef034498a8b0c83270f0c0b280b903264c8a3fac21103f23aa23aec1650eba53923f8c0031df11f8e47787828fbf012c4fa409584661c4203ac095156a01d23c0c78117f5064e91981928c0b18149db4159a79e09f2086c3530256043404181588c6334a4699847f1969053e31895668293053c0a447b1a97226623cdd055296622ca3ccc11d077a2dba3c0c4af18211dbe43789a28ec34aac944475b80ba4152335c66b14111d4e05a92950132141c83b46318c621f323a6c9d3067e03122b3c1390ace0cec5b84417882e1882106cd5d1d960834746473b899640b2399d28727391c5e5be87cf119d1c1e37091028dbf43748768bdc8dbb190415d911f22d215048bd46c786823efa35dc36124591a1619c8f608cf7000c68f466b9306014c503464b823a2112323cd5d1d92111c7654631a2261fc207ac3452ace1f3c8c187e50f9a444c2f785250d6615843f589150c42470439a87b1092a03d436f86dd0e2e46943238ac48c4b036c0708d3880eb01d44e546238ace2642310c5612a3518661df904885d30ba40774615800635a22f4cd51069116ae2be85aa8ba7133c01445cf8b72198a2e5ce51230244aa2d5c5870cc5169627e85091151168e0b485568b37274419f8b6c8af71dfc8a545778aee03842bd45778aee373a212c5ad084915ee06a8e5e883f3c5420f862d038246c456d880e8a2b18b428a880e8aef036c708454385f622f2298c01326bd0f261e4824c84d7335c674826b19551456391817688a311440c344ed807a250223ec49b08fa10d49924425a362109224bc50702b103f607e85dc892748e482c446fa406377a07fc0b101fe4b5222fc4bd156d11460c28167036501960328fbd1f6208546c944378afa15fc9f981e8884b526c3a74423888e3bb44d7441380b2211a1f3d241046216f438543c18a5614d43be438d87a20fe21c5c53501210bae4ac8cfe84c33e2c7f982611e610b0e2628496856b0ad474f8f5e856b0ad40fa90f71e610ad66b681f31b490abe0be844e85372b04039898a85331afc849428f897212f4563428d85f60fcc0c341e583ce07942be800903990a0e0f281e70026502213ed04f182e1d4a13cc01d0301097e38f93590e7508960bc863103ad088e9fe81cd06ce4cea10cc219055e37b210cca93157907ae15c82a9056e2a2a0efd2610345075e237802883ab17342d98618836b05f43b0419587361a9c176418f807a0114247414f8e521c9c8b593ad03be0f720a4c4fd09fe177499240fd89fa1c2207cc19b0365034e68b8d0f09aa32ea04acab5131101960328dad041e3fc2032c21304223692018c5ab0062103c3fb8c76805f10ec212402982f2155a012c14f004a02543488627005211dc2dc8db10cba0194807802f03de08040e68f6700123f7a017c14f012a00a423b8db1005e034c1e540658b9a0192069c4771b6211c42439427280640248078217044e0e2c2d0802b135e3d9c7fc87d70fba1f7c02685c701f100a6012814f012a1a440178d1b1e7a00a40f791bf01fa36c47f28f6703ee403c2d685cf1066065422887070a1e034c7cd87390066052207ecf3d0c4e1a4403581f51e76063c7b385cd219609f2014cf3d012a00940a7802f005236c40698f9b0e723cf424390090b5600c434882cb046e403c97f828c81a7)) (q (ReplayFast.packedGroup 6 0x361c187837b07611f1e6a18d3f1a8a34ec6a3837f061e0ec63e383b08f7b1ef4570826f04ae34fa3dec7bd04de098c57547bd9baa095c700813b1ba50d26737813b1d690b5e1ef8de71c16375c7128e1f07e2099409d837f1c6638fc18782d70f5a1ef41a4895703fa43346fd4af59b6236441318d4a8a9343a42a44aeb9ee204ec73b4ae19a82098c6c048bd8e8e16e4a0181cd008222f256ccff30df2402a568c2651ee90bf617e8ad11fa10bf612b82711f490a9617d82fd054a00f445e4807900e2b64132890921fe3ec256ccf7f1ee21be47bc4ad184ca3de2562c1870302500c9fd85bd2435284e5098ee71d2609b47634a718c661662003c00714e1045600381149583001c9e14993800e264a063c007018d20e600388388293001c0a44171800e05c247ac00711e91096003842484bf001c12f45cb800e172a23ec00708f915ee003857a8927001c24940ff800e03fa55fc007278d077e00381de957b001c7ac4ab5800e433a448c007112106ae00381aa954b001c6fe436f800e0dba4a7c007129d2a4e003912c8473001c11c4a91800e539a545c00724c128de00393448e7f001c39f4a1d800e42324bac007233125ce003913e92e3001c91e496d800e46524b5c00724a1259e003949a92a3001c86b4843800e210a4a6c0072591182600386089297001c9274943800e4b5249ec007260524ee00392d2925f001c90e4919800e492a481c007229523fe00390f491ef001c8bf48df800e46c2466c00722d520ee003883a911b001c44648c3800e422245bc00720cd22d600390409153001c83748a1800e40f22ccc0070b31008e0038022911f095ca4c48079fa2201c7da42098b0a2d120fac27b1e6a3c2c0fe8d7283e709dc0fa8da703e635ea0fac20903ea3d8a420c8411ac521f643e82771a920824711487d9a7a37a40fe8df090cf0e3c18248599b1a232202fc0070a0e017c857907d0045215e003850f146e065c831482b816202cc41548559f5a39e426a8fa29057001c930902e8f9314143864739842e4fea231c4631409165e2cb825d0e71165e79e82631bf104460888f3d1bf209ec7a54111822209dc2cb47799dd2178674e825d1d85165e13a8e3e8b272874756458fa9462f2c3208bce8b07163c2c184a90966317a2c7c4b5097e131c627458398e212f462844f189fe4bb2250cf791c0a09bc7ca440784860ea47cd440391720cc637881bf03860f6c099833086af1ca490a42498ffa15c20f6c1c104910776391921480ef06a49ca4053800e0d8c49e40218f961f44068915909e2064200fc00703824d6a00ccf4123224cfc0e64011823e0cfc4544007928601dc0ee800706ae2a2a003c7c9003e01dc20185930b2e160c3ea946306ae14a4008800710ce17844978073250a23348498778800f004403b942f28c6144420187d50032001c394878710ae1aac1d58822800f006400f87c9116a01dcaa788090fa6518c29483452632007c45a867d000e001426188df0942230a00cc07728c614a40ee8021120612e447f401180ee100c3ea80110032518c294808b06ae00840d9805311fe540442c4053804201dc20187d506ae007c0d980110032518c294808b00a62154a80887c83bb07b4203858f0b061974415402183ba3ccc03b401f8042250c4ba80770806101ca3183570a2225b42ae87870d56007c48c93891002444c8a188f702da1ca448e401f880601dc3c386ab022e00844a1835712da518c28889750022007c799888f0b1623dca98947d029a02d22c5c3ad104501de03b858b12861f262c785830cba5154a2c91f10f91162e30e8006880b0694a2640779286160c2c7807703da1974a2a40778b16250c202802112da01dc2c985830db200442c7801f129602d433180af1c7910164b88007080a1904324896b22ea252a2c5c58f0b06250c450865d28aa162a403c6f91fb1162e450858f0b06250c32e801f002202d42c5894d0f93163c00f8e3f202a098c1278faa8b17250c4b3858b098e25ca2c5c00708060044203801f03da201c05a8951127602bc9b5438d82ce06a40c1429587661d4437887c88043228401041ed800e10148ba40c987562512010c58f0b060084922865c8043163c00f824f00420b3436040218042069c0ee40218032008400f8011221650144a1858f0b16160c5488003071a22d445b80c903da19747278eab052a3afa548c367268528d61b181cc928750c40ee46c1946a1b044a14a8b92e212f44a84a7d88ce42742444a778faa042c265816d0e520b6c0c2487f8a3a21fcaa747e1876a1f82538c101021221c496f8b6a94d71b34420830a94d31ca40b691db26d916ee2dd8186900b20149c4480d901a40c221ec43d030920ce425828a8f570c2c1188f5485334acc3d588330531192e1d5864a94cf15741d58e4a91eb0dac47a4a4783522b72510c68d14412916138825b1f2a3e6437c8f8a946b250c12b82711f55289e9658a271e96099478c4a2784ba09dc7d54a25896a12bc5fb4a2394463f443408fd294471a243418fd694431a1c3459022943b287413b82751bc928766ec827b1d3528561318f909427284c13482771d99284e74682711d35280e13d8fda93fb37746ef82691bb1043e296810e84273b141098d6093eb028c99090710aad22ee1cc88ba93130bdc4c449f19e9a136a237d20327ae) (q (ReplayFast.packedGroup 6 0x36e06d8f2081174c840ae85031e0100d601a837501152066089810300451fe616f83768f2b1e544fe826f23351e564fe8ec704ea3a3200fc1030226007a3c9c4350bee4ab23b7c0a326f651ba093c02b024d1d8669585568e6b33b42ab449789f6125a2e6c5cd14e11bf635586fd0e6a1a2434590e48dfb212c42887e50fa61bf434683ea8eb70b7c1a983028e0b2ecc5d780f314751bfe37f876101151bfe02b875a8cd7237c56d463f88863f3a2e1c0a5097a12a463444258d1e10922ced27711ed14ae0b283b916061f2c40e88288a3742742db866289df03bc01144e39c6e1f4225dc7231d1112b62ce85c7040217aa226c44d095a3f1c12b8f9c895b09c4568444da00a3e4c12d8fb883bf09440b981de878716e485843b19a3632d41378cf28327288451141278b42110c2e19138824344344df40a18142260c49180a11306048491489d3024e21a40a281931b2a505c0628a070572147419c86ff07d61aac3e89159098612f481889df13d6138c4fd41938142260c090922913a627144d1824320f21c740b38127059a064c05b80bd13e63dcc6ce93cf093d064e7b9946f196e058a090c1270142260c09089d303260f644d19079138a090c1d8838d27fe0b347b943b194120484050898303260f644e289d307660ec40a24193824202844c18a0903260f0c4e2843da3b2409a1e1c0a1130606a40a289d307620edc4d143b1897a27ac15c855d024e52b448286ab0a26146c4fd84e313bd064e09089d3024e02844c18869239212b40c980c5138a19848c283b52009048609380a1130621a41e981a70242064e0b3882b0305049e0508983032628241d683af138a049c4e941938142260c91489d3075227149229141148e12ec503843f018a05144fd82b90ab215b440487d30642268a090c661230a4052050c0a11412048406291cb0761048609081450786028450481b11e0627140c989a2878704840a280a11412274c4d183c3075627148e580c5132e49ac50343c3934602e44e983bf20f20284504844d087a281c19c94b9078511361f088190f96059406889c5238a255a21ec12124d605121e1c957138900861df80b9004223ea1b2c2cd1985048609080a114120d941d8c76f13890d960508a092216281caa780f3100251f48d985ef2a8a27ea090c0a1141215ac0c489d303662e2433584e713f640c43ff80d1024227148e594c4824340c440091130ffe1f04068816507720eac44091110e3221b453381212995028605086d3219102864348365235e189c0508145154a19e482d888881430d948d786270142491450389d30e3a21a425989f30cf224f44d18a91252e265c06243658142491450389d30e3a21a438d9059085a031446f819f138a0ea43c940a1814211840a240a1a48a281c86486c3235e16d49a68efb138a268c12180a1031221a407984b3097a02e472389f313d61074232847c86b3300c3828c1e869314ac367830713120c2a0c8c1c3037a04241b68302831b28240398c48828b18fc0a288e7031a29ec50080c500b23224871887917c5063631f814506b203120a2c059191218fc5a3814514f606340938be327fe0eb49ea418d8c7e05149e48a7a828b0514500811f168e0164644863f032602e41e38be303221e3c8c187b9031a4dc42778ae506c626cc8858c86831b06345a38059191218fc0c98be303e305f40b683cd087906365a383c700b2322431f819319922f8a0a2c63f168e016464481ad266229ec0c991b517c501664b4863f00b2317c1ef8705190e08e4a2d8eff06ce24646f990b681973944365892f0e81016631f80cb06ca05144b481ad0212425c5cc80ff25324b84a47805b00b201ec22682a503e22b92065c63f245229ec4e18be3140218fc44b8c7b031a0ccc1b1834f15ca032c062418d940229ec08e89c317c605940a2863f07ee0ecc0c6879123d62d1c77d8243055202e427c8e570cce52cc067916d18824a940398d80828b18fc4b48145035a425c5cc80ff00f60b2a0a2c9c317c618fc5008ac515d60c3408f83b1112e4e64438818118f629ec2a4815f02d2462428c83c324ba1b2c361878f190e0bb48c187b90dc20cfc90b8145062e1e541f6837f06910ec631f83b106c60b2a1d8c9c317c62d1c1218efb15d628043fc83b11f351fe6186863f12d2464c7a082a504721fe464343b199ca1b2c1808c87067e3c4413b82751f1e380439e83b095d718fc570d25301892b16a7c863e93874d3431fcc190c7e3224474c3af004918fe31f895718322d1c1bc88e914f653245008005138523a65a388e9138741ac64348e9932e306231fcc1911d22f8c1d4863e81ff02cc07f49a985720ea41f5432187760c824abd1cb01890956672895704ae095466b495799d2097466a48bd99160eb45f247c782f2430a1d8c03b02f6475a187c2df06090b5e6ee82711bc90a9645e85bd039a002c9fd93eb0d960bdc18082a50e5e2b14604953121d200941d887c707e20c3c16b82631f111f1e3e38e0d04ae37fa3e3c26f04c63dba1d8c8bd0b7a4fec1808ac5036200940e6800b181254c487486cb1e1e0ec49cc87bd06fe0dec38a83f11f3d1ef64d489c2876322f42de93eb06022b1401281cd00164fec604953121d21b2c17b82a50e5e1ef41f8830f0762098c16b43b1a1d20e5a187c3df0f8e098c6c28d551b06) (ReplayFast.packedGroup 6 0x75c8bc803d09da44649639403016a0b1ca2085f70036069c0be830705da0b741018e69126628a2101c49304ae080c2e1449390aa170a112c5b512a61cf44e183fd1a1a05e4a05887d092608948f684cf2125089624985b512a61cf44e183fd23da0894361883a8927254c4e1940b07fa05e48f685b50e7a3434249887da58621f44c192b7007a09542ab49c392a616d435c89c307e21e0a4e1c5b50d72254c4e1877f138a124c32f49c592a6270c9cc85b50d721934a0c94f708c2260a4e1c3010076254ca05873d252a23de47b8d1a92a716d43318953208a132c314862b0c5a19844e194030052510a4e1c4cb00521de24a9c6290c5618b433089bf0052254ca018778937f13ec2828d1b19ca1c4412b825d0d2a1834a018cd487274274331439187260e4486149b3816626ca45dc8bb1dc926ce0588022929b253411e488d88aa08dc2294827904e2232453c6890d06229a4d1cff304ce38823b0c7611b4926766bd8d7904ca35d24c8c447135e00ac86349899b7a36b41328d8a8bd30c4c2f480cc824f323c6668ccb19a21a0c093464583064ee432249838b06414c161497789f6140c22949698b72259e47d81cc927f0424a3249199a0a07fc67148fb808200f40c340e78a0e140c26880e691ef339412e8cc090f303fc43c48e78b72358a45dd0eb1d7a378c12e94031d31229e71d901104ea3d22451cd13196209d466c488992da01da441c11111034ffc513487d8cc218ac59785b50cbd21e645b818284fb09f40ac87511b1a14144414869a6420e5415a4841a88e4ac2418c62d0b9d20ae3fe856e8f33095c70a479384ca38fa15ad321182e435412541f383e60ad2381c01b001a02d237fd15b1f711b76019803b02a507d67e28a031c3507ce43e81f303e91abe78287428b3f356c12e8d5883af1d040eb87468023047c1f490f30f961f3c3e887b70fca460c8ac83170e064e242cf80108ce73ba477c82771d3900d602b8034820b041456045a58302060c01d82d4870f3ddc2a8867520ba126c2d283868c47553c8978320835f06bc1f44619866e047c7fd46059eb6076a2e6d419248516766bb8bc681fb1b9c07e457385f621022b3c39b117506ae4af81aa8a67093426d40cd83fe033223ec1c10b9907760ee90a488eb00f424380b481971b2c3a38e0312be032a239d4b108e5103e1a286ae82930a640a443d187a218121f0c3af0db90e1e23e8abe8707257c76042dd8ce61e4a0ebc71f1525067e2b784fb0aea009c391816d22f250d40cf80a903ae24fa141cbc100962eda12dc1a90ae614040138077071a00ec95b9076848b059c0d4947a817b2bf405e8baa843b188c1b4821d132108be672822f04ae0994677422f99d2096c689421d8ace2752061c4650dfd022e20a859d2769009e8cf861d20b615bc27d8027043a248c04582b9019e030c1a2822f075e06e47fc8fc501b208cc6d8422f845e2cac2578b3e845f08bc122861914c612bc53a4245868a0ae41ef807314c604741df8b590f1e03443dc87cb07c2109c8e58a69220a538a117c2dd281d030e82d861d24d6467c0618c4b095e31e2061c61d1246009c9358a29019e416c10e83af0506396c0618b3d095e2ca2061c2b9048608bc61a8a611782472c0618b7e845f12bc5eb8a7323961e645c8421d8aea06a4013856f0a66416c30e919f019e03bc0dc89e3095e27da0dcc3af1cd103be836899d12ed009e013905b24d611845fc861d095e303a013c0270ade14cc82d861d08c2273c25789ca804f416c30e802708c2248c52684af14a1009e2ba81b1031215bc28084ff09fa4a442ba905b0c3a49ac8cf8383070e009c0dc821d016203ba10ed0df043a22cc02181852a2a05b4a9d421d8aa2120442c874e8373009c82d92910aea15bc30e8383070e140427f84fd24d6467c93b80ef0922122c2a8874f0d224c8422040ef816605e40be80ef038616142ca86d9061103be370833f023a0624067847510560f1c5ac878f23061ee43b283170e0e01ac16981cf01de039e0348022804f416c9488575031215bc045861d07060e1c19f850109fe13f427d8471037a1df493b90d1106202cc0bc817d043a085ca139353044e08a40678475105601a47328d4d1cb239547318e430046009c22481b9048a01341ff85a1081e039c9ae421d837a0624434869b0d3e176c117821d019e11d44f3882a90d31954861894f12ce21463a5869c9063122c2a88553264254ec90683a48707467c82d861d07061e021c3cb65095e2da21c1c1890c3a229c8e580cf08ea0e1c72d882b04860e0a415cb13095e2c3a045c56f0a4e14bc27d84610592022c86f80f702ba1102045c4610592022ca0193fd0d3d022e8cf84610592022c05f481d888611246c4825d1add03de6d984910916228c2a980f68ec3369c1328d8484c309843b08f1104ee3e3a3b0c25d04ca3cd2213c3870f020ea45ec84af17850e1e1d783ad07072eac2578ba684db09b466a8cd904e2335a136c26d04d209dc677426d9a2609b467443758a9a152c3b088311a210a0e1ba809d12ca0572045c09d2642137401f808b02ba13ec2b881a9019e05f4127858d0afe49ac26586d9084e070426880230a0e161c2ed940b0d320e1c1c193fd2916477c1414375a64212340a3856f0a5e149c86f40e19b62371c3988dc281b7036c6e480e11c91)))) (q (q (ReplayFast.packedGroup 6 0x509c028859f0efa152c0be8127003a099467284892639007605580e702fa509c028801d13e6132c2cf877d1a4a34146958c9b197a111c09d89da824f00744f984cb0b3e1df46878c9705d6344422389da81cf02ac028877b05ea01a469989fb000502ae02884cb0b3e1df400e84cb0a96123c31880a480a30074265859f0efa152c28182cd0d22259424d80510916132c2e14051859a1a5428285030a961a4424d89650b720074265859f0efa06f426787390bba2ad42e1401d93e6014423b80ab092e16e42a784cf09a2141428384fb003a039ca13873913f63394093856f0e22346c0c081a707e20cbc17681bb197e342c09d8c9e8377277c3de4127803a039c4fd80510b721ce4a1389f3037a049c16684cf0996140c2828691137e177454986d881cf02ac4b0401d8156014423b85b9037a153c2a685030a0a06040c2803d284e1ce400e85dd099a0e9417b8126803b153c2a685db0d720e8c058801d01cd049e05584cb0b3e1df44de40ab80a2153c2a6804111ce0c0417a80ab02fa034e06983a50c5a1742069c5050456085c0f785b90b3e06f4267850301a6049c35c81bb0bba2a4c28180b5256e417c57441bb8a061984331866f084e346a093c1270d220b32093c47108ee132c2cf877d024d034e4f9821708ee06f42a6854b012e0b1c05883f90e82039c1e183d30d6d02ae02883010a9a034c05586270d221d0485640d38a9e060a055c1bd00a211dc02088e7042e034c0dd80ab003a354a055c54f0a9602aa0ddc2170456140c28284cd279e1772069c50505ea239c10b822b0602153c2a68503074a13342ee86910e824d5a028c05105ea034a055c0ab01cd034e2a781850996167c3be805105ee034c2a681bb0a0a099467285db13f60e3c3ab41bb80a2132c2cf877d05ea0bdc6964051850e33ec13c854f1a26254c67281852122338c0ea89f31a0a0c440dd84cb0b3e1df469283ff060227ac2d486a1065a0de416c87b50ebe1e843b380510c3e431465c41d5899e17242e38d2f1a5616cc23e405199c601442cf850509f6076c0ec829d03de2464697857303aa34aa196c6a106224f3ca378d2f1972172414e80510c0a187c126428784f20a1c848895319c90a1e29e84230a0a141c4f9832d0a96132c2cf877d04f2123c2a7854d050e0dfc1d0830106221d142f0827b1a1e325c23f8b751716111c1c183748bc3132c2cf877d195a17845c5840b170114f621185050a0e27cc196854b0996167c3be8279091e153427d822906021d1411883a10ae6260c4f5827b0e62270a211c27912c10e86654827b19fd0dfe67a827b194d0a1e66e827b194509e64f981bd0a9e153401e837f00d227f41d283a12122027413c80e680d3509c01e89f30b3e06f42a7854d09a2140c28383010e8a0e941d085d1212202742ed857f0046232c920806903de4adc00e810908e2108c667850509f61c3c265859f0efa14f414389c488471414283832d0a9a1d142a78375193233e446294e3136d0a1e211867f088e26bc3ee881b050e34d437c8d068cff325437c8c9c88471414283832d084632546498c9113a6279a211c44708461904625453d99fe343c6888d171a2a325c37c867f08450dfe4fd8ce506fe34cc13289ce86ff27ec672942713e6132c2cf877d13fa125c5008d251a0a32f467d8d2b1936111c09d853d06fe26ea500c2650a7927f6a84830693f700f40de9091013a507ca37857f2482039a29ed42713e6132c2cf877d0a0a141c67f80d31a1e33d468885bd1f92542439c853d192e0bac1968cdd088e0c444d549f3844e153c17d818107e60b222e8c54f0a9a4d4c1d2459f8b3e36cc28184fb0ba208ac114845a92a7254c6898267195517462e8859f099610a41d849eb996609ec69849c39966329c65789c31945279e1888ba493bf0dfc67e49d39a9e32724e7c17d198d27162828507065a13ec3878d271a0233dc66f8d230e62270e18886f91749260e28284fb0e1e343c68b8cff1a2232ac66e847f0df207fc56a43838b660e0a4a9c26504c632c2462cd03062233823bdc54f030117866558731196517466998d1b04e233ca12ccce504b232ac12b8ca484b3098c12c8ce88b3f140c27d84550462114a250c22b0e2106ae4078f46812f025c0d58661265245e440741ab8356025c40786910ba106ae0d580970c5a23121e4c5e104d506ae0d580970c5a1dec33185b90b6a0fdc1e4859e83570d8c25081ab1d45128604b862d0b720a94331446f8942098c12c8fbc812f06ac38a81ab12a6061c23785b912ce0c0416380970cc111be0d5846f12a706ac1f894f90cc23d1c0de85b9129d22ee45d8e088f3338143cc8e289177386412b8e2c8b231644331487d996a145241dccdb0aad178665282691941167e182838f1e81124e005814684070d8c15241ab892606ac101802500760b541f98f170bc113b66b8825d1b15124e0d5820307e646cc1298f170ef1080ea058202844b2b9c1d68aae840706ac78b80be835706ac3308225219106aea058461044a257ca0c81ab040600f42e79403116e0b1ca2183238c5218ac1918d1b21390c8e0148ce504ae33ca101c225061605f43bc41aba83208948bc87410e3e06ac101830b0cb60c140be803b02120ff41fc944101121a541918025230e3bf445d859f1cda11245654203844a1d0438f81ab12be) (ReplayFast.packedGroup 6 0x40947b680ab0056111c026830100f23a1c3b5857905ee3faa188ce351c7e38e46a58dfb0b4e111c015804d0b8e1db2066c54304f638d471c8d4b1bf601341888de7019a0fc471945439b8602ac09d83011d0d0b6604b84710a862bd47058fa31f223d4c2b389af009a0b643eb89910f3a0cfc3ed45719c6a098c7d145679f4e098c71c4543803a16e428a8580899f133c2228d9104ae367a298c4cf08863f5412b8fa6899f3f3c12b8fa28957101410e449f8dfe3d5a24dc6d924ca13920ccc61d24d6096c0cc80cf145239a20ccc49f04b618740cc849b0172455224dc56b009645bc013849b1336187401384af296211cc5c191cb1789126e2b5804b20b6009c58f4199a0b646bc12d8027202a0664531864914ad066612d916f20b6127c30e80270332346c24d80cf1b6239a403980ee893f416c8d7861d08c2009c80a87810c922ff42578bee893714c404882292502057446440018b4200021c4c43b071112663d792c709e2126223dc0370ae6086c2be81cc88f31a443a7432b87b2141c282889b23c509361958301088218b40a9802d805a0932210cc7f075e304a1a4c4cf04aa0704316859886570c0425540cb81961b2c2a1430f99b6097468d424982f605f412442d18aea05e441542af8c52189c31582d1055e1944326905b15d10b46315862705a24bac328864d0b050b46328864d05850abe24f849b08f613f40bc8570853728c4531868514b50a3e51385db022100062e380010bd509de184830b0d4e16ea125c03b016907f60888a2703e702748389321084e00a433941e78362060a0dbc8a304ee09ec650412d861605f443383f881c3153c0b682b4801b1c2c306800d27fa0c2c4cf80e1060a04b499093ff032a53ac2b387c8825b0abc18540e186161ba438684fb02fa0c3c15a844e801b17fc306812d001a1ba434488c90e1a13ec434400d81c20b4409685ff0c1a255444981cd0082002c006881f060d038609681b70c1617fc30680e10d364904464899f2582207c8c841b78bfe18343498955036e224a070d1f5025a182c2f985ff0c1a1a6c1f881e7220e0e7c12581f303fa03820f9c96703e5092e2488db30b2507f6147829a825b182c2f985ff0c1a092c8fa81e7022208c40e68db300820d24096849103fa038423c829a81c31d1c0708ad709722b320fec1111b66010424884790842029473e899503fa37ec13d8f6c849717fc30686e90d12224c46491f51d660cac3cb82df0026092a344c1cd00820c1c16f801885a31834164418f8dba3eac13d8e0a803306f43508a370d421a2418385b3039a00648cb818f1e560b4475983f111f50b4634482d10d411b76131879280331a8434485b30a6a0b448c6870d0dc60062350c68928222552344c22b03e919fe26592e50fde14b44b5850e8157370c80f90251c7e3db40ea82d8813300cc04c80aa8cbb18cc4c9462f959e3f0230bc5b50b0117261d983f88b0318b432e41f58b9207d2253c5ab0cc6233487e4381845644ea0c7c5810b12185a029c1bd23de1c942a6898d0c5e495493586e507020bdc2de82b5127a014c8c58f871792129c5e94053837a15440c781cd00a60f049cf466f8caa253a321c8d9075a246a318c26f1a91187e138827b1a81185626d895527f64ff42de861485fb187c34482fc8c3f1a2c4e34615900e1854522888f15b11856484827104ae3ea211bc2371cae098c72f446f88de1e6216bc2d70c2a09bc1318eb08c2b426c76342d79f863772139c2731dce3b341378de484e709cc13d82d684e73b1c1398dde822b22dc08a881886e301c41b8460589b6224c04e85c285b3168416c45ed837a1b941ec81731136235c81381a305ee18cc28088f48bc3147409183bd105a2e5a2e8c657012d123e0b68abc82ff05fc24745c98b9209cc13790148b9338fc1388e2e8b8709b40ae42d9888e171c16c85ec825b0db40968231061516ee1a882ec8b5306f40e084da8ae7086c9f44549944a30342628bf08a7b189c46f41158162060a083d1ad02161f5408a85ba81ff03fc43c8107030d13368d7862711fd017e02f80eb2071017e39483d92072017c64044ad830e06049d888b681ef500c07b42518afe0942250c3551d29125e3a1874706023f24a8a447f86a624fa06ace5301aa379a1ffc2651f5a3e9c37c83fe88bf406c1328f9e884f346c66d82771a65108e63c83af181d0ffe132873110aa32121e4c3a9075e23e21d0ca151281099e7ff827b1c49098613093fb04cd0bfe38882ff0e110dfea1e854886eb09d465a432d860254c2001c0030c2a036472742eb88be2aea133c2eb065a099c13d8f8a865b380413289a286231e8c3fd879f0fb2111c4d7864309590bae7c78e2304c63fca16cc8150fb202bc4d7429d88c20b32143c03d146909e649981db04ca3e9a135d14d1bcd08de6e68dcf04ae372a0edc4f303ab40a437c90248377197485887270e9d056e11384a0812b08dc04a4153879209ac137827519a9049e444838c81cf0d4c069c0990dba054c055c057004501a6365895f047101461a2851d0776004200ec01d0a9a141402883f10ea101462a7854d11f606040c1830105ea0144069896880a3346c0348d3313f60994672401d8996167c3be80ab007a007411495092582024405a8139021211c46948cbf257a34da00ec0ab13e6056c26580ab01ce)) (q (ReplayFast.packedGroup 6 0xfe41fb817d0452085c01282e50046012411f84f308be04d41328e871eda409409d85e8834f06f404e85db02da093c0c9818d8afe161c2c6801d1579056600680f786c639c2034c00d065a45e2015c02b0595019e00682f52a61018e2dc93570c5a0b1c2af4019a21600360068019037a16e4033801d00d2056407b82c7042e3cfc1e191a902d2059c0f18063276e2afc17681a71471018e00c800d0b72019c23b802502b203dc163822b0786007404b8f3f02be059c15181ab03c61cdc0ac8019001a16e40338477004a425c00e809701ee0b1c79f816702be08ac1e19357054606ac0f1820300c605a48d493b703760bb42788d5f098e06320f1c00d012e00642dc8067054611dc84b802502b203dc163822b0786007479f815f02ce06ac0b491a9042e01a40de81e30407131c05041e3875a078c9db8abf05da069c51641e380c617244fc41ab828a06ac1d684c5177a13c40dd41ab97ce29fc5a583c5048602e42628401188a19a48b68c7281ef006400680f7012d069e1f8895882b3019c00681e3012d01a678b828c80cf00640338203054a01a41fe81ad112e10fc0d3800d0ba2025c0ac81450142018c53c8a812062177c5704159801a025c033801904060ff415e8cf30355019e0068019012e05641b183fd07ee088c2dc81bd04a605e419180672159088e407871483ab42b49ab86290c5609642ab4159801a006404b940311ce21c4874871480cf121432784250d3a424c3a585d28033019c00c80be80cf00341298ea300330034407800d012e019c1498f470ef20fc41f9817d00321dfc3374019890e05f48689271061500360ac8a2700320c24a13825f02fa0fcc1f88159235e13cc13782f70e1600346d9873303aa0ffc01241d5a02a07547d5901b20523a1c80f837d09aa2f7a006c0190612509c12f83f304de0bdc385815909e6069c0d683f1235e00341ef81ef058e085c114802508be04d4132837d03aa088c3de426f80320c24a13825f02fa0fcc1f8815907be0c1ca8485bd1f92009439c81ef08be0c9c09a82651eda4d8c7f5425f82b21fc211fc0251b2209946e142258a0a0cbc4d342238a3e088c5428a81118e2922111cc6d075a36da0acd3ff0031014e30f8d9a803307d40c7826f022100368d7800d04be0062006c00d028a05641128019279e014c11183f11319088e9ff818728220c041c04053847e006600c844f003200340a28159235e0894360828707ce009484b84630cf60c0417a83830e150066006814502b246bc11286c1050e289c02983810e160e0c11182f50031014e00686c1235e05140ac822507e2014c513428782b200340a2836707e608944208746844b322c45e87a482b3220c0ac822504df007415a422584be05660ac86c083cb0eb480a415982b20d8c27981590452425c012822b042e0d8c11281e504f108960ac802504560d8c37c822503b609861328fac844b05641149097004a085c1b181e586020bdc8d784630cf60cfc1f88327061d056600682cb282218541a7828704dd0036012800d061207f40ac82c703ca504424b830f044a0cf427982ef07e60fb442e400d83fa0c241639411092e0564188830f117a08941b3800d0d9a088c1308b990676118a188d4111f36063c111835a850f0d8c17d83ef030e259c2bf93530d8109be1fd81a710220fdc803844d04de0c44a0f857f050d09be13d826f1f8d0c467138e1304e238c2187cb9f075a2d720acc1fd0612056416383f128221fc20acc34f07ea53841638159061e3b741e882f52a290c3e16394111b66125c9fd93fd0afa0b1c76e8551091250642e681e9004a115c11283710ec226740ff898882b322040ac88c886131b0412fd3ff03e9063e0c78f28847f4ffc088423d8d224baa0f1cefb00cd076649781d90d861d020ecc92f11421d0a0d5c2a50392072c0de871d235e225c3a086510d860c0446f85990e9e1b442eb823f0f8e0614461855300fe22ca09acf911f4e3d4c6c885c70626013409a81d880cf53e403341358f4217a43df839706960c04066c6f91f59019e00a82a50452425c10183f9039606f438e91af07a6432432886c30602237c3a7841d127a08a472980ef00ce498c76f4015944e0c240d5801502fa0c0c1858179016602c41688651090a1cf486185a304aa4d341f880cc802b0c3c18481ab016602c416883fd112e113c32b86510cb20b2c03481350a9e46240bd81690d861dfc00a8943154a0dbc42186f30872143c29d860900fe461a09ac30905a2113c32b83fd03560b2c24286590ca24d3418780b301620c440c0810300d20fe438f873d12be0c1432d8135154a25441e781e32a061adc12f823c862323dc861430f88c20b42184c2d105e71de41f980be83570b44464934d03550b66234951e80a31b84028413586a24e1441388970e82257c1858305154a008c4218109064a04d421c853b25f90b4616882cd017d092603b838d090a0922168c657144d0a4e1878ce484eb1c74168426783860c22066c6a505da1b4c1798826815708044c84067842e39d41148d5704563a140338e791cfe09941318e871bae1a442dc92c308e2121c74188b105263a044728e7280cf32fc73f85db1bae09ec0338e86814f3d1c0a380a7101e4c84391883b04ea21f203cc94715cd00ae0f7822b042e089c16c8267019a0c4413d8dc3203e) (q (ReplayFast.packedGroup 6 0x296c35982530cfa097c51886e10dee001450f425f8ac2472c50f8f971479094e0cc81b5049a01b41a28a5b0d6645bc9c886f50e5e297c129825f1462472c51e83ab0e32105c2f283511fee37847fa425f8d660a0441f87d30bc6287a129d3bd14bd093603b80f1071a00ec0d491c9049a2de4460953900be1fb44198b54849b01dc078838d007606a41a2916f27224e1c492888900be0ecc5dd822387560c6a0dad16f2722276c4bd86b300ee06a407895390bde472441b8281135506660cc916f048a25ea0ccc19902da1ca448e811702da54c48be8181090606d20ccc245147a091408b85450d56149c397952f075621ec1a287171462066452f82c11ff20d4450841998de2009c2538198843b0edc50f420b8c924052036c00d17e201b4618916f13b2082c61b8223186a0d1410e8a5900ee06a407891c916ee4e1c08b8c2e843b00345f88223186a01b4618916f043a276211fd0150a4e1cea111c06d0499082e0368c31041649ac61a420b801a01b4618916f13b2082c52c8bf1043b54b4590420b801a01b4618916f13b22fc41a2892104b60e3403b8889186603c41d988bf0f9e460c0a0923f16ed01b6006806d185e08fc10e856b022e1b5422884f5257d01b60068bf1047e27641118c350a3a159426490310ffe200c40487e523061f4c1058b77050244d441787650f861ad403693c10bc62c82105c00d044630d45f8823f13b20d1410e820b14b245045dc8315164108fe10594c914b1088e922821d844630dc10e8bb90416058452c4223801a30d461b821d17722fc41058a59123e088c61786b310fe2ddc1ea80f513b1088e0068c350a3a2fc461b938910121f4c1058a5909d21ecc4ec421d801a2fc41118c350a3a08749c44223801a2fc41058a59048e2764488821d90121f4c0648b20841700345f8821d1772088c61b8b89041630d2111c92112e6088a10ec00d047e27645f88253186e2e2410e8c3484a70774111423f82da08fc61a80f32245082e006892117e2082c43689d912760b14619420b841609369358c30841700345f8915301a21ffc818820a847f08fc10e89d8847f248449d8223898e30ca10ec00d17e208741df8b20843b047428f821d186620b40068bf123962ddc9398b20843b0034394818912422fc48e5893b23de2c845bb814913b20ecc0ff82ad1585082e2738c2e84071b9433b8679120637da0ffc1230a3e0cdca0341f3801a235c3fc861a80cb3ef47d8806503fe082c7ab847b1e3d030e00680c30a9103d61d780f483e316d41c941e792061c2a0f1cf6b088e3da20edc8b709dd04060b688a881a7003414484bd110d024600688e0811f0244062808f155222544b940918122131c5514091811e2aa404880d320c22832069c091153a15ac935804b154d024601380c5098a416c54d408f801a023c551916f130e49ac82d8377043a2a6c04891a0811f2a1c0068a99011e28345c48aa703b6079c4c389110ffe0344993408f811e07c40b08a96811f023c00683af1531023e0068a99154e553c40487d301a600341998377011e0f92069c00d03e22a5c54c889503c60da42558109020206940698f8c83c70034553954f10121f4c54c81e307d507c60068a9907561c640f88aa72202553c35586b310122a843e991ad043a26a20f8c00d09ce2a842898a9903e2078c46841f1801a2a641db8a8683cf2254263893b0189078e1588a8683b7003454c83bf150d06ee2c2859082772d2c5a78027166d02ae08e91a4809b04ec02680aa82ff0614569817e831b00340de81c105a104b6216874f213a237a053cc4d07b2197481340679bb61c743a092cf0a7227a4266402b801a0f7200cc4b10c09003600c800d07e600ac7518019001a0fcc01586052816019a04bd40b0ce50036015867308c200340b680670c5a4d4c0c1406780560bcc00cc02b0032289c033802b003207ca033c067003300ac04b812d0032009c053818d0c2e203c182839903cd029e04b802b025a029c00a4019803204b401581b18c8a3d1a053c515014e346a00cc00d025a05b40c280190e4645e412683f105f2425200cc12d003200ac0d8800d02da025c0c284b11e8e0fc431690950e5606ec9388304837719549328304836300340d8838f073609f20d8c18d025b1184a05802b012e00540068729001a00ac0d8800d003200ac265829326a6411409641b182da430c0fe41ad944e12140d3c2930aad06360158f4681ef4c84088842721564d4a033c02b0221018e38587110dce240a015c02b03620034031806728ad018e00681f10057063407b83fd00560a940318024831b46f407bc02b27f615fc9a980f6826b24cc0ed84f3026a098207bc18d034e03dc1fc41a787da0bbc1ce8461001906360158159a8062e6a09ac6f904f1018e6f3827b04c63be40318ec2805700ac07bc461079a0032034c2631ef901262ab873d1e7d00ae9f0806902b203dc024806706c60fdc0128229073a09049b892c7005501a60ac80f70092019c034839d26ae2d0c246404982b206f40d38049026a06b404e816d06c6093c0c683f6835b0d8c1fc83f702fa06b411480a1035700941cb823f09e6099409d8e86826b056401e81aa809305640d38135007a01240d5c2d5299d069ea058e8909761cb48564135a84e3c241fb4049807a05640f781bd07be069c1ce80b106c6) (ReplayFast.packedGroup 6 0x460c0e293bb0d56046c864819d17020664082824c843b00d410e826f098e01bc8b7926b13c2265c4cc4275a24628643b9828884df087402f828d1355087610e807484c30efc993421d806a0b1402f926b043a09845e08b7f02ca0cdc22e4261859600d210ec03500be0de410e83452a5a098445f88ed15e1098601a821d2a5a017c1de8af0843b49ac01a805f16fe0cdc479405f806a017c156821d171201bc8b782612a221ec2130c035055a0874130806d04de0d1408e86df23962bfa137c03500be0ab410e8b8900de45bc1424261855a017c01a821d171201bc8b781890dea09844dd81d310b61ca4aa3816d07ae0e8c23286330541098610e82ad239609d210ec26f043a06a403a421d84c20a344bd805f006a0ab41a28525056601bc10e880485670ab401a834500be0acc85c87cd22260a2c52d86fd28e909be02f91c904dd0ace01a83ab04c109be1378034855b0ab403a926b25ae2982156c03500be01d48b7926b13c2472c5e0864b05662ca213ac2c715fd017e02f80750e3a48fc8ea91cb07661c6c33382ad097e12d452b827500d90ab6006926b0cfa0ab48598b29178202e40b2824308010ab601a82ad05970b1c4938afe858f54b401a42ada2de19f401a8999137641e43c5405f80ea0ab4531805f23910ab6156803500ea49ac625952d16550b062739031187d0ab64f1828da2de01d2144c07b116d019e1b08066850b472c4dd41c785622c9a07ccc470142297ca968b2680bf06a45314035801a0ab40b3828900de00d40c080f100be2fe41468bfb0bce51ec5f94075898e01ba02fc00d00be49145fd405f801a00d415688fd02ce06040c1803b00be2e9c58782cb17de02c41d682431516317201ac00d051201bc58a800d05120ab40b382c1161e19d40d282cb17de071c47182c701f200d43948c5700ea0b2414242cb851212f403742c7801a19d4156816711fa45d447184350e4a224446681cb03f90b060068289130201ba156c00d051201bc40b800d051201bc15682c10e5205b44b18980858300341448b1500dd0ab60068a4d174e0a2403788fd051a2fec587931f01a212cc3ff806d2a9e242c1c38bf8851b0034144806f11fa12cc036897116290a26935800d051a2fbc1448a4d22de272c0278bf8854319e446d9108851b003458782a117f645bc4e58289149a0a343ae8ba6854b158437d428d851a11940b6872910550a86146828904eb11942b7929104ea13f43cd428d801a009c2a44289a4d600340d4866517e62fe403b80f122de272c8e48b65067e4e1c5fd8249a35e1c741249060850f01bc3948f7704fb12cc036414f832224ea06ec67d06f2077413e83d924b603744f183a71702001459540dd84fa0f6492d814f00de19f41bc8199239619d48b384ff0a121b6c8ba80dd2a9e200c3f2833910fe2454355947313b60014591427d83ba053c0378a63239628c450f827b8562188a0a7c06f171207740a791cb1701053e5c48997165503a619b89e080df00345fa80e914ba09f45bd83bd04f627740a78c43068a01bca9588ed13fd09f6006806f177a03a413d816d07ae1bc40d9889d030503a6006806f177a053c6218bf504f627748e580e916f509ee0378bbd04f64c6c52e427b964a00345fa806f177a053c621899723962dea0a7c00d164a2fd40378bbd23962dec1dd84e718721b94394816d12560ac40a78a5d07b2459c81388d7048e1d6431982e713ba4e0c19b811f1ff601ac1b985ed06d625320a7c00d029e31145fa8b2500de2ef48e58b7b07762ae20dad1e100d9053e037906b177901be0068bf5075200340378a5d17ea05948b08b2480df00345fa827b188a1c640b38189125601bc9c280e7249a27740da8c4301f60d14560811323ba053a0dac00d17ea01bc92680b712560f6c099827b188a139c1aa84a11872252c0e78561028a0b14592800d07b61c641d583b725ee3ee43e587cd059e31643d49113200636fc150406f801a09ec622837917ea01bc2748247036a310a037cb7b001a277408f8bf5066e0ed413d8c45075622ac03787cd0f9e310c889918309ce30e49c194cb06363ecc35580f109aa2b1c1b58fef0efa0c2a13dc00d17ea24ac38e94c912e649144ee814518861494162827b16f60ed4a3c90f284f700345fa892b12e605141629245188653244ee83450e3a493495480b70cce2c941db83e90f961f3c3d487e523060a8427b81cf158e0d4493f40e7a70a06947c684050212039a13cc00d059909be8e58a3d07563ba2129c19914c201b4935825284c3472c51e419981f60664129806c84bf47dc4884253896629720a7c14f184d03ee0cc80fb034a13a492d8821244e10641d981b504a60eac5aa883d1775094e1298b79113e2d52129c33904a644cc5dd4253867220120dacbbd16f60ca461c40fb833201b407d81b504a60eac0b3924d006a0f6c12f89dd068a2c941db8fed1b560d441b9425faa9e20243e983ab04be25144cc425faa9e20243e983451351094e036920f0e5212cc5de41b589662dea07dc1b513ba01bc5de80e991ae0b4c08f86e1067228bc592406f801a277408f8525125a24a4370833907561bdc1da88cf081e0c6c61c87cb0f9e1aac35886ad01e21edc3f2918308a21c1c18b91350eca13d403785c701d2405407d863d0ec506d619c880a833306640da8345049a))))) (q (q (q (ReplayFast.packedGroup 6 0x20644be846710ca01fc30784f10d52424c2cc81e10bb903de0da80f7119106e66d981b5037204440e2c4810389071e990848c838b0444854883b06ea346a0dcc00d059206d48538db308821ca440741b5836a06e40de85bf119a19c40dc8db30bee121c34b41b9890e07f20dac487217a07f40cec4cb0b3e1df20c4c16311910596a05879481f7115c00840f983220372074c00d059103762c281bd0b2a1b6413340c1801a28ec1a2897880df3bd42218ef080c70dac031406d810e0042033d2570021017e9da801080a311949758010806b0ac419040118022037402888dd01f2014406e8aff01ba017c02889bb002201b412d806f006a244440487d311ba019c5e080750e922d5203ac3db06aa252a033c0dd00be01444dd801100da096c0378035122220243e983af01ba017c02889bb006a0d148a4405180a21c6401a83ab002201b412d806f018203a428f928b108a1aac0338011165220e4578406780a20044036825b00de00d406080e91222200488987190756147c42286ab251601d40b3806701f618845918af1022e1e1c9269385030a00fc56040e980be2662060c0350562030401a83b700a20044036825b00de157402f88d1295a144428986ab28e6276a060c035076e01441d5801100da096c037855d0a3e3b5203ac051002201b412d806f00be00d4198885b25162302028c0350022037402889731df6101c4574051806a0044036805f13c624e459583b700a22e041ed82b100ea0fa419983451296312a03ac06d165600d4008825b00de017c4f1851f0f961f443e091590a7e15b2028c0350562017c4f18035066e0044036825b00de0fa402887d118964564160406d801a019c06e8035147a01d40368a6280eb017c033897b01ba28f400880350756094c30e806f0a3e4a2c4118a310d5620e4530805f00ce25ec01a801104a61874037891110121f4c06e8a3d068a4c6450f405f8022019c06e803522de053c03794c9147a298428e807514c60eac02f8a5b108e46b203ac00d00ce532406e8a3d006a01b63f193cf080e287a02fd16f00de00440a780672992298428e80dd147a00d41d5889e8023019c02f8a5f00225324050401180be01b46238525006a03745df8075018a0ed40338a5f002201dc12480f104463122008c03500be01b4623852500ea031419c86e101ba2efc1da806f038e004203ac05f00da311c01a806714be059c06e8bbf22ee20840d480a100de147c1a28075100a312438e8b2705620fa43e89159206230ec16186ed1e5901d602f803501ba01d45df406d80be00d406e8bbf00da01d61db8b2680db00d4935806f00be03745df806d018a01d4050928b248a312203ac05f00ce091c52f406d806a49ac037806700be297c06e8bbf1042217c0508c490a3e071c468406780da017c06e8bbf006a01d40338c49077201bc0b2855d10520324593407580da017c0338c49006a03745df926b22de311ca8880a080cf017c06e806d177e00d41dc871d00ce49ac8b790c9188e028435580c1068a529408e915300d61e3c3f287b900ea03143838701039e0804564823b0546529a03ac05f01ba01b45df803500ce45bc05091530f2247ac38e871b0d922c9a033c05f00da062406e8075014203a46238067012103a6036805f00de00d40798075014203745df8165077224c4902827518763e045644075806a01bc02f806d0e3a03745df915301a21ffc9229031188e30ec079811729da1b5427a90ee80db0034036818900ea06cc0748035020b0ea4774407581d200d4036806f0a560ea477480f300ea24ec59440e9806a01b403780dd11ba03a449d8bc1171203e2074c0dd11ba26ec07480f992e62f0a074c00d023a01b4037851f01ba237401a8189171224445e088030292460c7d98aac80eb064449a406da4d6009c2b580dd05061874036926b004e15ac0c4803501d201d42548c2b22de54440e940758c3a01b4013807481d3003401a861d00da02ec206879123d6009c0c480dd0fc6199c25484f9163d037607480f9050e1ca401a816d01ba01bc25e8c2b12c609f207cc0e900de017c07c8a5f033a05346698104833b184c02f8c29006a31240ccc661075e082a082c05f02da1ca4074806f097a30a425981b481f3017c07c8c47006a03a40378add282e0e9c15c81a51892031405083af0a8103e607c806d01d212cc03740f980be1ca40b680f923c2155c2368105087a297a082c16d01d201bc07991b30496060a07cc00d00be00d4074806f0656297c59380f3054e0d92074c05f006a03a48b7926b148e03e2074c027006a18740ee8a4700da033c074825314c503a601a80bb037201d62548c2c80bf0a3402f926b00e9017e01a82bb020a0874074819d12f6298429286e100be43243558a1f0776285a02fc035043a066451e816d0e52017c33e8a6304a619041d7829b202a1bb4330419d887a00d40ce81a900de041415d8199178207144dd419d806a0aec0cc810515ba2f044dd819d00de07160288afe833b059c0cc867d006a09245e1824d0c820ebc11f40e9806a0ce407441998332131c491806e833301d401a821d058a04141da916f24d625ec53085250fc243cc3e686ab22264324a3a8a630516296a082c07500be08745188167118200d48b7926b071a01dc0d489ab16fe222401d80f1068a0ecc45f87cf0fca) (ReplayFast.packedGroup 6 0x153c2a68ceb08861cd20ecc003017e07648f68972838f071c001801884d304240c241d98b720aba0cec54b033a12220e3c1c704d202740ec4269838e000c06b80a303b3051c1bf41c780061c541619403007a06f4134800303961b0415784870ca2076413285890022071c22b42c380061b02134c00304d20b0c3a187210e46507c36042c384d203f213bcf1505ad09a650e818882a708c40a94265899e009212ec4430892362210fcfa1088a362a0e6c4570022073422184491b2d073622b80111b3211147e5405380a600920e3c5b30c1207320dbc2691d2d067e74c82691d95063e7478443065e3c34791418980060ec428a8714822300942b88567088e2bd206ac0cd2642137202cc01d036d000e06a8003004e09e2001c0d50006004426284c301d2016432b80cd09124c84021801481ab000c00884af0972130c06a8c4f058625244b840d5a4d6000c00884af097245bc2ba81a904f218740cf89e50582299462990d31789033e01280cf01aa11147a1825d1f4103562768024819f20740124043845608a401fc02506ee26241c1844504ca3e8201dc3a90049000e001803b007e00540748043094613ec281888c80870da4001403b800600ec01fc369031d00ee001803b0cae09e201dc1c70029000e074827920b6183c00181670076069401f82d9008608a404280d512ee033c1b2818881ab0d3c08884cb019f14547a3404388ae010c1b1834e807f000c0b3827901d2183c06780d508ae0b6c01f84cb069d03560748229010a22141499294819f000c01d817d0e0609e4074860f0e463c14067822904ee1cf451340cf88ae00fc93e834e8077059c9d7818100761c743a9400384f2416c07480031d6e087c0d983930ef1000e074827920b6033c1ba81b304f203a43078393000603543bc8477230d000e074844f0452000a1c9c0e10b490dd630780872116142c1ba421f885e03a40c7822904561264280911683af229c6fa405380a6187c318418f81d208a4115845681971b2c06540fd8d5e063a065c7470ca6195c06591ed0726075c25885f301d21ae49a7821f01f9032e06593cd01d1032e065801887274f34a0141b986ae06e2111c39304450e5e29b8010845b08b4a01439387520ebc5f3422384fa0eb4111430386d60c0a1a4c4db0c5218ac2c3857f0692155a1c3c36d073d0e0e6de844520390dde22484431b7209946c4402b95b600ac3aa437582122a7a1b9c55909b1078e0f18d7e86e32064461436f845603a21b4c0cd04f10d9e00e802886cb3c144644363a526045c90282d886b7116400842af8cbe0abc330435985720af409b435185720af40bd434fa58e48ec0fe434b892648ea128c8cd2055061ea37895511ce11020b5c18302da05ac0c3934111f6239c0e6825112a905660ac8e8a867b3b8c2218ee4865f3ef42218fba84db115c2b18010837706f40e081bb144d058e26d826d02c5054e22081530a29072601181c910e505360b6814d03010cb603f80108657044c019818683bf0d5c81383d902ce4774438889b03bd0ca60b38729204e247431b85f109fe54bc46f4327aa2e0042192c11700bd0c8e21780108643042c29692e909590c3e015830e863714bc0084315a0b60042189d05700210c461d79148861f46bc86485b5234e14f43c1400d801a1082184c00d0a910bae00682ea860300349c940bd801a02f217dc00d0e090be60068358852b003414a4149801a0522179c00d0e990bb6006859a85b3003422842d5801a468a0f5c00d03d50866006821885a300348b842cf801a242a027c00d009d0b36006891a8597003455d42c9801a22b2163c00d121d06ce00681b2858b003455b42c1801a2ff215dc00d149d0ace0068c04855b00345b342a7801a300a151c00d18010a86006890085370034589428d801a2eaa145c00d18150a260068bac850f00346094285801a3042141c00d184109f60068c1c84eb0034603426f801a2732129c00d13a9093e00689d0849b00345d9424b801a2aaa11fc00d16a508f60068ba8847700344dc4223801a2eba10ec00d11b1082e0068b1c8403003458841e1801a2c5a0eec00d1631074e0068a52839f003452a41c5801a28ea0dac00d06ed05ee0068c1e82ef003460d4137801a305207bc00d176903be0068bb0803700345b6400b8c5a093c78a800b00364282031c3c100c5033606680ef037a07f2077c0cd038206f42438f46819b03dc066855501de16dc32788df08f103be06692dd001a03dc0bb81370cea0b2406680f70aaa154c2a7942d02f605e40fe80cf01dd04de0bb80cd013603dc2aa85530a9e06d4a16817b02f21adc78d844f01df16fc113924125e619ec0778136836b003416480f682ef03342a784a281ef03342aa85530a9e03dc327866d0c720ad40b680cc81ef033407b8715090e1b0207bc5550a9e05da066c0f7019a06d40ce90a8836b03dc06681b5038906e600683c90c85033607b81b50b6e03342588691083e3d1a066c0f7090216dc0dc81b503a61df47a8860f037a03340e7869c819b193c0de85cb0c1e195c013821724821a4411e81dd112222d44078af507961a8c066800d084612cc45e40cd928224cc13183a1019a159a0eece0f2181074e0da81172a29073e3a5894e81ef06d485380f7033a01142df81bd0372061424682d90206045c17a82fb0602)) (q (ReplayFast.packedGroup 6 0xae498380e480ab00941d78055061a048c123813b0122292a09dc0550246091c186809101c6048c2738be120621fdc3ff412380aa038c091852d239e13a447c8bed11de292c2f083211565048e001813b02460ef40718bed1b460f8a09dc0550212000ca338a4a826f053c00a4055804a0ebc00189c901c6028433e811f066e130c0a08bed000a2f8408b821909ca459418486ab026d001600286e1023e0cdc261851f0aca1324818924902761ffc40180710f6e1fcc3f28281226a1ad42e285eb10261e743d68055251e0c620a0c0e30986139c0e48be1073e49240388ab28277144c406413781c621fc097c4bd179d04961cf801481df0d041dd874903a23d14077410d86460d3a082c4b9059d038e111802481b30ef419b811f2a42000c1f08b0c818b08645be40a1898e0052045c1c906460042043c071068203941f480b70766454200ac0150116000ca638086811700540d28003010f005406c83db018a0f641d9808701160514050851f066e038c3dd8805206d038e043801501b20f6c06280a1066e0f641d9808b028a04141f484e317d5036600180d901c6021a082c08b0142021c0a283b525160cdc261851f07d212f43e787d123064564934903101e2000c641805f18c903f618484e481df0cdc08f8071057e3fea071c8e9004a0ea45f540d9a396000c00a925b018a021c8138241209e199c474808701420cdc08f808b028a147c3dd8b4f02860eec3e58ffb0f52036414f408b92460052043c0030506022c04380ef075a346a045c08b010e03bc001836905a20794141408b8116021c077800305060eb40ee82790552090c7b9408b802a059c04380ef094610141c681850142051407881170a3e04dc1b9840900060a0c1d689d725a22432043c01502e61ca452392a302c2313428285d5207e0be2015c3230939005600a80fd03ba00ac3ff80d1263e4c544ab80ee8057021c0a28003002a0a0c2ae93a7098612f481880a1054e0c9c09b401581160054001802b17d6021c0a280fd169e049498f408b81fa0054001802b17d6021c0a28c8d01e60412015c01501fa000c0158c8d2396412c062402b92ae0054043814501fa000c0918b4f0f7654840ff808b01410056043814501fa0054394835701c6472c06281230966043401592cd2a42080c59d410d810e03f40a28b8900422d32071c0a101fa021c0a28015239603140ff80e30219005607e8861002902ae08a8942802b03f40438145171202ac00a94b914ce2d34015c08701fa000c0454015810e02ac07e814509662e2400188f117d22f54372836d0406005401540ab810e051407e80a102ae24443ff80d104c22c22043c0fd015604ec06283bd24d645bc09780a1010e0ae48e180fd0156000c1308b4e81570c0409d80c524d605ec3708003050603f409181dd078e45bc17980a101564c54077878f0e5205b48c187b902820c5c07882d32a6221c453483a504f2502c0ce83b881571b849f8878f0fca460c055831b2356245409b4301a4d615ac180413b82760f048e580ee878304ec001828301fa21bc0ee413ba4d615ac001812f191a45bc0508345000603f4025952b0275018e0de8062854b145c152420386da080a1dfc10b0cfd075600181d48773051c2e1419f833e3b920ffc3bd03fd002e0e0800a85fb18ec17e4115822604521b9c51306e505660ac82d6833311c40cc43b78006163a1d1c00323150e86001937c8447000c11141b9800606e20ddc00303750e7e30692b480eb0cc403a439b800616021ccc00307850e4e00190ac8707000c85842d180060b421bfc00322bd0dde001877086eb000c331436980061982104c00304110d9600185aa86c7000c5ed4359800646a21a8c0030eed099e0de8266811b10ec046401188b600421a7c45300210cd622a80108667106c0084309882a004216dc44b00210b663078010859f182c0084085810a0042161c5fd002108e62fa8010845b1804008407d80fa0042041c08300210866294801083b310cc00841cf886200420e4c5350021071e001851a831b0d543d5418980063cfa0a9c00318e901fe03f8f36825f04bc8e5916f014203f406281532a5a0ebc2394153a4d645bc04380fd014254ac5a6412f81fa45bc050926b025e2fa4a968b08825f03f4a8894b91699049606887ff09ce439a086c9110a3e047c19b878881fb073c00188e91505030e308801081170ccc0a284e7002a031419a808b262a03443ff84c3206212f40088ae3014a4bd4061408b818a139c26180110116030c57188631561030e0848e6709ce064454f86110a1604945478873039221c4963408ba5ea2ccc0cc8b4e802b04240a291cb002a54dc2618010802b04249c284e70322051410c84c300220434733802310e200540458c8317d61894632408b828a00861d78020802b2d3c4368b088007000c00a87430e46022c78386c0811703f400ac0150311021e06280a1066e0cfc0bd407f800600540a981c6802b502c00181c703b2063432b8015090e12141578033045a500c11886590e5e02c4061843b00fe022c0438023116e2064097804904720b0c15c82bd06b20d441798e7c85873f3c7db8fdd1cf647342d840c383b2121c00181c7002a08c400880c30a620cba061c1c703b2195c15c82cf22de030a157c2310a06167c4ae849d00220abc15c8308855f) (q (ReplayFast.packedGroup 6 0x11c048808301830d7c374839f00ea14047fe81488123011c04880c10029024602a823f00062d8c1d782b9001202445ab88b9008e009c071851f0aba0dac0ba83b31295024602a804708e2000c0dd8091047e2d8c25e819901c6096c0a440918006011c273809105122f8425e81992176038a048c04709ce0d7c3748471018a4b1c06c8091002a0edc13c82bd1f9a102c0e480c30e210246048804681b311c406c8046818b011c23880c501b302441b440c5944e011c407860504f2024685d812880ab0154041809104b6038c004851f008e032c07b93891006460c417824b073e130c0e4409180aa0874041830d008e00240e2926b0122052407180f70496157419d898e80ab011c93580548183131c93580e28107005403bc081009f49ac023c009018a01dc023804f01b20052027c009018a011c02a80770106013c013861d062a12bc5e24047808e03140418077001254b45764077808e01dc060800316c503060628055124601dc0238877061e292a03bc0c500ee030402a825b004e049a060c077008e28b412d80e300120314ab6808280ef011c00a80c1145a039c03b808081cf0024062804701060d1407887eb022e2d6a060c015010603140048055265a0c6c98780c1001203140418055002a4cb418d930f10ea12fc51f805f01ea290a041c047018a00245b08055066e020c524825b00ee091400a80f117be2c2c28c8784810703140238b61010603140238b6100aa18745eb80a1895e0c52041c01501b20022023c0a10106038c0738015008e000c5f640e78142048c5e6861d062a12945eb40a1818a002400180e701c602845c4810a82330c8c8b940a1800602845258009018a0d1407380e30a4a4e2440487d30622286a073c119002a048c05080c501ce049e51f861d1482129418a40e78012013c07380088247020c0718027000600540238bed0106038c01380150233000c05080c500120d1402382ab1495020e06280090a3e028408c93890ffe034409180831491048e062956d0011046605080c50012000c5258bed021754b458640a187b60cc409380e30216000c0508119098603f462a411991d20312050c33107b6049c05080e282170024062810b179a0d1419883db024e000c5e7825f01c5042e19883db024e04a2062c123018a093402380150232038c085823d049a03140238015023204a625e80e28217130c259828d01fb0c8c8ba40c5849a08fc07e8015021613040628123800603da085c23f01fa093409180e3063603f400a8009049a0cfc09481c50ad2012c11e800301ee00e4085805f051104a6004833f0dc2092403b824501ee03c49ba828882470054004932d047d03f6126812301fa038a091c24d0986000c07b831501c60316004852527124cf440180c5051104662b580fd84b6009c0e2804b0479031e10c9472808f23a402340c1801204e406080c681cf54b458040c781e21fac08b8a4281070984585404781061cbc004821d049a0714292811d018e038c025823d021621c402384c50636039c07e878d05120b542f78561228a0a9424a824b016610249c281190045011e262815f0c8206142a38009023a0934292821d0e5e0c6c07e828905aa011c8a2840904964e144d9811983b20cb419a410b81e2045c004811d049a1494397828905aa1584a9c813f0fd201cc06880e70a8e190427040e7801204743f3818b051a02dc18940c7801209342928083038a1574079856d100217bc063818102be155414a89f8818f03c4a9c81170511020e186840307b6049c040c4c701c501b60e482cf06aa49e2023c561257100e635984c90dc240d4942888b106a01ac84784090f8610ac19a4033a7620464429921f0666011a004c157001245bc0714013804e0052004c56b02ae002400980390066091c0978091024500ce0ab801303a2055c009806d00721ba41b081910a72020401988b702124e1453589b327d603a477089f106920dd2040c2690072064445b84c3010501b6261806c807304a409d8109270a039c085803900f602040634039821604a409d80e7270a042401c807d0106031e0118871097a053a01cc0030216031c094813b01ce04240a0808d006e00cc01c847f096e05fc0a7414180b6000c08580c7025204ec0738141206220243e988ef06a6002437891312a0d042e094918f09860e5a063c52d021654bc42987d5025204ec095938502aa01b40638871005d055629688530faa132c094812b0de2104c800850e82770d4c6ed4129800615ac004805502522d82009c56b02ae002402a801302762d84001812996c62e24094413b800604ea0a7cbcd01e628fa0a0cbdf01e6290a09dc0090276050c9b08be1034a2f7c5c48a428277134c08480dd0012039c9b088e911dd004e0ab80130ad604ec0044129a99228b2009c10902810026a64856b029e002425e823c8013063410e80ff0012004c09483bf051240c440187e502124d841c38a1902aa08fc126824b11d60e5a0c6c21d031a12f411e80ff03a3130c03e418da99215ac0a7c2fb029e02820bdd2c7130a428a0abc23b000623a44e4414582ce06ca0a1c52d2a39050629c86ba8277000c02a88e916c504be0e280551459048e47484e7021214e4071805516c62f8448b9031100220242f787750246063409786ab0ab2144c26b4123821214e448b80ad00d6) (ReplayFast.packedGroup 6 0x33493b881880b306f410488c8809b0b3c0454027822640bc0be915102ce009401380a313ea051c02c83b0804f059c8a8902f02fa009c024d0270011009e1bc80271a3601241c28f9b05ea165a013c379004e38cc02682631f3d013669080498146275a013c3790092028c026802713ad013605180ed02e20bc4030822513ad01261bd837d1f120bd47a340438386070487d8009070a010c1be837b1f11010e0e181c121f600241068384804f33f41bd8d20803b33bc3408cf08023187400a400d801a49ac006916f02f205f40488011003a009c00a8029898a0c52013c0e9004e0c2c5138233046a25940e380ac803b1514074801d0052009c18a92c7008616e484e83748087010c07440298452089c115801d0006072c0c481350356282c4748252802300340bc817d012203a4008801d044e00f417b85bd053a000c0138315016a00bc81594610d461af2008c011144e259405e4011804e4a441d08a26801b05e40be809101d2000c0318011016202cc00680290526289c24384850b6a0ddc0d386a300921b6424d869500be1f540568ba30442005c0264029812205f40bc8063002202c400680e9000606f400e8217045616f40148475090a012486183770d46126c026ce0f156900a6048817d02f2018c00880b1001a03a417b8227003a027c0be8003019a120c00a8029098a1a8c02f86bc801b11c40748003018608a410b822b044e0c1c00684f3026a01340668015098e02da026c025000613ac1ff8e87203e370c812804d1ed9003606180e9045608a401281cb042e0074133800308ea121427a8189218603ec34888cd1b8a078c26184af1da6003459c829710a9030e1498a27090e13d4061869500fd030e51380e9000602b41199464802305e40be809101d2000c0088293144e234c05e830b25de08cc21480ac817b000c0f84011837603a400e803d016a00440e58250802300f40748229004a089c115806302fa02440f780030afa17041b284f3002204d485f908707fe3a1c80f8dc3204a1044814401181d216242be800300221b6205bcc8b11d205da008c3650afa08ac114809f005e137c008409f845608a402180fa80c705e40be809101d2025403180b7003a089c01e8381016a1b3c04f817b005202f41b289c10086072205ec3810b7a025446640b7812a000c1498a2711a60d941b5909d03cd02560e181bd0605018e0748091017a018c46680b680c7024407485fb0dce018c5138363090e02b434882211c1e0252031c6e70bf6161c10b838100c6056c0e48e0f06ee010a05ec0bd0b7a0e0205ec607144e121c7288233015902de0bc817d012203a40d6801d044e0e0401484670af502b606780fa8023073c008409b8cfa09e2048c09d20e24c841b3940b03f901de280850b069d01be0378076811b12e426182a280df15d46698ee900de0054263822302da02340c180910e52430a048c8490bb61fc2046c36907463be2037c0e9000615d4774806f011a12e426182a3075e318a046c0e9011a01bc048809b01f608a444281b081370384a3d92c7069619ca046c06f01221fc41358779011a11d4963809b28f501be04880d5019a01bc046409180ee1a54074822b0ce501de03b8ed0811b03ec114877881071a7c00a407780ee020c01282571d85020ea058f1501b501de03b81eb04e62e6c04e8d8d01060154043c2d9002901de0f58077011a3a2c509862d06d20dd43018086811b01dc0f5808d04e6024401e81cb005d023603b8003106216e416b803d005e023412b8024811b3aec22184451d7a08c46ad407780ee02341398b9b013a024406680151b1a020a048c09104e20092048ce911dde08c42228d68811b023413b80da811b01dc243808d067a095c048940b1d750246221940b1d7902361188d6b088a3bc2043c5b7033e0cf422181b6810726d4767868b1ded0206aa3800880e701cc03bc4b11425016e15b8ecb00b63a840fb8e8d00e707bc041815880b701cc0f7808100ee0c7c0278083040a016c7ef816500a9020e465816a80ef01cc0f793d900ee0812040c07303de0c7417793d9040901de389847b1b66191c1ad81c9072e06d2039c08100e63b2c762821500ee3572039cc6b03de01cca01816a810302043fa8edb03f63a92040cecb13623b1203bcc6b03de4fac21b815880e731ac0f780770422084c01b81fb1d4a016c6628089011a0e5c03981ef00ee08440fd8ea527b6084a03bcedb041e07e46b38ea900b607a42eb805480e7176409593d880ab064c34c8014809f485c1ce8008808f0b3c00a40098012011c027807301060154038808f00ee01b2027c04724d6020c0438009009e011c071851f010200540658ab327121ffc0688091141e098454440918106021c0238081002a015403a808e810f02b402384e7098e0054065809110121dd404340918012147c3e240878012013c04881670a3e0afc1a087d30ed23ecc09e811b01e24c3404340918ad6011c2738009009e0d040418139036602dc1aa809107161b1a05bc05500122d6c7038a2c81230d0409c86e906aa1b1c66280b6809f024411e804f025102de209832b0111024604880ad809e038a048c0090a3e000c07b938910121dd4041824b056e03a403884c30122131c0728015015a033405b818726dd02de65b82b5046d01b60368014812302dc18980bc8107)))) (q (q (ReplayFast.packedGroup 6 0x256c066800b00ee01ac93b804115be0d041928c6f0ab24fe49248f250752047c078816f17264dbc04c813a8083000c142895b010a0cb41b8881903b626cc02f80cf05c231bc1d4884f172500262598003050a256c2618007003a033400581cd002606cc53a80731d8e2b7c1d4832d022a0022003c01d019a002c0e680030faa030c020804502a2014408680070966024c53a4007803a033400581cd00a2004c00187d5018601040228151021a013c13e8a7f18e602eca4f800680a300740668003001607343ea80c3008a052c9b7817900260cbc26184af03b2057c639404f80160734054807c808b000c3ea80c30016073407f8ecb1d92110c03e4041834a3e3402b80fe803b002c0208055003a176c0058041057a0bf47ed4041803a502c05f801d057a002c24381cd090a05ec0c4817f0006065c0cc94030b72079c53e804f043643440e88169075a0ea404c8e450415007615e800b00820074220846f03321a0c034804e803b0074020c1ed00161234449849112aa02c42628469008a028c029401d8c5a4c840a9400b803a0144005848d02da04bc02c400b8016010400e8f090c09014600e800b019a12449cf85f91e12058c020c23501d1007600e85ad031610b400e80410aaa01fa020c5ad00a2007400586d1259a077c85a8315046a0102028c11b01c20644096401d8b5a03e40898025037200740d5402d80e236a2005c00b013600b2005c02d001600a4020c2bd1f8a131c0ec402d8016007600e8041003a03342589277034e08c438a8265010e500a00ec0e306de0712005c02d001600740098019008201440a0815b0365014608985b3037a038406b404183ea1b042ed80e6805b0074053400b803a00b4005810b233a142c281836f01c60184513400b803a00b4020808b01f20334028800b04620992045c0f5005a01040de801d03ca16cc094819d23c10106258828f005a46742848132805b03d400e809f005a06f43bf895f02aa0e249cf808b096100b60168041013e03d400e80a7019a039c00c81130462099405e80d7890a500c0758158817b3c5406b40a7819a022e071849101aa02f2016c01d0afe16cc2d785ad01ca0c1418580e909b6022c0164041803a042c02085b30031027e00e80a7003a0534023809f0006036c09181290efe49944af40db803a053404f80f502aa03d409985050dd605ca053c14d0083042c07c85a9014d007602080590136070c00e86050b66067423e80db030d007604e81c3057a00740ae40598082070c2628491061237bc04d8053857a014c06b80df250e385c3408e188083010402c816d0b5a05ec0bf809b04b207420b6c8c906de2552020c4c502da02f411785a909b616cc9fe82c30082036c0e840bd81d208ac05e416d898a12d4263800306a201440b6800d00ce00940cacc73075e0a2a0b6c5ad031205fc094816d090a121c26280e1008206541a487fd038e08c42818334838716b40e1419b8336007a04ac09501b9018e1bc8062802b214400a4105820a0052060c0c10029079e33e82ae809b013400a40598cfa01620f2ceb9002903f607e80148233046400a41df8cfa22620a6c22d0029035606a80148013053400441dd83be00220ecc3790445075e194800883ab4c6c00441d1891e00220e5c1f3001101d603a8014819b033400a41c787220022053c0a7001107161bc8882838719f41cd41b7a12a00220d8c75b001106b616e8014835719ac00441a786f243a20d0c25b0029067e1bc859c833319f41cc41978cfa0e4a0cace890011064e33e836883230d5c004416f82de00220c6c015053200220c5c67d0705062633e8208830f29a40044007800e00220c2ca77001105260a4801483074acc00a417f8cfa0d8a0bdc67d06b105d6849801482e72af40044171956a00520b6c67d06fd054e33e815282c30584004407f8cfa01fa065c0cb002905ae21e800882cb0de4a37415f802a1cfc004415b96d600220acc9750011055e87d800882ab5034004414fa2ae00220a3d1b500110516a3e800882834ee4004413fa4ea002209ed1f3001104ee8f28008826b0e9c0044133a2ce0022098d1cb001104be1bc8d9c825322d400441278e5a0022091c72b0011046e39480088227193c00a410b8d260052080c691002903e6347801481ef19d400a40f582e60022076c671002903ae2fb801481cf1a6c00a40e58c060052071c695002903860b6800881b70b9c00440d985be0022067c2e50011031600b800f1745030e08480f8817b003422740b78c820792030d321056a21a41a681730ede0182034c069117502c6246849108d236cc42c81d6815318fc7ea40a3865a0dc204fc23900290246a768145255d022e26d838f0a65018e00483ab0b3901861ca91e2809f18bc34686872019010e1ec8008804f009c07d404182020022013c25d043d007e00f800911ae010c0e08027026204cc0758507032a421440c401f8086009c098801f00860de49e783790082009c285850702ce010c82f89d6808701040138131008625b470e8818808300b40278f4702ce01840d0804f005a009c286850b0a0e14040de804110ae15448b14061809e009c286819704fe1d42027c02d02fa25b40e1804e805b009c03081670a0e02a42ab86350a0e00b2030c04302ce25b4030806303ea075400c406384f2018601380430262) (ReplayFast.packedGroup 6 0x6637281c9008e1c22008c1c9008e3d52002c003000900360c880090272003c0d980910086075a002c005001204e400782b9002206cc0b3800d0121004601d8144801b0044006400580020024017851f134a15b44019183003223a4002802111aa2e940188a39029204747d9808e80630004002801911d200845d28009005e147c4d2856d10121f4c0b08b0315f50086000802f11d2001401080c100610086000802f11d200140108031897a319a010c0090272003c03a8020805f00644748005001204e40078b9f191601d4060802180da06cc489401991d200640108009001e2d2c15883bb01de148c573802783920492010c0010032002408f88e90a3e26942b684c3100620248c187d31f661d240e4812515290066000800911d2001409c800f191610fc4d2856d10121f4c3a48b50800b23a400080190012008401380a5171600ec0024027897a008600086f5001e081c01d816a803300ec0984017881203ea009c00902722bbc926829121c2443c08c8a8c801b00340098cf3213a1b02008c001013a02d401e8011012d004e000800d0032173c3604011807a003400c40098002005c004801100250076372870905fe1afc366951502ea4b32004c009003a00840ea83ab0049008600e8001002e002427489a50006208409b8da30ada20243e98021005e319a00ec001003a005c00184bd13dd007600e8017097a00044c580271336000400b89ed2a9e20243e980c904f604c44d640278002005c2ae800902c2060c7d7899a803b000400b855d00120afc010802709ce01d40b080a5003a21ac62d402780020afc0f78017001227b4aa7834310121f4c1f583ab039626b413d899a804312f400b401d80120eac0b04017801e0044127800311d22812008d4c900130044004801d11d2005a00ec001001e000c09b8206801300040088017003a000c09b802103760ae425e8c670012147408389a50ada1ffc40480d10fa6009c582813d171500be5c58035166d009e0008003126d0086008801d002e12f40008b89026e008459a401d826e000400e851d004e00c426587d50a5a54bc902803702560d4c0a1810f005e0b6ca114037a35a1aac00b818500c6208c0cf4031806200ec00b40318006009c1d98109006204ac1a981b1029e0b8c9a440318002000c00e851d002e26942b688090fa6009c82380012ace12f419c8a32804f007428e8017004e00c42ae83ab120900c60008027003a00c490284bd14dd00c6000851d002e26941ae856c804f000400e851d002e009c01889a50ada20243e98003026228e401a8a2a806303848909205097a0022013c01d002e404caa7401d800212f45364017801e005c09b8006802f005c25e8001026e0aca00bc001002e147400e89a50ada1ffc06884bd04024c5498f81310559007600080f30a3a041c89082c905422bcc0704017800212f415d4015800215742ad8274802712f41374011801e06cc037400f814200040d08011001e004c532400f800249ac008800f18a6004e25c8314801f000400980110ad6012c00782c080270004935916f034200442b5897f0fbe2792007d52d1659002e3249015075a04c2003c00703a500260008c6701e629ba003c0010546012c0bb4001800203a4005809b019a001c136822901aa3d1c006833d0002026c00380e9019a002c1368229044203547a3800d001611c47498ee51d4e00c477140078002026c07480d5001208a4003832d0372000406a8f47001a02cc05540078002026c06a8009000e031406680130006130c25781d901c2057c0ca4009800e000404d8013019a03a400580fb015a009c01f82170202078c6e2811109860a5c00695011341001e000809b00260334074800b0006003c00380d5001202b401380fb042e00fc08081e31b8a130c14b8b4a801f000404d80cd001609b4004c00101d201ec114823301aa376c07f800d1e8d001e00083ad028e00340ad4001803a03340058007015200740058083003a03340058001000e073493b8019114a00dc10d832d06e226cc45b848509a201040e786ef01da1772000c01d019a002c00381cd000611c400b81bf001e06f40e085a903da09547478907031e121419280c3011207bc04a94eb037200547dd849f0001001e00381bd0031001e15c8007003a0334009800b001203ec13683ad01c2057c26184af0515002615c801d0026002415481e08083155c39281708013002415c82a909660a6a004c2b90552007400981e109860102003c01d019a004c0058003000e0ae4166827d0966130c142804101f5001e001801d0026033400581cd00d6001c004827d12de28140228c73095e01dc027848b26de154c5ca80f10366066c0d18577076607640d7813b066e2e7a027c01d019a002c0098003001225bc02281cd1fc2000c059801d019a002c0098009000e25bc0228c73095e01dc0e6806b24ee013c4d981030026000c4b788b704fa28140c0805f03b606cc63f81a30a320ecc1708619173d013e00e801300060024003896f008a31cc257827d019a002c0e6805d065a0d3c03c84fb09fe072402d90d1036605f40ee924d075206d40324045803a033400581cd0152010600e80cd08ca122c05981e502e2002c03b831300ae026445b810305d1002600e84c301fa130c2598007003a033400581cd000627dc0048003050a)) (q (ReplayFast.packedGroup 5 0x4c00886ab0b16000400380090a3e004c9c487ff01a2001400a83b316b202e40058200802b00040038015097a029200ac00102ae001c004851f00264e2440191830fca04e4007800d036600443558005104a03c4ab481b701b2002c156882f20f60b140c682b28027001c25e8001000a000c13a400d8002004c00680cb000e001400a8275096e009a00ac0150012001c28f80110d56162a00ac1610019004e0008005001e0bac0008009000e147c002800d019600542b68803230620bc00984bd0559004e03a800d80020034269800700120044355882501e2000c06e90311006460c3f2812108120014007808d01a612f41598013206a021c15680fb270a0cb40428ac1004611b401540138002002400886ab000a0acc1a382c4801b0004002800f01a600040b38009000e147c00886ab000a002c15082b3014a1b5c36286d5002a09d42b688030fca460c81a8347055a0b140d6859908d624742c58126801712f4003c001000a003c005800701a5002e0008005001e12e4151400780020014007800b000e0a8c001827d001a4e6c024932102310036000800f000a0784154800b000e05dc151800304fa192405780110d560024425884d0fca1e9c81a801b026a0764684400b8002001400782a3097207240058105058e002409c81250b9a0072005c001000a003c151800b09720134069400b80020044355800f000a05dc004800b003640d441b91130546005c13e8013050e001c0b3939b001a51ea005c001000a003c00b827d00260a1c265800702ce0a8c00881f10015005e002800f00260a1c36a801080270004002800f02ee0a8c0048139000609f4009801b05da005c16581b50059005e370888b0812148404380fa8027003c09881d9004900460028009001e000c010827d005e0a1c00b82cb00e2006400883db249a04c403a801f02ee004c3598db51b5e0df40b28d8e8023000400c8009004200140078017059601c40178287054604e40d9800700222bbc6b24019801e0084002801b0012005c1658071005e0a1c001827d00323f9c0bb401980320084002800f002e0b2c15b80e9001201c409c8aef1b3d005e002800f00420b1c00b8149000d005e0008005001e008401782870546000c13e818302ee1acc25c8087002e04d40ec9018802f0004002800f00420a8c001827d005e0a1c25c80090272006c1768fe70dc2222c0358016805f045c0008005001e459404682188043130c00080090a3e001400180150ada1ffc068800f01a612f408c80f70aa2008415680812552080498f82ba8043000400c8005097a0acc00182750012147c00a856d10061f9483d80c70149) (q (ReplayFast.packedGroup 2 0xc26284b5000e0a8c160827522de019c18d926b016e09bc0d482b301c2046c15d813f0ad20ab419f8039014a00cc48e92af08da02d2003c0050002000c26384bf11d2318c01480058012004435580070a3e004c2c58005001204e4007800d03660512002c001001a001400a800b0575005600380090a3e) (ReplayFast.packedGroup 0 0xa000425f84c70326)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33671 : (runProg 6 (evenMask 217) (s33671,get4 s33671 0) p33671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h64 h78 h87 h90 h94 h110 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R (R Z7768 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z999,Z5047,Z999,Z999⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5763,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2666,Z6961,Z2666,Z2666⟩⟩,⟨⟨Z181,Z4228,Z181,Z181⟩,⟨(R u22 Z1119 22),Z5307,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z1975,Z5857,Z1975,Z1975⟩,⟨(R u40 Z2843 40),(R (R Z7271 u64 64) u128 128),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u90 Z488 90),Z4558,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1353 90),(R Z5534 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2230 107),Z6542,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3076,Z7399,Z3076,Z3076⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4932,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1472,Z5678,Z1472,Z1472⟩,⟨(R u113 Z2508 113),Z6806,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3432,(R (R Z7577 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R (R Z7831 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1021,(R Z5227 u87 87),Z1021,Z1021⟩,⟨Z1778,Z5784,Z1778,Z1778⟩,⟨(R u49 Z2682 49),(R Z6992 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4296,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1173,Z5357,Z1173,Z1173⟩,⟨(R (R Z2047 u104 104) u111 111),Z6042,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨(R u49 Z2902 49),(R Z7308 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z525 43),Z4594,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1392,(R Z5552 u87 87),Z1392,Z1392⟩,⟨(R u43 Z2250 43),(R (R Z6626 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3139 109),Z7426,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z774 u111 111),(R Z4974 u87 87),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1515 u94 94),Z5702,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2525 49),Z6834,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3503,Z7613,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,Z5261,Z1042,Z1042⟩,⟨Z1847,Z5807,Z1847,Z1847⟩,⟨(R u22 Z2749 22),(R (R Z7036 u64 64) u128 128),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z317,Z4478,Z317,Z317⟩,⟨Z1219,Z5382,Z1219,Z1219⟩,⟨(R u40 Z2066 40),(R Z6234 u16 16),(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨Z2978,(R Z7330 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R Z588 u16 16),Z4623,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,(R Z5572 u87 87),Z1430,Z1430⟩,⟨(R u45 Z2301 45),Z6719,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R Z7467 u64 64) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5006,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1583,Z5722,Z1583,Z1583⟩,⟨Z2575,(R (R Z6877 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3589,(R Z7657 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4101,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1102 22),Z5282,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u45 Z1892 45),Z5829,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2784 u86 86),(R (R Z7117 u64 64) u128 128),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4522,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u90 Z1283 90),Z5403,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2201,Z6382,Z2201,Z2201⟩,⟨(R u43 Z3009 43),(R (R Z7362 u16 16) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z631 45),Z4676,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1449,Z5660,Z1449,Z1449⟩,⟨(R u45 Z2335 45),(R Z6769 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3325,Z7526,Z3325,Z3325⟩⟩,⟨⟨Z972,Z5026,Z972,Z972⟩,⟨(R Z1646 u16 16),Z5741,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2645,(R Z6924 u16 16),Z2645,Z2645⟩,⟨Z3644,(R Z7701 u94 94),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R (R (R Z7781 u64 64) u94 94) u128 128),(R u65 Z19 65)⟩,⟨Z1003,Z5052,Z1003,Z1003⟩,⟨Z1731,Z5768,Z1731,Z1731⟩,⟨Z2670,Z6968,Z2670,Z2670⟩⟩,⟨⟨(R Z188 u72 72),Z4235,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1152,(R Z5329 u87 87),Z1152,Z1152⟩,⟨(R (R Z1990 u104 104) u110 110),Z5864,(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨(R u40 Z2852 40),(R Z7293 u16 16),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4566,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5538 u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2238 107),(R (R Z6565 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3099 u128 128),Z7406,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z724,Z4942,Z724,Z724⟩,⟨Z1488,Z5683,Z1488,Z1488⟩,⟨(R u113 Z2512 113),Z6811,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3439,(R (R Z7587 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R (R Z7851 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1027,(R Z5232 u87 87),Z1027,Z1027⟩,⟨Z1782,Z5792,Z1782,Z1782⟩,⟨(R u113 Z2712 113),(R Z7004 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4378 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 (R u8 Z1204 8) 22),Z5361,(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨(R u40 (R u8 Z2053 8) 40),Z6062,(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨Z2942,(R Z7315 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z547 107),Z4601,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1408,(R Z5556 u87 87),Z1408,Z1408⟩,⟨(R u107 Z2270 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R (R Z7433 u64 64) u128 128),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u78 Z807 78),Z4992,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u22 Z1521 22),Z5709,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u49 Z2530 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3536,Z7628,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1056,Z5265,Z1056,Z1056⟩,⟨(R u40 Z1856 40),Z5812,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R u22 Z2754 22),(R Z7056 u16 16),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4492,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5386,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6262 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2984,(R Z7336 u16 16),Z2984,Z2984⟩⟩,⟨⟨Z599,Z4630,Z599,Z599⟩,⟨(R Z1434 u26 26),(R Z5578 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2312 45),Z6727,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u127 Z3250 127),Z7483,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z923 90),Z5010,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1599,Z5727,Z1599,Z1599⟩,⟨(R u49 Z2588 49),(R Z6885 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3613,(R (R Z7666 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,Z4106,Z139,Z139⟩,⟨(R u22 Z1106 22),Z5287,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u109 Z1925 109),Z5838,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2797,(R (R (R Z7144 u64 64) u94 94) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z414 1),Z4533,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1290 90),Z5412,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2205,(R Z6458 u94 94),Z2205,Z2205⟩,⟨(R u107 Z3035 107),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4694,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1453 90),Z5665,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6775 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3339,(R (R Z7551 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R Z985 u87 87),Z5031,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5747,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2650,Z6932,Z2650,Z2650⟩,⟨Z3707,(R (R Z7711 u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R Z7791 u94 94),(R u65 Z23 65)⟩,⟨Z1007,Z5199,Z1007,Z1007⟩,⟨Z1755,Z5772,Z1755,Z1755⟩,⟨Z2674,(R Z6973 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R Z192 u72 72),Z4248,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1158,(R Z5335 u87 87),Z1158,Z1158⟩,⟨(R (R Z1995 u104 104) u110 110),Z5974,(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,⟨Z2870,(R Z7297 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u90 Z501 90),Z4571,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1362,(R Z5543 u87 87),Z1362,Z1362⟩,⟨Z2242,(R Z6582 u94 94),Z2242,Z2242⟩,⟨(R Z3103 u128 128),Z7413,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4949,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1504,Z5690,Z1504,Z1504⟩,⟨(R u113 Z2517 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3464,(R (R Z7596 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1031,Z5249,Z1031,Z1031⟩,⟨(R u107 Z1818 107),Z5797,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2719 113),Z7012,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4396 u87 87),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u8 Z1209 8),Z5369,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u40 Z2057 40),Z6086,(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨Z2957,(R Z7320 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u107 Z556 107),Z4606,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1412,(R Z5561 u87 87),Z1412,Z1412⟩,⟨(R u107 Z2274 107),Z6694,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3176,(R Z7444 u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u78 Z819 78),Z4997,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5713,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u113 Z2551 113),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3559,(R Z7643 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1093 u86 86),Z5270,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1883,Z5819,Z1883,Z1883⟩,⟨Z2768,(R Z7065 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4500,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5392,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6282 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2989,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z609,Z4644,Z609,Z609⟩,⟨(R u90 Z1441 90),(R Z5584 u87 87),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2325 109),Z6743,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),Z7493,(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩,⟨⟨Z941,Z5016,Z941,Z941⟩,⟨(R u127 Z1605 127),Z5732,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2604 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3618,Z7678,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4206,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u22 Z1110 22),Z5293,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1943,Z5843,Z1943,Z1943⟩,⟨(R u127 Z2818 127),(R Z7184 u16 16),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z459,Z4538,Z459,Z459⟩,⟨(R u90 Z1336 90),(R Z5523 u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2214 43),Z6482,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u109 Z659 109),Z4704,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1457,Z5669,Z1457,Z1457⟩,⟨(R (R (R Z2483 u104 104) u110 110) u111 111),Z6788,(R (R (R Z2483 u104 104) u110 110) u111 111),(R (R (R Z2483 u104 104) u110 110) u111 111)⟩,⟨Z3359,Z7568,Z3359,Z3359⟩⟩,⟨⟨Z990,Z5037,Z990,Z990⟩,⟨Z1659,Z5754,Z1659,Z1659⟩,⟨Z2654,Z6936,Z2654,Z2654⟩,⟨Z3715,(R Z7736 u94 94),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3797,(R (R (R Z7796 u64 64) u94 94) u128 128),(R u65 Z27 65)⟩,⟨Z1017,(R Z5223 u87 87),Z1017,Z1017⟩,⟨Z1771,Z5779,Z1771,Z1771⟩,⟨Z2678,Z6979,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z221 65),Z4272,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1163,Z5353,Z1163,Z1163⟩,⟨Z2038,Z6010,Z2038,Z2038⟩,⟨(R Z2889 u104 104),(R Z7302 u16 16),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u90 Z505 90),Z4580,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1384,(R Z5547 u87 87),Z1384,Z1384⟩,⟨(R u43 Z2246 43),(R (R (R Z6597 u64 64) u94 94) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3115 45),(R (R Z7422 u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z756,(R Z4970 u87 87),Z756,Z756⟩,⟨Z1509,Z5696,Z1509,Z1509⟩,⟨(R u113 Z2521 113),Z6824,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(R Z7603 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1037,Z5256,Z1037,Z1037⟩,⟨(R u107 Z1830 107),Z5802,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2731,(R (R Z7030 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z308 8),Z4470,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5375,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u40 (R u8 Z2062 8) 40),Z6154,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨(R Z2971 u26 26),(R Z7324 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z565,Z4614,Z565,Z565⟩,⟨Z1420,(R Z5567 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2278 107),Z6713,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3182 u64 64),(R Z7456 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5002,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1575,Z5718,Z1575,Z1575⟩,⟨(R u113 Z2555 113),Z6865,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3575,(R Z7652 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1098 22),Z5278,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1887,Z5824,Z1887,Z1887⟩,⟨Z2777,Z7097,Z2777,Z2777⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4514,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R Z1276 u26 26),Z5398,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2177,Z6334,Z2177,Z2177⟩,⟨Z2993,(R (R Z7353 u16 16) u94 94),Z2993,Z2993⟩⟩,⟨⟨Z615,Z4664,Z615,Z615⟩,⟨Z1445,Z5656,Z1445,Z1445⟩,⟨(R u45 Z2330 45),(R Z6764 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,Z7507,Z3317,Z3317⟩⟩,⟨⟨Z960,Z5022,Z960,Z960⟩,⟨(R u127 Z1614 127),Z5736,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2616 113),(R Z6917 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3633,Z7683,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z165,Z4216,Z165,Z165⟩,⟨(R u22 Z1114 22),Z5299,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u40 Z1955 40),Z5850,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R u127 Z2830 127),(R (R Z7226 u64 64) u128 128),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4546,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1343 90),(R Z5528 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2225 43),Z6514,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3067,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z699 78),Z4926,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1466,Z5674,Z1466,Z1466⟩,⟨(R u49 Z2496 49),(R Z6797 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3413,Z7573,Z3413,Z3413⟩⟩,⟨⟨Z994,Z5042,Z994,Z994⟩,⟨(R (R Z1674 u94 94) u128 128),Z5758,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨Z2662,(R (R Z6945 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3735,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R Z7771 u94 94),(R u1 Z5 1)⟩,⟨Z1000,Z5048,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5764,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2667,(R Z6962 u94 94),Z2667,Z2667⟩⟩,⟨⟨Z182,Z4232,Z182,Z182⟩,⟨Z1149,Z5308,Z1149,Z1149⟩,⟨Z1976,Z5858,Z1976,Z1976⟩,⟨(R u40 Z2846 40),(R (R Z7277 u64 64) u128 128),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4560,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5535 u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2232 107),Z6550,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3077 u64 64),Z7400,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z4933,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1473,Z5680,Z1473,Z1473⟩,⟨(R u113 Z2509 113),Z6807,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3433,(R Z7579 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,Z7843,(R u65 Z34 65)⟩,⟨Z1022,(R Z5228 u87 87),Z1022,Z1022⟩,⟨Z1779,Z5789,Z1779,Z1779⟩,⟨(R u49 Z2688 49),Z6997,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4300,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,Z5358,Z1201,Z1201⟩,⟨(R Z2048 u111 111),Z6046,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u113 Z2924 113),(R Z7309 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4596,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R Z5553 u87 87),Z1397,Z1397⟩,⟨(R u43 Z2251 43),Z6634,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3141 109),Z7427,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4975 u87 87),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1516 u94 94),Z5703,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2526 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,(R (R Z7617 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1044 22),Z5262,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u40 Z1849 40),Z5808,(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R u22 Z2750 22),Z7043,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z320,Z4480,Z320,Z320⟩,⟨(R u8 Z1220 8),Z5383,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u40 (R u8 Z2067 8) 40),(R Z6246 u16 16),(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨(R u90 Z2979 90),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z589,Z4624,Z589,Z589⟩,⟨Z1431,(R Z5573 u87 87),Z1431,Z1431⟩,⟨(R u45 Z2306 45),Z6720,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),Z7469,(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5007,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1584,Z5723,Z1584,Z1584⟩,⟨(R u49 Z2576 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,(R Z7658 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4102,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1103 22),Z5283,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u45 Z1898 45),Z5830,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2785 u86 86),Z7130,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z4524,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u90 Z1284 90),Z5404,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2202 u110 110),Z6386,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u107 Z3028 107),(R (R Z7363 u16 16) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z633 45),Z4682,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u90 Z1450 90),Z5661,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2337 45),(R (R Z6770 u16 16) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3326,Z7527,Z3326,Z3326⟩⟩,⟨⟨Z982,Z5027,Z982,Z982⟩,⟨(R Z1647 u64 64),Z5743,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2646,(R Z6927 u16 16),Z2646,Z2646⟩,⟨Z3649,(R (R (R Z7704 u64 64) u94 94) u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R Z7787 u94 94),(R u65 Z20 65)⟩,⟨Z1004,Z5054,Z1004,Z1004⟩,⟨Z1742,Z5769,Z1742,Z1742⟩,⟨Z2671,(R (R Z6970 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z189 u72 72),Z4236,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1154,(R Z5330 u87 87),Z1154,Z1154⟩,⟨(R (R Z1991 u104 104) u110 110),Z5866,(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,⟨(R u40 Z2856 40),(R Z7294 u16 16),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u78 Z498 78),Z4568,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5539 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2239 107),(R (R Z6566 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3100 u128 128),Z7407,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4944,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1489,Z5685,Z1489,Z1489⟩,⟨(R u113 Z2513 113),Z6813,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,(R Z7588 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1028,(R Z5233 u87 87),Z1028,Z1028⟩,⟨Z1784,Z5793,Z1784,Z1784⟩,⟨(R u113 Z2713 113),(R Z7005 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z244,(R Z4380 u87 87),Z244,Z244⟩,⟨(R u22 Z1205 22),Z5363,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u40 Z2054 40),(R Z6066 u94 94),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2946,(R Z7316 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z548 107),Z4602,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1409,(R Z5557 u87 87),Z1409,Z1409⟩,⟨(R u107 Z2271 107),Z6674,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3150 109),(R Z7435 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z813,Z4993,Z813,Z813⟩,⟨Z1523,Z5710,Z1523,Z1523⟩,⟨(R u49 Z2532 49),(R Z6848 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3540,(R (R Z7629 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1089 u86 86) u87 87),Z5266,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1867,Z5814,Z1867,Z1867⟩,⟨Z2755,(R Z7058 u16 16),Z2755,Z2755⟩⟩,⟨⟨(R Z348 u72 72),Z4494,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5387,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6266 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2985 90),(R Z7338 u16 16),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z602,Z4632,Z602,Z602⟩,⟨(R Z1435 u26 26),(R Z5579 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 Z2322 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 Z3252 127),(R (R Z7485 u64 64) u128 128),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z924 90),Z5012,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1601,Z5728,Z1601,Z1601⟩,⟨(R u49 Z2591 49),Z6888,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3614,Z7668,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,⟨(R u22 Z1107 22),Z5288,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u109 Z1930 109),Z5839,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2810,(R (R Z7157 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z434 65),Z4534,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1293,Z5413,Z1293,Z1293⟩,⟨(R Z2206 u110 110),Z6466,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7373 u16 16),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4696,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1454 90),Z5666,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨Z2435,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2435,Z2435⟩,⟨Z3351,(R (R Z7560 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z986,Z5032,Z986,Z986⟩,⟨(R (R Z1651 u16 16) u64 64),Z5748,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2651,Z6933,Z2651,Z2651⟩,⟨Z3708,(R (R Z7729 u64 64) u128 128),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R Z7792 u94 94),(R u65 Z24 65)⟩,⟨Z1008,Z5203,Z1008,Z1008⟩,⟨Z1756,Z5774,Z1756,Z1756⟩,⟨Z2675,Z6974,Z2675,Z2675⟩⟩,⟨⟨(R Z193 u72 72),(R Z4258 u87 87),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1159,(R Z5336 u87 87),Z1159,Z1159⟩,⟨(R u40 Z2006 40),Z5986,(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨Z2873,(R (R Z7298 u16 16) u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4572,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1365,(R Z5544 u87 87),Z1365,Z1365⟩,⟨(R u43 Z2243 43),(R Z6586 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3104 u128 128),(R Z7414 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z750,(R Z4967 u87 87),Z750,Z750⟩,⟨Z1505,Z5691,Z1505,Z1505⟩,⟨(R u113 Z2518 113),(R Z6820 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3465,(R Z7597 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z5250,Z1032,Z1032⟩,⟨(R u107 Z1819 107),Z5798,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2720 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4402 u87 87),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1210,Z5371,Z1210,Z1210⟩,⟨(R u40 (R u8 Z2058 8) 40),Z6094,(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨Z2958,(R Z7321 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z557 107),Z4608,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1413,(R Z5562 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2275 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3179 u64 64),Z7448,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z828 u72 72),Z4998,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1572,Z5714,Z1572,Z1572⟩,⟨(R u113 Z2552 113),Z6860,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3560,Z7647,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1094 u87 87),Z5272,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1884 u104 104),Z5820,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2771,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z354 8),Z4504,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1254,Z5393,Z1254,Z1254⟩,⟨Z2155,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2155,Z2155⟩,⟨(R u90 Z2990 90),(R Z7348 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z612,Z4650,Z612,Z612⟩,⟨(R u90 Z1442 90),Z5653,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2326 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R Z7500 u64 64) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩,⟨⟨Z954,Z5017,Z954,Z954⟩,⟨(R u127 Z1608 127),Z5733,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2605 113),Z6904,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3619,Z7679,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4208,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u22 Z1111 22),Z5295,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u40 Z1944 40),Z5845,(R u40 Z1944 40),(R u40 Z1944 40)⟩,⟨Z2819,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z463,Z4540,Z463,Z463⟩,⟨(R u90 Z1337 90),(R Z5524 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2217 43),(R (R Z6490 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3045 107),(R Z7388 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4716,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1458,Z5670,Z1458,Z1458⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),Z6789,(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩,⟨Z3395,(R Z7569 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z991,Z5038,Z991,Z991⟩,⟨Z1668,Z5755,Z1668,Z1668⟩,⟨Z2659,(R Z6937 u94 94),Z2659,Z2659⟩,⟨Z3716,(R Z7737 u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R (R Z7814 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1018,(R Z5224 u87 87),Z1018,Z1018⟩,⟨Z1772,Z5780,Z1772,Z1772⟩,⟨Z2679,(R (R Z6981 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z225 65),Z4280,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1164,Z5354,Z1164,Z1164⟩,⟨(R (R Z2043 u104 104) u111 111),Z6014,(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z7303 u16 16),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z512,Z4582,Z512,Z512⟩,⟨Z1385,(R Z5548 u87 87),Z1385,Z1385⟩,⟨(R u43 Z2247 43),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3124 45),Z7423,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z758,(R Z4971 u87 87),Z758,Z758⟩,⟨Z1510,Z5698,Z1510,Z1510⟩,⟨Z2522,Z6825,Z2522,Z2522⟩,⟨Z3496,(R (R (R Z7604 u64 64) u94 94) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,Z5258,Z1038,Z1038⟩,⟨Z1837,Z5803,Z1837,Z1837⟩,⟨Z2734,Z7031,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z309 8),Z4472,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u22 Z1216 22),Z5377,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u40 Z2063 40),(R Z6198 u94 94),(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨(R Z2972 u26 26),(R Z7325 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z579,Z4616,Z579,Z579⟩,⟨Z1421,(R Z5568 u87 87),Z1421,Z1421⟩,⟨Z2294,Z6714,Z2294,Z2294⟩,⟨(R Z3184 u64 64),(R Z7457 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5003,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1577,Z5719,Z1577,Z1577⟩,⟨(R u113 Z2556 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3578,(R Z7653 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4086,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1099 22),Z5279,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1888 u104 104),Z5825,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2781,(R Z7098 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4516,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R Z1278 u26 26),Z5399,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2178,(R (R Z6346 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2999,(R Z7357 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z616,Z4666,Z616,Z616⟩,⟨Z1446,Z5657,Z1446,Z1446⟩,⟨(R u45 Z2331 45),(R Z6766 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,Z7512,Z3319,Z3319⟩⟩,⟨⟨Z962,Z5023,Z962,Z962⟩,⟨(R u127 Z1617 127),Z5738,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2617 113),(R Z6919 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3637,(R (R Z7684 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z175,Z4218,Z175,Z175⟩,⟨(R u22 Z1115 22),Z5303,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u40 Z1956 40),Z5853,(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨(R Z2836 u87 87),(R (R Z7237 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4548,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1347 90),(R Z5530 u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2226 107),Z6518,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3073 u64 64),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4928,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1467,Z5675,Z1467,Z1467⟩,⟨(R u49 Z2505 49),Z6802,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3417,Z7574,Z3417,Z3417⟩⟩,⟨⟨Z996,Z5043,Z996,Z996⟩,⟨(R (R Z1675 u94 94) u128 128),Z5759,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2663,(R (R Z6958 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3741,(R (R Z7747 u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R Z7772 u94 94),(R u1 Z9 1)⟩,⟨Z1001,Z5049,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5765,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2668,Z6966,Z2668,Z2668⟩⟩,⟨⟨Z183,Z4233,Z183,Z183⟩,⟨Z1150,Z5310,Z1150,Z1150⟩,⟨Z1979,Z5860,Z1979,Z1979⟩,⟨Z2847,(R (R Z7286 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z492 78),Z4562,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5536 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2233 107),Z6554,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3078 u64 64),Z7401,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4938 u87 87),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1477,Z5681,Z1477,Z1477⟩,⟨(R u113 Z2510 113),Z6808,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3434,Z7583,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R (R Z7845 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1025,(R Z5230 u87 87),Z1025,Z1025⟩,⟨Z1780,Z5790,Z1780,Z1780⟩,⟨(R u49 Z2694 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4304,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1202 22),Z5359,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u40 Z2050 40),Z6054,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2928 113),(R Z7310 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4598,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1399,(R Z5554 u87 87),Z1399,Z1399⟩,⟨(R u43 Z2252 43),Z6638,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7429,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4977 u87 87),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R Z1517 u94 94),Z5705,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2527 49),(R Z6839 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3528,Z7623,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1045 22),Z5263,(R u22 Z1045 22),(R u22 Z1045 22)⟩,⟨(R u40 Z1850 40),Z5809,(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨Z2751,(R Z7054 u16 16),Z2751,Z2751⟩⟩,⟨⟨Z341,Z4488,Z341,Z341⟩,⟨(R u8 Z1221 8),Z5384,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u40 (R u8 Z2068 8) 40),(R Z6254 u16 16),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,⟨(R u90 Z2982 90),(R Z7333 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z590 u16 16),Z4626,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1432,(R Z5575 u87 87),Z1432,Z1432⟩,⟨(R u45 Z2308 45),Z6721,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7479,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z883,Z5008,Z883,Z883⟩,⟨Z1586,Z5725,Z1586,Z1586⟩,⟨(R u49 Z2578 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3596,(R (R (R Z7659 u64 64) u94 94) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4103,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1104 22),Z5285,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u109 Z1918 109),Z5833,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2786 u86 86),Z7132,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4526,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u90 Z1286 90),Z5408,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2203 u110 110),(R (R Z6446 u64 64) u128 128),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R (R Z7365 u16 16) u94 94),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u45 Z634 45),Z4684,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1451 90),Z5663,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6772 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3327,(R Z7531 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R Z983 u87 87),Z5029,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5744,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2647,(R Z6928 u16 16),Z2647,Z2647⟩,⟨Z3651,Z7707,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R Z7788 u94 94),(R u65 Z21 65)⟩,⟨Z1005,Z5196,Z1005,Z1005⟩,⟨Z1749,Z5770,Z1749,Z1749⟩,⟨Z2672,Z6971,Z2672,Z2672⟩⟩,⟨⟨(R Z190 u72 72),Z4240,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1155,(R Z5331 u87 87),Z1155,Z1155⟩,⟨(R (R Z1993 u104 104) u110 110),Z5869,(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,⟨(R u40 Z2859 40),(R Z7295 u16 16),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u90 Z499 90),Z4569,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1360,(R Z5540 u87 87),Z1360,Z1360⟩,⟨(R u107 Z2240 107),(R (R Z6567 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3101 u128 128),Z7411,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4946,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1490,Z5688,Z1490,Z1490⟩,⟨(R u113 Z2515 113),Z6815,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3462,Z7592,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1029,Z5247,Z1029,Z1029⟩,⟨Z1807,Z5794,Z1807,Z1807⟩,⟨(R u113 Z2714 113),(R Z7006 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,(R Z4382 u87 87),Z247,Z247⟩,⟨Z1206,Z5364,Z1206,Z1206⟩,⟨(R u40 Z2055 40),Z6074,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2947,(R Z7317 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u107 Z551 107),Z4603,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1410,(R Z5559 u87 87),Z1410,Z1410⟩,⟨(R u107 Z2272 107),Z6682,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3151 109),Z7436,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z815 78),Z4994,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u22 Z1528 22),Z5711,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u113 Z2549 113),(R Z6851 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3553,(R (R Z7632 u64 64) u128 128),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1090 u86 86) u87 87),Z5268,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1873,Z5817,Z1873,Z1873⟩,⟨Z2762,(R Z7060 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4496,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5388,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6274 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2987 90),(R Z7339 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z603,Z4636,Z603,Z603⟩,⟨(R Z1437 u26 26),(R Z5581 u87 87),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2323 109),Z6738,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u127 Z3255 127),Z7489,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z932 u86 86),Z5013,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u127 Z1602 127),Z5729,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2602 113),Z6889,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3615,Z7669,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4112,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u22 Z1108 22),Z5289,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 Z1931 109),Z5840,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u127 Z2815 127),(R (R Z7166 u64 64) u128 128),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4535,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1306,(R Z5521 u87 87),Z1306,Z1306⟩,⟨(R u43 Z2211 43),Z6474,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3041 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4700,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 Z1455 90),Z5667,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6784 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3352,(R (R Z7563 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R Z988 u87 87),Z5033,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1656,Z5750,Z1656,Z1656⟩,⟨Z2652,Z6934,Z2652,Z2652⟩,⟨Z3710,(R Z7733 u94 94),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R (R (R Z7793 u64 64) u94 94) u128 128),(R u65 Z25 65)⟩,⟨Z1009,Z5204,Z1009,Z1009⟩,⟨Z1768,Z5775,Z1768,Z1768⟩,⟨Z2676,Z6977,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z195 1),Z4266,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1160,(R Z5338 u87 87),Z1160,Z1160⟩,⟨Z2022,Z5990,Z2022,Z2022⟩,⟨Z2879,(R Z7299 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z503 78),Z4574,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1371,(R Z5545 u87 87),Z1371,Z1371⟩,⟨(R u43 Z2244 43),(R Z6590 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3105,Z7418,Z3105,Z3105⟩⟩,⟨⟨Z752,(R Z4968 u87 87),Z752,Z752⟩,⟨Z1506,Z5693,Z1506,Z1506⟩,⟨(R u113 Z2519 113),Z6821,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3467,(R Z7600 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1033,Z5253,Z1033,Z1033⟩,⟨(R u107 Z1827 107),Z5799,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2725 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4404 u87 87),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u8 Z1211 8),Z5373,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u40 (R u8 Z2059 8) 40),(R (R Z6098 u64 64) u128 128),(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,⟨Z2960,(R Z7322 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z558 107),Z4610,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1418,(R Z5563 u87 87),Z1418,Z1418⟩,⟨(R u107 Z2276 107),Z6702,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3180 u64 64),Z7449,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4999,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1573,Z5715,Z1573,Z1573⟩,⟨(R u113 Z2553 113),Z6861,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3561,Z7648,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4056,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1096 22),Z5273,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1885 u104 104),Z5821,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2772,Z7085,Z2772,Z2772⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4506,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1267,Z5394,Z1267,Z1267⟩,⟨Z2175,Z6302,Z2175,Z2175⟩,⟨(R u90 Z2991 90),(R Z7349 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z613,Z4652,Z613,Z613⟩,⟨(R u90 Z1443 90),Z5654,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2327 109),Z6751,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),Z7502,(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨Z957,Z5018,Z957,Z957⟩,⟨Z1610,Z5734,Z1610,Z1610⟩,⟨(R u113 Z2612 113),Z6905,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3620,(R (R Z7681 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4209,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u22 Z1112 22),Z5296,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u40 Z1946 40),Z5847,(R u40 Z1946 40),(R u40 Z1946 40)⟩,⟨(R u127 Z2821 127),(R (R Z7214 u64 64) u128 128),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z474,Z4542,Z474,Z474⟩,⟨(R u90 Z1341 90),(R Z5525 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2223 43),(R Z6498 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3052,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u109 Z663 109),Z4724,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1459,Z5672,Z1459,Z1459⟩,⟨(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),Z6793,(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128)⟩,⟨Z3399,Z7570,Z3399,Z3399⟩⟩,⟨⟨Z992,Z5039,Z992,Z992⟩,⟨(R Z1672 u94 94),Z5756,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2660,Z6941,Z2660,Z2660⟩,⟨Z3719,(R Z7738 u94 94),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,Z7823,(R u65 Z29 65)⟩,⟨Z1019,(R Z5225 u87 87),Z1019,Z1019⟩,⟨Z1774,Z5781,Z1774,Z1774⟩,⟨Z2680,(R Z6983 u94 94),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z226 65),Z4288,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,Z5355,Z1167,Z1167⟩,⟨(R (R Z2044 u104 104) u111 111),Z6022,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u43 Z519 43),Z4592,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1388,(R Z5549 u87 87),Z1388,Z1388⟩,⟨(R u43 Z2248 43),(R (R (R Z6599 u64 64) u94 94) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7424,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4972 u87 87),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1513 u94 94),Z5699,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2523 49),Z6826,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,Z7608,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1039,Z5259,Z1039,Z1039⟩,⟨Z1840,Z5804,Z1840,Z1840⟩,⟨(R u22 Z2743 22),Z7032,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u8 Z310 8),Z4474,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5378,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u40 (R u8 Z2064 8) 40),Z6218,(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨Z2973,(R Z7327 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R Z586 u16 16),Z4621,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1422,(R Z5569 u87 87),Z1422,Z1422⟩,⟨(R u45 Z2297 45),Z6716,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3189,(R (R (R Z7460 u64 64) u94 94) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5004,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1578,Z5720,Z1578,Z1578⟩,⟨(R u113 Z2557 113),Z6874,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3581,(R Z7655 u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1100 22),Z5280,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z1889 u104 104),Z5826,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R Z2782 u86 86),Z7108,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u8 Z365 8),Z4518,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1279 u26 26),Z5400,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2179,(R Z6366 u94 94),Z2179,Z2179⟩,⟨(R u43 Z3002 43),(R Z7358 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z617,Z4668,Z617,Z617⟩,⟨Z1447,Z5658,Z1447,Z1447⟩,⟨(R u45 Z2332 45),(R Z6767 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3323,Z7517,Z3323,Z3323⟩⟩,⟨⟨Z970,Z5024,Z970,Z970⟩,⟨(R Z1619 u87 87),Z5739,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2626,(R Z6920 u16 16),Z2626,Z2626⟩,⟨Z3639,(R (R Z7687 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z176,Z4220,Z176,Z176⟩,⟨(R u22 Z1116 22),Z5304,(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨(R u40 Z1959 40),Z5854,(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨Z2840,(R (R Z7256 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4554,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1348 90),(R Z5532 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2228 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3074 u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z708 78),Z4929,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1468,Z5676,Z1468,Z1468⟩,⟨(R u113 Z2506 113),Z6804,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3418,Z7575,Z3418,Z3418⟩⟩,⟨⟨Z997,Z5044,Z997,Z997⟩,⟨(R (R Z1677 u94 94) u128 128),Z5761,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨Z2664,Z6959,Z2664,Z2664⟩,⟨Z3756,(R (R Z7753 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R (R (R Z7775 u64 64) u94 94) u128 128),(R u1 Z18 1)⟩,⟨Z1002,Z5051,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5766,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2669,Z6967,Z2669,Z2669⟩⟩,⟨⟨Z187,Z4234,Z187,Z187⟩,⟨Z1151,(R Z5328 u87 87),Z1151,Z1151⟩,⟨Z1988,Z5863,Z1988,Z1988⟩,⟨(R u40 Z2850 40),(R (R Z7289 u64 64) u128 128),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u78 Z496 78),Z4564,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5537 u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2234 107),Z6558,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3087,(R Z7402 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4940,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1487,Z5682,Z1487,Z1487⟩,⟨(R u113 Z2511 113),Z6810,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3437,Z7584,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R (R Z7847 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1026,(R Z5231 u87 87),Z1026,Z1026⟩,⟨Z1781,Z5791,Z1781,Z1781⟩,⟨(R u113 Z2708 113),(R Z7001 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4376 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1203 22),Z5360,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u40 Z2052 40),Z6058,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u113 Z2937 113),(R (R Z7311 u16 16) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4600,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1407,(R Z5555 u87 87),Z1407,Z1407⟩,⟨(R u107 Z2269 107),Z6646,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7430,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R u78 Z806 78),Z4991,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1518,Z5708,Z1518,Z1518⟩,⟨(R u49 Z2528 49),Z6844,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3531,(R (R Z7626 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,⟨(R u22 Z1051 22),Z5264,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1853,Z5811,Z1853,Z1853⟩,⟨(R u22 Z2752 22),(R Z7055 u16 16),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z344,Z4490,Z344,Z344⟩,⟨Z1245,Z5385,Z1245,Z1245⟩,⟨(R u40 (R u8 Z2069 8) 40),(R (R Z6258 u16 16) u94 94),(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,⟨Z2983,(R (R Z7334 u16 16) u94 94),Z2983,Z2983⟩⟩,⟨⟨(R Z591 u16 16),Z4628,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1433,(R Z5577 u87 87),Z1433,Z1433⟩,⟨(R u45 Z2311 45),Z6723,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R Z7482 u64 64) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R Z907 u26 26),Z5009,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1589,Z5726,Z1589,Z1589⟩,⟨(R u49 Z2579 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3598,Z7663,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1105 22),Z5286,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 Z1924 109),Z5835,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2787,(R (R Z7136 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z406,Z4528,Z406,Z406⟩,⟨(R u90 Z1287 90),Z5410,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2204 u110 110),Z6454,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u107 Z3033 107),(R (R Z7366 u16 16) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4688,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1452 90),Z5664,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6774 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3328,(R (R (R Z7538 u64 64) u94 94) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R Z984 u87 87),Z5030,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5745,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2648,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2648,Z2648⟩,⟨Z3682,Z7708,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R (R (R Z7790 u64 64) u94 94) u128 128),(R u65 Z22 65)⟩,⟨Z1006,Z5197,Z1006,Z1006⟩,⟨Z1754,Z5771,Z1754,Z1754⟩,⟨Z2673,Z6972,Z2673,Z2673⟩⟩,⟨⟨Z191,Z4244,Z191,Z191⟩,⟨Z1157,(R Z5332 u87 87),Z1157,Z1157⟩,⟨(R Z1994 u110 110),(R Z5966 u16 16),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2867,(R Z7296 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z500,Z4570,Z500,Z500⟩,⟨Z1361,(R Z5542 u87 87),Z1361,Z1361⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6574 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3102,Z7412,Z3102,Z3102⟩⟩,⟨⟨(R Z748 u16 16),Z4947,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1503,Z5689,Z1503,Z1503⟩,⟨(R u113 Z2516 113),Z6816,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3463,Z7593,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,Z5248,Z1030,Z1030⟩,⟨(R u107 Z1815 107),Z5796,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2718 113),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R Z4386 u87 87),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u8 Z1207 8),Z5368,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u40 (R u8 Z2056 8) 40),Z6082,(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨Z2949,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z554 107),Z4604,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1411,(R Z5560 u87 87),Z1411,Z1411⟩,⟨(R u107 Z2273 107),Z6690,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3158,Z7440,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z816 78),Z4996,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u22 Z1534 22),Z5712,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u113 Z2550 113),(R Z6854 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3555,Z7639,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5269,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1879,Z5818,Z1879,Z1879⟩,⟨Z2763,(R Z7064 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4498,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5391,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6278 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u90 Z2988 90),(R Z7340 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z608,Z4642,Z608,Z608⟩,⟨(R u90 Z1440 90),(R Z5582 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2324 109),Z6740,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(R Z7492 u94 94),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩,⟨⟨Z936,Z5014,Z936,Z936⟩,⟨Z1604,Z5730,Z1604,Z1604⟩,⟨(R u113 Z2603 113),(R Z6892 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3616,(R (R Z7672 u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4200 u87 87),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u22 Z1109 22),Z5290,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1939,Z5841,Z1939,Z1939⟩,⟨Z2816,(R Z7175 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z455,Z4536,Z455,Z455⟩,⟨(R u90 Z1335 90),(R Z5522 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2213 43),Z6478,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7379 u16 16),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u109 Z657 109),Z4702,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1456,Z5668,Z1456,Z1456⟩,⟨(R (R (R (R Z2482 u104 104) u110 110) u111 111) u128 128),Z6786,(R (R (R (R Z2482 u104 104) u110 110) u111 111) u128 128),(R (R (R (R Z2482 u104 104) u110 110) u111 111) u128 128)⟩,⟨Z3357,Z7567,Z3357,Z3357⟩⟩,⟨⟨Z989,Z5034,Z989,Z989⟩,⟨Z1657,Z5753,Z1657,Z1657⟩,⟨Z2653,Z6935,Z2653,Z2653⟩,⟨Z3713,(R Z7734 u94 94),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R (R (R Z7795 u64 64) u94 94) u128 128),(R u65 Z26 65)⟩,⟨Z1016,Z5205,Z1016,Z1016⟩,⟨Z1769,Z5777,Z1769,Z1769⟩,⟨Z2677,Z6978,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z200 1),Z4270,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1161,Z5352,Z1161,Z1161⟩,⟨Z2035,(R Z5994 u94 94),Z2035,Z2035⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7300 u16 16),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4576,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1383,(R Z5546 u87 87),Z1383,Z1383⟩,⟨(R u43 Z2245 43),(R Z6594 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3113 45),Z7419,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z755,(R Z4969 u87 87),Z755,Z755⟩,⟨Z1507,Z5694,Z1507,Z1507⟩,⟨(R u113 Z2520 113),Z6822,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3488,(R Z7601 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1034,Z5254,Z1034,Z1034⟩,⟨(R u107 Z1828 107),Z5800,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2726 113),Z7027,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,(R Z4408 u87 87),Z300,Z300⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5374,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u40 Z2060 40),Z6122,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R Z2968 u26 26),(R (R Z7323 u16 16) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z559,Z4612,Z559,Z559⟩,⟨Z1419,(R Z5564 u87 87),Z1419,Z1419⟩,⟨(R u107 Z2277 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3181 u64 64),(R Z7453 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5000,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1574,Z5717,Z1574,Z1574⟩,⟨(R u113 Z2554 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3572,(R (R Z7651 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4080,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1097 22),Z5277,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z1886 u104 104),Z5823,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2774,Z7095,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z359 8),Z4508,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1275 u26 26),Z5395,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2176,(R Z6314 u94 94),Z2176,Z2176⟩,⟨(R u90 Z2992 90),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z614,Z4656,Z614,Z614⟩,⟨Z1444,Z5655,Z1444,Z1444⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R Z6763 u64 64) u128 128),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7503 u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z959,Z5021,Z959,Z959⟩,⟨(R u127 Z1611 127),Z5735,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2614 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3632,Z7682,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z161,Z4210,Z161,Z161⟩,⟨(R u22 Z1113 22),Z5298,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1949,Z5848,Z1949,Z1949⟩,⟨(R u127 Z2827 127),Z7215,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4544,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1342 90),(R Z5527 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2224 43),Z6506,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3056,(R Z7392 u16 16),Z3056,Z3056⟩⟩,⟨⟨(R u109 Z664 109),(R Z4923 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1464,Z5673,Z1464,Z1464⟩,⟨(R u49 Z2490 49),Z6795,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3412,Z7571,Z3412,Z3412⟩⟩,⟨⟨Z993,Z5040,Z993,Z993⟩,⟨(R (R Z1673 u94 94) u128 128),Z5757,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2661,Z6942,Z2661,Z2661⟩,⟨Z3733,(R Z7739 u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3811,(R (R Z7829 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1020,(R Z5226 u87 87),Z1020,Z1020⟩,⟨Z1775,Z5783,Z1775,Z1775⟩,⟨Z2681,(R (R Z6991 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z4294,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1172,Z5356,Z1172,Z1172⟩,⟨(R (R Z2046 u104 104) u111 111),(R (R Z6026 u64 64) u128 128),(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z7307 u16 16),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u43 Z522 43),Z4593,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1391,(R Z5551 u87 87),Z1391,Z1391⟩,⟨(R u43 Z2249 43),(R (R Z6625 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3137 109),(R Z7425 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4973 u87 87),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1514 u94 94),Z5700,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2524 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,(R (R Z7611 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1040,Z5260,Z1040,Z1040⟩,⟨Z1841,Z5805,Z1841,Z1841⟩,⟨Z2748,(R (R Z7033 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z314,Z4476,Z314,Z314⟩,⟨(R u8 Z1218 8),Z5379,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u40 (R u8 Z2065 8) 40),(R (R Z6230 u64 64) u128 128),(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,⟨(R u90 Z2976 90),(R Z7328 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z587 u16 16),Z4622,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1423,(R Z5570 u87 87),Z1423,Z1423⟩,⟨(R u45 Z2300 45),Z6718,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7464,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5005,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1580,Z5721,Z1580,Z1580⟩,⟨(R u113 Z2558 113),Z6876,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3585,(R Z7656 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4096,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1101 22),Z5281,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1890,Z5828,Z1890,Z1890⟩,⟨(R Z2783 u86 86),(R Z7109 u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4520,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R u90 Z1281 90),Z5401,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2195,Z6374,Z2195,Z2195⟩,⟨(R u43 Z3007 43),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z618,Z4674,Z618,Z618⟩,⟨Z1448,Z5659,Z1448,Z1448⟩,⟨(R u45 Z2334 45),(R Z6768 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3324,(R Z7522 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z971,Z5025,Z971,Z971⟩,⟨Z1625,Z5740,Z1625,Z1625⟩,⟨Z2628,(R (R Z6923 u16 16) u94 94),Z2628,Z2628⟩,⟨Z3641,(R Z7700 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z177,Z4224,Z177,Z177⟩,⟨(R u22 Z1117 22),Z5305,(R u22 Z1117 22),(R u22 Z1117 22)⟩,⟨Z1962,Z5855,Z1962,Z1962⟩,⟨Z2841,(R (R (R Z7264 u64 64) u94 94) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z486 78),Z4556,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1349 90),(R Z5533 u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2229 107),(R Z6534 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3075 u64 64),Z7398,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4930,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1471,Z5677,Z1471,Z1471⟩,⟨(R u113 Z2507 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3420,Z7576,Z3420,Z3420⟩⟩,⟨⟨Z998,Z5045,Z998,Z998⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5762,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2665,Z6960,Z2665,Z2665⟩,⟨Z3758,(R (R Z7765 u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33671 ok33671)
