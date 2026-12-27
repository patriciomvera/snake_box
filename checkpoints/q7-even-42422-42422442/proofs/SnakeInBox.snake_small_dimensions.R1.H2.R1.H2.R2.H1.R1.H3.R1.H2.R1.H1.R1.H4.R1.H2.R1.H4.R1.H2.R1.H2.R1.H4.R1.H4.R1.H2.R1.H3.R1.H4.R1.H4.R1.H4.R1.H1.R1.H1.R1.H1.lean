import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s31336 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 15369347237) (lf 9298167903037351002136) (lf 15369347237) (lf 15369347237)) (node (lf 12953575599) (lf 8707691939896383438856) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 9003074061943710777406) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205143287027277828) (lf 3416479) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926403964965) (lf 8265069181109560524844) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668971721) (lf 8781388850795878055956) (lf 128107668971721) (lf 128107668971721)) (lf 16040714415)) (node (node (lf 6420178585566483398790) (lf 12215148598) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 167129056133164) (lf 1117015865776078944) (lf 167129056133164) (lf 167129056133164)) (node (lf 64327135043605) (lf 8781695104366632828964) (lf 64327135043605) (lf 64327135043605)) (lf 16846250171)) (node (node (lf 12282159239) (lf 1008911879311720464) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 1062965522885083192) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305045) (lf 1062946276330930224) (lf 15101305045) (lf 15101305045)) (lf 3260687))) (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 95668115193886) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231119024) (lf 8707745983091911983112) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1621361843598311496)) (node (node (lf 7379382255801213173892) (lf 1135014318145765392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062946280693907620) (lf 12886327342) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249052440094493458500) (lf 936830091722719252) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 139104933028069)) (node (node (lf 5436219409) (lf 116561319460940) (lf 5436219409) (lf 5436219409)) (node (lf 63225878470707) (lf 138552290541646) (lf 63225878470707) (lf 63225878470707)) (node (lf 2023641) (lf 1044926379994873894) (lf 2023641) (lf 2023641)) (lf 139104664527069)) (node (node (lf 972878684850667668) (lf 6346391613663047041048) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1515673) (lf 1062977069569114216) (lf 1515673) (lf 1515673)) (node (lf 140752589652184) (lf 9003074054247129382960) (lf 140752589652184) (lf 140752589652184)) (lf 3260709))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 12416491657) (lf 1135012669817847838) (lf 12416491657) (lf 12416491657)) (node (lf 1026937276696404162) (lf 7674584203072756809742) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16846266603)) (node (node (lf 11611021445) (lf 819744752982736926) (lf 11611021445) (lf 11611021445)) (node (lf 61027123585067) (lf 109963377180726) (lf 61027123585067) (lf 61027123585067)) (node (lf 1712209) (lf 8560054952304818077732) (lf 1712209) (lf 1712209)) (lf 2023607)) (node (node (lf 12013723795) (lf 6346364587667236257808) (lf 12013723795) (lf 12013723795)) (node (lf 12013838485) (lf 950352989795991572) (lf 12013838485) (lf 12013838485)) (node (lf 8120901705) (lf 9445561721537805353002) (lf 8120901705) (lf 8120901705)) (lf 140753999085758)) (node (node (lf 1810581) (lf 94568200896536) (lf 1810581) (lf 1810581)) (node (lf 138001528610995) (lf 738665109706276872) (lf 138001528610995) (lf 138001528610995)) (node (lf 1990887) (lf 9445615772429915291704) (lf 1990887) (lf 1990887)) (lf 3178801))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532267570048622626) (lf 819749695282135084) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729259987013) (lf 882783596854083598) (lf 57729259987013) (lf 57729259987013)) (lf 1135037413930598572)) (node (node (lf 87420906365067) (lf 900827139401121836) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015105904807) (lf 12482871354) (lf 105015105904807) (lf 105015105904807)) (node (lf 123709085573265) (lf 855774093315112996) (lf 123709085573265) (lf 123709085573265)) (lf 141303956185273)) (node (node (lf 14295408773) (lf 7379472327789397770256) (lf 14295408773) (lf 14295408773)) (node (lf 31339772698647) (lf 950367284923760682) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 8707800044979138199594) (lf 1810643) (lf 1810643)) (lf 3187075)) (node (node (lf 158331687862288) (lf 954868684320047128) (lf 158331687862288) (lf 158331687862288)) (node (lf 1564735) (lf 8560054936911655288840) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 1044949469739221052) (lf 7315693637) (lf 7315693637)) (lf 3522875)))) (node (node (node (node (lf 90119) (lf 3391821) (lf 90119) (lf 90119)) (node (lf 30239724199943) (lf 6715389548831227346974) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819325111) (lf 882780298319200264) (lf 12819325111) (lf 12819325111)) (node (lf 7449927719) (lf 9445831951809099235396) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268778631) (lf 878285499884830736) (lf 10268778631) (lf 10268778631)) (node (lf 59927477755949) (lf 9150539918246993887276) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560226109437932765320) (lf 765693304540315668) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846332147)) (node (node (lf 7600842271574581174406) (lf 1116999922454822970) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702701) (lf 13422395464) (lf 11879702701) (lf 11879702701)) (node (lf 102762974708232082422267924) (lf 765703200144965670) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 70926889492541)) (node (node (lf 3825410071) (lf 900799095412162576) (lf 3825410071) (lf 3825410071)) (node (lf 171531867463704) (lf 129749620514876) (lf 171531867463704) (lf 171531867463704)) (node (lf 1810645) (lf 8707718983484380266544) (lf 1810645) (lf 1810645)) (lf 3277077))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 12416508069) (lf 100066161770526) (lf 12416508069) (lf 12416508069)) (node (lf 140750441873584) (lf 8781587002582412951560) (lf 140750441873584) (lf 140750441873584)) (lf 15638257865)) (node (node (lf 1171595) (lf 878297595049787416) (lf 1171595) (lf 1171595)) (node (lf 26941189349391) (lf 11677564974) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028331806735) (lf 1153002877057728532) (lf 61028331806735) (lf 61028331806735)) (lf 16712114389)) (node (node (lf 114908697059465) (lf 13825761358) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289920815357025861650) (lf 138553498501216) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728663) (lf 8781713119864653971494) (lf 1728663) (lf 1728663)) (lf 1139548161054703836)) (node (node (lf 3959676955) (lf 711652309108768792) (lf 3959676955) (lf 3959676955)) (node (lf 16711688377) (lf 639585917903945736) (lf 16711688377) (lf 16711688377)) (node (lf 876645) (lf 9445588747533616136242) (lf 876645) (lf 876645)) (lf 3211559))) (node (node (node (lf 1351813) (lf 3260777) (lf 1351813) (lf 1351813)) (node (lf 15637881009) (lf 113260301500446) (lf 15637881009) (lf 15637881009)) (node (lf 1026937276495052932) (lf 7674593210272011567118) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040943819)) (node (node (lf 1171471) (lf 900827138461597726) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 116560447045686) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412361) (lf 6567833613938326896676) (lf 53331750412361) (lf 53331750412361)) (lf 70926621122665)) (node (node (lf 1243006692703223812) (lf 9150269686876188377104) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16443187365) (lf 950356289404665892) (lf 16443187365) (lf 16443187365)) (node (lf 14564368585) (lf 1044928579018129450) (lf 14564368585) (lf 14564368585)) (lf 17249050873)) (node (node (lf 86441664369572064459407374) (lf 95667712540696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001260109995) (lf 8707601867903835865096) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 882809985133166652) (lf 1925315) (lf 1925315)) (lf 3326257))) (node (node (node (lf 11208351879) (lf 3309941) (lf 11208351879) (lf 11208351879)) (node (lf 102816082665643) (lf 837764093791649836) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874309) (lf 1071934784022216718) (lf 57729796874309) (lf 57729796874309)) (lf 138554371768492)) (node (node (lf 96216999387271) (lf 1008900885470511148) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458746027) (lf 9298276008120105762874) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912791167120) (lf 1062939679261163556) (lf 114912791167120) (lf 114912791167120)) (lf 9187586568371679461560)) (node (node (lf 2080579607) (lf 9150359758868735950864) (lf 2080579607) (lf 2080579607)) (node (lf 105015777091763) (lf 1071972721200316458) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728715) (lf 8707908131370195288106) (lf 1728715) (lf 1728715)) (lf 3285391)) (node (node (lf 417827) (lf 1135012669415194648) (lf 417827) (lf 417827)) (node (lf 34638307647519) (lf 6567833598545164107784) (lf 34638307647519) (lf 34638307647519)) (node (lf 6778560549) (lf 1153035862406725692) (lf 6778560549) (lf 6778560549)) (lf 3277117)))) (node (node (node (node (lf 548883) (lf 3457359) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 774706002426953758) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292319) (lf 1071931485487333384) (lf 12819292319) (lf 12819292319)) (node (lf 15638257831) (lf 9445804936808404729936) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731907717) (lf 107215269789712) (lf 9731907717) (lf 9731907717)) (node (lf 130304007577771) (lf 136350985551916) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302231115) (lf 6789194534027151147028) (lf 5302231115) (lf 5302231115)) (lf 68727597867093)) (node (node (lf 26939175854089) (lf 136352529645688) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879702673) (lf 13825065036) (lf 11879702673) (lf 11879702673)) (node (lf 8117540287063797563540) (lf 7231916401692590342182) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 114852675792889672121417788)) (node (node (lf 3825410057) (lf 113259361976336) (lf 3825410057) (lf 3825410057)) (node (lf 16711622839) (lf 134154579509308) (lf 16711622839) (lf 16711622839)) (node (lf 778271) (lf 8781532981377116962864) (lf 778271) (lf 778271)) (lf 3359007))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 9150422816960100646942) (lf 11879637129) (lf 11879637129)) (node (lf 1663171) (lf 8781713103371979554824) (lf 1663171) (lf 1663171)) (lf 16712016073)) (node (node (lf 10403045515) (lf 107212584878104) (lf 10403045515) (lf 10403045515)) (node (lf 61026184060967) (lf 136351119769646) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858300559) (lf 6494001601647080685604) (lf 114912858300559) (lf 114912858300559)) (lf 2023543)) (node (node (lf 14027202705) (lf 1117009268907638868) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 116007604027400) (lf 12550824083) (lf 12550824083)) (node (lf 1108004269683425430) (lf 7674638261661448142890) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 17249001711)) (node (node (lf 1269899) (lf 9150296712871999160344) (lf 1269899) (lf 1269899)) (node (lf 34638710399027) (lf 8707502788712033533960) (lf 34638710399027) (lf 34638710399027)) (node (lf 942187) (lf 882806686598266936) (lf 942187) (lf 942187)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 1044936280432230564) (lf 9150593953745941037086) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13893181639) (lf 765690006005432334) (lf 13893181639) (lf 13893181639)) (lf 9224444023324234301610)) (node (node (lf 43432789811215) (lf 10603487262) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524510351) (lf 900825491073204282) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388905489) (lf 7231916400593078714404) (lf 44535388905489) (lf 44535388905489)) (lf 113643749955258445950943320)) (node (node (lf 10268876947) (lf 6862900443329807499280) (lf 10268876947) (lf 10268876947)) (node (lf 134152768077988) (lf 950352991003951142) (lf 134152768077988) (lf 134152768077988)) (node (lf 16711950553) (lf 1153014971685634090) (lf 16711950553) (lf 16711950553)) (lf 17249018049)) (node (node (lf 104464276209814) (lf 100065759117336) (lf 104464276209814) (lf 104464276209814)) (node (lf 1126004372998013082) (lf 7674593206973476683784) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1597603) (lf 1071961172301299772) (lf 1597603) (lf 1597603)) (lf 3277107))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 12886310956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135164195684672269221896) (lf 8560226076996030562318) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13503516619794991923246)) (node (node (lf 113811198713999) (lf 13087637548) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384938639) (lf 116561118134348) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 8707718976887310499876) (lf 1728595) (lf 1728595)) (lf 2072827)) (node (node (lf 10268893331) (lf 95667175669776) (lf 10268893331) (lf 10268893331)) (node (lf 100617327796375) (lf 950360688256548912) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 801737494722134064) (lf 1663131) (lf 1663131)) (lf 3178761)) (node (node (lf 1466531) (lf 1008889885857775640) (lf 1466531) (lf 1466531)) (node (lf 106115691405495) (lf 7674638242969750470664) (lf 106115691405495) (lf 106115691405495)) (node (lf 15638241445) (lf 1153049056546455612) (lf 15638241445) (lf 15638241445)) (lf 3277119)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 9150359766565317345310) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744825) (lf 7674701293364533772296) (lf 141300197744825) (lf 141300197744825)) (lf 1908841)) (node (node (lf 10268844169) (lf 1008913528579162128) (lf 10268844169) (lf 10268844169)) (node (lf 11879686309) (lf 864791195690647598) (lf 11879686309) (lf 11879686309)) (node (lf 1053955576127045770) (lf 8707655917696434176020) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 139104933028083)) (node (node (lf 44533509398543) (lf 13423108168) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751766673) (lf 1117015860944044108) (lf 106114751766673) (lf 106114751766673)) (node (lf 974931) (lf 8707691956389057855526) (lf 974931) (lf 974931)) (lf 139105067245805)) (node (node (lf 101715094446217) (lf 9150593946049359642640) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614297241) (lf 950373883335802942) (lf 136901614297241) (lf 136901614297241)) (node (lf 141302345474257) (lf 9445669811227397324848) (lf 141302345474257) (lf 141302345474257)) (lf 3277089))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (node (lf 15637733513) (lf 954868684722700318) (lf 15637733513) (lf 15637733513)) (node (lf 97926681079912863791333380) (lf 666610814203101198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315742763)) (node (node (lf 13624500363) (lf 1116999920173121560) (lf 13624500363) (lf 13624500363)) (node (lf 34637770743847) (lf 9150422830154240180278) (lf 34637770743847) (lf 34637770743847)) (node (lf 936862535504150670) (lf 765702100633337892) (lf 936862535504150670) (lf 936862535504150670)) (lf 16712130791)) (node (node (lf 1543675923) (lf 16644595832) (lf 1543675923) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 1062965519663857672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901717) (lf 9445525692740786323498) (lf 8120901717) (lf 8120901717)) (lf 16577847487)) (node (node (lf 12550660251) (lf 7379472332187444281368) (lf 12550660251) (lf 12550660251)) (node (lf 67624059232299) (lf 7674512142180183867400) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990885) (lf 1071957873766400056) (lf 1990885) (lf 1990885)) (lf 3260715))) (node (node (node (lf 2617319431) (lf 3211631) (lf 2617319431) (lf 2617319431)) (node (lf 1044936280432214152) (lf 6715398563727063498796) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13893165191) (lf 8707655914397899292686) (lf 13893165191) (lf 13893165191)) (lf 13429720636300764741676)) (node (node (lf 81605370723237347941498886) (lf 1116999920575774750) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403519221927) (lf 12886425658) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396644407632502259728) (lf 9445525689442251440164) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 136905775456441)) (node (node (lf 1253525) (lf 9150296708473952649232) (lf 1253525) (lf 1253525)) (node (lf 1499191) (lf 950357389318963242) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 8560172049193664806954) (lf 16711884953) (lf 16711884953)) (lf 141304224555201)) (node (node (lf 2080579601) (lf 102264782405656) (lf 2080579601) (lf 2080579601)) (node (lf 1423205656064114732) (lf 765686707470549000) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 7852597349) (lf 1062957271447273532) (lf 7852597349) (lf 7852597349)) (lf 3211577))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 1008900880974053420) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 8781713106670514438158) (lf 128107132035269) (lf 128107132035269)) (lf 16040943823)) (node (node (lf 96217938911367) (lf 1008913530592428078) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 13825998926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1990867) (lf 8560226089090658467876) (lf 1990867) (lf 1990867)) (lf 2056435)) (node (node (lf 10671546515) (lf 8264979093723850162192) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 1071972721602969648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 855780690384879664) (lf 6510321741) (lf 6510321741)) (lf 3293449)) (node (node (lf 10773348923200854310916) (lf 116558433779736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691372719) (lf 801715504489578504) (lf 106115691372719) (lf 106115691372719)) (node (lf 16443547845) (lf 1099009158747635772) (lf 16443547845) (lf 16443547845)) (lf 3195205))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 1351813) (lf 136349643374616) (lf 1351813) (lf 1351813)) (node (lf 12953575583) (lf 9002839845076273135624) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 8707800059272789360708) (lf 7986815079) (lf 7986815079))) (node (node (lf 84122371432583) (lf 3506557) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723179) (lf 113261241024556) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035209) (lf 747678906030800916) (lf 128107132035209) (lf 128107132035209)) (lf 1076488969238724782)) (node (node (lf 7600770206283894702214) (lf 13087719478) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369121227842879504) (lf 1135030264285593696) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974726248130400632900) (lf 8781713118765142343716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2072701)) (node (node (lf 6715326495144419672198) (lf 12886081552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 171527639580696) (lf 116011630624828) (lf 171527639580696) (lf 171527639580696)) (node (lf 16980386013) (lf 1071953475719888944) (lf 16980386013) (lf 16980386013)) (lf 3293455))) (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 127005338427527) (lf 9150368773764572102686) (lf 127005338427527) (lf 127005338427527)) (node (lf 140750441922744) (lf 8781532959386884407304) (lf 140750441922744) (lf 140750441922744)) (lf 1621361843598295112)) (node (node (lf 1138699) (lf 878288798956634136) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1135012670891589678) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504266) (lf 1044916484390223892) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 139104933028053)) (node (node (lf 9731956873) (lf 123158389325900) (lf 9731956873) (lf 9731956873)) (node (lf 11289668611578869858322) (lf 123159530176596) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1777815) (lf 1062940778772791334) (lf 1777815) (lf 1777815)) (lf 1153060609606975724)) (node (node (lf 7969822186296669536392) (lf 6862900447727854010392) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2039993) (lf 1099008065611399276) (lf 2039993) (lf 2039993)) (node (lf 140752589652176) (lf 9445795912016963928112) (lf 140752589652176) (lf 140752589652176)) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 15637880997) (lf 109961766567966) (lf 15637880997) (lf 15637880997)) (node (lf 954873085387358340) (lf 8560027918612425900046) (lf 954873085387358340) (lf 954873085387358340)) (lf 15906726091)) (node (node (lf 1417361) (lf 878301993499017246) (lf 1417361) (lf 1417361)) (node (lf 61026049810447) (lf 1008906378532192310) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523156041) (lf 8707628904894762926116) (lf 44535523156041) (lf 44535523156041)) (lf 16577781943)) (node (node (lf 12013756563) (lf 6862873421732043227152) (lf 12013756563) (lf 12013756563)) (node (lf 16443138213) (lf 116008409333780) (lf 16443138213) (lf 16443138213)) (node (lf 5973286937) (lf 855777391849996330) (lf 5973286937) (lf 5973286937)) (lf 137455464202430)) (node (node (lf 14765211796) (lf 9150359763266782461976) (lf 14765211796) (lf 14765211796)) (node (lf 105015911211163) (lf 7231862342004387381256) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892547) (lf 8707908139066776682552) (lf 1892547) (lf 1892547)) (lf 3211569))) (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 8264961094718503436332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 936826793187835918) (lf 40136939708425) (lf 40136939708425)) (lf 130307833233580)) (node (node (lf 96216999387275) (lf 107213927055404) (lf 96216999387275) (lf 96216999387275)) (node (lf 96218744414351) (lf 123157785346106) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085524113) (lf 882795691481989156) (lf 123709085524113) (lf 123709085524113)) (lf 9445854497302812360920)) (node (node (lf 1745045) (lf 774698305845559312) (lf 1745045) (lf 1745045)) (node (lf 34638307680295) (lf 950373881993625642) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810635) (lf 8781587021274110623786) (lf 1810635) (lf 1810635)) (lf 3219847)) (node (node (lf 303139) (lf 1008911879848591384) (lf 303139) (lf 303139)) (node (lf 34638576148527) (lf 8707628889501600137224) (lf 34638576148527) (lf 34638576148527)) (node (lf 7315693605) (lf 1062963868517138492) (lf 7315693605) (lf 7315693605)) (lf 3178813)))) (node (node (node (node (lf 155655) (lf 3440973) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 6862963501421172195358) (lf 56628540203047) (lf 56628540203047)) (node (lf 105015911243935) (lf 936823494652952584) (lf 105015911243935) (lf 105015911243935)) (node (lf 16040927463) (lf 8707908152260916215888) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370119) (lf 878288798419763216) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723173) (lf 123156845821996) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262138234951729288) (lf 7674611227969055965204) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443662515)) (node (node (lf 7600842271574514024582) (lf 123158390112352) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 106114751783085) (lf 113263120072776) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704738771141) (lf 7674611237864660615206) (lf 134704738771141) (lf 134704738771141)) (lf 68727329366077)) (node (node (lf 1677893641) (lf 109960827043856) (lf 1677893641) (lf 1677893641)) (node (lf 12953526455) (lf 129756532932668) (lf 12953526455) (lf 12953526455)) (node (lf 2072797) (lf 7674728336952530599984) (lf 2072797) (lf 2072797)) (lf 3293461))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 11208532105) (lf 864793393640194078) (lf 11208532105) (lf 11208532105)) (node (lf 565315) (lf 9002947931467330224136) (lf 565315) (lf 565315)) (lf 136904835899593)) (node (node (lf 1269899) (lf 878304192119652376) (lf 1269899) (lf 1269899)) (node (lf 61026184060971) (lf 113261375242286) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929432590) (lf 8707745989688981749780) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980549861)) (node (node (lf 114910844559503) (lf 13826023502) (lf 114910844559503) (lf 114910844559503)) (node (lf 92487031319406406267060242) (lf 138555109113976) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 2023623) (lf 6789194546121779052586) (lf 2023623) (lf 2023623)) (lf 1153060609204256988)) (node (node (lf 3959644179) (lf 7822131139562495524888) (lf 3959644179) (lf 3959644179)) (node (lf 136902151184537) (lf 7010402333927667777544) (lf 136902151184537) (lf 136902151184537)) (node (lf 942181) (lf 8707800049377184710706) (lf 942181) (lf 942181)) (lf 3227943))) (node (node (node (lf 1613957) (lf 3309929) (lf 1613957) (lf 1613957)) (node (lf 15637815433) (lf 9150512888952648220702) (lf 15637815433) (lf 15637815433)) (node (lf 1630279) (lf 8707610878401625505806) (lf 1630279) (lf 1630279)) (lf 16040943787)) (node (node (lf 17043571204107) (lf 107212987531294) (lf 17043571204107) (lf 17043571204107)) (node (lf 61027123585039) (lf 123157516910646) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523123217) (lf 6789194542823244169252) (lf 44535523123217) (lf 44535523123217)) (lf 70926621122617)) (node (node (lf 10182981044251920580612) (lf 9297843639466133225488) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443187349) (lf 116009483075620) (lf 16443187349) (lf 16443187349)) (node (lf 16711885013) (lf 1062942977796046890) (lf 16711885013) (lf 16711885013)) (lf 17249050849)) (node (node (lf 105014032031887) (lf 9297942723055982067736) (lf 105014032031887) (lf 105014032031887)) (node (lf 855786745484361882) (lf 6272640657369000624136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925283) (lf 936853181466918972) (lf 1925283) (lf 1925283)) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 8264979109117012951084) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535120437257) (lf 1098956382189092878) (lf 44535120437257) (lf 44535120437257)) (lf 1957999)) (node (node (lf 113809185431687) (lf 1008913530458210348) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403384971407) (lf 1008916280579457096) (lf 131403384971407) (lf 131403384971407)) (node (lf 123159329751184) (lf 1071946878650122276) (lf 123159329751184) (lf 123159329751184)) (lf 9445854497302006923448)) (node (node (lf 1677910023) (lf 9297933711458680799248) (lf 1677910023) (lf 1677910023)) (node (lf 101717107957927) (lf 1098994318964588586) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056403) (lf 8781713122063677227050) (lf 2056403) (lf 2056403)) (lf 3318163)) (node (node (lf 1351843) (lf 109961363914776) (lf 1351843) (lf 1351843)) (node (lf 11732412989545260630046) (lf 6789194527430081380360) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15906709733) (lf 1062977062656868412) (lf 15906709733) (lf 15906709733)) (lf 3162431)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 7822194193255813709854) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819226783) (lf 1098953083654209544) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 9445831973799331790956) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268778629) (lf 900827137522073616) (lf 10268778629) (lf 10268778629)) (node (lf 11611234469) (lf 138550008840236) (lf 11611234469) (lf 11611234469)) (node (lf 5167996939) (lf 792714902304587796) (lf 5167996939) (lf 5167996939)) (lf 13724936103172250681444)) (node (node (lf 44531361898505) (lf 138551351337084) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751783057) (lf 1008922871206674508) (lf 106114751783057) (lf 106114751783057)) (node (lf 9003002018649834406036) (lf 8707655927592038826022) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 114852675792886373586534460)) (node (node (lf 5973155865) (lf 9150512881256066826256) (lf 5973155865) (lf 5973155865)) (node (lf 106115288719513) (lf 140746078969916) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843297) (lf 8560226095687728234544) (lf 1843297) (lf 1843297)) (lf 3408159))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 15637815463) (lf 900825489194156062) (lf 15637815463) (lf 15637815463)) (node (lf 1613893) (lf 9003074032256896827400) (lf 1613893) (lf 1613893)) (lf 1117020816129425608)) (node (node (lf 11476787339) (lf 1008913529116033048) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 138550143057966) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 747687702123823140) (lf 131405666967695) (lf 131405666967695)) (lf 8121147447)) (node (node (lf 114910844559497) (lf 15033720928) (lf 114910844559497) (lf 114910844559497)) (node (lf 16308986035) (lf 936823494854443016) (lf 16308986035) (lf 16308986035)) (node (lf 1777753) (lf 8560081977201117233194) (lf 1777753) (lf 1777753)) (lf 17248936127)) (node (node (lf 1532059) (lf 9297870665461944008728) (lf 1532059) (lf 1532059)) (node (lf 34638710399019) (lf 6272559592575707807752) (lf 34638710399019) (lf 34638710399019)) (node (lf 106994141370981130044981282) (lf 936849882932019256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 1044931881714614408) (lf 9298167906335885885470) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15503794375) (lf 7674611224670521081870) (lf 15503794375) (lf 15503794375)) (lf 1941613)) (node (node (lf 43433863553039) (lf 10940039198) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403519221931) (lf 105565599137850) (lf 131403519221931) (lf 131403519221931)) (node (lf 53331750395921) (lf 7674638258362913259556) (lf 53331750395921) (lf 53331750395921)) (lf 113643749955258445950812216)) (node (node (lf 1220755) (lf 864777999537651728) (lf 1220755) (lf 1220755)) (node (lf 134152768077972) (lf 950356289538883622) (lf 134152768077972) (lf 134152768077972)) (node (lf 15101272217) (lf 8707718980185845383210) (lf 15101272217) (lf 15101272217)) (lf 17248821441)) (node (node (lf 104464276209806) (lf 864793393237540888) (lf 104464276209806) (lf 104464276209806)) (node (lf 1126002723126591642) (lf 8707610875103090622472) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8929278100447367282850) (lf 1098982770468175932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 900814488574951468) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147973) (lf 8707800029585975410702) (lf 128106595147973) (lf 128106595147973)) (lf 1648378493627121710)) (node (node (lf 96217938911371) (lf 1116999921515298860) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458745999) (lf 123158187999308) (lf 131404458745999) (lf 131404458745999)) (node (lf 696403) (lf 7674728330355460833316) (lf 696403) (lf 696403)) (lf 16980599027)) (node (node (lf 10671562903) (lf 9150368766067990708240) (lf 10671562903) (lf 10671562903)) (node (lf 105015642742935) (lf 116010288382000) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056347) (lf 8560090987698906873904) (lf 2056347) (lf 2056347)) (lf 3211529)) (node (node (lf 1351717) (lf 10201169944) (lf 1351717) (lf 1351717)) (node (lf 106115691405487) (lf 8560081958509419560968) (lf 106115691405487) (lf 106115691405487)) (node (lf 16443613413) (lf 1071986461069115452) (lf 16443613413) (lf 16443613413)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 9297933719155262193694) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 8560145008904202862600) (lf 141300197744817) (lf 141300197744817)) (lf 1621361843598311524)) (node (node (lf 110511187435657) (lf 10939924496) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577765) (lf 864793394713935918) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 828743699323617300) (lf 59928551710789) (lf 59928551710789)) (lf 16712114419)) (node (node (lf 3288473609) (lf 13423370312) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 16643981388) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038938879508502) (lf 855775192826740774) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141304224719085)) (node (node (lf 119309428007049) (lf 9298167898639304491024) (lf 119309428007049) (lf 119309428007049)) (node (lf 1581241) (lf 1062965523690389572) (lf 1581241) (lf 1581241)) (node (lf 141302345441489) (lf 8707908134668730171440) (lf 141302345441489) (lf 141302345441489)) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 12416589989) (lf 1008911880251244574) (lf 12416589989) (lf 12416589989)) (node (lf 97926681115941660810297348) (lf 6272631653468280750094) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449960491)) (node (node (lf 1187979) (lf 1135014318682636312) (lf 1187979) (lf 1187979)) (node (lf 25841409253391) (lf 9297996782744185028662) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071971074416656526) (lf 7010528450110397169700) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16712130743)) (node (node (lf 3422724115) (lf 16912769148) (lf 3422724115) (lf 3422724115)) (node (lf 12416606373) (lf 950352989393338382) (lf 12416606373) (lf 12416606373)) (node (lf 6510288969) (lf 828755793951522858) (lf 6510288969) (lf 6510288969)) (lf 140754267586798)) (node (node (lf 12550627475) (lf 774702703892070424) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 8707529810309797806088) (lf 34638576115755) (lf 34638576115755)) (node (lf 1876163) (lf 1153022668267028536) (lf 1876163) (lf 1876163)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3244399) (lf 4764803079) (lf 4764803079)) (node (lf 32438747504683) (lf 864786797509853228) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503777927) (lf 828740400788733966) (lf 15503777927) (lf 15503777927)) (lf 139104127639725)) (node (node (lf 81605370723245044590043146) (lf 1134996726899245086) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 105015240155279) (lf 1116998273187381306) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396644407632368042000) (lf 7674647265562168016932) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 141303956283625)) (node (node (lf 14295441557) (lf 9297870661063897497616) (lf 14295441557) (lf 14295441557)) (node (lf 34638441930803) (lf 950360687853895722) (lf 34638441930803) (lf 34638441930803)) (node (lf 778333) (lf 8707746001783609655338) (lf 778333) (lf 778333)) (lf 141303956119745)) (node (node (lf 6509813785) (lf 9150422813661565763608) (lf 6509813785) (lf 6509813785)) (node (lf 173731159187514) (lf 7010528434717234380808) (lf 173731159187514) (lf 173731159187514)) (node (lf 7047258181) (lf 1071964470836232252) (lf 7047258181) (lf 7047258181)) (lf 3277113))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538393350187) (lf 11543347244) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455598217) (lf 6272631656766815633428) (lf 114912455598217) (lf 114912455598217)) (lf 16040943791)) (node (node (lf 113810124955783) (lf 13087653934) (lf 113810124955783) (lf 113810124955783)) (node (lf 1450033) (lf 14228652116) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 8707800041680603316260) (lf 1728659) (lf 1728659)) (lf 2056427)) (node (node (lf 12282159251) (lf 102264245534736) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 116010422599730) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 882802288551755824) (lf 6241820749) (lf 6241820749)) (lf 3326217)) (node (node (lf 1315106069256880132) (lf 9298113859841822457880) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115691372703) (lf 7674647250169005228040) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443547813) (lf 1153052355081388092) (lf 16443547813) (lf 16443547813)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3424585) (lf 155653) (lf 155653)) (node (lf 1876133) (lf 138548666662936) (lf 1876133) (lf 1876133)) (node (lf 105015911309487) (lf 9445561702846107680776) (lf 105015911309487) (lf 105015911309487)) (node (lf 7047274567) (lf 8707908145663846449220) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907719) (lf 3539325) (lf 9731907719) (lf 9731907719)) (node (lf 33538393350181) (lf 8265096202707324796972) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769540) (lf 6494019607249497178132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1990771)) (node (node (lf 7600842263877932630150) (lf 105565599850554) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 167129056133136) (lf 16644571256) (lf 167129056133136) (lf 167129056133136)) (node (lf 102762089264516544363790356) (lf 9445795905419894161444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 70926889558125)) (node (node (lf 1253401) (lf 1116998270368808976) (lf 1253401) (lf 1253401)) (node (lf 171531867463734) (lf 116012436029500) (lf 171531867463734) (lf 171531867463734)) (node (lf 1843421) (lf 1098975073886765104) (lf 1843421) (lf 1843421)) (lf 3178773))) (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 864791194616905758) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922736) (lf 8560226073697495678984) (lf 140750441922736) (lf 140750441922736)) (lf 136904835915977)) (node (node (lf 2885804043) (lf 774708756306296856) (lf 2885804043) (lf 2885804043)) (node (lf 26941189349415) (lf 109962840309806) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285802504260) (lf 1062930883168141332) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 16980582645)) (node (node (lf 11879456911) (lf 1597516) (lf 11879456911) (lf 11879456911)) (node (lf 11289920815357227327522) (lf 138552693194836) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728711) (lf 1071947978161750054) (lf 1728711) (lf 1728711)) (lf 1153060609606975708)) (node (node (lf 972878684850667656) (lf 864778000074522648) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16711622809) (lf 1153051261139943532) (lf 16711622809) (lf 16711622809)) (node (lf 140752589619408) (lf 9445561725935851864114) (lf 140752589619408) (lf 140752589619408)) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 15637717129) (lf 954849988058906654) (lf 15637717129) (lf 15637717129)) (node (lf 1026930679425286276) (lf 8707601871202370748430) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15906726059)) (node (node (lf 1417349) (lf 878304192522305566) (lf 1417349) (lf 1417349)) (node (lf 34637770711055) (lf 12214435894) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 8781415881189735350308) (lf 53331750412365) (lf 53331750412365)) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 864774701002719248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443138197) (lf 1062965520469164052) (lf 16443138197) (lf 16443138197)) (node (lf 8120901657) (lf 882798990016872490) (lf 8120901657) (lf 8120901657)) (lf 2105473)) (node (node (lf 1302559) (lf 9297933715856727310360) (lf 1302559) (lf 1302559)) (node (lf 138001528610987) (lf 7674584199774221926408) (lf 138001528610987) (lf 138001528610987)) (node (lf 1892515) (lf 9445795916415010439224) (lf 1892515) (lf 1892515)) (lf 3244337))) (node (node (node (lf 11208302727) (lf 3195253) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 100067101294636) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874311) (lf 1044913185855340558) (lf 57729796874311) (lf 57729796874311)) (lf 138554371817644)) (node (node (lf 113809185431691) (lf 954857689941966892) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403384971431) (lf 136351925076026) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329751240) (lf 936838887815741476) (lf 123159329751240) (lf 123159329751240)) (lf 9445854497302812360888)) (node (node (lf 14295408773) (lf 8264916043329066860560) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855638) (lf 1044951123436044330) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 9002947950159027896362) (lf 2056413) (lf 2056413)) (lf 3252619)) (node (node (lf 319523) (lf 12886147096) (lf 319523) (lf 319523)) (node (lf 34638576148511) (lf 9002776794681489833992) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852564549) (lf 1071971067906097212) (lf 7852564549) (lf 7852564549)) (lf 3195197)))) (node (node (node (node (lf 548871) (lf 3457357) (lf 548871) (lf 548871)) (node (lf 10846928735012479320070) (lf 864785697058684958) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819325103) (lf 1044909887320457224) (lf 12819325103) (lf 12819325103)) (node (lf 16577798375) (lf 9003074071839315427408) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004103) (lf 878296495001272336) (lf 13490004103) (lf 13490004103)) (node (lf 11068532865974057410602) (lf 9150593961442522431532) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8560262142083443769480) (lf 8707628896098669903892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9224480056519836713138)) (node (node (lf 1187857) (lf 1573027) (lf 1187857) (lf 1187857)) (node (lf 97318524526737) (lf 123158724870216) (lf 97318524526737) (lf 97318524526737)) (node (lf 134704470204565) (lf 8707628905994274553894) (lf 134704470204565) (lf 134704470204565)) (lf 114852675792889672658419804)) (node (node (lf 3825410069) (lf 1008885487811264528) (lf 3825410069) (lf 3825410069)) (node (lf 1515703) (lf 129749620613180) (lf 1515703) (lf 1515703)) (node (lf 794719) (lf 8560172052492199690288) (lf 794719) (lf 794719)) (lf 3375385))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 15637733541) (lf 8264979101420431556638) (lf 15637733541) (lf 15637733541)) (node (lf 1614019) (lf 9445669789237164769288) (lf 1614019) (lf 1614019)) (lf 16712016101)) (node (node (lf 1400971) (lf 107215269855256) (lf 1400971) (lf 1400971)) (node (lf 34637904994343) (lf 9150512897748741242926) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 8707800032884510294036) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16980549845)) (node (node (lf 11879456905) (lf 14228414548) (lf 11879456905) (lf 11879456905)) (node (lf 12550856883) (lf 116009886015530) (lf 12550856883) (lf 12550856883)) (node (lf 1630359) (lf 792726996932493354) (lf 1630359) (lf 1630359)) (lf 17249034479)) (node (node (lf 1302683) (lf 8264852997332330070040) (lf 1302683) (lf 1302683)) (node (lf 16711622809) (lf 7231763262812585050120) (lf 16711622809) (lf 16711622809)) (node (lf 876647) (lf 9445669812326908952626) (lf 876647) (lf 876647)) (lf 3260711))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 15637880969) (lf 116558836432926) (lf 15637880969) (lf 15637880969)) (node (lf 5302198343) (lf 6494019603950962294798) (lf 5302198343) (lf 5302198343)) (lf 16846250155)) (node (node (lf 17043571204103) (lf 1008895937332641822) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318524510375) (lf 136351656640566) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412305) (lf 792723698397610020) (lf 53331750412305) (lf 53331750412305)) (lf 66528306077753)) (node (node (lf 1243039678052057092) (lf 6346391609265000529936) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16443023509) (lf 950373881590972452) (lf 16443023509) (lf 16443023509)) (node (lf 14564368537) (lf 1071950177185005610) (lf 14564368537) (lf 14564368537)) (lf 17249050817)) (node (node (lf 105014031999119) (lf 864791194214252568) (lf 105014031999119) (lf 105014031999119)) (node (lf 1126004372998078634) (lf 6494001586253917896712) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990851) (lf 1044939574134423612) (lf 1990851) (lf 1990851)) (lf 3195187))) (node (node (node (lf 11208417415) (lf 3375481) (lf 11208417415) (lf 11208417415)) (node (lf 6862972516324592599178) (lf 102266124582956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259970569) (lf 1152999578522845198) (lf 57729259970569) (lf 57729259970569)) (lf 1648378493627318350)) (node (node (lf 96217938927759) (lf 11544059948) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105872015) (lf 13423345736) (lf 105015105872015) (lf 105015105872015)) (node (lf 1008921229322158224) (lf 1098968476816998436) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 9445854496202495295672)) (node (node (lf 3691192343) (lf 864786795630805008) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091751) (lf 1153037514493132842) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728667) (lf 9003074050948594499626) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 1368227) (lf 9150485864056349065240) (lf 1368227) (lf 1368227)) (node (lf 1432179320012783646) (lf 792708305234821128) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 16443580645) (lf 1071984262045827132) (lf 16443580645) (lf 16443580645)) (lf 3211583)))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 8264916051025648255006) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7084410014100092207262) (lf 1152996279987961864) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16577781927)) (node (node (lf 110511187370117) (lf 107212048007184) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125925) (lf 9298276000423524368428) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772278987) (lf 7674638249566820237332) (lf 15772278987) (lf 15772278987)) (lf 13724936101522781798484)) (node (node (lf 3288473615) (lf 138551552901244) (lf 3288473615) (lf 3288473615)) (node (lf 12953460909) (lf 1117009263874179148) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 801731997163995174) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304224768245)) (node (node (lf 84628054252196339615170568) (lf 116557896908816) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136902151184567) (lf 140751649374268) (lf 136902151184567) (lf 136902151184567)) (node (lf 8657838161) (lf 8707800048277673082928) (lf 8657838161) (lf 8657838161)) (lf 3473695))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 105563720089630) (lf 12416508041) (lf 12416508041)) (node (lf 46734412161093) (lf 9445795890026731372552) (lf 46734412161093) (lf 46734412161093)) (lf 1925227)) (node (node (lf 13624270987) (lf 10939990040) (lf 13624270987) (lf 13624270987)) (node (lf 61027123601455) (lf 864793395250806838) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405532717199) (lf 6494019616045590200356) (lf 131405532717199) (lf 131405532717199)) (lf 16712130803)) (node (node (lf 936845489248256136) (lf 15033983072) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16308920467) (lf 950373879711924232) (lf 16308920467) (lf 16308920467)) (node (lf 6510288981) (lf 8707655929791062081578) (lf 6510288981) (lf 6510288981)) (lf 16846348479)) (node (node (lf 10671579283) (lf 6420241640352802766872) (lf 10671579283) (lf 10671579283)) (node (lf 33539064487979) (lf 6493920521460625080328) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1044936275599523896) (lf 1892581) (lf 1892581)) (lf 3195179))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279761125512) (lf 136350046027806) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490512007) (lf 8707628892800135020558) (lf 13490512007) (lf 13490512007)) (lf 68726792233005)) (node (node (lf 43433863667727) (lf 10603749406) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155303) (lf 954868686601748538) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750363153) (lf 8560081973902582349860) (lf 53331750363153) (lf 53331750363153)) (lf 113643491687329514818043960)) (node (node (lf 14295408787) (lf 8264852992934283558928) (lf 14295408787) (lf 14295408787)) (node (lf 134152365310100) (lf 116009617293350) (lf 134152365310100) (lf 134152365310100)) (node (lf 16711885001) (lf 9445588743135569625130) (lf 16711885001) (lf 16711885001)) (lf 141304224751841)) (node (node (lf 104464276177038) (lf 7379535382582227583000) (lf 104464276177038) (lf 104464276177038)) (node (lf 68723570860077) (lf 6494019600652427411464) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 936856480001851452) (lf 1876069) (lf 1876069)) (lf 3408183))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 109962706092076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107132035271) (lf 8781587005880947834894) (lf 128107132035271) (lf 128107132035271)) (lf 1648378493358686254)) (node (node (lf 113810124955787) (lf 1135001675037114412) (lf 113810124955787) (lf 113810124955787)) (node (lf 7010555477762724118670) (lf 1572940) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1745107) (lf 8560172045895129923620) (lf 1745107) (lf 1745107)) (lf 16980599019)) (node (node (lf 10268893319) (lf 9297942718657935556624) (lf 10268893319) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 950373882396278832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867216195738) (lf 828759092486406192) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3227913)) (node (node (lf 1315075282931302404) (lf 113259898847256) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 106115691405471) (lf 8707655911099364409352) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906676933) (lf 1099008059235991612) (lf 15906676933) (lf 15906676933)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 12282290311) (lf 864786796570329118) (lf 12282290311) (lf 12282290311)) (node (lf 141300197695665) (lf 8707718961494147710984) (lf 141300197695665) (lf 141300197695665)) (lf 1621353597059760200)) (node (node (lf 13490069641) (lf 13087408144) (lf 13490069641) (lf 13490069641)) (node (lf 15906250925) (lf 102266258800686) (lf 15906250925) (lf 15906250925)) (node (lf 59928820162629) (lf 8707691946493453205524) (lf 59928820162629) (lf 59928820162629)) (lf 139104664576213)) (node (node (lf 5435957257) (lf 1117002671837872200) (lf 5435957257) (lf 5435957257)) (node (lf 864788446912544912) (lf 116562057658446) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777875) (lf 882796790993616934) (lf 1777875) (lf 1777875)) (lf 141304224719069)) (node (node (lf 828746454143238280) (lf 136349106503696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 1062965524495695952) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214430691536) (lf 9003056039848619868208) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3260771) (lf 4630814725) (lf 4630814725)) (node (lf 11879620745) (lf 12886196254) (lf 11879620745) (lf 11879620745)) (node (lf 97926681115943859833552900) (lf 6493992582353198022670) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7181262891)) (node (node (lf 1417355) (lf 774708756708950046) (lf 1417355) (lf 1417355)) (node (lf 61026049810471) (lf 12886392886) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071971074416623758) (lf 7231889378995314442276) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2023667)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (node (lf 12416606357) (lf 950356287928270862) (lf 12416606357) (lf 12416606357)) (node (lf 8120967257) (lf 7010591503803715354666) (lf 8120967257) (lf 8120967257)) (lf 140754267586750)) (node (node (lf 12550627467) (lf 7822194189957278826520) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 6272631650169745866760) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 8707718987882426777656) (lf 1876131) (lf 1876131)) (lf 3326251))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 58827831894059) (lf 8264925065921484406828) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486430125394151096454) (lf 8707691943194918322190) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104127590573)) (node (node (lf 81605370723245044590043142) (lf 1135014319085289502) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131404458762415) (lf 1135012671696896058) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709085573321) (lf 828752495416639524) (lf 123709085573321) (lf 123709085573321)) (lf 136905641238745)) (node (node (lf 10268876933) (lf 6420241635954756255760) (lf 10268876933) (lf 10268876933)) (node (lf 31339772796967) (lf 116009885728810) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007691) (lf 9445615764733333897258) (lf 1007691) (lf 1007691)) (lf 1157563659344150720)) (node (node (lf 6509813777) (lf 105563317436440) (lf 6509813777) (lf 6509813777)) (node (lf 1423205656064114732) (lf 7231889363602151653384) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 7047258149) (lf 1098986069003108412) (lf 7047258149) (lf 7047258149)) (lf 3391803))) (node (node (node (lf 9740205143286557491204) (lf 3375485) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416811) (lf 1116987273641558060) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906181) (lf 6493992585651732906004) (lf 128107668906181) (lf 128107668906181)) (lf 16040911055)) (node (node (lf 113811198697607) (lf 107215270101046) (lf 113811198697607) (lf 113811198697607)) (node (lf 26941189365777) (lf 1117009268706312276) (lf 26941189365777) (lf 26941189365777)) (node (lf 1744981) (lf 9445669804630327558180) (lf 1744981) (lf 1744981)) (lf 2056379)) (node (node (lf 10671546503) (lf 105562780565520) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651826838) (lf 1062965522482430002) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 936845484885508144) (lf 8389369941) (lf 8389369941)) (lf 3162383)) (node (node (lf 10773348923200854310916) (lf 123155503644696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575607) (lf 828737102253850632) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 1153055653616320572) (lf 15369543845) (lf 15369543845)) (lf 3260741))))) (node (node (node (node (node (lf 286725) (lf 3375437) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 6420241643651337650206) (lf 1368103) (lf 1368103)) (node (lf 105015911309471) (lf 855758700152324104) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047274535) (lf 9003056050843736145988) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416805) (lf 116559775957036) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 6789167512429386874900) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7852679219)) (node (node (lf 7600842271574581174410) (lf 13087752250) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 167129056116752) (lf 16913006716) (lf 167129056116752) (lf 167129056116752)) (node (lf 102762974726248130400632852) (lf 6789167522324991524902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70926889558077)) (node (node (lf 31337759301653) (lf 1135012668878323728) (lf 31337759301653) (lf 31337759301653)) (node (lf 1405189058262908952) (lf 127557509644348) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16980353237) (lf 1153018270220517424) (lf 16980353237) (lf 16980353237)) (lf 3195157))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 8264961087021922041886) (lf 11879637157) (lf 11879637157)) (node (lf 1153027620231119024) (lf 8707800026287440527368) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16712016103)) (node (node (lf 2885902347) (lf 878296495538143256) (lf 2885902347) (lf 2885902347)) (node (lf 34637904994347) (lf 1008901980485681198) (lf 34637904994347) (lf 34637904994347)) (node (lf 1695823) (lf 1071938082557100052) (lf 1695823) (lf 1695823)) (lf 16712114405)) (node (node (lf 14026940559) (lf 136352529055820) (lf 14026940559) (lf 14026940559)) (node (lf 11289920813158002606098) (lf 136354475212896) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2023635) (lf 1153012772662378534) (lf 2023635) (lf 2023635)) (lf 1153060609606910172)) (node (node (lf 972878684850651272) (lf 7379409281792660979736) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953526425) (lf 6272532570977943535624) (lf 12953526425) (lf 12953526425)) (node (lf 843877) (lf 1062947375842558002) (lf 843877) (lf 843877)) (lf 3162407))) (node (node (node (lf 1220741) (lf 3228009) (lf 1220741) (lf 1220741)) (node (lf 12416589961) (lf 10603823134) (lf 12416589961) (lf 12416589961)) (node (lf 8412670170696942895236) (lf 747675607495917582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16846282987)) (node (node (lf 94567664795780) (lf 107215269904414) (lf 94567664795780) (lf 94567664795780)) (node (lf 61027123585063) (lf 113261912113206) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535523155985) (lf 9445498667844487168036) (lf 44535523155985) (lf 44535523155985)) (lf 66528440295481)) (node (node (lf 1220629) (lf 83572547584016) (lf 1220629) (lf 1220629)) (node (lf 12416491669) (lf 950352990869733412) (lf 12416491669) (lf 12416491669)) (node (lf 15101272277) (lf 936842186350624810) (lf 15101272277) (lf 15101272277)) (lf 70926889590881)) (node (node (lf 4228112399) (lf 864786796167675928) (lf 4228112399) (lf 4228112399)) (node (lf 102816351084699) (lf 8560027915313891016712) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 9445831945212029468728) (lf 1990891) (lf 1990891)) (lf 3309873))) (node (node (node (lf 10134610055) (lf 3277173) (lf 10134610055) (lf 10134610055)) (node (lf 90068884532267569981440010) (lf 864793394579718188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259986953) (lf 1062927584633257998) (lf 57729259986953) (lf 57729259986953)) (lf 1135037413930598572)) (node (node (lf 87420906365063) (lf 954870334929666092) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015105904783) (lf 138550948364346) (lf 105015105904783) (lf 105015105904783)) (node (lf 1008921229322158224) (lf 1044925280483246116) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 9445854497302812229816)) (node (node (lf 1237015) (lf 94567664025616) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 1062965521945559082) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810587) (lf 9445669807928862441514) (lf 1810587) (lf 1810587)) (lf 3260675)) (node (node (lf 352291) (lf 1116998270905679896) (lf 352291) (lf 352291)) (node (lf 34638576082975) (lf 9445498652451324379144) (lf 34638576082975) (lf 34638576082975)) (node (lf 7852564517) (lf 1098992666072973372) (lf 7852564517) (lf 7852564517)) (lf 3244349)))) (node (node (node (node (lf 155659) (lf 3440975) (lf 155659) (lf 155659)) (node (lf 10847144912193109418018) (lf 7379472335485979164702) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819325087) (lf 1062924286098374664) (lf 12819325087) (lf 12819325087)) (node (lf 15638257863) (lf 9445795929609149972560) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122371432581) (lf 878301992559493136) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879686315) (lf 9298167914032467279916) (lf 11879686315) (lf 11879686315)) (node (lf 8560262142083443753096) (lf 8781415872393642328084) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2007157)) (node (node (lf 1140973577) (lf 1597632) (lf 1140973577) (lf 1140973577)) (node (lf 12953460911) (lf 138551887888456) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834406084) (lf 792724797909237798) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 114852675792889672658288700)) (node (node (lf 31337759285257) (lf 9664299024) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 130856044576828) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 8707746005082144538672) (lf 778319) (lf 778319)) (lf 3522841))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589991) (lf 102265185058846) (lf 12416589991) (lf 12416589991)) (node (lf 1630403) (lf 8707908112678497615880) (lf 1630403) (lf 1630403)) (lf 15638241481)) (node (node (lf 1663115) (lf 900827138058944536) (lf 1663115) (lf 1663115)) (node (lf 26941189316623) (lf 123156980039726) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967755) (lf 8707908119275567382548) (lf 131405666967755) (lf 131405666967755)) (lf 9298276040563618513108)) (node (node (lf 14026940553) (lf 14228676692) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 950352988990685192) (lf 12282388627) (lf 12282388627)) (node (lf 2023575) (lf 7010555475006696325162) (lf 2023575) (lf 2023575)) (lf 17249034431)) (node (node (lf 1269907) (lf 86871619387416) (lf 1269907) (lf 1269907)) (node (lf 1531963) (lf 7674485120582419595272) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 855785088431390776) (lf 942183) (lf 942183)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 828759099600830600) (lf 123155906297886) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217785703672605851654) (lf 6789167509130851991566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15772246187)) (node (node (lf 25840603766799) (lf 1008913529518686238) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155307) (lf 138550679928886) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750395977) (lf 7010555471708161441828) (lf 53331750395977) (lf 53331750395977)) (lf 70926621024313)) (node (node (lf 1243039678253408260) (lf 6420178585559972954128) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 101167016476820) (lf 1062965521542905892) (lf 101167016476820) (lf 101167016476820)) (node (lf 15101272265) (lf 1098971775351881770) (lf 15101272265) (lf 15101272265)) (lf 17249018081)) (node (node (lf 87421510402190) (lf 7379517368183718068248) (lf 87421510402190) (lf 87421510402190)) (node (lf 1126004372998078618) (lf 747672308961034248) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990819) (lf 1062953972912341052) (lf 1990819) (lf 1990819)) (lf 3227955))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695816810658) (lf 9150422824656682041388) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729796874249) (lf 7674728318260832927758) (lf 57729796874249) (lf 57729796874249)) (lf 1648378493627318318)) (node (node (lf 113810124972175) (lf 11543273516) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458746023) (lf 1117002671636545608) (lf 131404458746023) (lf 131404458746023)) (node (lf 123159329702032) (lf 1153011673150750756) (lf 123159329702032) (lf 123159329702032)) (lf 8389615675)) (node (node (lf 3691241495) (lf 8264925050528321617936) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 950357389721616432) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056395) (lf 9445795908718429044778) (lf 2056395) (lf 2056395)) (lf 3547567)) (node (node (lf 1400995) (lf 954846689524023320) (lf 1400995) (lf 1400995)) (node (lf 1432179319744348190) (lf 7231916385199915925512) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15638241477) (lf 1099005860212703292) (lf 15638241477) (lf 15638241477)) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 94568603549726) (lf 12282355879) (lf 12282355879)) (node (lf 106115691389105) (lf 7231979435594699227144) (lf 106115691389105) (lf 106115691389105)) (lf 9076870068535266164902)) (node (node (lf 13490004101) (lf 954870333050617872) (lf 13490004101) (lf 13490004101)) (node (lf 15906218155) (lf 6863008546213539004462) (lf 15906218155) (lf 15906218155)) (node (lf 13893197963) (lf 8560081965106489327636) (lf 13893197963) (lf 13893197963)) (lf 13724936103172250566740)) (node (node (lf 5435957263) (lf 1008916280780783688) (lf 5435957263) (lf 5435957263)) (node (lf 11879686289) (lf 15033172044) (lf 11879686289) (lf 11879686289)) (node (lf 778329) (lf 828753594928267302) (lf 778329) (lf 778329)) (lf 141304224768237)) (node (node (lf 101715094462601) (lf 123154966773776) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622839) (lf 140746079068220) (lf 16711622839) (lf 16711622839)) (node (lf 106390194929471084095537232) (lf 9002947953457562779696) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3490079))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 15637880999) (lf 927847086958428190) (lf 15637880999) (lf 15637880999)) (node (lf 55531042086981) (lf 9445831918823750402056) (lf 55531042086981) (lf 55531042086981)) (lf 7449976939)) (node (node (lf 11476885643) (lf 13087473688) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060943) (lf 102266795671606) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071971074416656582) (lf 6789167521225479897124) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2040055)) (node (node (lf 1204243) (lf 1117015865977405536) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 936823495659749384) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973385289) (lf 9002803834970951778346) (lf 5973385289) (lf 5973385289)) (lf 16846282943)) (node (node (lf 10671579275) (lf 864785696656031768) (lf 10671579275) (lf 10671579275)) (node (lf 33539064422427) (lf 666607515668217864) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925349) (lf 1062950674377441336) (lf 1925349) (lf 1925349)) (lf 3244331))) (node (node (node (lf 1543577607) (lf 3162479) (lf 1543577607) (lf 1543577607)) (node (lf 1044936280432230536) (lf 138549069316126) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15503843527) (lf 792711603769704462) (lf 15503843527) (lf 15503843527)) (lf 13429788191944845590572)) (node (node (lf 81604190059559036492267526) (lf 13087522846) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 1008911882130292794) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396576851988690042896) (lf 8707655926492527198244) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 113643749955258445145505848)) (node (node (lf 10268876933) (lf 86871082516496) (lf 10268876933) (lf 10268876933)) (node (lf 134152767963284) (lf 950356289807319082) (lf 134152767963284) (lf 134152767963284)) (node (lf 14564270233) (lf 7674728333653995716650) (lf 14564270233) (lf 14564270233)) (lf 141304224751809)) (node (node (lf 855771350710796430) (lf 8264979098121896673304) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 173726931304492) (lf 6789167505832317108232) (lf 173726931304492) (lf 173726931304492)) (node (lf 7315726437) (lf 1044942872669356092) (lf 7315726437) (lf 7315726437)) (lf 3178809))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 9150485875051465343020) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 9445669792535699652622) (lf 128106595147913) (lf 128106595147913)) (lf 13503516619794991923246)) (node (node (lf 113811198697611) (lf 1135014320024813612) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781442908838841073806) (lf 136352327729228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728707) (lf 8707745998485074772004) (lf 1728707) (lf 1728707)) (lf 16980598971)) (node (node (lf 12282175639) (lf 100065222246416) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 1062965522348212272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 8707691961886615994416) (lf 6510321749) (lf 6510321749)) (lf 3260681)) (node (node (lf 1315106069726666786) (lf 8265096191712208519192) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 12953575611) (lf 8781442887394336833544) (lf 12953575611) (lf 12953575611)) (node (lf 15906676901) (lf 1153051255569743932) (lf 15906676901) (lf 15906676901)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 15503646887) (lf 8264925058224903012382) (lf 15503646887) (lf 15503646887)) (node (lf 106115624272048) (lf 7674728314962298044424) (lf 106115624272048) (lf 106115624272048)) (lf 13282196222757368004680)) (node (node (lf 13490135177) (lf 1116999919636250640) (lf 13490135177) (lf 13490135177)) (node (lf 15906218149) (lf 927847088032170030) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114947140) (lf 882786895388966932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16980549875)) (node (node (lf 44533509398537) (lf 116559171977292) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466419) (lf 123159127523406) (lf 1466419) (lf 1466419)) (node (lf 1777863) (lf 936839987327369254) (lf 1777863) (lf 1777863)) (lf 141304224653533)) (node (node (lf 972861642219094152) (lf 138548129792016) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16711688377) (lf 1153037517043269712) (lf 16711688377) (lf 16711688377)) (node (lf 123709823844560) (lf 8781713125362212110384) (lf 123709823844560) (lf 123709823844560)) (lf 3227941))) (node (node (node (lf 1122437) (lf 3309923) (lf 1122437) (lf 1122437)) (node (lf 15637815461) (lf 1116998271308333086) (lf 15637815461) (lf 15637815461)) (node (lf 117111478853765) (lf 738668408241160206) (lf 117111478853765) (lf 117111478853765)) (lf 16040960235)) (node (node (lf 1187973) (lf 878296495940796446) (lf 1187973) (lf 1187973)) (node (lf 34637770743823) (lf 1135012671428460598) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071970524325265550) (lf 7674611236765148987428) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2023655)) (node (node (lf 12013707411) (lf 1135043458626453624) (lf 12013707411) (lf 12013707411)) (node (lf 16443187379) (lf 116008006680590) (lf 16443187379) (lf 16443187379)) (node (lf 6510288921) (lf 8707691958588081111082) (lf 6510288921) (lf 6510288921)) (lf 140754267521214)) (node (node (lf 1269909) (lf 8264916047727113371672) (lf 1269909) (lf 1269909)) (node (lf 105015911276715) (lf 6493992579054663139336) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925351) (lf 9002893914660080746552) (lf 1925351) (lf 1925351)) (lf 3391789))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (node (lf 90067113590792198824411146) (lf 95669054717996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 855761998687207438) (lf 1646665) (lf 1646665)) (lf 138554371817700)) (node (node (lf 81605370723245044522893318) (lf 107215270019116) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403519221903) (lf 9150485882748046737466) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858284177) (lf 8707691955289546227748) (lf 114912858284177) (lf 114912858284177)) (lf 136905641238713)) (node (node (lf 1220741) (lf 6715389541134645952528) (lf 1220741) (lf 1220741)) (node (lf 34638441930791) (lf 950363986388828202) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825608356753915930) (lf 8560226092389193351210) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162371)) (node (node (lf 6509764625) (lf 927847086555775000) (lf 6509764625) (lf 6509764625)) (node (lf 173731159187500) (lf 7674611221371986198536) (lf 173731159187500) (lf 173731159187500)) (node (lf 7852630117) (lf 1153029265336860732) (lf 7852630117) (lf 7852630117)) (lf 3506491))) (node (node (node (lf 9740205143287027277830) (lf 3391869) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 33538124898341) (lf 1135001672419475500) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 738671706776043540) (lf 128106595131529) (lf 128106595131529)) (lf 16040911023)) (node (node (lf 113811198828687) (lf 1008913531129298998) (lf 113811198828687) (lf 113811198828687)) (node (lf 1369121227842879504) (lf 15033958496) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 64327672045589) (lf 8707908128071660404772) (lf 64327672045589) (lf 64327672045589)) (lf 16846315707)) (node (node (lf 12282224791) (lf 927847086018904080) (lf 12282224791) (lf 12282224791)) (node (lf 1515577) (lf 116010825252920) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 1044931877553012784) (lf 8389369933) (lf 8389369933)) (lf 3244303)) (node (node (lf 1417381) (lf 9150593950447406153752) (lf 1417381) (lf 1417381)) (node (lf 106115691307167) (lf 7674674271766769500168) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892455) (lf 8560172060188781084734) (lf 1892455) (lf 1892455)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p31336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30ac5fd8bff0bca1a1c19487cb0f9a1d843b188630f523b4434986cd184a08b45e8835d04193b4638186609d8b012421684490cce058c3568ec49d9f0d6c1ae8c1905c22f42766c64d0ae93b2e75183049d9304545d74ec789fa140475f8c1e9d8b10b4224866700a2161c2a485128f0b1a1c09d814d06521e14761c8790f951e3e1d983d68edf1dbc3c74ec186762fea434c695029a1dae3b588688e5718dc30086570b66213c43c88368e471c8c2b2872a9d7f10b42244ebd80de14c275dc6f90d193ae642e88669d6f195c18088511d6b21ec3e14eb385461e2c5f881eb05620abc42acc29175e02cc1e6476d8eda2152758c8790f4d3abe3b287aa908316cc3b688408f3321743cc4ead8c720982755c65f1d53190432185749d4f2f7c5f88e57054e0dbc60c4ea586023a8e3d388790f813a863e083029d371ea4741c87b0f691e2e113878a9cf30ecc6054e6b859a09ba3c5c78b1815308e15c8e9b17bd1e2e7358c190f1630ac73c83b1184539e673c8e8317bd3a7e3b487d09d3b06cc1e74e9b85460b1c1628e689d072f4414c823b17fe39ac60c835f0f1630ac0f28e83177207ac056823f068630945fd860702760c8c3e687630f52083c15182c71d2f09c43258c289cf308ec5ff8e6b18322f441af878b185607947418bb905720ecc11f8343184a2fec303813b041e3a2c1914e6b8f1630ac7358c0b184e3a5c5ef82830c722f440f28e83177208ec5ff834317f604ec1ae83b506461f3c3b287b71cf2099274bc78b18562f44741829904762ffc0f582cf009208fc1a18c2517f60d740568bb917f604ec30381e5166a09c413685c90c9e192c1d783c318520c8c3e687630f52083c24782c900a62ebc01781450a5a073425b810a9cd739ac6054e959c320522735c78b185617ec14c81eb166a3a5c5ef878b18560a641a18bfb076a2f440f2823b17fe0d747418bb902760c8c3e687630f5208fc61286071d361b3c616841b1d2a39aa74dc78b18562f440f28e83177208ec5ff834317f604ec1ae83b506460e1474cc7cb10f21f5a74bc645059e198413782710e421c641e18c3698470d0c5fd478b97a21e2c611823f1849308e14c823b17fe0d7c60c8c0b03ca181c61187030e161c1c6138c2d0bee106c33086350c7e19146148bdf057a3a545d780a51cca1ea43b187b504ce0f541314e9585b63a4e092831c984708ec5ff86cd0bb2181c611861a80a310b402885fd08893a463998c289d1f13f42808c1f1d0f10b402885fd088d308e11d8bff0d9a17647418bb9108a1d8c432869709fa140460f8849885a01442fe84488f172f447418bb904762ffc11f8c250bb21b34303878b09fa140460f842d00a217f4223845f0c3e21243b487db1d0d1e2e5e8823f184a181c11d8bff0d9a17647418bb90f16307c21680510bfa308c30f845f0889308e0f28843108a1d843b187a70f0e123c000800b02991e2e7418bb9007610cc215823f184a181c11d8bff0d9a17640f2878b0ec21e9c1078e870fb21d8c3fc88650876308c34b4e879d0e2ffa611c2990e06308c613870b1815308e2fb86610c7e1914611478b8bb2210c30d476b8ed61e2a746c8790f653a1e70c83869d070a6411d8bff1d0e309c2fb8227047e0d041a68bd1184a302c5fd8c2b03ca181c1ae85d90d0e3a0c38186610c7e19146148bdf057a0ed410783251d171ea4744c87b0f993a1e1a0834d18162fec615870b0bbe3a0a742c0ad04e53a0e34381e904762ffc113823f17a230941ae86cd0d26218c3b087a70f96123c740c00b064d39fe2a48e7d8b12144a3fdc86b0ff539ee167826c9cf302945d781250532028c73bc049018d39d61a48c2a9ce71e9c3b087d7070939c64298e6f90d61e7a736c64f017209ca735ce65175d20ee3b2883b0b6539a65d78c290166399e32582708cd316042a3859e8ccb19942db86689ccb079c02e82bb04211e4644387908213182c3194107820e007c0844e639cca398c4c784c3132139964c58b09098e2c2a731c4d109962c4272fc6c91cbd398602c86070421397e3828b2a9cbb095c12785f10c6530de05c8574980b1a2c2f686ae980730dc60286c9180530de36786cd186d396e1cd84289cb302cc32282749caf2f445f882a517bd39562a784e30b3d394e0738e509847394c15e8c2908d2308a729cbdf08d22f72728c1ad039d11f61728e4e88e711f423985309c9f192c3414e4d877e0ce42e382749c9719341384e4987a61c0638086ff0ba538ae71581d71c8f06dc017448f8c0e084a244c48f0a3e1222722c42d0a1a17e42244e43885a17f40b184489c83192432385749c7f06bc0d8802e9c7b155c0d24819905e188e44088188c43188c2d386209c77220441744a18922128271cc497097d1cd629887350ae938de13483d09c6b114425e4e338dfa1cfa718c6f70e510f363258274834f09b413881b30c9a193c2ba419d834e148c0ce43cb879a15cc1e54e2f8c72195a716c6010c7619c2715c179036a075a714c6790cf60412713c2f1044938962f686329c47030c3314e218cb619742e94e1f8372074270ec09f09152c062a283810da528fe51f8b0103ba26122adca3f1602076c4f3451789e6145c2ad85069c3706b40e84e19977206345ff453f8af21634269853f0b2d02ae05580af0ae9385e0f382c10766098270ac1e303f1) (ReplayFast.packedGroup 6 0xbbc52f4335865200345ef878b17e207ac19a4761801a2f7c3c58bf1054e39e43b047cb8f162fc40068bdf17f60ed43b082a7037a30623b0c78b17e200345ef81e7000e098447787b287b718fc33041bd840a080c194800d17be001c3c58bf103d60a8c15582a918522ebc3098069044a29b41f888df1c9206ee0de81bb005d0cd615582a918522ebc30980691c4d0ca619a833b17f600343c58e5706521ecc3b087c1000e0c045f8432997a20cd41218c250c0e00343c58e5717be001c74081e704c2097c2d88009001e08447458328866b00343c58e5717a22f7c0f3800717fe0cd41ed8bfb06ba083c3d487630f6a1f3460583b50f0a16c413043db866a00343c58e5717a22f7c0038c0b068630ac1ed8c270c721c2c3f185de87b71e2c12b85f107b618fc3b2c1ff0cc50f6e614878b17e2003472b81ff000e2f7c5e883350c76177c3b087c105fe04341ed8e768bbf079c3d387b304220024131433583fe0cd43c58bd10c1230a42d68bff001a395c5ef81e7000e2fc42ef826104c639e400480a5183208345d782f30f4e296c52c876107f61f043eb8a0705fe07641c145df8f162ffc19a8bd1001a395c5ef81e70f661ed43b087630fae1ea41c1820d00121d945fd83411c310cd60f5878b04ae17c45e88609185217fc2d685a717fe003472b800717e20d745fd8343181630ac2ef802d066a174c31f87cb184d1f8e3b087e307bd177e006878b1cae2ffc2d68bd10c1230a41af8c1917be079c00385df0ec21ecc13180a5175e0bcc399842914b5177e3c58bff04ae17c45e8835d17f6302c1a18c2b06b21f8c76743db87b6216476043db9d0a21645fd81ff07b6009c006878b1cae2f445ef81e704ae17c41a18c0b18563a5c3d987610fc6177c3048c291d8a2ebc02e820d06b23b3e00381eb07ae0f7c1d7870b0672309c2e38ed09d8b00345ef800705e63ace3c78c188bbf00347428bd10bbe2f7a74bce8507b6028c006878b1cae2f445ef81e7000e097c1318e790b5a18ec60c8e651d1f30a41798bae9d0b21645fd81ff0146005c006878b1cae2f7c0f380070f4e1ea43b0876310c61ed413185a90b6218d431c8c270bee0d041a18bb918563b44763869490b3028c006878b1cae2f7c0f3800710b21ea43b187b504be3a061da8c0a90b3028c3b283db001a1e2c72b8bd117be079c003820f1cca0d8c5d78c1905e630a431d82630f6a1d8c42c866e8ecb00343c58e5717a22f7c0f380070b5a16bc3038263184a1ed43db82430ec61d945ff87a90f9e0d74740820c9cd3221c43643db83fe0f6a3afc63b18511cae3858c268bbf39940548bae87b71e2c0068e5701522ebc003878b17e2045409a895c80271d7c009400d815a0f6c60c800d17a20b840ff80070f162fc40f5826d04e2192c6148a7114be0fc415b8b35175d00361ed8c1903fe00345ff80070f162fc40f5872b06ba2fec1df834318163acc61580ad04e618d43228c270bbe1f2e3858eb68e5702b40f283db183200345ff80070f162fc43e582a305ce2ebc752872a91df1d843e083008f970f6c60c81ff000e1e2c5f881eb04da09c43258c290562296c1f88a5887b707fc0068bff0f162fc40f587cb0ec21e9c1ed8bd103ca0ab41af8ed5041e0834304805d1cd10f6e1ed80ad03fe001c3c58bf103d6299473a821711dd39d652f821714c90f6e1168c2507c208140ff800d17fe001c3c5835b17f60d0c6058c2b0d9a0f6c613870b14e22a44549875708412cd6171806904e216fc11248ef856a3a5a3e5c0ad0f82001c3c58bf10f96192c61487ed856a0c023e5c7e303fe001c0f58273075e0f5c605478583ca0d74192472b85463b5402e8c190f0a084234bc7a710f23a82006c6970c96003234bc22917a207941218c25000e30a40ff83490676302c6158bfb0bb21a1c0068645184e1c2c477872a801b00340ff83af03d63a12006cec1001a1a5a3b4c86b0fcd1d9e2c587288d2f08a45e881e506920d1c6158bb90d0e04ec194400d84522f441218c250c0e1f343b187a901961e2c5f881eb001a0abc1588baf185202cc32581ff04e100360068e74839b0734080400d84522f443e687630f5207941218c250c0e084402e8baf0166003406587d10ed220f43e587610fc6001c0f585d90d0e16cc31a8271052a302c61380cd8e160f72065c1e50546083c108836300ba30641738bae800f1e2c5f880070bee309c1448c0a800f09dc3c58bf103d62cd4605827b05122f7c61380ad0c8a09cc13883af05463b1460f800708561a5c615834d06920d0c5dc8bff17f607a409d8e8f17a20b841718c19175e0d6c19187cb0f9a1f443b087630ed21f043f68767060a0fac06580cd00253a3e0f482a306ba0c8c3e687630f523b541078c190f0b18241748c288d2f09dc605878b17e20a24613827b17be19140f580ad04e60ebc13882a3166a3b1460f800707b62ffc114824306760d1c5e8848917f62ee40f28e8f0f090f6e59a80ad0c8a3b1460f85e503d609cc1d7827100920f6c3b087a70f963b3c5fd8341077e2ee460c8ec71daa2f441168ed3184a2114366876310ca3b4434b4ed5854607941af820f041a182402e8c2905d62eba769c22d05ca309461486cd0c02186a767c1e90d0e3b3c19243db815a19140f58273075e1f8c76883da800f0004002800700762ee41a68341068e)) (q (ReplayFast.packedGroup 6 0x78c3d387a910f221ec3cd87b503ee16a43ea43b7800e2f1413b81e318320d7c6058e8510f21e6c0fac1f7076e07d42f18c2b0772309a1eec3dd051e2f7c2248c290e6630b413b8007178a078c14e8c270bc607dc3ce887b0fb21f8a224c007178a09dc0f1863b057a18242ef820f10f21ea43cd887b0f6a098c0018ed887bb0b6c18a83dd1d220a3c5ef82770c760af42ef88790f36271c02f8007178a078c70c81f7068a39da1eecc2d062a0d6402f8bff000e2f1413b89e50702386476e83af181611241db870707b91fa642e87e89dbb04fc0f88007178a0ce4342868b1856302c2f383b70e0e1e8475c86929c531bc439247e380be2ffc1c283830d963864224c3451855050e13b829d184e302c0a1835908911f5605282bb04c511260038bc503c6178c02f8bff03ee1e7c43587e70f3a21ec3ec83831c320d143f18c2a828709dc1478bdf0c6a3b745e8805f17fe001c5e281e3053a309c2f18c0b03ee1e6c43c85df18521e9c3d9844918321e7c43587e70b8e07c418a831706120f5c1d78339082a009c0a18141039e171c0f8840f0faa38a22efc2bd0bbd3b8609b813f1d29177e30485de9dbf18243374e95800e2f145dc80391d2911261af84489dbb001c5e2829d184e178c1478bdf04ee078c0fb8c0b0c6a09dc0038bc503c61e6c43c87b31dba09941d78eda9dbb1e6c43c87b3181616fc13b81f1014602945d78069024a0b5c112836f18321d8c7148c289db718d40038bc503c6099413183b3054630641b787e49db309dc0038bc51daf078c0fa4ed38b02144a768c5550c621ba2767c1e3058e083a763c2cd059e2f4476a8c189d8b16142d14e178166385a760c5f31d4f162c3924e9790f21e6c0fd4e858f4e1ecc22443eb800e2f1413f81e30ec6097c61480a505be2eba19ec5ad042903360928baf038e0faa02fc007178a017c61380cd029b0a2c60540cd800e2f1419e805f184e001c5e2833f1856179c0a683af03c607f43cf886b0fce03346054e819d1a1e6a02fc14d0366017a73cc29d0cc91ffe41587fe9c2f0b44138405f80be0a7470b46ed8e06197c2f98c2b0e661bb273bc5e71855395e05682709c933ac43cd4e2f800e2f140f182a305ba1d7c130433d80720cf45dc4e178cca162c19e81c287bb1e7c43587e707b921662c581c2829b017c0f88007178a302c0a6836984fe0a2c5ef8c27015a191470b414d800e2f1419f8c2b0bce0cf45dc80391816017c0f881e303fa1e6c43c87a70f6621640a6833906b20da41b58c1917a211245ef828f015a385c1368c230c960b446148baf0c121f2e02e821488930ae41d9826104be16b40048214829b001c5e281e30bce00e40fe87a110ba1e240f88137029a00b400c802709fa140460f84490f962f7a224ce170b6e11223e5c501183e001c5e281e30bce00e40fe879f10d6214c71785f50f9538be2808c1f09fa00b400c844890b30cfc615833d1772302c02f85b90b8e17343428e2f184e21643818e45853a198242cc33d17720cfc61585b90d0a001c5e281e30bce00e40fe87a110ba219c42c4e2f800e2f140f185e7007207f43d0885d10ce1c2c34a84fd0a02307c02584489c2f0a3c1394b3788aa00ba42cc6950a022162376c707185913fe21585010875017e5f8805f181613fc3cf886b0fce001c5e282850dd92cce3db886b0f3e07da52fc683038a129c06f47e583e216fc2e382250fab008419c47638c76385a02fcbf100be0dac1948007178a302c14284ff0ec31e7475a8300865307c415183290e57007c01382250b820ce2194c2a303e21cac112802100d20ce45d785c705520ca2395c2a30b7e184c13a8c2905562f7a02fcbf103e22f4402f82a3055e395c15882ad175e30a460c80b30c960efc13a405f97e2017c43c879b181613fe0038bc5050a0edc19f8c2a877317cc0038bc5006200f401c8c1f177210b42868448876f078c2f381f680bf2f445f8837f063e07c40038bc503c61e9c3d9833d067e2ee46058c2b00720a140fa879f10d6214c3b1872b17be1d841dc83b3076e30643f2805f0e0e30b43998c290c1218ec2ef405f800e2f140f1803903ea1e8442e88670bce2cdc5998a5f04c616b42d8863d041e0844349869500be1acc27f83650abe1f54440882894bf001c5e285e703c6002410885af0c0e1a5461285010bd6216660f804b1d8d1f960038bc50bce2fc414287cb984e1c2c717472b800e2f140f18bf118160a1401c81f50f3e21ac42985e70fca192c322872b0f951f966058007178a078c5f88285007207d43cf886b0fce02b41398297184e1f8e38583de8f97309c614878b8c6e195a3b1c007178a078c5f88285177200e40fa879f10d61f9c37647618f661e9c130825f0b5a002410846ed875e0f5a19ac79f10d61f9c1eb432984ea2f7a12ec5490a6106f60f185dd03f900360278e44800f07fc376800d17be1e2c5f8800704ba0a9c19a8c191d4e06f2003cc0b000e1e2c5f88301001a2f7c1948c1907661bb431c8c270bee18d400387c30ec61f9476883d886530ca40068bdf0dda18ec3f18c288ddb0ca41168c2514be18046148c0b0f961d8442c8c188dcb1b9429086ec94bf302c194822d184a08a45ff80070f162fc43e5834318561764366876118320dbc19a8a598602186c477c7c5108f21ac423485986520dbc19a87e3800e) (ReplayFast.packedGroup 6 0x37c13f8bdf05a20b345d78bd100ba0d8c3f1821481bf003c5fd8007178a017c60c83b10546078c0fe879b10f21e9c3d982610f1e2f7c5e882d106c61f2c5d740cb842a0024133405f800e2f140f1805f17a20b5417082ef05da2fc45ef8c29175e09e412f814280bf302c0658bdf000e2f1413f80cb00be2f7a065c00f17f6001c5e282cf05d22fc4614860901961e9c43c879b0dda07d202fc1f50f3621e40038bc5076e1124747400f800e003c02f80df049d0ca6023802e854f0ac476f40df8bbe1f640fa87a110ba219c3cd88790f66003c5f8805f17fe07c40038bc503c60a9c60c836f06520f743f287090fce09d45d78bdf014a050c1318c290b5216c431c8613184e0894010825906721ccc2f5868b185a30ac32f870301bd0f761538c190fb207d43cd88790f66001c5e281e305c20bbc17683dd17bd1f9e1328258854f0a9c3ecc00f17e2001c5e286ed850a302a153c00f17e2177c153835906521f9a153c00f17e2177c0038bc503e2078c15382a30dda2f7c3b18c270bc60a1c180879f03ed1d8e32280ad052e09ca376c2a70546003c5f88007178a09e40fa879b0f3a21e443d87b30f860bfc37682f11d911bb65f88007178a09e4614876318150a9e0078bf10dda2f7c153805f17fe001c5e2827903ea1e7443d87c305fe1f641c1879b10f21fac0ec83ee8ddb1bb405685df001e2fc40f8826d04ee1f9e3b081f48f3f3ad43ce46ed8bbe003c5f881f1056a0acc42a45df800e2f140078bf1075e302c14286ec86d30d7c3048ece84cb18442ef425f8f6e21ac3cf81f4819b02dc2ba400f83e2097c00783691815003e0f8800f019a097c1e08bdf04ca302a1e0c0ad1cf509960fa879b10f21ecc066826505ba1d7c1e0426584ca02a409280cd001e0c74395840302011cae00a80c684cb0994613825f03ea1e6c43c87b3019a003c0f88007178a078c5d780a508922f441b78edb028630a4309822500420ce42dc86628e1307c4395426583ea1e6c43c87b3019a07c40038bc503c618e41e08265003e028c05487ef04c50f060038bc503c60a8c16d8263014a2eba132c05f001e09945d78125018e011c70c819d1381099631c825f03ea1e6c43c87b3019a07c40038bc503c60294224826317a20b0c1b782331852309430982250042297a12fc0cd001e017c0038bc503c60ebc1df8bdf181609fc0fa879b10f21ecc717825f184e18e4384826484bf03341df8bdf000e2f14605827f075e017c0fa879b10f21ecc717800f03c60f0412f8709814602943f38bae878303341e083bf17be003c02f81f105461c2400f80a90fdf2ebc16182bb18522f44309836f04491c261518007178a302c13f87e7175e0b0c384863f18511f9e09280c7002a011c08083f51c3206744db4709858630a433286630e663b02165c5f30e49033600781f1000e2f1438480cd0546302c145827f184e2f7c3228e56819b0b2c38483af1832003c02f8bff03e2001c5e28c0b051609fc6138bdf0c8a02b413882cd1d8e1f9c5e887ab06be21ac3f780cc8fcf1c24007805f17fe07c40038bc503c602b460580c7051600c40258c27183e19142f482711d8e1f8e74b87a68f1f0a8c16683eb17bd1c2616583af0e111da63b4879e8e13302c376c33503e91b2e0c2838886e31adc29842cb9832003c02f8bff03e2001c365825518160da40fa879b10f21e9c1658a6711be0ecc5ef8ec71cd609b452d87e5003e005c05983e706e238ac50642cb83e20da40fa879f10d61f9c165878f17bd0b2e187805f000e1b2c12a800f03e239ac136864b0fca02cc6148359175e0b2c73a46cb84662f4460581f1001e308c02f8bff06be001c5e281e306d207d43cd88790f4e3a141078bdf0c123b54614864b04dd177e034822486d3001c1b48bc4801f003c1478bde81bf1b2c349400f801e09dc5e88c0b03ea1e6c43c83b71852037c616879f10d61f9c13b829d184e1c241ef43b78c76177a06fc05f17fe003c5e88733076d003e0038bc504ee078c0fa879b10f21ecc06f8613001e0f766148baf028718ec16180a504c5037e06f8185181609dc0038bc503ea1e7443d87d902861e6c43c877d0f6608cc6128309062a07c40f182250042014c0348baf014a0f7460c87e3058630a452f83af04ca18d431c86ed184d297e02f800703e20ce4345873306ae30b46018edc8fc702940038bc503c6097c13183af0c6a18ec20a8a5f18510f7605283e1057e1f8a0a1c05f17fe0d641c140df83e20f745e880df00d20b5c1478bdf04ee302c0fa879f10d61f9c007822506de3aca007c06900be07d43d0885d0f121e6c43c87b30b82170c10f8613185218ec770805f03e2001c5e281e306720ebc13280a3001e00bc0238e9481bf0f745e88143051e2f7c0f88baf01be0a8c15f82c3183230a41b78613044a0c54037868309721ccc39b8563181630b43768c270e4e1c2458346ed84ee07d43cf886b0fce1bb41ef40df851e2f7c05283dd17a2050c13b81f1000e2f140f18c0b0fc60b541b781f50f3621e43d9877d04c6097c31d83af1852184c3418225094e0c5402980df038a10520fac007178a078c0fa47e384ee001c5e281e318320ecc12f87b710d61e7c0fb85e3053a309a1eec28f17be09dc02f8bff000e2f141db83dd175e112602e82bb03c6112410885a70b5a07dc74087d48893))) (q (q (ReplayFast.packedGroup 6 0x3b762c484f502c63b7277ec1ad1df71f2c77cc85902a6057c441c0bb005d207629781a08fbb1f743c940e7903a220a070c0e101ce00ba77bc6f50de6174a77ac5671de715cc394480590e62012778c1730136067a3e7c86b0f9d0e6635d83990dd5296e22884df14b521fe2a6887e829b10440a6450589e61412777c7491ddb1adc373487f8d5a21fa41ac52d033d207641a881c8f6707bc3d94eeb8a4614bc3734ee98d561ca2773c749136f1adc39e487f89ea161c4db437786ee21fa5ffced30da50ca60a9832882cb05945ff4ee58b0e1ca273dc4f50b12058c73d4377910221ba1bac3750a5e0dda771c6c11ccf1d347334ee18aca159c1e74edf89e61a442834edd8d5a144a76dc0e9026907d620481f49853154c0bb838f18513b6625981069dab026c71e4ed38c4621ba767c08f010600ba764c1ad1d8f05fc20881d09cff13d473f47dd91021f7275dc4f3086a140a74bc5531d2d3ad601f80c69cd339a41b247d3910e1f4a759c86f0da53a6e2c28e978ea616823e8c585035a05cc2a98e1b1ca2168420c87d103851e5e2c487969d2b19ec7454e699cd21f4a748c1b310b13a3e0a9802e9043221c410851a9d171af435f85d29d0b18fc2f986629d032f44201852f0e7939f627a8e7c9cf715342894e778a9e167273ac147038539ae0ac8858902321844084e678de21cf272bc6ad0b0e1c92729c39d033938ee1ce84289c5f1d643804e2b881e387a70cc74b0e03160c2d041578e02055a3e6c1ad0f990cde0ac819c82af10141e783d1066e055a616c0ab005d30ae05d8150985305640d04c258aa21d7a611c52f18330fd470f4c0389ea3b4a35ac6b90d6a174a5ffc155005d2fee2c586f70e492fc6201873d0ae607425e8c4031c352ee637d86f90ba52cce27c8eba94cf0b0c6c14a5f8dfa103c3a14a5b81de12e2506c4f50a25143e27a850e906720d441949b782b6144a46fc63f00bd219e22a853090ab160c39247ef8cf619fc2e947e78d361a9c2e947e38b161c9a3ecc55903411f460d280a900c605423e6c3fb02fe07423dac5590f691f2e0be8e52836f06dc07081ce8f7316140e147b582b2068405f80bb02e205d401746ed8aa21bb23d9c64504e11eae07080bf005d1e9e0ac81c28f2f056c0e1415784d6174a0a8c15702a200ba3c7c5850e9f15443a785a08ebf16142d0475b88a212323aac88110fd1bb62c2875b0b41101e203817f1c3d1a6637e86b70ea20fdc39e43358aa20cd22efc1730341123e305873a87d738ec43f43b982ee06821b1c6990d42174a19ec8350f2d0cd62c187550b4107e601e81f884bf15242c48510842b02b41728e6683fb01ec0fdc7a710f21dc20fac6fd029b1b0439e40cb8bb21b2430d400f800e2f140658bf10dda07d4605800f0669037e2d385a90cdd017e2f58662801f017c60c800f03fa2fea065c05f18320a8c0078bfb000e2f140f180df1856179c34380cb07762f7c16882cd05a62ebc5e88c2900ba0d8c30482150f4e1ea443c887b0f361f34193800503f5032e0078bfb01be30ac3438007178a017c60c82a303c605345ef80cb17a20b5c12f8baf014a099c3db886b0f9e0c941ad822f17fd032e0a68bdf001e2fec06f8c2b0d0e001c5e2805f18320a8c0f18363064a1f4442e87ad0f720cf45d782df185218ec30480ca867b029402e833d04cd05360078bfb01be30ac3438007178a017c60c82a303c60b4416682d3175e2f44614836300ba18241928e8b0429037e0038bc50772037c2ea85e3184e05341eec2910c8a198a0a6c3b901be017c60c800f17f6001c5e28bdf07760fac5d782d717a20f741b187b710d605321eec05f1832003c5fd83bb05460f720a6c5ab03c605321f5c05f07d6001c5e283b901be177461280c904660be21f5c3b901be169c02f8c190546003c5fd8007178a078c16982d905be2f7c5e88baf07760d8c02e80a5042a3a6c13343b980be3064151800f17f6001c5e281e30b5a097c5e88363077230a416982df17be2ebc1dd805d042a1ea443d87b507bb0fac60543b9801e2fec02f8c1903fa0a8c0038bc503c6097c5e885ad001e2fec02f8c1906c618ec5ef82d1175e017410a87a910f61f342d8832484bf0b3416c875f17bd037e02f8c19001e2fec06f825f06c62f4416c8c290c0208cc612425f80be3064151800f17f6001c5e281e304be30a416982d905be2f7c5e88baf0776017405282670f6e21ac3d5820c84bf16bc02f8c190546003c5fd8007178a078c3048bd1059a0b5c5ef8baf0776029413387b710d605363e7832481bf097c613814d01be30a20a6c05f18320a8c0078bfb000e2f140f182d305b20b7c5ef8bd1175e0ee41b1805d0f6e3abc10a40df84be309c02f8c190546003c5fd8007178a037c43d879d0f6a1f341dc8bdf029a07f61d88c0a829b001c5e2814d001e2fec02f8c19059a2f441b18007178a078c191800503f90ee60f183bb05023ab206fc7a900be30640038bc501be30941248bff06d208cc5e840df8f52097c6138007178a0ee45ff8c0b01be00e41a58bb88773017c60c82a3001e2fec0038bc503c63b1c5ef83bb05022ccc75643b783c607ea130c7ab10d6216c33740df80be30640078bfb000e2f140f180df04fe2f7c16882cd175e2f4402e83630fc6123a12fc3b900be3064151800f17f6001c5e281e31816) (ReplayFast.packedGroup 6 0xa1c1428d4a88c309fc1408d80832b13cc2308817103e188c410876f10de065423386d48a13013c75f446381e204d2230c4f30a2e142423181950f1a1dbc410887708c1118e231846d104221b436a4fd98af6141a307c48108ea14c2306c60f0c1a14c27ebc9fd1362293a7eac1db14a93f4e50c81db13852c560f3827903f1275e13f82851a711da60fb83df8ed20f7a4bcca2d13ae07644bc49b183b2265a4a4c9b1129127fe2be857f162926c67e989b103ba27fa7e9c1df03b229424a4c94912b2076c4cc44a1886a12827e8c2970f653f3e29c86910afa3d6a7e6c30f08493c1e2b98f06887f3a0c3e1425f83663e820b0c43f02c2097a7e5c38114113f2634886d29f8f18441124fc5802e0282282c5370a093f0e059802e90a302cc42847958c960b9413844ab8f2a12aa7e0c0ad04e13efe26984d514e5399e7d5858b0e9a1bc439385f303660fdc71983d11cce18fc0f785271d163ef621885749f7717ec3574fb98736095a230c4610da93ede31686e49f6b182c5dc4fb38a5e075a7d8cbb90e753ebe314862f0ba53eb610c824e9f571d347d4c6f11d4d3e9e31f85d29f4b1d447764fa383660cb47d0c6fd079d3e7e31886ea9f3b38547cdc8010f493e662a9875e9f2f19f433c85d29f2b17d42224f938aa6386243ec03f1e9d203643e870c894b140c40684a4894315ec250880d0a053e46377855e900f201c2514885874206823f0c7e111093e3e2a6815b0b12144450685f90742067404984449f1b0e840ce4f8b8dfa1d0a7c4c52b09193e1e22884b69f0b1484297819e9f07012c2214f8180963dfe2fc84469e4b15dc29a84cf086a3c9207cc0eb005d03ce07980f9005d3df62c58ef28feb01a43fa4ef39de621627bdce3f03853bbe2ac83ad0d4a3bba7bcc09903393dde3a486f11eeb1adc39d4f73813206927b8c62d0ba53dbe0b98e509edb15840e14c05869e30141ab4f6b80963afa7b1c1591ec53da60ba8f109ecf149c2ba4f6588a213aa7b1c3a503393d8603282509ebf14ac25f4f5d80963cda7adcbff0a0d3d660b185109eaf012c2224f55835a3d4e0b18f4c81cf039c3864f5181f639427a7c0a9018d3d362c481c29e9714bc0e84f498a9e167a2aec4a30aba1c327a3c34b03853d1602280a09e871b0420887429e7b06cc37b8f3c9e83018c0504f3f881e3c9e37e873c902306cc37e8f268f2b20443ca486780ce219a79ec7270e4a15d42f986430cc53cee32984a49e7314ac3754f378156031a79ac83d10890f261e485749c4b17b4712832f8b821aba0bdc17b065d3cce01f80c7003e0282798ce41096a1262797cef70e493cb630d882510893cae02284429e53161472a48618302218240cc8190a05206e04e85550c621aa2282c4350a0a127c406c80d10353c9e39d84af0ae93c0e05d80bf1e053c962828623105e165a790c7cb1e413c8e0b186ae9e4302fc09380bb1e053c7e0bc802e9e3b02fc71f432f865e051278dc5f908893b4e76985029e33160c3a585a29e0b16142cf4ead9c2a1e7c1834e4d835a1f2c0aa4e438aee1d1c34885971032141a713c17902892cd60488f04904f1bc439f444f889e209a443c5ef088922063a38691160121ee378873a90f30d04116837a90e718c424448718bde1102435c041008a1442432c5f30bea1b8c295848490c305ec017485f8c7e198a0d3c1ef034d21760248e4290af07c472641f98bd207e2428c1ef16691e2e2eb878a87830a3c1e047d583ca1f52426c1e71d5908360f2820c8feb07b4713432b83d20caa193c1e9064d0c960f48324864707a4191421183ca0842107c1e5041d098e0f3826284cf079c1334439885610e221dc42b087510f6215843c8a1313cc28441f783c607da283c4f30a0d140e27985028b2f16342cb41c98b220722256c58f095912ae2c784aa8fc31fd43f0477590d61dd2412c87b104920fe43d88648ff321ec3fc478790f61e1a3cec87b0f3920f643d8850901b2184406451b90e6146a41cc87310e1208e44088229013220440447bf91021efa2afc8870abd1fce3f9885e90571fcc42648018fe62002227c82b089d205641588148f0720ac3c1477990561de23f8c85d0fe11f6e42e87da8f1321743c4482990f220a2009c879002520de43c88568fd721e43f5477d90f21df22d9c83d0b6520a641b85b2904f20fc2d94825907216ca2afc8270abd208e414855e8a37209428d48039046146a227c803089d3c5e303821383ca084a78ac1ad02e60742580c6b316010e662ac83989de3155c778425f89ea097a132c1ed04c9050e0f381429c2f07bc70b421583de085272cc1ef1cb111f6309847c9c9707bc72543cd83de0f32220c42d0881111e21684468d1b13e4346414589f60512112c1ed044909b60f7826c8a2b13d428a451189ea144224cc4310931110e2168442888b10b4222445d885e117213ac1ef04e909be0f7826e84e707bc139427183de09c25e2c00717890ce60f883389dcf1bc47734ee387fa3b8a599c6bd16651d8e0f787629cdb07bc7364f13817e02ec788c02f02a205c40cf4f0f8b0a3c362a785a09e171f9c3724f098d6e1baa289c54b0b1213d40b185129e0f15940e14f058f9602ec0918f03805e3c060bc8e508d53114426f848c8a271aa42894eff81da06e420581d2891f1afc24741558b12070c0b081551105)) (q (ReplayFast.packedGroup 6 0x24421b8c4f7085e15641b840ed835a03b2890c1db117d447e25f84e48a671bc4299511d9ac2365413d8de28a6714cc2c5874d0e4d446e0ac8f78a233415449e50fd8afe157282ac9250caa23c27d0c1b307ee3e8274bc39d083d38262c490549c0f1d4c7cc4dbf9b7e22740ec85851d2e22da6dfc6ed032a1d4c6df4581885a151c2c08f589b7f40dc7ed85bb0b8618cc2e686af085a24e4492891b127a24bc21a86911c0e3824367839b1b7d0c6618c84289de70eac35b875120ed039e34880e6912f0eac2ac8fa49127162c0b186ad1de506563a6858b0b9216ec0ca8e3b02b2070c2b98727053a198a0cac6f1032a162c39385338b9216ec71141958b1600740158195038615cc39380c7053a396a0cad1170b163c347178533028e058c37887250d1e22dc87e859102d2076444b889f11260654771888e832b1acc1c08194a22f445c44c81d91165445e0ed81dd111144562b98726a2271bc43935111885a10bc2ab848aa21f22740ee8934a083410449a43c3878615d2886d05b0541442e37b8726a2130ea421451078b1610c427b910583661bdc2ba51039af631841548d44a0ab153482a51018de210c427b858b035a15d287fc42d085e026c2ab8486a1fb1a947d550fb8806108a288c5890a2143e60ed88baa1ef156427b842f0d7605dc29850f583b622e2879c69907fa0ce2878c8cf03b22262877c0e521db125c25c50eb8d46197c320873aa1d314d42cb40e78afa039c28350e78b021442286c50d088d43962068f269ee3189c7b84e438a7a390a835c0b30c9641aa871c745085143860ec89649283076c0ee8940a1bf077c4a64fd1815a3f441f98762a1bb005400f80c6a1b7012c86cc5f51d7d435e57984d115d525160ee8944a1ab0f540e850d386820f3a868cb031482076c4f450cf815a3f42866c1f103de0f4a865c68d0ba5417e4d589f7a0be27da833c05d20cd39860f28e60a19339241db50c7868e070a862cffd0c35430e85d83b6a18302b413650bf906e210a85ec07702921e1c3b950bb8ef21e8a85cc5bf0cc542de254877d01b142d61a48724a16712a44c850b180ca018c17b4a39817a00ba519ca39086a28ca2d5c5ab064d42be3cd8e8d028542b631c8262a1570a743934a9f953e03444b650a98c6e1962853ce49212d42962f386870d25428e02c9090a1430d7c107509f8f860c0a84ec0590425426e31d82629fff17743008fff03ed4266300861ca12f01741649090a12b0e6c20f5093832201da848c609042141b6052906ca11f02a4081508d80ba422e3038210a1130e6c12c508781660f32842c34906f5420e3ba87c4a103084483fc61d20fb20ac3d8507b80c6040a83cc34d038541de2ac86eaa0eb02cc1718270a0e709e4838c0351c2941be32282911c2d41b631d82ab060610fc131506980ba41a2835c2eb04e141a63039067855e0c0c7518210a0cb169c2d68658a0c701ec830c8010ef5417e0ed89e0a0bb0c4c20f43738a5e1cec39e861305de0dcc1124b0b96162c242648b10961713142678b0a8d4718fc32f4129896e12fc09484ee8a1f152c2c386a30a1d14de23f85ef008a111a23bc52d08ee067a252c5370949409e2f585f30dc53da60349026941b056c2c4854d0a2228342fc80bf0176111404d8f69033d416e0568274a0b301142f7847f08890a5632285f7052a198a82bc2d304e141560ad8510a0a7117c31950518bea17e4391504f88d22c22826d04d1a92339c13c8d7ea09b413413d82851981413666a827f1a65412e3258fc0a0930d5c09f8338a08f062c03e5045824a04c425c503d8e9a40f2821c74d0fc71bc43f14a6d876a29b2820c1db116d40fe01180251d1540f61cd8422999f34bc667827f1af125e64bc903d19e20a24670503d850a0a1c6e74979999e36241458d7892a324d448d84cf124907464bc81d103be076c4a8503b85a6192c13750398036007474547f58c261fd281bc5810a8e168281ac94709a627ca819c04f005d03d6296817902fa03d425c50318af2165a817c40301c140b607d80f581ea00ba815c5c30b921a0a814c5b70d05409e11286bf0c261d0a812c3d52047096c6a550219c421c9a80fc5650ace0f4280ec52d02fa12e480dc497005d40663218498a02f152424650158b7e18ca070c1b501c1404e5ea818b190940462f58252a01f086417a41559c7e0552070c0e11c8f06d40ea81d302fa391a806ce8b0e81038e07180e9005d402e2c48e1b036a06b4291817d03a61444054804b005d40260d881af200f0244042802e8e1f1bbc3875005815204123d5c1ad0f9606d43d581d2a0072ee474ac73d1d2a1cfa800c09d02693ffe30e8ffd90561e927fdc3f508493fe60dc81d29347148c296848a928703ac25c41d1934607744a141b5836a05e40e84ff7817e220a713c1b51c4d1c4e36983770e253fd62c58ff3835a070a7f8c61d00f63fbe3bc884a98471bf4611873c9fdb12cc2754feb8ade1cfa78fc17d1e3d03b607681d29fd30c542124fe789c2168a7f1c7531fc53f9618a86649fc73d2c2d08fe18a42148c5f84f4b8ace15942018f4b1fbf100c39e4fdd807e3d027edc54f09c616924adc5c70cc521de0d784990ae912ae06a84ab0391207e0d981c2894b15ec21a84a48f1b077c4ad476f8d663f3a388c26d04e60bac37d87428dab1954388451784f2) (q (ReplayFast.packedGroup 6 0x21fc57d48d5810e112c5178aff11aa290a517c691145e153457d4a438a7a15e457688191f1e2bea517c68f0d2239f457d48d5a2aa112e043820b95fe28f40ed89e4832b458c86d8488819314847934087832a021c064820b149d0e4e0ac8e52841714f446b88d30afe05641ce819d007e082c52686911032455452141778d820ff40bb8393089606723c9c45121dd17165648819158103260ac839d033a1714064817707fa112e20f823106f903260ac839d033a00fc2c88791145e24d44998acb15c61acc0b781a90dde0f941058b2309e614e42d987931006072422580c9013244c489e899709de070c068856309722c7a105c159041516ce3aa86230afe14e4348850311aa16ca517c159073a3de45174a498caa4472517c1dd02b2067401f910f113628bc1058994945f14f42bf8691103245544c54819899e10d440c85969287100420f420b8a9a3e3c3cb91351c7d021e04389af041628a4527838b07fa077c20f831b12ad082e52789af032a0e0438181df12ae082c51780c3142e19948ac83d5073636da105c1df12ae05b41c086b30b1a151446b88d303661bf41fb912f079e293419884f311023f3c4368875028e2084419881f089640c42b180bb017e1304262802f12862922043c20b010e457c1c583fd0636107a0b4c4bb097e1144277408793fa0654565838122be030c0b4808715c505a61f28168953b051c0b18fcf164505a63818665151619541ea8db71bee10646e7408787021acc0b48545126624d42bf870303661bf41fb912f079e2c8c18f83310d2244ac7ad8b01161a062c43680c30fa602ec05f866515160d94017865507d2071c0438aaf01d22ec22aec30b0841082e2ae819503b6457c1c5820b13921c0c0618665138219541fe81f913b20f9c1ea8dce91ab126c386455d83b62744359915f03b614f40ca857f0aba051c0b189f90d223b7c7e78e431e4a188c1bf84c113d621bc368809d063618648a584888abb457c0ed81950e06030c05d8665138219542ae89f9225e27641f283d51b9e10044e4826d204515760ca81db13821954381866522be43f426084cf098a27ac4fa8451138202ec89389c90aba276413690248abb207c1fb8563203e412c7c343f98eaa20242bf86550ab906560ca8b2914ae0fe450281dd133e23460ac8f788f230fdc0d986fd07a205641ce85c5083e02b47c5828f1f450fe60ed8b288413014428a419584123b8c1fc81950b1605648998e6b073a06742b981b1007e1e44063874d0e4e0a7471d4791836206bc0ac80831d9e208c227c1eb069d10de267898a87f3235c469858b02b244cc735839d033a06bc0d8803f1d9e44da190ca9d019e25ea104cee30411082e1fc905c84131e4475d89af149e077c4ab8e67145e28a41c0816d0d6615e42c6854511aa234422f858b22c62934279914114420f8c3a68fab0de21c9c34785f3160221b443788750fa6208431188331c460d9c1b28503206218d41058209064210dc262844ea283100481e500188aa45023c8cebb0b163b8c80088b5116e27f44e8853d0d6605bc8af8e6713b206a41f2874d1f561bc481e87270d1e17cc20089c922ce1b4c43688750f2220cc0e490310192035426089f51c6a1a7c7cb516786fe459618d8428a0033b8c75d816922be076c5658e6715c606a41f28fab207a1a3c2008b01155e21b43c881c90192035458f84df0636400278ecf1d1df1458e2a48edca2c3096c1de4ebb9d7626bc5278a430a8a15e42678597106220e47718a2916023b4e3478faa9d773b8c75d854503b62c34565874d1f561bc472b868f16462c042bd84351da53aee4fe89eb0af214f42678597105e188c3a68fab0de2395c3478ebb13f1457e7eb81db22bb07744a3515b843a095a7bdc0c51ef5383600a8017020132b67068cad0a02380a573c65515cd45668968a56a2af335c2308d349c6f103437e8e36a2ab05648984e37836638da622cc67188a09fc62a5153885e13dc2984877804e13ec43b515193ca28f48a7c1d91305453627a85870de202aa8a5c84904b1452628e8529033d451e0b8814499a335ec668828b1b1d207628e852903411716290881c88bb15b471f85310b8a11728a2cd7b1b0a140464948358a3e20d28a1c45500e145062468487227f17bc75f513d836206bc0ac83a1033a00fc89b513b8eba43926d6cd671b5a0ed46f44823835e07c419c85cd1c7d16ce279857b1045020674f85b280ff01fc0008080a27306a47c840e78a72039a7bcc3a11ef144de06381ff11bb0d5c1a7868b0671230e07b8e3891832304461802e91b7236c46e802ea26b05d4045819ea26706cc3d35131813e3e3273ec15b1cf93cee79d8f7c910b05644424e1f8816387a194c32910b143f62bf853d0b2e20bc3aa88090d2243f2897c5890366058c0e14e759cea3f3a896c655142d44ae2bf843517fd44a627091270a3e167a893c0f10d0212f2874c17d027a00ba388c0b30e2121962f58864a0af17740fb44778a3e11da611c40f1845118613c84609fcf16147f3450d8aee43a21b9c5f90a1901b603683729f47192c82b41f988123e8a0f1c1e303f10f060f783c0a1cf151c873501b8aa638ba798c4bd0976116480d425d89ea09725ffc69117fe140a05ac575016a3cc2892c357069e1a2c35751238372073a7acc42d0b123d6248ac9150e8e) (ReplayFast.packedGroup 6 0x26544bd897112ce10d46aec25b1ab93d3680f831b1e99407e1cd8e0e88834144220501d8eb210a277cc01f03623be2805c1af06713f6605682729f5b41241a84f6b815204027b2c5890a2a39fc51c8f569ec316f42e586629eb743c44594f1b8a8e300c78d90e69e9b07644cf486b88f621ac2224f3b837e15d2792c1631e523bee2a38c0321ce3bc62fc8f569dbf02e413a495b8b72256a769c2851a093aee3228272977702147d6493b977624ea709c74d2225371e290852306f503263a983f7019216826e2c39b0636383a443c0c30cc911e623c888690eb06cc37e83d0864321d41904da5896215d2536c5bf0cbd21d61cd808710ea1d4c532c315085121d60b18875010e051c38186650ea6108c1fe83f714ca29b43488a8713f219541c08dc494db1c0c3328dc71c260e0432a89c090eb021c0a387030d8a058c60f834506961d4c214842307fa10041fb8875062a09bc5368a65070227643778ed294cb29943778ab694db37146dd8da51a82195453643798a42148c1bc4a6595923aec5324ed393f2270475dc65501cd39f622a808d09150c861cd8321010e16140e181b106ae01247078299018e04c43a985a29ceb0a7c332432187360c8260fc5b70b8e1aba190c0870b0a1b145908703038606c40d78875103e0c847074c058ea6108a190c703038a1b1418d8315061e031c60f8015009200fc0809125180a0d3c12a85b906720dbc1904bbb831a06445dd43219cea1954622832107aa071c6e74e7b831a329273ac9671ca707644e04e0f8ea610a264ec29b0cc9307e05680f904e601242db912497ff01241ab4bb1851e03e259ac5f91ed521d651788749643021c58ec753206d08262c4834904112a763608740901b1bbc496880c949b1bec1394a398be617d428a4a2f8b72171c32f499b862a107a49dcc9d03163002496c5912271246622a848c91ab1a3c7ec48838c8a09ba07cc0ad018d039607280f891031624104ce7f041121d62f986ae9067354469c8285198d1f862c485748daf07644cd46d58d22129207ec0fd005d1b4e1fb84248bbf0fdc71945978b2e09622e2c25b1aa10ef62c683d504b60ef22c6c6ef0b19165e7b080a082f706bc0bd43bd8fc20ef22c6c3d50da914f66f48d670506383a07ac3f71e4d021e04380f50a7e2bfc0ac8f150af216342088abd0d6614f42cb8831107206b47358b07145e1b4c1bf85df22aa1534576881915f5163626784d315da3bc44c1453f82e62f4207ac087035a03d457f89e51d922af4359838103be260c3e585c5010e03d44f28aff0a7e2bb40ef8983099e243c48681ad0d8a030c42c8a710eba2c1c33286551e42383a29fc08701ea2bfc4f281ad0a7e2af435983810b1a077c4c187cb0b8b051c487890d02c63be457d8fcf160d16360d68859160e16347a68afa8b1b0e04359853d035a22040ef8875130620cc81884c515f239d42b18a5a8a7f3b240434467898a2be2225c04903fe031a07ac7cd01ea112c4fe8acb161a15141c08467028e1f3456586b302c62a745918b290af63b4c7ad44678f9a2b2c35981ad1fea2ca48958f4d1645112e233844b02c6057c4fc892d125e141e0ef902f1329119e22581ad0386162429f444b8f9a06b422581471e4a27ac560891912360e0435981df1f9e262c77d8b0e889713f4279853d0af216343e68ff508961acc28384cf103210d42cb8691105a20c4502893d127620e41c0816d03be1b5c410899f1f06119c7908b35183d141e4f589191236077c43f898a889713f429e85790b8a1a4456740f581ea27f42258b2302c624cc49a84032015112e3e68acb0d660e042a2857b0896051c54e8f5b1da62ca2225c7cd15961acc1c0857b0a8a24cc49a81ad1fea070c594856517fe10cc20187ab035a100c5e881b503a6148c296852f02fa02a43a1802f1fda112a07ac5071106141c07a868f1cfe14fe4fc892d125e077c43f89948a0f03d4348868f0a0e057c0a98fab140a24f449d81df0a7e267a45bc1ad11aa386a283c0f50d223fd4502893d1276077c43f899e81eb1f3407a8507116d24a60778e5091ab074c05490e8916f06b40e18883808e058c0a989f9125a24bc0ef89950a7f1f2c44145078a7a158c2c489f915922c0443a8833206214fc262899514b62c7207ac53d0af203d47fa81470a0e188c437882f2062130426984c51fea011c0d6815311aa2c0445a88b71df6251a07ac53d0af21f340d680f5140a2b3c1c086b316023d6c43a8147106640c429f81c3098a267c2b18a5b164103d629e857901ea051c76f8e430c46130426984c510de057c0a988d5160222d445b902f128d23563e68901120625dc56380ef203a39421fcc1df12ed03d629e8579035a070c2b183f92062134c26280f514b624ac494887f88061eaa07ac4c10a7a1f3481a8977113622744c883810d6611445ff843317a2148c07a844b807e121a1fcc53d0af21f34417883117a2188c41c817d02f2140c21983f9017602fc2258901120600ba225cb01116a22dc01743f98a7a112c3598b010da222d445b90350c320fe44d189c1007e28e2225c901120625dc26983f914ca031451c4087810e2bfc22588d510fe2c1a521c48b1eca122243fd15515da21fc3478a431cf62bea521d15515da21fc347853d0af2133c2cb882f101210d479281471e7521fe29e85791032))))) (q (q (q (ReplayFast.packedGroup 6 0xfc61f8839f08453d2e1fa8422916f0c2c20f4367854a0d9a255c44d0955163620181ad1e96070c29dc15f116d0fae29d84cf0b1a0fac8184fa58ea21d047d2873d0dd619fc2f68bb8a2c31bbc1ea9160a38705342b98ec6a3830e8c0ff8f7104a146fe297917d016a1d0a71ec5531e091f660b98159074a1f620bac17f1c35022e0ba808b1c7946f66fb8cef050235428ddc6a70bd61b928dcc3010f8a3abc84b486784e20fcc139473182620b7c7f684b30b364014274873110cd46de35b8740a36b17bc22351b3893a11ac21c51b18aa616928d7c2770cc5135e25484d6a14f429c1db51ada35a00e401e8c9ea35b31fc01d8ce2a3571a1c19351a98bce00e41db50bb806e42ec03d47bb814a050c06c87830f75469e2ee83b6a3170d748c547bd8f621ef48d2c2110012098a8d1c57303ad39de2718e76a343100c81e476b80c6401234ac1ad1cd510f609d85010d0e052c3b5869481fb052c07e843ca33f04ec0a4519da326290e52184ee928b26944a289e2a33730542368ddea33300ac00e80c6a32f00a400d80c6a32b162c3208724a32715542a884ee892b125425f498b88de262a841d08300fd42ee85d81e2a32302cc13a518f84b209448c6c0650449462e7588ec3213a16bc1934bf182e61d4435b8bf0a31302cc13641c9835205bc1f281c8a30f175c303846f0c39451e21c87f90f513ece2f4914694bb02d47d94a0782e60e4c728812310f9257652e895d140d3eee1ce8fbaa30b15cc0d78c2ca30715442d25181896e12ec22c81008dcf1564373517f80ba0abc108517d835a074a8bdc6f10b061d2c392426f8c9a09ba885c58b221545e63608742a2ef07d436082750c9a1cea89ac6fd0e75435e2368438879b0efc1e64e1d821a387486b49b58c9e09c24aec95d03b626d24aeca7103ba41744ae4fbb9cd6056486c819d011238fa7afcfbb06a505de0ac81768c4b18ac3128bb8904706cc41148658aaa219276fc55722691f963278ede8e130dbc17083bf0e121f9413a4f3d8b163cf20aac0bf02a921e612188789e733d7c3a04aad8a3e3ce2068c0d1019e2ab28bac40d1f1545ce10d825697770c445dd5171804a00ac217810109711d962fb87648f27137c3c94ee980963ba28b7c0491c0d2ad61f38ab4a2db1bf40d983d1186e412c2938f8a9f7b13dc7de4fbb9f760d3a70ece1d15d945ae5c2827f16c545a66fa8d4f04fa361270ec4d51305113e0f8844e8ffb155c70e40fd8f121ff207bc0f701f9459e2958070a2bf1fe4422417b82a605ea368c6910da1456636083fd0e813d9635681631eca1c8a76dc3111db543661d08092985b14a40ba8c2c871f056c0ce4337871e0cda46ac1f103d60d3c1a8814711a93ba675f90d91dd144a6894808715e943360d990cc816f30dc05b8270a2a3039c57951298b2644a28a7c03506e7178c1db404f809e0dca10ec21d00e1452e3f987b0a28f1e741db514382ca39fa89ed0511d7d44ae1b6873c9dcb1ab4772489382c61ab47b28892a253039c57a50ef83b627727e4c5cb0cc13ace031802e8a7314e47e44093812605740ce43b9871e0ee2601c585103d21ae05584988b2301a4080432183661e5a0b0c7f30f49039e07390ef0b220c847c7855302b638242c2859f180617e4435819f02ea067421681611e8e243471f45918642164457d4503886a140a2c8d0ef01ce3e643a583210b221a445834591a1de039c7cc874b0aa616142cf84c1064216441bf8159034205d45838159121a243c7bd8a7122aa19542528aec8b2344a487780e70b0a0c84899912b0a722af456c86b30b223aca895c0e721de3e643a58321160d44a68778c2901cd140e29c857b0a053bee8a3802e9c0f0a4c07c4d5d84ee3cda506ce09085a2832073c32101ce43ba355c6ab0d3e174a59bc54f09ba1672406c64f0931039e07389e48e27149c39d457f8a9e114426e84868a3310bc59b40e781ce3ca42bf41f98096121a073c0e703f21c4c8a7854515da2bec55e86b3070244ac28c8b068e27058c77d40e781ce14642bfc1c522a114663a586f11d4e1aac2c287270ebe14846ae40e781ce2c1a1dec6c10e75039e0e2857f077a4544703818d0caa2bec07386ef15b10ef60e2857f22a21614061854514e22b641ea83bd0d222bea1dec6550a3244a41de457f9e4a454228cc57f0e26146457c8491101a2b6289cc27919dd0ef656c8aa103520f9c1de4c37986e069a89bc5eb0c6516362bf858c81d703ac017510f8432094a87ec0e904320c443b182f6a1e308748a150ef86422bfa1dec6ef0afe0ef2075c861043a0214075845900e143a61e68edf036215d2703c0c314e10c861908e07010d29b62da8a6c892f10c424b81508c1b183431950e7849e099412c50ab97620c2c7a782f8903b05641ce874d103941761ce911aa09305647bc913c903b10a42c5819d0386207401f812d0ae642ac79b45098b6a14222d9c0a9203916462c881a90dde16ca80fc2910cc940760318100964318fc7a6866292f70e6c18d901c86430c84590897b010d3d361cd8a649abb1cec061885e92f7161480f897b140a38bc3ac851d0a9e11044fc89eb086a0e6c18a830f0846270479e89c9078235744ec497ba03e16147a68e2f0eb214742a7897aa04b04c42d1497b88820e6c18d8315061e3cf421183c112f607644c5497b83b2) (ReplayFast.packedGroup 6 0x10b4497850f12793706276800e99371bf42c281b31f792fc621685cd073a38240ac8f5e87ff39441ff8104952b1d4487d4a938d7605fc8a9480b8756446a403c6370bc6195c7389070900b191483a4675842e0c72339c5672229141633985ad0ce9127e2ec846d09fd11c621a8505093e202c402818b08e1163e0ef89948abf163c248855f100d1b8e1a486e2951f2fb453fc11517511cae054872b200922fe1ce88be90830794304884094c3298464d8191176d29860c6818b17f9286e3e58f02938b093c7e3825892f70c6c84a49639dfa21fa47bc8f71c3221fa4a6c0e714c123de47b887f12f629c247bc87f1f2621fc47b83350b2629c44e28963129927163ac8335138a2fc44d049c5a06e29dc22f888d03b22a4c5098f83142225ae21a839b1b8123de43f8ee314e123d6187842690ff3efc4e2888d10fe286c0ed8a8f0f1e2a540738a7e90ff21fc5478fe314e121fe7df89c511ee23d40ef8a7110fe25aa7dfcfbf1436281c5384fbf98522a3c46890d69dab1614064496985be0c724b1c88d12c6039c4b44e1f82e6387a076c41301d93a6e16f82dd22f9394e7248e6094ef29c453b854f1d352fc62c9888d13761bb407389c294ef164c44686ed14ee3f8c50780e714e522364468a70953b104454e488d911a3f8c50b8bf112ce3b547294fbb863647aa76ad1e311192a4e50c8fcb13412586168918892833efc4b184cf12c123c624184ee91db250486f89a08117026c76a808b033a05c4819488d911a29c48d08a8b142e438c4468a7111e223b47dd488d911a2a4a86bc1dd12d52a0601b90d6911b47c441d87450d6e29c44468a81142e3f7c20191b70c1623b44788bb90bda3f847764a8194e21adc41d87450dd63f8450b488d95022234871c1db1381060e012802d0306454a540c83b0e8a2a044b2916514e13e961fe8422950320ec3a28a810dca22344df88eb11d21d1431691f31f692a067d2888d137e438c4b291f514e223ac47486b710761d148f9873d0df61be48fb8a811f2e17b43758fe122bd47de35b883b0e8a129c0ec8683142a182c7f086eaa3eb223487189650e8a46dc4df91f394e2100c8afc1d91429189635b85550c4a1baa871ca7117e30c6c5f846798cf21f9a5f8c83b21c5223654591f1107622348af88bf82b2113a446ca7117e220ec45f81dd223622328afca7117e220ec50b81dd0f6a259a7dac6b7236e3ed439e4fa59076457c538840123e21adc2ac88ed11e23e928afca8b0e8e29c4200883b0e8a2a444e088ed11e21adc7d28fe122bd22f66878c57057634b2452c8a503b622f28f8ca910e8e2a2a8f7c1d503a614bc2b98fde92bf07644af51ed808e070a8f5c1d912d1457e54581db142d20ee1cd8a708f9f0154236807b1fde1882195c2bb00ba399406b87830f5d079e2ed846922be10e2008c1e704ce1edc3e7883b00220caa8c0d181020d479e3788574a3cb17bc7ab51e18d9a11bc31051dd90561882637c60700ba0aec637507d831e00cc03e443d8c0e187483e8e648027079c0528055002503f628085e1027610f432a80fca37f20dc338518b875e0ce283fc60708da178483f8e6089ff00ec27f509d8276462a7f5c60700ba42027d9c35906713ce623d8ea79f1e028273fc04b088a39fc75f4e559f3213ba5b8cfb310892b3e3038c6e959b01147ca4acb8c0e4272564c61f1fde01f2563c6650cc6162c37a80aa90d3140401d813b0d0e21a2562c7cb1fed2b062aa86bb072e3e7a55ec5e908763e6c0f14ab78d820df2514c559075a06924e8cb7116de0d745a949778d6e3c9a1e4ce2b081e1bf48df43c7878e0f22496c6b71e7d240e34089019fd63ce240bc63123b91f463ac85a28943150434884a08c930c4c21345038d021cfa1fcc3f9157913ce35286f10e923a9a24cc64909310fe63e889d107f228a427981db159513ce480897709e625ec56744f3920225dc2c28e5515821bb456683f91452032458e8753156e2b247f384f30afa1a445628ac70a061244496881692030fe451487d103b227423d5c5550dd50fe63e889d11fc62b2c1fc84031202240c3d5417982f23fda3e8c90112062b148f08acb23ca1f4451451e1a3c2479a77dc1511df547a6696841b1aa1479e29f8a28a3cb2b2c7cc86ed0e8a039c56651e38e8a3e628f0c1dd20ba25da8efc52b090d47762aa848ca1af176c86b51db83721bf420783d08b5f16bc10951a58c1218ec15e91a48fab3ac47468e650b5a1f52638cd491a420aec6324c6f842241f430d4baf98e22ebc2368c6e97bf355c2368bdea3b311b467951d78bd6197a8eacdfb1aa20af469351d3882603fc3a1856f0ae612fc29681d6a3a32c143a38b06a267067c12381a0a093039c5824c298b0a44cc61481592092070a1c3c35d070d3e360ac8f8ca30b1cb405591850ae9473e57e843515dd21ae4358574816302c40d681029f1f3e3c2214a99953628741f28a98985b05c461651859c8212bc24c4da58396369261bc1b3078a30da2a6c125039d11862a6851708c234b22a6cccd19d209f465c415b8a9a056c70487970b1206740d0804523093a667ce8438870f0e1c74c91aaa39b00cc2ec846d0a0210ec8afd15f0c3d472e7248e14a3930ac433851c782e6448a70cc6f10b1606b470c874b0a3a1484291873b238b02d47284a878caa2a1a818c3f31f99)) (q (ReplayFast.packedGroup 6 0x46c5ab419396ba16bc7618b61007a2cec0c98439025a1b2a21cc1930b5e3b0c5b0803d1676429c5b4832316ba1e843ed84390d972d5c1428623855e227a21cc56d0a52073c2b0851d0e6616841258b6d06fe149c28e8b650dd61b3c3658948832716bc7618b61007a2cec02e87a30ef22cbc087909280c301845ae4189821a049c03d846b16c501862d78ec316c200f43d087db0f363ac4103837f03e6202c1c2838316821b140c28191032606240238b2f00c22d5c142876904a21c0c0f984f908722dac1a8870b03e22d9c75985eb1e062cea21cc5ed1e450186096806104962d92030c7a30ffe1e6c758837f165a13c478b86c700a6018402e80a110062cec22f86231d6610e446a843a9e0713e427b805d214e084c5b485ff1f4d3be6385887e9d871e9441587a30ef213d40258ec316ca14dc8da8b2f08be00d402c819100f93b0e27a804b0c0e187430d845f0d9a3dfc5b545af89ea16bc27a8b5e864713d41918b5f8bd2178c5b090db16cd0c8e19187a90f3a13d42d7c3b703ee00f45b090db1db62d72191cb5f06be13d41918ec30f3616bc78b821316ca169c1db803d006a2d8429b8b2e8b5f13d40008059076e469c59785e916ca14dc5b043b180ba0b14106432386462d72192ceb3165d0c8e5af835f0a4e0dfc294820706fa15b42b584f909f60f4419c8b5907620c8c192800b0b5d3ace01f84f709f602a47594ef39db62d3c1418b469db70a2c13f8b6696872d0c0c78b309d3314742ba44d78226127426b4e2b8c12425c70fd14b0ce137060fd80769b7f42743b84daba12e1ebc3c180d89a63135458447e189ea1f82409c3bd08291fee3608414878b078c4938dd887870f141e144d7975611ac3fd881309ad34a66318d471a3e11246724c9b9f2e3dda613c46d184d31e6236843a87bf0f7c70a43d9870a0f641ac918a911302a409384b300d222223c5c5d70c021e2c79a861c8f770b0c3dd498b823e262a49fc03d127d21a62f2886898eb100c8f74abd807a2af25d5c5e123652a4e0158baa8a6715e4299492384fa248a2d9c1230b6513fe2f284fe879b0ba41e649ff88622a4a406c18113fd02e605c880c936b02e44da4c4b85fa29c2624c31321552fc632590e8975700a477c4a93a2e205ca52fc0851db527fe04690f08413058c10446b98d72184483b422184420df24bdc18f00f925462c48ebe927f17a474c49318aa615643ae492f89a21962495c04b21b6405c7ca49278bc63852491c2a9014a42b248ec4c51321245681a89fc91fb178c838419f8316325204ac557012a067a460c8c11a520adc62548c185620abc63c489f822a0bfc3e28e6f1d5e38542d3917e912b0bac843480b831a0e0a1f9c68123a50c861f9880a82e724540b988c1112a0c8447e891d21f21d1c04381db1161225647e89348643417444f88fd123a23040b983211142226444a8747010d0c8636285bb064200740158159073a031c892829908521d140ee88fe922b227c48a8c9b121524560b986c5123a245489488c0923b441c44f49178a4221ea484c30f212911362268a5e920f3cfc226c52f1c550e9e1d38f7282e711340b989070d32243a45cc5550915227e0b9890688e31adc872444d913e113482e8910889b24ac0b98909113e113423889368a87140465244719172227c0b9890903b6236448883f512f5113645c89270922441c0618f29127e1604479891d13fe24c432a844d0986150c238489f82e6242464d89171172227c0ef8936922f227c48b88d91246077449b4923922e23646df8910922f05cc484802b004a471c70f810482e705cc46088fd208123fe073892291fb23046df890e91f324bc348893c82e7243c0b983af0b9a00b40bb833902b20e4c5f8874d1c7608f41ce88dc91eb077c46748d79a8e34c41428cbe9183235c487802b004a100c8be839b083e0c6c1878104915335446c3827d1bed206640c88908b8744a4463442783be242a0c1c411029a05fc8d1417382e6060c213881911fe060c0868173004a23044958427099a1e3c1d785c90056170c47a8275115223f4069822511f123d61d48751080223d247fc18303be109a47ec7512056456247cc02b004a04142e485c309da1a0c6298c49057a31d2460c6b70ea222ca213c6b70f1e242c3a88427116715541d48f9e884f1e3c0c1810d0d6e242c4958173084e100c3a891b71fbe15cc46088ff1166007401580250142245c26580751b82041447c80d307c62eaa460c02b004a0e540bf837d03ae222617881049033077c45645338a6a2062213c10d1eb5060e487839f121e060c3a8878f02e6222401580250a66222c20191b7084e45f474d81048a67076c44c4183921e1d442998183073e0c620c1c5c9075e00ac4608275073e17242dd86670d6e1d440b9878f0b9a00b454a842307fa43cc88c81830aaa25442728d611bc60ed46d548c18ea21004405c31308491576200855c82e7202c0b988c102b20eac1d7802d0b9a0d6419c819d048a0d3a460cef31017202c3c788911e0607744854173901615643c781731216224447e8a93111f077446343ff813e18c488841738f1e05cc87b88fe82e7202c00e802d005600940b990f7111e077478a88c082e70074016802b004a43dc44781dd118205cc1ff480b9016243a781c7d9118d0dc60b983709ce31a941d186e48a1f) (ReplayFast.packedGroup 6 0xd045ac868703d205ac5ab81eb045a179c5a88b690c1212b43d488250c6a1d92278cb5d010212441ea8061168e0c8c1a68b6b09ea0f7c86d8b610bca10ac1a08b590d0e07a41a381eb09f213dc293851d0d8a1ba47b88693045a179c31a886316a22da4304882889230f7c0308b4714e222345b684910e0639d2248c74d10fd0f7e0308b4706460d345b58b5d02d62d5c2b5856116ce1ca41448ef8810302040308b4706460d345b5834116b21a1c1a38b5b0ad615b41e9816b16ae07ac29385290ac20f7c122822d10f22cbc5a8835d0f0a2aec74f87290f5a179c2568b6887bf01845a38323068e2d6c1a68b6b0a4e14741ef408180c22d1c191834716b60d345b585270a3a02041efcb650dd21b340308b4706460d1c5ad856b0ada0d041e98b590a4e14a40ac89db03222cbc1158b5106f60d7455c408180c22d1c191834d16d613d45ae870b16ce436c5b085e5085617dc381834116b21a1c0f4834716b607ac11685e716a22da433087850c1218d404043d9895a0ac434b41a58a5214740d2432589ea149428e8849091505ae0b58b2f00c22d1c192834d168200cc113823b047e2d445ad8b6500b2181c1ec8b6108da25ec3b88eb104260d741a18b5887b301640308b47069a2d0401984f51d0e117c1a1897b1b7e2d62192c16b00c22d1c27a8b6b064a089c11d823f16a22d6c5b285d90d9a21245b28607165e01640308b4716c211b430f88431d62084c1ae834116b10c960308b47064a08ec5ad432582d62cbc5a0803300c22d1c27a818f044e08fc5a88b6500b2181c2ec86cd239a2d84743845f159105ae030823d168d01860308b5b02d6091c0b58b5d09222d942ee832504ee07cc15083d907be1c0c2788b3b1d6616f42e5865e89e301845ad816b064a07cc15083d909222d945ab87e90f363ac4276823516a113b6303917e89b7177426c449182d601841268b5a864715b47b6416b82d60c8c5ab806104922d6a0b5cb2f16ca064c5b28b2f006a1fa43d2882b0bba12445b1816b09b5124659780350fd21e94415832316ae0c940308b5b053a2d9c8c3883a82d72d942488b2f02d6043c59d416b96ca1244086816b1fd912460308b5b165e00d41918b570fd21e8c3bc819300f6016441d4323965e0c8c5b1811f006a1fa43ce87c3064a09dc1834323965e00d43f4879d0f8613c40c98b6509222cec0888323064a09dc15782fe892313c4248845f02d612cc09384ec89232cbc278819309222d92278cb2f006a1fa43d1877903122cec0b5812709e23fb45b28b2f092300d43f4879b1d621242278c0350fd21e8c3bc818916761e9441585dd21322da44448b5109b3181c30e416b965e00d40f9880b16ae1fa43d187a50ef220ac0b584d916ca17740c981891676094c44484dba1322da226ccb5709b2136a248c49116d10c8e1918b5089b700d43f487a30ef201845ad823716a2016408d807a89b3117c5ab806116b613645b4860b09b60e8c89b44db864a07cc15044d9806a1fa43cd8eb1092301845ad8491095b0ac4851416b806a1fa43d2882b0f4620543bc8593165a13c427a8b6302d62d94256845f08d621c45b044ad80c22d6c08f80350fd21e8c3bc807b00b2124611b8b5082d7047c01a85dd08de062430e862109b201ec03f84db0c0218143018545092205ac28d880f0959202e597806116b609241178b6516a2181c01a87e90f4a20ac2ee81930c391fa619282771dad179e305880a88731e748d343d79ca60eda0c9c4f503250c960308b5b064a08bc5a8824916ca227c59783d70bce00d41db879b1d62398415187a30ef201643f4831d021a04c421c807a913f0c94030824716b520ee1178b508fd30c940308b5b0ad6149c20b841d0e790f5e5b5806116b615b42b08f46864b2d5c5ae828500c220ec5ad432380c208dc5ad406180c22d441eb87e9064a08e459781910645202e27c84f70bd63e9a192cb5703da202c59d811b0649202e0888239165d1fa61eb8b5716ba0a145b285dd03ee1e743e1806116a207b43f48b2f1d662cec08a830687b313d401e83d88fd30f5c1bf81f300e609621ecd0db16c10f5e0308b5103da13e427b83d716d2184c1188b2f006a0f6431f85d30baa17ac2f983b716ca2dac3d086cd0fb606441c443d980c22d44119806116a208c4597803516ba3b6c76b87a11d721fa43ed8b6709f213ec5b2880b16c2227c5b586cd0e1642941ec8b58913f13d459a480b80c22d441eb8b6904622cbc01a8b5d1db63b5c3d187ff16ce11b45d58b6311122cec3b4c0550e27043c85d46cb821e01ea1ebc06116a208c41198b650c020f5a2d7c56b0e2510e62378b6287af177427a8b2f006a469c3d2882b0c361874366845f08da2dac7c08b6086472cbc01a8b5706fe07cc12c83d716ce453c14387a306461de4029807687af01845a88611006a13d486d85eb16c217a41db87a10f461f6c3bc838900fe1b14829432386fe07cc76b87a10f3a1f6c3e1838305fe0d6415189c48327117c2368f8316c1062602a811100f5018627a8b5f0b5e1e8c3bc87a10fd20c8c27c84fb0a3a3b0c5b0803d00c20d641ae8b5903e20ce41d78b5d03263acc59780592126062421c82db0322047403e8b6308be0f5c13b8edb063a199420d870109dd10e62d787a30ef23b0c5b0803d00c20d745ac81f103263acc59780592126))) (q (q (ReplayFast.packedGroup 6 0xd9e0b683e107022c043598dbb10da105c3e983671b0d171618c8f9306323bbc2e283190de22e542c587270e4a17cc44b8f610cc6217c2e48ea910f606bc0d88a3b22a228fc76781591f09225e5279151018628fa2e2c3190b8a26ac35288969357406c58945c58632406c52743ab943e28b450a88830b890c6618c83ab1f32293a1d5c9ab06323e641d58b13962e29960738b2687572bf41d58a6493570c647cc8afe92fb156466b431992fa26ac7eb831915fb19945458df686330e6c18c49aba0023fac6fb8f4d0cc926a635b91931625269e4d489ab086a269a4bec97d15fa2bfa4bec945206e25f47878f83201925f64be874fa06e16147878f830e9e377c07391ce92fb27740ec897c9fb7398c2748de895fb3f6c81b8f8315de377c8948a3295df3f6c81b875f1f0615446ef8aef15ee10d457e500d9466377a801c18f1b75400672d8ff18b0a40927f5d0371e1e3e0c6ef8f4d150f3fc454384351fd62c3a7f8c9f3148e07644c74feb8caa2a1c21a8a769fbf0a848868ecd8fca3b32545ca8b16513e9e2eb8ace95173e9c5454adb95b644a451549a5a2522692519ca3314692b7656a8adb0d222b727e5c2771c621ca452684609f8f00fc2cb4fa78caa2c5a361c2771f7a3e9a110c6c304413efe502865513e53ef6583865515e93e9e3328ca49f3f2bb421a8af48833106420d8d74902b37ec40a8c6c9f0318ec02c8609057a3dfe130821081fb00ec07e4f738c1e18ca7b6c8410f613d6e2f483b69ea318248e44f318a2e3cc226bc03709ad31e62ed8c78825704ac7f647118e161c42380c74b0e011bfe01a81bc86671bfc1994bab806e2eaa79fc04b08f13b6616f812b1db12b1e05e8ac688bb05cc22e4b7180722dc2045c42d01153cd615791b8865702941954f238bba3faa250c4c30941292e2548a23859238aa068c0d11446034c52543c983720f2274ac42f0862247a41dc83b1d293c5659987ee9e271aec1c886e89e07416c41f4ef9897205ca775cea90cc1038e0b980e29db717d42444ec3812e094a5abc41307e606d40b98b5687e7104c1f980ff0a5e075275cc6c1082236fa74fc6fb232136fe3a08dbf0e85394e43d865b1d15299e62b8a671a5939062078e3283cf18040f347ef8d0205cc3f74e2f97723dd26e2c68122e936fe378875c964b094c85a82568a0710042814a87950e2c9266bc6b71627409c8754af182d213aa522c5630ade1c924f7cdb7050e3372324c4010c910e561ca87511f4924861b18724923f12fc0b9458f8d6e1d0a283ccd71626141c52281db03ba27bc0ac8f791329141e5788cd71626100c78a89ef0a0e02fc2c745079242335c589891f08063c5428389ee99af335c5784ccb8dfa332a66bccd71fc6291266bccd713de3e643a98af099af2bc40ec8dc51329332e0dc840f1e7e29747194b61881e1bf40d685851c3611348be852901691aa604d86a88fa3160c3e840238036008c2ac85550141275e69d82bb18b5129626784a491af235c5b0827f13ad2d865b08ce4941b02fc04d85571e2628348004cc3855e3b2c2764cb5806a321e02c86071fe12ece5f6827f17a92db661f8ccd055232e25b5cc9304f232225b4cd4d056e31423e7c0370f9d2d9e477830496cb090c2144b638b4e16a43384b6191ae09ec66949d79a8e09e46be48339066275c89c8d8693af275c13d8cd88a2f10bc21884b702e51186230851716c209ec1448cc296c3335c1418cb48a2f118428b828b22ad2d7e0568b5d8ec629343934b5b848210a2379c03d0bd2429a34ec69d19ba34ec13c8d748d3b1a746958285196d1a7613f827b1995161e2c386f30d3a1c925acc2af1a112d5e0798e4696a3160c74c8e2e968f2d1c0c5818d17ad2d1e5d98191190d0df635d8eeb06f90cbe2da832e922f19fc35f91748f571adc3d54701922e1c02591c1a102e2237255acf0f09d1208e1a788dd03860084411433386661a32354c5570d512a6600a839b0636080c4e247498de21d243934945928a2c8c0ef81d91475289654c8a2507c60fa45154a25956a289252ec52714b92d062c58e30967706b478f8f5106512cbe2938e410d692cb61d48f710dc92c8e4a2898103b6254a564c0b302092aee25984e8957301dc0fd90a293db16d485c49db961a10d459149c7824a40124bdc3a30dd511ce2f784730a6218cc2a5844691ab012c4a843cd83de0f3486541cd80ce073244fc191138d21c62aa848690c705cc8018682887f09f408882a9124610fc181483f8542118444643bb980e2f641dd8bf890771be437d87ef201920a62eb86370c3642fc33748258bf62ee240ac7f51a4d203e15d82c31a49202e2fb90108fd344b4508478589c2118a385c2e723111a5e0c5814e8d270b8c8c441938562064a2a2c2b70605146e5d08ba30d9a2e020f4c2b103d113de3ed87ac855b0ab485044f186de0c92248c45f09fd0f7e30085d90d9a186a192c61305de08920f4c35d03271824107416b86ba083a040c2ab213501860308b4703fe01845a38323069a2dac1a08b590d0e0d1c5ad8b5d02d62d5c0f584f501020f7c86d8b610bca12441ea81931d6609141158b3b16ca2d4427686cd0f5220fc349419389e201845a38323068e2d6c1a68b6b165e07a45b283250d9a064c0ac819113d907a60308b4706460d345b584f507be436c5b085e50856) (ReplayFast.packedGroup 6 0x1e5653d84c515051da648e898e8d6337dc6f885d71b0e3054358845f0e9231b40889069087e349c6a880ad05261e546fd909911de15123a4cdf71be2175c6c380490152049c06382931aa218e43688d27111237ec84c8601055613ac42184a7237d1b4615286070c3a20ac3de46b19be201448cd84ef018629d223acd87182a37dc2c984751bd2047c2bc86b118da10fc6a882930c622a440438a7a8d631ac4225c0a9089515e602885c51bbe127453980c3131111d66c38049182a164c79f8ddf006e1ac4277845f08ea31b40c487711d1a248c2bc44758b263054277845f1e7e377c01b8fed1bf611d402c84ad0f5e1de403e81df00f51ac60618243085229c22bcce071aa111d61168d26814f12b48a58f5080af30546fb80fb0b2633bc2f180571b0e0a1c47e87a50eda20ac23a845f014e37c430e8621010e4192053c035050e178c0538de90937047c75640a7806a0a1c47e87a30ef2117c0c48c6d01521e6c746859317262e5c26081271e7e377c49f8abd0af2126c29a850d105a20c441c8fed1bf6201c3588d5101020aac0538f9110991ac630c8035050e23f43d1877908be0624636879b1d622e5425688071a4e184403482e30202099431786310f9a05fc7b98b050d621b4223acc1501f6015c23a46cb832201fa23accef1b0e37dc14388fd0f3a1f0c23a8d87050e178c01a86cb021a3ab2365c44101f517be08d8eac8a8b04442a244759b0e37a408f830680af37dc67780570502354405682771f4637ec2f18c150b2617bc22f86cb1bd204c45d88047009632a46ef84751be21b9e5b8909888eb04c45d880ad1f4637ec23a84eb094e1b9c4da90c1063a12fc1248f4b1c191b9e31b82a305a20b346368e2b1a4d1b2e22f82811aa202b413b8fa31bf6178c01a84c10d9631b402a811300f61dc43bd8eb11056425c84c8d27046637c2365c0ad1f46049470b82d10c9e3e1c39545ef8b2617bc6f4813109dd19663ce914e8bdf02b47d181ef0982145c2f78ddf009611142218bb10b6e09c452f81548bdf17146fb849d1611015e67785e3182a00d42c985ef1bd204c447e80570f461e9479f8779105637c432c845f213237ec0958c6d00aa1b2a32ccde90883164c277405b8c0219b202bcddf1bd204c42f18c150b26078c3d187a50ef220ac277845f00ae011c654805b1be242646fd812b0ed231b202dc2330492349c6dd805920f9015e6ef8de90262164c60a85e303c61e9441584ef08be2af4286882d0a6a13ac2288b93172e11046f8848b0aae196485d805700b62084301861c8cb337a4098810f18da02a40ef80c7062a2792220c1e30f461de401a8659217601642204659888201640ef807c8bdf33bc4668ddf009613042f18c15006a23f43d187a50ef21db441586590dce17bc2fc8df11bfa11bc8f087491b751b9e0258c151eae3afc22f854900f6014c02a805918da349c11982d70eb6271a32cc10d09a62ec43738658919b33bc2f18c15006a3e745d545a9919a0c0c3e287c1108e3a3413185a90b5a1872466c2a5113308ac6934897825608c46368d270f2f1f543cd81e285230a4480f8f3d2076220c4618eba8e9f20ac84c8dfa8dcf18e46a84437886e263a099c13309dd19e62fa8f568b8b11bc2358df123ca377a2d1c6630c8a20ca220c2331a4d0eae22f824b046237c426d8d26866b0d7c78b40fb866a161407d8f290ebe168c29181271ca240041d543c9815a069a07dc33501f6110481883c91e1e0eaa2cecb951e7a29c43328fbd1bed11062ce8e5b066a3c3c7ed80fb066a0f245ca84410e9e28f2220c5850881167607d8335079216142e2859d01f60cd42e283c907573e642c290370b423e0c2a883aa8b8b0f247cc8b951e1e0c5481b8f831e7a377c3328a871bed167659b810701a631b2279c6fd0e7e3c9c25785210b3911068c186b710210f262c28b9507910cd607d890701f6110406180fb088238dc279894503661e5c19a8c6d1c1a45547c78ddf13b62c5a19ac4f3128a171444b8955066a1adc1d686e711321bf48668f750cfa19e244bc117021e37a460a809f09dd13ce7a68441972a3cf457e431984ee031a0e7c6bf044903ee18c8441035a16140e180470ebe148c0e780a91d8a049c06382770a9e2aec6fd8e1b172a3f6c6d280fb01fe129c7cc8f41182a3f848e186fb2322354431d84f31b0e0a6414e8cef1bee3e0447e8d270f36089441b85ff0cd913ce08d84f312d9205605f8e8e88830c642208afe8e930924123823b045e37c460a8cef1a4e17748388ffd09b51a86378858b1b4917162758de9162e265c2638b1e888346842018fe915f9034e0698a9f019e03544bf40d392a628dc0698a1c8757377c3508a3286cf100421243359332039c4c64319863217141b383ab066a1102350c6a103b244a4577898488830c642e2836707561d24220474fa0922bd23a4c74f22522bda350c9dd01ce279a220c583206e3c34220900c87570eac2c589450de23ddc3a487250c7e1a8471143ab947644a42ad436786320eac1b344f3854a0aa41558814875745ec2c18e130be62c843804367863217141d584f31f561a3c2c58e13207a3b8c8a08a6513e22c645538ac306ce35444418645017a09d21d5cfab0b16384c2f9868f1dc64504378903d172a26b446788cd144e287c1d58e5317e235441b384f314a1)) (q (ReplayFast.packedGroup 6 0x20bc13188090c7a128a040c8f11be21774040845f08f642646ef88450f3a2c52040c2ab11e237c42738acd094e377c7168161162901e65ca8c1501020a7403c80490bee089c11d885f1a4e36ec6fd81951bd207ec09288d1062231b40c882c9139107ee6fd8d270092381c0638d5123aa02a431d8c6d095238aa0cac29d0262118a03cc081182a33bc01a81951bd201e46f8846f0bba07ec086812518da0154861807a83f701e40ca8de901020a745ca9199232e10dc244804b0bea24ac4a88f3708a6190477b866680f306546f48c1519de00d4040829d172a17ac73c885f00be3d841ee8ac70b1637ec28b86431d5235440d781bf195204740c581fb024a3fdc63684bb00a612a416180a51616036422f877f0eea01e20fdc593086e031c48a804b0aae11dc243419599de020414e8593026213bc2758e790b16065442f85f31c51065660a803508be11445ca82911cf2162c0ca8df1053a07ec2f990511bfa1c946ef856f02d202a40638047195216768d48f9b093d07ee73c858b08a20a745ca8ac70cc6031c7548495002a011c02581ad0202268c04a830f1289065614e8b950bd6217c02f8dfb1d5206fc1198ca91a4e47540c58059214607ec03e4081982a02042ce810d0b4616b42e281951ce917162d18de9182a04342d68df108de23440288ddf006e176c6438d2704521ac460a45ad8bee0a7c6c3822d1a4e217c6fd85a9895a0ac476545a391a217dc14f8d87182a049c63685a31be2217c6fd85a900a221248b186648b5330546ef919b0271168e2fb829f048608b414a885f1b7610a48ea82f7113d16762fb8049053e124e5ca8463958e031a09cc0370bb604ce0c48fef2131020660a8b9519de00d4040810d017e02ec06181331bd2118c6f8846f0bba321c69381ed0272122421690db0bea24ac4a8852d08a6115428c8e3f02ca450c75481450d16174a09cc4631be202040868c1519de00d405f80c3026637a423785dd190e349c33c8ddf0272124c63688051065118e04080bf018604cc2f584630b4617ac6f4866310be190c7c3879488c717ac04080bf018604cc05d8cef182a2e548f28ddf092620cc86786451d76199c0d9858b0dee15d423180b8892717a40868d87075700d47564133821a30546c38cef006a049c63681331be2177409c85f51f2a117c0c4885f0e9e1dea09cccef0bba305402a8d87006a377c8cd818921761dc43bd88331d6220ac27690991a4e08546fd413399de361c2f58f3f0cc6217c6ef86451bf617a46a88833215e41ca040cc151b0e33bc01a8b95010237a408f81331be211bc2ee8c871a4e07b42ce8489085a012c86d85f512561624229845108aa38fc75485d30b0e199c05e851922861a2443b41339b0e33bc2f5859d0266117c2f58de9023e18a409c885f0d4603141d58ddf085a3afc2c3889b1c410eae2c58b952176014c02a889b113a38fc6368ef7016904e66f4811f0bd62e5428b889b0ed2259c7c385630ae2394c7554081982a361c67780350b2602046f885dd09de117c1db85dd006a1e8c3d287791056062484c8c6d1fda37ea040ccef1b0e17ac040813384ee168a040cf3f1bbe17a42c984ef08be130401a865320e22af449f879b0f4615dc2868eb11d1a1de44178189101231b42518fed092637ec04084ad1aa2349c17190ce80af03ec02b8139047a33bc6fb8593026616a401f812d1762354414085e3075621143ce81f68b5337a40968436826700fc0968bb11aa20a042f184411be204cc22f847b1bbe225c0f18dfb0a6b1e9441590988883120c099413980ae03ec09c8df70b2611046f48535048a37c404e80511bbe127482745359bee361c01f8e071aa222a431c853508be09146f885d70da2226229ac5930b3a11066c3803f025e381c6a888a90882117c24187491be231b405281150b51110609784ee827337dc6c38cef050e015c07d8139018604bc6f4809d14ea133c53d41399bee361c677828700ae03ec22081391bd214d453d84d312cd14d66fb8cef1b0e0a1c220845f1bd2061c6ef9059011a37c4150853518da046483487691a4e38d430982e5044a192c0fa910c8a6b361c1438de9030e377c82c8df1024214d46fd82eb112a16cc7fd89828a6b0a1c7ff4187893a24fa09cc45f050e178c5c98b97098211ec2418ddf1be200f40f18abd0f421e9429a850d0f121db4415882d1062187431088390b5a180c30286571042390c29c818702720522220c4410b3b37a421bc43708eb134c698405781f6015c23a823f03d630546fb85930b3a17140988489085a21242a4891902a917166fb823f1be20a640248bb1018e35440548c6d044e349c15d907f1bbe17f40248951018e06c442e81c28b3b16740868131024a37a463680550b89167614c8049018e02a4636805509de37a408985c488eb015c07d804903d630546fb847504ee22a407c87c71be2175c3de884d08be44642ce8489141a21247df81630412400c654459d821a02b46c3812718da23346fd904b0c960ba413984250b39233684c82b716cd21366fb8df100a2466c5848655161d1ef62c587bc8f8f22a4024827701f2090c46886b08f7b442c5af46b19b7610a40c889e48b8b01442e28ddf006e418c5d54579832201dc3bc87c7060911d66c38c151bee164c23a86b11bd2047c2bc8489109215243ad87690186) (q (ReplayFast.packedGroup 6 0x1cc09380f90f7a00c4023804b18fe338c23690991086211475887f9095a127c21d863d19da13f483a885104b20e5c60f44e7911a20fc1438deb0bba18042738c6702220adc09c8dd9060a1f1442390990196117c7788df4827311b409c44e78bba0a1c09380f9008e012c6528dd908da1b9a053c08100ae09dc28680a709ce09dc2d18ce919ce33942eb811f08de426441587c9060d168e13b85a30c07378c6f5853588de177429a86fe8b230b8c2c840a780ae020413b80a70a1b33346c08d831afe178c40388fd0e0a1e946c2882b2132117c236849b9de235ea053c2770102015c053850d1be637b467585d7093514362868ce918ce37ac2a2879f0dfd143631b850d19ce30fc30082b70a8a17be07d87c08a1b178c47e87a50f3a20ac3e1854518ca180c84c845f08da3bc4630449b806a17ba053c12702363d344c1408180ae20fc05680a7093614340408d7d1b022dcc6c186370f7a1a140d385850b2a2a2a040c057014e126c286888d00b20d2c25687af0ef202046f18ce9023e00d403d85ad88be11ac8f28dd88a1b016413b850d1afa33346c08d83006a23f431b85e30c121e6c3d187a5106e1ffc3bc876d175642a46bd91e508be01ec263866c8a1b01642868df31bca33ac08f803511fa1e8c3ff8779175601ec6ed845f23c9143625682b10f523ac43ce87c10606047c67288fd1bc5126e02b80a700e620fc24d8d7d199a36046c18d0f0a1a09dc2d68c570d2e135c6bd450d806a35f405688fd0f461ffc3bc8bab1af6479422f850d18ae0154089807a8937015c053883f0936223431e85ad00e620fc34b82370d611a5e025813501f116b642881f50d25126e05382770d2e1a8c2d68df3093633aa2d6c277018608dc2d64713823e044463145ad80ae029c41f87130b5a126c8f28de318ce38d408f90b28e2730fc6728113056e25c44c182e10841126e01a85ad0bc623f48f287a308be1de40c4849b18c5139e6f98de509ce33aa34bc057014e20fc13b85771966348c68f84e7806a178c24d43ab826e05221a5cdf3050e33aa053c3ab040e015c039824f0696029c6668d811b0600d42f184e7214e315a273c0a71b02360c31b883f024e03e427386858c120a8c13090a289cf43047208e0c8903182470f90a2814f029c103848118ce23046f981111d96425a240c88d050e33ac61f84ad0562044476540a7907e049c07c8015008e029c25384e709021d7c27540a7911a029c6f984ad05621ec4333c7f30a09029e1438ceb0c6e029a273c4e701621ee21a5cf3f04ee199c6668d7b1b02360c01a83c50bc610ac31b87a10f4a210440387890eda1a1438186570bda1b7c357834b09fa1a5c649466784ee199c6f98ce9095a00d472483c48ccf168c67580818c6e02022d1c2770ccd0eae02b83ab111a18f479f883f046e168c3588ccd0ef6315a358c6b119c633ac61f8cdd006e1d22358c88d0e9e1b422d1c0ad024e01a42d1463d8d6232ca2d1c69305c621442038100875709dc2d186a31e7e08dc31e86111e7e015c01a83c50f4a1db42d68d7b18ae17a402a83ab0cae17b402a8f3f1af61c4c22f863309de464c3af45ad806a16b42f485ee8b47015c41f80ad024e168c6668cb3046e0b8c03482650202128c08d89828b4709dc01a85a31a1e348c2f185ee8e93015408887488ef736046ba810f00aa00d40c880770cb21dca3a7c055006a223408882871b6e37cc3a4c2b70af11b4662b828718cd1ac668782871a451a8e6878cb31a46349462388fd0f3e1512344c1e30f3e1fb232bcd811b06361431b87050cad180e63386030e0a31aa1d5c1e30f461de401a83aa8ccf23f43ce87c302360c1a1d5c10d075518f66668ce319d6337461f8111006e151402a87c50eea424a302c19118b5180e634880718cd16b601a8dd91af631842f185ac875701dc1d585c5832235d21d5c5e9075516b60888eac8b47015c41f8577815a1436171917704c9128e1fd8420892720043bd811d00f505f609282df09663b6418e900502fa2f4223bc11d2125118e169864b02c10f762f4803d00b211ac8a39090832b00f48534161851e3f0207dc8370cdd028e1778862810312b430482b104c101e672b884880af03ec02b8b9501020a7403c803f025a031c05781b11cf2162c8f3408180f2361c0408245045637c469380a3021a048c6618c6c814701e4040829f0bee00fc249408180f2058404e807902c2048c63680c3010237a46778d87159a377c0ca88df1be211a41ee8d5110660aa405143dda19e08541518f231a4d06560918c6d018602ec0868b951bf619940ca8f3d1d7506566c38d51106641b20b0c079010237a46c3803f02c203e40638833015231b408c896682c301e40408de919de361c01f8277052e02f46a881611be2177421b845f032a377c21690db0bea254423183dd1a4d118e152829087bb07b40328e3f02ca070a148c5dd0c0e136c42188451d621e7410881fb800238520cacd87007a24fc2698eac82c30a5c6a88277086e117c82c8ddf0472028c1528d2681472c5449f879d09a6427a040ccef1b0e00fc3298593098204bc0ca80f9018e354441980a3015202046368dfb0552217c277866520a2117c0b041958b2604bc260865304ee0a5c6a880811bf63fb42778c6d08be11ec15480a502c3377c58a8abd127e1e6c2bb850d1d1a) (ReplayFast.packedGroup 6 0xc0c11a87c1216e316a2d1cc650232168a153caa912e2131c2688aab1c6a2a92082c5e31bc2318c15b8697046a36ca040c2390102041415b8c650bde3182082c10505c2165c0f1864c820b1d844b881e302323182040cde11baa318c30081e3056e03ea02dc03f107e02b4091806300b637cc6f280811a4a061c6ed90591bda06ec22f8291054640740828f870ac6332c3f241bb824600fc1534187893a061c4c7845f09aa3d047cc8b1681033794762808080b700fc41f85170246016c0dd90590d0a18f46f58d230522117c15346858562347c76285950242265a31ec5e30c6e41643518063024602b40f780fb124e000401c85ff0aee0b9c31e8103094e19c442d88371d5e1f0484887ed1a3518f607f853b1cc6320c651845f052115de2bb8aa88bff378468f8ca1159e00343648de6837706ec6f18dd91a46078c158879d0f86048418141bb879e136c68e8dd5056206ec17385779d8a17fa26dc1e3093a18f468f405b80c6048c28b883f015a0b8c11c81051d8a129c2bb82b50d0a136c2f481e300b61e946f18deb105611a484c4685846a20fc05681230b223b140f7803f0472018c01784290d0a165457f46859bc2372c6d987090d9e389c582800d0dc915de1718aa10a1308d421444db9baa020611a842913062bd42698afe80b718dc0f1879b0f4a20dc3b68081093a016c6f0436d81be00c46058c0f18220db45d482b7023212a418187c50f8239bc3be89270002000c06c436d80ae2234061803100ae037c6058c0f1822136c5e7888d0a2e20fc2bb8c0d0bde3024056859100d207bc062802f04b206d4171806903de1c241b68e27044a059428445ff92e2134c55745ef88d2061a26dc5e30c120ac407d81f6893f18241309096879f020442788531d6239bc0f189271a3a00041e2c2b12121037e02b803101be37cc675834b1822178c01f812f079e31a424f8ded09b6349427686070f521e741e244db80ca3ce46ed81e30f4a1e7441587c306020a8c1598dd109ce117c30e86210bfe1b3c112836d1b71127e79f82391bb634940f182af08f71e743e1811506050f3e02b803101be3044097883f007e0d2c4468b8f19d6127c692850d08be120c23d8ded1bb61a1426d40df80ae00c406f810d024e04bc5d48bc1181e0adc14386370bc63adc7568705007a00e46098c09001a2eda06fc057006220fc06f836b911a03e401f81fb97820a1c60740df80ae00c413b80df19d22f040fd8c3f056e0f3c67385d70d2e337411a836a879f08e41b5cf35196507ee06f8ce90c6e00c45e08b4b04ee015c41f849f1966182415883cf02a30b9c67085ef0fd9037e13b80570062037c0a881fb0d461b9c633836b1a451b9e35886a301f60f12358c2b1056e311a1e2c1e30d620f1423d8f83206e13ba1e2cc61078a419c68e46b1979e30345d48a7f20d11a8e30086091a4107ee41f827702a207ec6078c671bd60adc2ee8697046a36da34bc6010d9e29620fdc0c504ee02b40f781fb05460b842cb81e30c9a1a5c0328f388d2f29fc2d1464d878a168e21289828b2f1e7407d87c30c021fb46e641fb8bc6031413b81fb03c6249c01c8597056e2ea46308c3900ca11ec21681651f05165e4b883c514fe08d423d8f8f0b2d0f1608a8c6083f718dc3cd87a5106e20ac3b082b718ca180484c845f09d2129c33641519e7e07ec0a883c518ce3764219d0971c92078a1e2c2b10c123cfc07d81e318c20dae08a906682a334740a88c4683f73cfc11c8c09175205460f182b70ec1037e13b8057006220fc0f7836b02a2303c1e28d2305620f3c1738dcf0fda1f143e08e6f1d5e20dc84880df03f50f3e03180c5015a07bc80e88fb005e06d42018aa0878b018c13b883f015a0b8c2c88239020a37ac25885dd079e16140e084ef194a117c23d803921323ff41e2415180ae20fc0f7803106d6031413b8637093e054415182e7037610cc2d1860901f6249c0008f7e82a320fc0f7836b093e178c062827702a216140e084ef08be193434b82b11e9a2a8234bcd210b461a2684c86859ffa078a326cf3f090646b45e783c50c7b182415880fa82a320fc0f7836b093e02b40a88253203a018c08284b1079d168e68e8bcf08f60a9e7c78f4082a318dc06282771e7e05440f1879b106e0a9c5e784830a1b018c273ce550141127e05682e30b2201a408284b1079e15948bb849b839e1cea1e7c1ad03de3f7c0e18ffb0786243c29d436b9d662cc20ddc1bb0c1203ec0f189271b9200043f68ea3212103ee31b80fb0f3506ee68e86891a3505466048d1d203a120c03182b11e8223ec0a88ff2814f10bc48f40818bc642a2018c07300ae20fc04080a7111a00c428b836b1afa33346c08d831afe11bc01a85e32132211442587f90ef22eac6bd804b01f20434643807b0c7a01540dd8c5686d7145c039834b093633a46738ce50c6e175c300846f2132210c4228eb1106e1fe42568bab0c7a338c02581bb187e0adc2548670837707bc349907510a201a412c81bb0c9a0dac1b683ce893700d414384399bc637ac23785dd087500c60188ccd1b02360c6bf80350bc610e430090990196117c236849b1b0910ee84c843988722112018c88d107e02b41a584e719d2339c2eb8031187e044415b813919c6012c3de8fbd060a10943e28867108e16dc84c845f088900c66748ce70bae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc0fa86fd03660efc13483c906cf0eb44a24269921e192c0f786b70c1618b47b883cd09f21b7c36e8269128a022477d4269849e27140368ebc8103000c040805682a30ba4340867f040a218a040c3670bfe3e6472d808103d609a43af8fe7018602ec762851f0a4605cc446812f024e120c1148071069220540a84269810217fc72d82690d022ad4762426993062a840ff8c4a810317fc41f864b0102030c312904a810320fc056864b0bfe396c1b3898301020a8c17282eb0d0209a413982771e1e18f62748e631bc2347c631830186023a8c27640819cb6260c41f864b1f3216147818ccb010117fe72d836c800f046c090800686cf182c1b385f1048618cc78784f388520db21b3c60b107e07bc325836706da13cc174868110c618bc2ff8625815a1d7c061852121ca09ca2ffc4e91d8913ce2c2883f0c96182c7278f03036613cc39c8ec50b42147440844f38dfa13cc7b38f2686cf0d9c41f864b0da63c0a2c8c1eb0dca164437545ef8dc61baa2d1c3c317e1165e2678dd48b2317ec59745779e3e39420ebc2932095023612883ad04a63b0c0468e3f128a3c7c0eb455181960e641e4450d8a1a31441528c468a1b0aa45ac436b97520aa45ec4269907e0bac134888d06d604443688c3e89431c4c605811917510f261288613231d079e236818881973f1c12c40038006032c1e48c251b02079c1cf842903cf360c7ba890f0df21bec37e86c50c6e07ac7b88d7f0bae180430d882910860a8c41b866d094e079c120822917da343c7c082c91a5a3a7c62b41e79afe1b140f58625094201442728c931af635f401d849d03cd0f26065805700060f246bf8d810a1a1c8c1a48e5b1afe35d43678b048a1b397c6c2850d0d9e0d246ba450d96362cac32a81ff11190f260658003045a343c1228bed0a1a16146c08d830c6e01645b984e71f020a8c6968293079114360018057048610a4282c7e306d9139e3048f7e89b725cc4ba874712dd0826104884889430d3437244338a3e148430b8fb0869702cc2c840cb81960d2c09785170246015c00181eb045609040428099086610a47fb80c31e3a2bd458389e502a6223432a8e7a8697032c001824108520d2a225cab1155e1d1c559434b8456012470381ff018e02a406f82a785ee2a82065c00300ae032c153834a82a31c8c58389e50d86062c0a8434b8896095c1a5844b04ae0e6c2258257018622341a483a31f7a2c146f586c91be9112e1148429089608a446880c3111a120c7de89e50dca0d3449d448388523ef45828deb0d9e36da153c0cb0006015c2f881eb04862344153844b8ce610fe391834d10b10a9e153875f1fce3ca481b8e5b0aa22c1457a8b0715f22bb42508afa854f0a9c74a8307026910ce6dc8db71a2e316c6d983cf8c6e292a1b6d1d115fd0c1e790842904150a9e093851708522bfc15391d08197032c00180491c0e112c183434b86921c8a183c0df05ee396c5504303933e265c3a3899c854f189c71741879d1a46920a8cc0f0e0a304a065c0030196015a07dc11b14fd032e0248e07045a08a40a88187019603ec3678e5b130606ec3898006830f02a40638277030e2ff46da8db91b6636dc69d846f023e175c155909911de0c0a0c3cec508522bfc4c18af509a6061c6f041bb93062bd458284d323062bfa0c3cde31bca351c2eb82ab0d2d054611682290092381c0ff80c7015202bc06580fb0d9e2bc42c285a11cb6464c58240fb97fa316c6db843f1a75037e5b482ab055231a2065cd49181a37ac21f8c64810327940ec8a3c80630a1c6f5400380ae00c40018bed019609dc01f8d81107e03e43de812f010235f2065c00300ae00c45f680df1afa36046c18637199a03ec62b8a4b1a1e032c11c8d7e819736046c185e30c0217bc6bd8151108a032c84c8d8508be3bc20a8cd810bc61e7441e89270cae00e40068c9281f700fc2f18123030e35ec82c81bb1afe117c3c590990e0a21146c2879d001a249c01c8c9281bf00c40018bed007e36046c18637199a04bc06f8c5701f635fc0a880651a1e0b247158291094e07ee22f84e882a3178c79c84e71af6117c34440fb9e7e08e46bd84331a1d037e018800317da018c097803f1b02360c66685e31e7235ec0f187a51056143422f8483213235fa02dc1211bc5000e06f8057006220fc001827706960dac08681fb02461ef402d8ce919ca02062ca8ec51515016e14386d11bc60adc25483050f8220dc282400381be015c018883f111a000c6748bc1018600fc675863719ca016c61f81190952292c4c789911966127471a80651d4e338a02dcce500b632cc342860902a215da02dcce5046a10a409089828007015c44680df06da016c0018df31bca31a406181190bc6263c24e8ddb20b237b48348d25046a36e4367899d1d5a1b9401c800d194d000e02b80df06da2234061805b000602046f18d2318ce182408c906681031ac431b8081054e416435180fb124e000409083030f8a1f047578837212219c42548c46854f18dc1e784db020b34745258c608103178c3588d1f18c6182402e80fb03c6249c6ea803920b217fa001c05b107e000c6f18c67056e046425482a713220b8448040038bc6020482c810500060adc63281f70c6e1e943ce876d10561f0c84c892f060d000e08285e3054e0b842cb89270002000c2d186970242) (ReplayFast.packedGroup 6 0x15c0e681bb057e0c54118888d0fc60c0c2ef90c109190afe18582d9059a0b5c189888d0bde19b408b89970ed238d421b41bb839a015c0018505037604c48c98233045e3c220ddc0570a0a1b140e68003057e08cc11782310f2a1b9477881bb021a049405d80c3111a145c33687050ce61f3c36841bb800608cc02b8505045e1b9411887951de21b1435b86eb0a962bec0dd8f9f1ba90afe02b8505039a000c134c2d905aa46da0e6c1cd00060c5413481cd00ae000c446862b025a00fc5d880c70752092c18380a9015e1f1c15f91931e110afe33986e307522ab418386c50bde12e47318acf1166189439c82be8c570734001831b2332465c0018269039a0ea412a86270c6218b402b888d0c52118c717462989de17bc2468503886e265a220cd3b1b6e0a0466e42c1862a11440b08bb1218212546118e0c84d3073400182690a060c5431587e300ae09a4001813106060734281844b08820c5486e888d0ce618a47f68f6b08060b02314c057062a223463a863d0cda091c06786dd0d9e2952220c0030262073418a90dd2332465c02b888d09de1104317862917723a047b5863d08c626d4578463d8da2043c3364503826213ac20085030d0215942b991ed189109a63f18057039a000c134831b06060c54446862b0bde123401f80c701521e2a315c4630c7912362f7811d0da109a60e6830f0005073602b8003039a04c427785050c62464c35b897a839b000c3738057039a1414362848d024a02ec09680c3111a09a428bc4631c963dd2134c2690bdd123602b81cd0a0a1b1400186e7063a09dc147898315ea2a8435b85170aaa1bac123875b091a18ac22a90048a2f000c02b81cd0a0a1b9c18e828f13062bd455086b7018a09dc1d185168c5731c431586c30dc6181c25b8c0b17b22ea4268843c8a2f1b1428b8c710da61b0a39fcd1f1a8e0af46f24517a0ee3d0412a41cd8006015c12587c90c4e18c431691e5039a030c446851708c617bc36887050b2a11ac57541cd8f92000c373862d063a0a3c05e86310492092c487890d1f6a2a844c18e1d1a3e351c6058db30576064463189e5039a28a228bc5170f851b9e02b800305461cfc373813109de13ac22f8309111a0c1c3e387e50ce61b8c30390808fcb0c248cc919708a218a4317883b0d022ee416d88c30e76125481c80c68dcf000c02b873f05460c4418491972332223418385ef0f8e1f9433985050dc61b9a3f2c00306221f2431386310c5a398c3408e2e8f93141402b47c780b20174368887d0cd91f0e4868e2e8e7f118c14780ad059e1cfc7198a4c8f7b01a4564479f847608f43cacaad102d1e2e08b866c8cff07ac33f477b96ae25123b6cceb050235323a7cbcf181e30346048ba917fa2f642f086cf18dd1d26236843c8e2701a44e347058bfe3762364c7051bae11bc60442bf857e1b22382c46908d6303236ec9d71a2d09a618386730dc619b436e82688dcf1b1456746e38bae177467446738ce637aa36ec3070cda31c436182bb0bba2f64089846f19691b4e2ee81f71a521e9426891dc857f0afc62382b918a10afe16282bf1a111b465e08c0f05022f62364cc5f1a360aec6a146c3997232cc15d8c3e8d6343740548f6b018e011c7fa45ef8bde378a34bc10f022e003a344cd4319c20a046e746858a42477a33fc6b71eea1b945568617104919ee39d913504dd0c1e1838d228ce7339c1408d488ce3158c2b891ed018d19b66338657987e0a0462844b78bba431437f42c1896e0b0469282b91a9912de6a18dd1057a346a160c2c705823422083cc1f06a904064da896101660404033806b096e3064083464d8b2a2aba31ec5df218118ae68f8bcf0226311a080cac9020212dc2968c188c4b18946928d090586311a312c625101e0af463446259a9a0b2462845ff99c60a046a245ef9a8e0a04672430799660a04684408d85d220ea001c6252212000a003c90f1f2d000e31280570006001c04687e31b020c1c2ff86b70d8a18f42aa85ee860f17fc32642eb8c0e186a134c05d159d023641f826905ca343c1758c5700ba0ba41518d81199a178c32586c5060e023433f868110c613ac6be8e63159e18ac6bf4269907e09a482580c30d3224b432b8aa1147a260c0678c57069616cc1294657a096030c326c6c50c6218f627781bb1af915462a88ac10791189602b8e5b0a0917fe0618fbd111911c608e8bec879b044c62b430783d607bc41f4269907e192c78140078fc6001a100c27d1a7505467a382508103027c4a2400780ae000c040878f22120e8c0a8800701862234100867b0d0205cc33f808d03d61ed41838269026a091478542698d0205cc09182f305e2095c3168fb484032a847de8d4b054a0aa412d8d2318ce2b640fa87f482a3001c04681eb0c96054400381d7011b20fc32580ad0186412c2388272800f442404686b7121e260c13483cd000e1a042758201094208ac12082f520ee15762098944840301240f580a905e6031c100883a800f260c5508aff15ea134c2ae822b0452001a2aec50d1fda120e6a382a51a3d001e1e686b70dd6464c00343cd8c620914277800684d345bc046c83f011a192c41f80ad0d320ea4781855d04e5023641f80ad0c9607bc4878269054611c417282e905d61a0433f827310c609dc316808d0c7909a641f80ad0c96412c78180c5125a)) (q (ReplayFast.packedGroup 6 0xc1b6890f121a008c31f8665145e4702128c8870005066e18b8664833307fc3304007921a001a040c0030046020414e81978de2162c7428724816b158c39084b90a3e3bb204fc1230ed50236340817303de0232040c0030046020486785550b221bc42fd809f1542260c0cb85b30b1606b405a8b5516e60a9403041978006433c1b38482813f000c04090cf0b22152a040c5550006008c31f86f10eca1a040408253013e0bcc05480630e7a41ec2c580b114b9027e0018253020600fc2c88023013e0bd2081c29700f1027e12882530d02104c39c8945013e02240cc819b032e162c22e81c28103008c3408555000618fc2c886f10eca17ec2f588df04ee0a5c04082f301521cf4297903f1c36040a040c2f5082618344c18081079918368f28e631a3e37546728c630f2e351a2aac003004618fc2c887650c4a155412981230c1918960868003004618fc3b285fb0d0215541298123013a130c6be8d1f1bc2330c63145558046155400145fb8006164401185fb09d63fb4340860da19e152a2fdc003004618fc3b2812f0aaa094a261cb0b161a2c5c2618b1e8907120c6be45a38b1606bc2ba4597921e3882287c9250a1e246c49a84350b2d16460018e5b1cf2396c0018023062a11c6238885e8abb0c6c72d45558186237a28bcd45191214046a7448f8e6e168a238c5f31f5507560ea894488973784605846d1ba90fc677b868d1c410be621784311df1008e001802305f2177c3b142f98006008c0f782cb05f202cc17387b31cb21bf47ba836d121e143217cc00300460be41b686b7226a1d8a17cce9503de14343b186450cc617cc5fd42a7803e3f120a8c58b220901e60568eb4804701e400180230bee16bc7bb8f750aca15cc14f8eea80f3008c0a8807916b60be403c815102460a9a17cc15105f201e45ad802280f301e40a88fb900f205441b686f10b162c9203cc15100462d94011815107e20a9c1b686f10486123c72e812710f614ac29086f100f2121a1f8c0230486054421482f98006008c14f804902a23d3c153424f853e3d3a0a8c151024a0544312831b06222a820a8c00300460a6c0248f4f0006008c024823d053617dc0f58e950c4a0544187844b0b5e21ec297852b00e22b1c71f832882a30db42d786f10253162c79b40238006008c094815122120a9c0918253049e202c36f86d921d6030c00191950cc505460a880231cb50546094802300060a9c1b68127024616bc378887b04a6202c290852f0a560fc43064129804604a4884812900063ddc01182a70d6e335c4be90eb0aaa3f7440541298046396c1b6887b0a561bc44138023054e02a417c825104a616442c5872508e2040c0a88571010204a2238c1cb1e8d0be61b6887b0d7e209c001913708e2093404f855d05f22a82238c00306da21ec295852f0a42209c01182a70b5e11c427584b10b161a8439a81bf1f0a2512238c87b0d7e44dc29585210de20fc62438e5721b50d9e090847086271abc7d642f98046145c127825111e20c4c39f402380460c6c18883f11541008e0118003053a18a40118003053a39e409585fb06ce0be2314c6b11cf10d9e312864c85f3347c6728de518c61bcc6ea4023861e008c16d82cba36e209c1b641a38a52068a095caf10c56158c16540238c520be474a830f0006104c486812b06ce008a165c56f059518a617c830f08260db443d85210a5e18a2315c6630c862bc2314c885128917ee86d804b229a031a011c6b704aa46ec375802308650fc60928624854f0fc4153459180c642c42a5c3f11541145e6878d2d057a360a286c65d1ca514161b18f2e81bf037c53343a98752184430a86b91166032a250cd7b08da35fa1b5c36b17d90f3625083cd17d90e661cc86b90449132615886370992120225bc52f22cd03ee07d8a8e879b0f346be40fb81f6043c62b448d8b2a378221fc5951b6510de08e8de286030abc18043f18a1a22f21c5c6cf096d0c4e2ca812113010c2e35b867a8583251c0ee89ae857f28144fe8747140506ee5a18b7e825718b409580a78b9a10c43f780a68257189c3168fb505ba38ba001c0030256089c0dd41cd87163e920ddc12b000608fc02b823d047606ec18d85050dca0d347c68a6113c906ee001812b047608f40dd8299009208fc0f5831d22de466486e80c71c7e02a4057843f057e2bc40e69193233a16442fe8950857f000c18e8057039a1e7c556805109721d3c7318d1f1bc637546f08d4718c6175c3a441cd80ae0c0c2258c750dba31c43678b2703ba29520ddc0030256089c095800300ae0a6411f81eb062208ec18791990a0a1b942fd869b0fde19fa095c003057e04c427781bb039a015c18582c10256118c3098315046608bc44690dd0ce6110433682250d9e2b043e6899d1562033c52a42c18616000c15f813109d613bc0dd81cd00ae0c54119822f0582223486e867308821b3c18983f11582073c45943f195622c6c59585df0caa408c57243138b161c9c358856f15e10c2e00182bf026213ac27784510376073418582d905ae2bc44618670857f06ec001831b0006015c0e681bb057e118c1188313062a08cc11787950c522232189c00300ae07340dd82bf0fc608c42318303062a123444642bf8006015c0e681bb057e0c4c18a8233045e08c43ca888d21ba18a40b090c10b7e0fc411243138006) (ReplayFast.packedGroup 6 0x175c84c418183020872192c2e30f790c0e16b871285f304bc09182f914350bd640f882285e30ee459140ffa1fe2832079c0ff02e603ca001c0031b0d0bb63a28002854b0c4480742979a7a06445ed409181222a6212cc7db0eed05e63e5817884a323444b2421f87461a9c7db421b93960f9c4d9419b8352066a0eac9871606077c4f441cf8d660e047e7419987ca06a4067819922c1066e1f3916083331f740e441978ebe148c72881271d89060e348857d0a720ddc387414d8caa291a095c2db063904a60638f37015214a472840df934a279a065c0e70a0d02d62db901480df04c418e405783163242011d06b1ff1007e50189af01ce27ca00ac4bd0976147c2b1859e800f015c001c023000e007c00a800305ae0a74749401f802a001c01182d700d208bc18d801f1ed60fec211401f800e0c54011801500060b5c03489ed0449001e0118015003e001c05a8235085201a41b686f10b6605343fa806e816b001c00f8023002a01a40658f6b016a0db4378814d025102d6011801f002a01a405a80cb1ed60e6c25190e68197001c72d836d003e008c00a80690de2032c06f81298fea126a06fc6c12255032e0118e5b0de2005400f8003016a01a40f6825921ce18441de863f0d06179c25a890f033502d602480150152008c114822d000e007c03481ed016a3dac802842906da440459d40b5802a049c2148aff160a1234367843e81471a1c796406f839e21ea036c6c90895001e00f8023002a01a40038239045608d41cc806d0f56032a036c00702460052003c01f004600540348003000e0e5c11285b50c2a43ac0118015000e0e5c3fa8f76800f007c011801500d2000c8dd806f085201b487390051ed62a740a686f9000d01b60018023002a007c0378069045a1b9403680a30d6e0894375834306f210447b5406f800646ec00f8015004607b403790e704b2087c35d8ac1024e19e487587031dce3ddc1b7863f11be143c0ea406f80da01ba051d1bb0b7e0662037c6b7000646ec875406d804608b4738401f8046005417682f105960bb42124015804600541188015004608d400f84f30006008c0cb80a3002a007c0368235047201941cc806f15421adc7ba87ab01be44d432082a704e901b611a822b04720f242a8836d07fa108200fc023002a08c4051802303da000c0368e9500de1bc4286887b077a185400f406f802a1424011406d802a008c11a822b047201bc03280a3032e07b4001863f0c260f2434186c11dc61bc4036873d03ea060c4c18aa109e2433c09480b5111a312c34e8c571a5a1b3c067825b146102d601f890f0cba165c1f884f90e4202ac0178e3f0b46051424b894480df008c00a8003032e028c03780b506ce2a8205ac023002a01940518239046a0e6411581970752032c560822480df019411c823507321b9411581ed0c7e184c1e48363158200740504015816a01bc00a812b000502d6011806f045e000c8dd80b51d2a00540f682f50b7e391205ac06f002a000c05a812b9fca0db205ac0030c7e008c037822f002a46ec722406f802a028c0cb8003219e02d406f806f01f6136a05ac003002a18fc037836d0256475c844406f802a44242a540158146065c0118003002a0a7418e806f1dc621ec30a90dd044901be14e8471063900560cb806f002a03ec4c1406f8146000c8678197004607b474a80df082625c200ac0a30006433c05a819700463b8c81e86f100da0c9400a90dd053e422200ac32500de005431f86130e7207b42f59137045a08dc2f3860f08e6198c1e6827712e20a5c8814129854a35fa05ac0b505f2008c0f680031eee1bc42c5863f0c26248205ac0b5032e008c0f68003233a13ac21685f521b6161c64d40b58146065c01181ed000618442f582370c620eb4277863f0d0602d417c85048147028c094802305b20b541654129861e028e10d80a302520db2095c5f7033104a601185090146086c0cb8303079a100448184ea8147008c095819703da000c378803f01463a542d7850d0251028e378863f1d82028a095c197004607b4001914113060f3427586811d2a04aa10dc023090608d4001821b03da094474a82f484a346ec1284483a212152c2418f768a97065c001898313520f32241c02305de3b9a22ec769132d104e1e6812b8a1a04aa1d6ce950046000c2f5861103da38ba128c63f0145065e01182510262065c188800306360be418b81ed1cf216bc16586f1017e02ec79e85771025065e12883170006065c73c43a797b209e45e0436b806e31e2152cc6505523522128c2a504a10d9e86780de85eb46ec71742a5854a16bc74a802303da000c378887b104e14341de85210a56185444682f5003e08641708367046e08a411a836b0bea17cc2458a45097e139426188d6803f2a8411280df003e1eca1b3c00300460a9443d81ed1d2a1af428686f1077a209c2d78219081a0d9c1b5c6630c86066a1b3c5f70be63eb217ac00300460a9443d81ed1d2a143429086f100da177c8a091a1074e220c06f8aaf1442076c4e442a580060a9444340a38c2607b434080a2854b030c0cb8002852f2db430983250792014c032913708be42ec1b541d58d6a0d8c1f8419b8b463fda040c51f0a56409a011c5910006008c31f808106da1adc14b829d0cc246ec81383ad0a46066c18e896905ba075214bc0810b22))) (q (q (ReplayFast.packedGroup 6 0x8865a68574836f0f3452a417f82fe117426384cd162d05fe58f876909a62c420bdce990b3d05ce1508461012103ce17691e8817b02f404840c38b0a3fca053c5b5205100b600e81ef1f8500ae00e87b4804b030c048401d82fe007405385811216029c2168e09004a007440c4025803a03cc0538173085a38247ac85810a4624a40db401d8442056c04880f3014e10b47048f590a92007401288af11620fac89788aa804b00ac00e80a71eb21524291815b0122029c2168e090b26076c0bd8025119100ae7aa80a6804b03cc05381731252232c1f5912f118900760538f59085a382445d852302e60074016802b004a077c450892903b6236a079c25101e61d1c110c9350b02029a079c0f31271029e487815b04a241542e4815b00561744110817f01e616ec33080a704e202442e686af02e610c4217904505ea35b46d0827b1be90bd60bf80f311f224e2128c17f127906de17a825082ff05fc0db9101118e03cc894891085eb170c07990f511b10946079893711fe233a0bfc74d02b617242dd817e8443007401580c782b6031a0dbc7450b9216ec487815b02ff198c3f140f3921e05fc3a2910901e605cc218842f208905fe0798173086210bc82285c90b76056c3318091005605fc138875102ed05fe07985d1014d03ce0db80f302fe22b20dbc78f036d073e2348c1a836f05fc448817f084d060e1458cd882ff1bb4079817b073e2a520bdd117111623d4451417788e622a469c82831b4503ce87b801d0056031c0798585074a056418a40f382f603cc015801d018e056c0bb40f3803a00b42e880f31edd05ee1b889ff18520ffc27741779122223c485416395aa2b4421a8ad281cf071c195409182c6039c048817703be259a0bbc1771381024653880bf02c605dc04891a1039e46840c180e70b26223404382208123058c0bb80e70b2622340488f55036e021c0e7409190fe058c048816307360de2048c091017e05dc073888d02f605fc11085330d2223cc81781ce8443238c81781b682ff039c4dc88e103b640bc507417b82ee05fc0bd41cf9fa6039a0dbc0e71376076c508417f81ce10c40b988a714b644820bdc17b21c6039a0bdc0bf205e285a0bbc15914e244c4468815901ce164c503879107260e740bb803f02f625040638f4f004e02bc46e823d045610a420f873308022bc4332895d02fe23046ca417f90fe039c0bf81dd0fd105fe0738593111a0f220b1c163019629c20b1ca71073e2a540bf816283072294073417f873e1d448b2417b8b1605643a68393073a38ec11e803f05e905e637e81b304be0f4c2068c3682db212459a835682af1014110815682c723b4073ca7102c63f8c3768c29111a05b44d089c301ce26ea0b6c1630ea607347f186ed02da0dfc21481790702282418d895e82f33eec50c416d82c61d4c7878b1d012229dc376888d02da29f47c1896a82db058c3a981cd1fc622340b6894d141105b60b188f7163a024434881790ea61d7c290851d0b0a22340b686b316021dbc0c1886d028e1f4c0e185710ae61cec39e836f07c20d941da839b1a8105e60b1858501923f8c376888d14de282c0738a6882c729c423a888d151a058c2478a1482c705e40a3848d12ca1f2c12889bf11d223ac4468efd02c6205443f8091036e05fc0e78a6282f312344b288e911d605e424689650f9609444df88e911d6223470d81b707c2258c24b80bf005e05ec7138a63063e05b41c086b31cd22c0224bc48d12ca23a447586911c9a0242128c251091b29c424b89bf08ea1234546447591d223ac3a8858d08ea285224bc497140e285224bc88d01962a34247c0e714f1123644681d9142a12343e68f55234229ac531809110fe0e0435986910afa1bbc29c886f0eaa2a2c386448d94e2120e1fa802288eb1d441cf80cb137e459487040cb8d320e7c3a8815907261564214823d05e102460488a8514e23f8c0658a12812311d450988e711ca120c4ca8ec901da29c4048902e8907120c0ef89bc890729c423a8a07142511d653881dd08ea2652065c88d150a1bb40658a8888eb239c05f88e5205e284c0ed905d137911ce454827b051235ba238d1bd08e234141418cc688e309fc1458d6e88970a0c61d443f968e24ec1418a60884302cc4da8e4b0ae90eb64f78d74821317c408440f1875a280a071c0f101c5056e061815a865f0cbc28144138c4e45ca1e8cef72041056e0ad839b0e9a10a42c5829d1c250f261e4899c865f11d4197439983660f42197cb0d09a22c5a160cfd7065e0b020adc15b07fa0e620adc15b0ea63d321ccc39b1335056e0ad87511e990c560ff82f482b70e6c1cc831502b63f5a18ac39b062a0e66201899a862b0c54197c1db08250c56160815b872622fc1cd84210a7e16cc18a8e9708521ccc74a815b07361e4418a842103fe45541978398884b3b3413a4399a31e18cc89b839886a30d5c09f835088430e6c20088b6879b021c52343c9810e263a1dcc3b907920f321dcc94b07722802209c1df12ad0fee2b98f4687e336a41da8d54879b1b5c52943c983b61e321dcc1dd13650eb604389f2814f05cc07885bb014d05760ae8bfe875307c40f58350873316dc886437983e216f40f585cf0d5e0d42197c5c1065e3eb21bbc40f0047113401191da86df0ba42474367808a3ce2127c127049d0d8e27d85a2843b) (ReplayFast.packedGroup 6 0x13fa2aec55d1b29057e0af8153005d05960b28f1a8a9716342eb854b177d175e1438289178116365fa8bc9050a303a2aec28b19a5152e1458bec89b30a1467a44af850a2f0a255c28519e5126619c835488cf02a4034802e87f701640fe84ac834714740d141578c16055a1fac4af09310f6e067846715e9026e8778af28117026c2ac84df08a21aa43c984870dc2022a17ac2f51f1505160a2802e87331bdc1cc43958bae136219ec64b04e50afe15f833d1b1209ec6a9433d8512152a15fcdcf1a8609f46bc41c98c9609c20d4c5f707b5066e1d184310dc906661a683431c4d05be1a3833b1c4d03c61768b948193176c2368c86804705bc06489af0332279401180c9135e3f8c17680f0804703244d7816f033628141ea89d913ca0fd4011419b819226bc0ccd1a113c905be04889e4819327940e280c902de164c376801e82df03240b78a05012206a44ec83d501e30c847df858d01e103260d489d9073605bc502809107aa03244a3819907f21d1432489c903361f7c19e81c901aa27d47f382ec835305bc34c8ed5035106660b78395033206a615f80f08193077406789e501920fe40ccc753039903260d48a0303ba033c4f28753012205bc5028585163a1d7c4fc80c90a421a444ec83d507ca06644e48401180a1cf41fd8dd2835327940ee86ed019d05be4f28ee307f205bc73389d9035240f41f0914113921d3445a8fab0fc617cc34f855d019e3c3c4f587d10e0213043358405095627d22aec55d22b90f260ee83c8810f2bd40438b0484ef09dc79e453f84ee14fa2aac2770aa9196e13b8b5c884309dc7ec406f84ee01ba094c27702510dde13b837687b709dc1ed432b84ee0caa0bcc27702f1056e13b84208123056c048464d84ee3d3a011c277004504ae13b812a8c7b09dc86e430b84ee0c2a03cc27700f105f613b817c820309dc080463384ee2a2a318c2770f6518be13b8b5e8c5b09dc4f640b784ee02da315c277218118a613b89608c4f09dc385462584ee1a4a30ac2771d75184613b86748c1f09dc395405f84ee017a306c27710bd17ee13b8f5c8ba709dc4b445d184ee2932137c27704dd173613b91888b9309dc4da45c384ee465a2e0c27722d916ee13b895a8b4709dc7b040f984ee03e222ec45d0121165e13b904a8b2309dc7d1457d84ee1c42241c2771e650fa613b885087c709dc70b421584ee08521e8c2771cd90e9613b8e4a867f196c048429f853e024214dc29b01210a4e149809085330a64048429d853a0242062c0c501210a3e147809083ff07fc048426d84ee09b218ec27706390c361868090864309dc332427384ee09ca138c27704e10c5e13b8660834f09dc0d34309862e024217ec30901210306060809083eb0f4404840e581ca3cc2079c1f103d605641d2834e819f033c1fc8aff072a03845938087162d038657f80cf07f21d142be81f502b62ca40488ae307aa0bb2067caff019e1004067890915fd033e07089970afa2ca457f815b01222abc17e80cf149e0c8457190c107aa0f8c079432182b6120a067c0cf13fa03844d840cf95fe056c04880e1132e2abc17e857d0726281c2d98a4f019e19945458079188a08f462c40e195fe15f4594815b012216441ea8ae30b2e1d141908aff02b615f459480910b220f545718a8b0cca038452788d113fa2abc1f485a30b762c9c1c083f71f420cfc6de45bb8b2e1d1457f839f22c9168e57f859102b602442be8b2907aa2b8c3328a8b0b2e1c1c1fb8e008b2f2bfc0ad80910afa2ca42c883d515c62c5c0438699164d164657f857d02b62a2c58b82ed0afa2bfc0ad80870cca2c9c2c6c7510a65038657f857d02b62c5c3328a8b01c20bb429980870ea22c9a070caff0afa2ca40ad809112660f5457180bf07ea03822c3c03f008e303c0c58ca48b0311cc7fa457d95fe468440e8fd715fe15763a6855c8a7f2fec88585f310be16bc79e40cb81961f64065853f0d2a30a43ae40cb91a628f40658a4f02b20e4c04487b9007e0dc2065c5930e8a28f406581b681e7096c0798d4280570e94015457780c215dc13d8279169515de5b9827f1691150e68d8c071b92373483f8dce8a2f451428b827d0a8637622aac0471e6d15466db86cd1bd5152e1418d2e8a73152c29c8d9a8a9709ec1448d688a7703c429d80871faa2c9a29dca4703b62c5a29cc2831a65061e75881868a670bb46fb450f83823cea286cde319ca0a1c6be4509831e1416861807c82af192c1b7401d803a055a281c01d15890f4600e83d081ef007407b44f3803a40b2219c01d086513c600e857689b7007435a44d3803a2cb2266c01d1075131e00e900681cb007407244b5803a1aaa251c01d1e3d126e00e8c2c892f007477e448f803a3fda246c01d1e3911d600e900881d700740754473803a14ea0b2c01d02c90ca600e832888bb00747bd4435803a2182218c01d1ee1055600e815481c30074070442f803a391a216c01d1f5d109e00e8f20880b00747cb43ff803a3c421f5c01d1ded0f3600e87e686ff00747454371803a38fa1b7c01d0ba500be00e802e86cb0074615432b8b7a3f2218fc31f19fe09fc6b4431f85160a0c6604031863e339c0188d7e863f0c7c142828b1b350c7e67f828919a90c5613d8bbc85eb38cc35b875c829b053452b425980ee09641c142a18c0e039a128cae715c1)) (q (ReplayFast.packedGroup 6 0x149c14d856b0ac2074439281a90e75034e06983410645058e1da816281a7034c14c804903d615b42b584fb0a4a14a41e98227015a00bc11e8071024a1932069c299047e034427a808f1d0e149c28e81bb00c2034c1a686e903460a0c5c18b8717220a5412d823d166241fc1138b54852b034414c81bb00c20a0c5bf823f170e1b3427a808f1d0e2e0c56f846d047a2cc20d1c5270a3a034411f86e90ad6158439481bb00c213d45be851b17162e8c1da8ae90e0e2b740e88ba481a706ec030823f01a213d40478e87047a068c14a8b9b17022d145be8ba1167211b40c780d3076a275214ac2990506034a0ddc299009207ac11380ad0c5208f432b40d3847e034427a808f1d0e149c2948b7f17062dec5c3823d044e452459881bb06f62d54236835d139d03462b0856d218d023e04784f51091023e0ff8323009a07ac292851d011e0344332916f015a0ecc093812f0cae08b424540d18a4a1474068408f8a4a147404780d1847e08f4245408f86460d041a681eb09f2023c5c18b9116e62dec21585e50d0e034412285e7085a08b45988b8f0c6a2d547b684ac81a30c8c1a3808f16fe0d345c885271da217dc02681eb0ad615a429285610a3a122c2428b871d6604bc115860d0d9a04a459f84bf22de0bdc068408f864603c42fb804d03d615ac2b485250ac21474047848b090a3acc097822b0c1a04a425f916f00c20bdc13d80d31679023e1918341068e07ac2b6856b0a4a149c294851d048a21e42f3822d090e0a54047806107a60bdc13d8b6f16f22d4c4e88b3d076a0b2454b43b38a4a1474243824509090ec65e3827f17c10c563368285062903c61cd80f0861f0ecc1d8830f03160c5618a8bbe87670ecc1dc818b16d50ee65d9827917b10ece63f818b17810ec6142827f20250c3e63e827b18f503c604880f11f560c8215cc41f01aa108a078c2b90e3603c421441cd9d52018413d8b7481e30ae42c580f1038606bc2b68e910e36024438c831b1aba01240e688dc81e30ae438d84231fa217cc048860d0e32162c02381bf069a003418786431d522d4474c852501e2018413f83b1025a04c4822848709862d321d8c64d0d122bc45a6430f812217cc8d742b9864202420fcc1b71d5246ba0dbc71f064105b60a68fbf03b618ca06ac31b03a20c3c20d80910ea603540b6903d036e45f470d85230a5a39e42f7864d065e00fc0fc41b7857239e423385ef0896071c08b895682db05b4048830f01aa1d4c0e8841b0e8a40f43a883b1076639e4233844b038e06da1d9c2b901210ec68be8e1b02fa09be297874282db15bc13787530e5a05b4162c0a902d105b62b985650386011c06340d58ea60744187841b083a02440f785c9015a118c3158161074a06cc2db87e1058a16048be847301aa01e40b68357224a1b6c8ce42c581220c3c13785c908c61d4c0b482b98c7a3daa137c091061e106c3a982c508c618ac13785c10a4214bc0e0913305710b1620d80910ea6074416282eb89d619fa162d03d1cf10ae6307867a854343541dc426f8e863e2c1374297985e30341418be0841f01640c8835f070613dc10641d1841e327438b871f0eb21d5c38d841b083a074411e823f063607ac04880490b023e344a482a1052e2dfc6ae42a180922e1c6ae42978d9a2e446ae41d1841e02442fb91af0c86327438b871f0eb2183418d841b03a201243268d5d0d122bc45cc41d1841e327438b871f0d1a0744030831b012201246ae41d1841e32743ac823d06361a340f5841b076616041cc8f8d03a1083e113823d047e0c6c34681eb061e106c20e80910d2610fc1a6804d0542083c14182970572341c2eb84730c9a0b1462742b9812206445f28be117961b34326835f070a2e9c3eb8eb10761083e1078daf0322301a107c34d041e345c6da8bfd1a760ae483f885d1b61083e0c88c0d18262f3c5ec85d90d9a0d7c30382b9041e1ec441582ea85431a6404882a10cc6064461946999b7a064460e466381220a840c8866317c60ae45e942a19a3234fc6008dc30c9a0a8462e4663832230bc5e986cd06be181c33142a1821e0a82349c23d0d233e34011468d863645ba162c2c5038e043c4a74689898205fc71a832e8cbb33e41458e0a8aeb17442ba46578a52149427d865c8a3f147c291807088cf119c344444b988a195c145844a8cff05fc2f7c5ef0cfe0a0c1458cbe8cff358413f8cfa8cf745f41604675977a0a0c5e4444b88963112339c5f30c1919c66b58df304fe340a18fc701064218342f9917a819b0c7c33940278b9209bc066826c8033009c00c83188b9f0a1465d446788ce0a0c13f8cf088cf32ec1458d5286cb070c02380f88667173c19942cb8e8a0b2a064c03701910a9607482a4849f07b4233415783de055a0aec3a102b9023e024824e8107023c041837106ca070a0f8c1f10d160dba2a4c29f020319e486d85491dba0c8206ac10101210346068899312b203544b944618b7a07ac2e5831708c119b65d98bbe8ccb0184332827b05062dda332cb7304fa2e2a257c4af17dd198e739820e8cc32ea41418ba68cbb01c4017464988d211bc5ee827f1785175e600828317ad110622085d7196e0a2c69f45d784fe0a0c66f458d8b1a2d245a78289169516362c6828505162dda2c6cb8b050e2dca1e6cef300c22e2c1408b4a86670f3419944ff9f36) (q (ReplayFast.packedGroup 6 0xc3c34840718b9605ec0d7848f002e049c09780bf037e06cc0d881ad01e218fc32286410b8e1524038863f039a11640cf41cd8c7e12540cfc70109c901c687e84e30a3220340fc8339144a10540cf826f00e1067e114822d06a622e438d8adb07e2001a0bdc58b1d52005c0bd81270262162c0e1833f0c7e19142928577092a023c1a6917b09c905ee2c581c3008e190c00b833f0c7e19343808af0802f3c6400b4163837e05ea030c125025a147a00bc33f0c82172c2c58061092e06b431e8129002e0ca2030c06122aa03c4105406181e2190c19f863f0c82172c2db858b0cf20d8c230806103e601240b182ed1bd237545c2871b158e3aa42878d5d088a379c26381ad19423de42808bc50316417a0b1c061009207cc2e5863f0c82190c078833f0c8a0d8c23086790b1607340b1856d035a06c40d983711aba131c4498f7914be2f140fc819f1ace355c645871b03160b2c6b2419f8b96190431f80f100c2162c19f86450c860d8c2308163035a06cc024856d1aba0dc452f81f903e606c42638bc5039a3de444986790b8e09ec13b871b033e08fc113823b024a147c1a983391e26156c8948a2b04b628720cfcc951b16365c0cf82cb8a0227dc4d3427784ee36620fcc74510260b2a0b1c64502c63aa20e6c6430c8a19040df850f02c701340e640618b9618fc3208643067e19141b184610b16120c0b181bf00c2143a0b1c4830b9618fc320864301e20cfc322836308c2235c33c86350b8e162c0fc87451eca14fc2d783bd0e76209c75488dd067208bc0d687fb05460b6c0b18d631a16127c629416384fe33cc0b18cda83f3120c2e5863f0c82190c2db833f0c8a0d8c23085c70b1610f438d84a303f20186110827f00c1128e1ab835503660eca241c5cb0c7e1904321836308c2171c1768de9170a1c6c0a8850f06aa0ecc1ab446181ca02fc19740e589860394197444589ea143c28a427781e20094190858b0e4a04940988c771ace2e7c708843d04ee0b0c1a18dad153510f667e8de904fe359a216c5950bdd108e2cb847087cf00dc5d5906108ed03ce1ea8024805703cc01543e58a3a069a013c5670ada06cc0134397808e0c621c8c3390b8e09ca1bec1df019d0ace251912281a300fc05480d0810302041b6429f8566071c50e429d8a423e22134cc9919260a2c63e421f809603e20ddcc81191e09fc65341a589c611120cdd1d91789034e0ef8022810302043a289b70df246dc323819b0122034c0f584d3136e15cc2b2907883371d144db85730aca070c3a2890d010226dc37c91b70c8e0694069834d033506963c78159121a00940dd4081834a0a7c0d2829d0f1e3b9c0d28091121a1d144db856f236e191c44380c50cbe475c66b8a6d232646ec04088650ab21dec34184b91e82094c1cb87f4834b3b9c10f40d38e8a26dc8db864712ee10843c782ed1dce1d144bb817308ce069418b80d315b225dc773831707aa29041f383e515462afc266826907221a9c1be40d3936e15cc2b280d2862f24141ea8912843f1d148db863f043e0c5a0e7c1cf182e11bc6ff41cf88d6073a20fc1ef08c1106e52f815e8403071c51e40dd87a215d206dc52122e9002606d800901b904861cd80d5083e0484048841b07ee18aa090c0d50736107c2018120829b3d4c424412181aa03c4048814d021a108c1008123025e447404e8173048a014411581210a7210b469a8c591a26363c2ed8469087910b613d8c5519863432100c42301aa03c40a688d10736107c100842d0906008a216c8d1012209ec2168022840323441008c0f09ef0644011442d9a7e06445f14423829a234400d80910e8a14ec3ab816c829b006c0a682c087930a241418c84829b1d4400d80d501e205cc024839501221d141c99155011213bc1978371223a39ac31983c9029910662168422840302446db8201083112fe13d8be289072fd40c88d768867323413d8c98824336046f58c671a4604846614423a2d2108c6d0442da2d20a2413d8d6c88470a0c69b441d80d23daa20dc0d51285100670d917d06ee14bc2be43fd8dfa1742008c68700210ee6283865513f50ed602c81fd1595006e3a9801a81fb062c07e408d811a1cea04dc09b14690ece1c68338873f0f848bc8a24872b07ac0f7817286f714342ae8289050a33ea186c273061a09d21bcc74b222503de07b8f308647012432643138ce2068c141828b19890a6e37b85d0852b1b4433a828b04fe2f8a128cc65188e19840e8d07f18c106ee239894483471db433840f58b16442c32d40c781aa0c72055c7b1105611b41ca402984a20fe41f2814c80370e6c0d1801b1fe2383a00dcc0518521004048878f003616d407883fd005240dc2dc80f50c7a3c3c3f18225090609547128fac8053081400dc0ab0052006c063878f1e4a06ec1bc40ab815606ee2c180f11c2502ae214875f0a3a148c2a785530a8e02ac60281bb01221e3c20083fd1d8a04c4274863d090619f41128f7304a906ee07a878f0e76456437c831281571d7c28e8091044e08fc024843306360c642c280ab0e6e0ae20d4c64b0c7e05ca0d2c39f0571068e290875e81a711cc0e140d180c600ba026c32301a601341a680d1047a0694113829b0bee023c0f585250a52068c3068321035212340928070835315ac29285610a3a0c6432681291c7213a42cf89448347) (ReplayFast.packedGroup 6 0x264471a84bd065e116471e80a0803b00fc0048c671b020adc6748005003a019404583671bb211ec0f1408b82e602b40028318803b00240b98d8118ce33a40028d2300ba0f143d4879d003a36040f18dd91e7e0c046f5401d843e1bcc6ec400998ce0024607801d051e352c0a187b71d5e08c404c407b849637aa00ec009181e0bec6338ce917122e34123807b0462092c6db8de31a4637ac525805d0592177431a863b159e3c8c6a5828d0a821b1c366846908ca07bc0b084210f7e200c6fa8dd90366059c1b085f9003a0fe203dc009181e319c6748005049637ac11885dd1a4618f41b381951bb100260398c67002a303c0878ce918ce0154002807b0182035c045831d05460b3c1668dcf0012348a045c0050115035e6338d4b05860294674803500aa035c00980d91a461dfc1198e6f234e37aa06bc005094e0baa060c005051e352c3dd808b894e12a42758de280f730a4011807b006a00140c88db7049208bc6f58d230bba0c748e5909680f700d402a866b000a0a8c17e81911b6e09241178deb05b6348c73087af0ef201ec22f846d1bb2087c6a584e9014a129c009401581aa006c299401380ba0b246d54005802604b46078015047e37ac0458005006632941a3834d068236dc6fa8da7044e0a7436683871a45022e086808b18ce004c0968c0f00aa04c46f18015047e37ac237807b0ee23ac411d82271b6e348c1da8607066a0d747328dcf1b4e352c1df83c0802b004c00a8db7025a303c67480350262378c0458c6700aa11dc3b9879d0ee23ac48d383b71bd6169c1198d23212e39946f984631a95026684b8d22802b00546744009a12e071c3d7878300110056009812d181e00d40458c6700aa04c46f1810d06220c2412482db045e165c6f58d231a96181c23781fd1cc9004e0608015045209bc04c808b18ce36040098df3056e2a8200ac015181e02640458c671b02004c6f98ce902e600d405680d71bd604e42ee8dd90266117c7ab85b704e2009200ac22b0029029e8538d228133029c04c80d799d2005460780350116319c02a8d81002637cc15b810d0af236dc11b85a91a4502660538015181e05cc05680131be636041ca808b18ce37ac129910f02720b846ec8dcf009600bc7809095040100560b980ad002637cc1ca808b18ce026409784c71bc60c3c78084a90242082c00a8af8814f029c060cd230116319c0098df3212e3ac43e08d81056e043418240a7802608b46f5808b18ce36046f980a70456303c09c80511bb1029e116845f002637ac0458c671b0237cc15b810d013a08a410b8c0f1b6e0fe4053838121060c12053cb670c41004e0738d23018208b46f580c101ce348c11580c101ce348c0c4808b18ce352c0528d8105520434607805500260bbc6e781c701ae1e043cc82291b6e06440f040139b0203040738d230312352c607808b026a075c024839518ce029c0098dd9034a14cc09087331b9e10bc14f40139b0203040738d230312352c607808b026a075c30986830df618d42608c6700aa0294154810d171210ac01b846d00f61dc43b98e8d0efa004c3fc826304ce036406b8a8106d606ac0e3857b0452373c2af87330dde14cc13b84291545075e0458c6700aa0294154810d094e137c06c80510efe37643ba803703cd062617281d68183039c69186131b020e540458c6702e606a417280ad042a030413a80910566062414f918d0812373a0c4c0e71a4605cc10a8091015a06a41728275018211f46c083950116319c1598135053e13846e787330a65039e6c0808b18ce039c0c4820719d2188c01a803d181e41646ec42078312022c6338d81055e04341498d4b0faa3a820c4c0e70116319c0c48c0f048a05cc0d484210b2e04bc77f82e9061e373c09082008313039c0458c6700ba04345c58073026a3cfc6ec8037031201dc0c8818b1b6e32941218173015a0fd405683fd0a1d0626073808b00e604d479f8dd90c16319c6c082af0ee21fac0c481730352108419f85968313022c633805d1b020abc3b88eb1041a1ddc3ed87730ff201cc10382431b6e06441ae81890712369c65286c5068639742488df483e317b40f841898be2022c63382af00ba0d341a08df51b4e0d7410687a90f5a1ebc74487db0ef246ac1c280050d8a414c0c440e78116319c6c082af1bd6043417f8d4b0c0e05cc0738dcf075e04bc0648c0e875f1ccc18742ff9bd63604056864b0116319c2768eb10f821eb43f882af021a0bfc2cb8273067f0ba41d78dcf038e0fb2045c127011503be02c82b11571022e077808b1e5219a47c1408b81de0c3c090808b0eba162c37887291dca2cd2045c30f0242378c04580cf15da133c57a408b824a0c3c0908de3072a022a077c125061e378c1ca833f1e5204843a2808701170f6c077808b04150cfe6ec830f0242378c576846b0246303a187cec50a650b6e6f98de31bd611bc30085dd190e1874691884b045e1de43658db6853b06440c58db7068e329212ec05110920a7412e4235846a348a064c0731bd6081c30380c91cc2095c6ec87b100a220ac22f83490c3a17646fa42cb87b2348a13bc58310aa19cc1bc426f824210a212dc17b235d07e62bb8554839b333c13d85ce82f7162c0bd856d0c820cfc0388d5d007e06b4078863f1f1a1c044a240718c8a005c0978131067e05ec0df8071033f))))) (q (q (q (ReplayFast.packedGroup 6 0x360400a80011be6007401680051fd900b60048d81002a00740048d81072a00046f984b3005a030c239811b05e6027c607402d803a00046f984b30012360400280a920f6046c607401d8012016c6c04015822a319a004c015000237cc2318d4b0012348c002801d005a319c08782bb181e092c123831d1bd636dc16e86071b9e39940e3835f0f5a1fc41f7402d803a00046f980050ba500760048d23000237cc00e8c0f005a378c08b8c67049637ac303829919d2177416f800500c63dac0e2803f20ae1e94415803908be13547a080cb2362033a01cc61d1bd500b614c80011be6118c6a58005005a319c2248ce8805b018c16f84b3200900760008df3000a2e2c08e810f1bc6319c7f68abb0e623c3a004c0011be608c460780091112043c6334009846210dc6074001801200740168c0f1b02046c00082430452348c15880c8805b303c6db81910d21007600081ff000200740028322803b002400e8001005a08ac691402d98ce36046a582ab0c761824130917e803b00041498001001236041228deb0c0209041158db71a460074633802d1bea0f7c4218eb1055a07a46e78da7077e189a016c001008609146f582411b6e08ac691801d18ce02cc031802d05621804002834d0686369c713816b20f61ec42538666803b0ac4300800109da1ea43d88e8910561fcc1ef8df5069a32941a18da706ba04ec19385b10cdd00260008009000a45ba004cd4b000201240048c0f047608fc1138db70d46348c0c88059057a08443d78779003a008c03b807f071e00dc22f8e871bb10076002810f18ce02a418c8298801308f4000c03902e6007400480051716013c00080651a460114062824e808b0c94258841d036a1c2402281c11c4d0196000804f00120194607807b0b65019601c8d81003a33a42568e4900c901ee01c804f000200241ca8d8100f6373c158860902e6007467480051716018c068809f094e12c402283670382376471381e3077e1e6c8c888370c6a19da03dc3e100f6303c06881b50b650006027803902e636040048ce905460b8c1738d231b9e3a946c0807b181e182415683c51b6e00041268deb0ec206f203dc11b07b1013e0048039015205cc6c08ce9000a01046ec803d009e0b8c6918079181e046c07785870631013e6748005001201046ec803d02e636042e6863d1ed6101c1f4864d00f2348c2c38c0f023603ba022c0b303960f0c2124039808a00e4607801d001233a43358005171602a4027809100ca0a3c3cd87a51a9620ac0c38d2303da01a41198303083a37ac2ee8601045e36dc1c58df700f6187c36285511bea01f43ae871d0e2a3ae46d28f6880fb37dc2cc815f08b901ee054800508be11b46ec804b08860594277404f800a005418e404599d200e46078035003a002400282a305ae348c85187a90f3a019404c80418096193201cc07b0012001401c80a9007e0c6201ccce90bba07dc3cd82311a46061c050401d803a303c01c8247003a303c01c82350012007460780391b0209346748deb007e02a400282b107423d0422f8319052100e6004801d181e36dc0318ce9000a0104652844f0072013c03e808b23520edc6fa85e91bb211fc29b80451e8a142c01681710341022e00e8c0f001233a465280390f421e2473d80d10756329203ec04f19d2010465280390012007460780631bc600146f585dd0c02469c3d087a506ae1e24415861d08be11a46ec80450bf2111c7a2802d09fa061409b814a809f33a40208ca50072113c004801d181e378c002803f01a204dc0538deb0bba18048d387a10f4a0d5c3c4882b0c3a117c2348f411bb206142fc844709fa052a020cdb7003a303c0278deb01161e6c053801d181e01040048063047200b46918137027e369c1ae824b1b02064c3d4807d1d1216aa045c04f1bd600746078eb10472348c6db800901160d146d381e904963602053c24b02e5022e1d4835101a1013e004801d181e378c67486190bba180403e87a51056186c30e8551009e37d203ec04119d2001432681f6809f117c234804f1bb10076674807d0c0601f400e8d8119d208cc691808b01430a3c6a5408b806a061c3cd8ed680fb378c00e8d81011601f400482d1171618a43358005016617248c081b902b60f8c2db82331a460164674803511aa37642f4846b049236dc0c8850480fb33a41198d23006a352c03e8191049236da03ec2bd21461ebc3bc863b00b201f403b84cb0901022e6748035087100760398de3001219ac00282fb02e600740458deb1316094c17183250b923e1a045c01d00120bec0b980050116348c1a58625080e0fa2045cce91bc6047c01a85ad07f5007617d817319d2378c08f80090a6a37ac1658de3023e0b8c00e82b51b9e0b8c002834b0822099200ec00512e100266748c67001236040b982b7003a303c0458de3095202842a287c50f8239bc41b8b6320e102866c08de318ce12a4088866b000a264425d85630ae20d92045cc670012360400e8c0f022233a401a805502e60014045818500ee1dcc3ce8065043e02667ad8dd88117319c004801d181e33a401a8173000a008c045821f1bb217a40c88db7014e00246c08c67003a303c0028173043e376409c82371bd5022e6c08111056e01943ce909e80cb1bfc0f18deb1e7e376200ec03f00123604633866b000a00746f181190952) (ReplayFast.packedGroup 6 0x40fc064836e80b70e541b88053037e01ec0b981af0362090c116843f00ce0d6421a8069021a03ac02d801b000204d428f818108f2144429580ed08323bd408a40698ada15cc2b38d5c80cf15b42b9839506e206cc0d781ad0ace00a46ae8173045a0e5407182a50a3e0bdc399875f00ca05da014c133038e0afa010c38d22b5006e0f580bb017e006c07180e9035e044400d802105ce07ac0748155109202fc091812700e602ec012858b0b0a0194014817710e605c2014c065098600a429e81b507fd00a6261816d223900860f5801b01d2055442480bf01c606bc091812700e602ec01280210a4614b42978435027a0504782848703863b842c5857d057e130c014911c804307ac00d80e902aa02fc07181af0246049c03980bb004a008406081c30b16161404d402183d6006c07480b28037048c093807301760094085806b00ce01a4010807f037e029c869862b0035029e1d2801b857e0d041a38375003501fe783807f1d3a3a448978c0301370cec1a18849033a026c0408655127606140c18165098a32b203fc62b00f60afc0e38337156e090c1a480a70ece01fa053c25d00db122403680e080ff01f40c5807f0295008601280730176042c0338069014e0084091812703d605bc37e8409225e059c2e48857039209c42e388d10372095c0cb81c10a1e058c04781988373234403983471806078a0ccc46102da2e720cbc3531ebe1b6c185416783660f4c1a0833b180610fc0ce807702ca059c0fa818482df0094039806700d2029c03581b90c5604cc332853101da009420c835900d2014c091810d066e0e346e38341110201ec21f884900b6000408ac5170771016e03e805b00660962053c58b014e06e409991130e5e1d9c076c3432109029e5a0834d1d2101ce0d6802501da0ddc315807303da07ac0b78197022a107c195820d00020c1c09881250896074c39981a3014e18dc511419782de01cc2e581eb0b7a03b40d680250b16065c2d18394832f1bc42a68131024a14a429681d310d612f43068733084501ce24b807282df1d140cb806480e7140c01280ed06ee18ac3e5815505f202ec05f84f1024a085c0b7815f110e10fc0cc8419033a212403985170305085e443817280e71f2c05d815f017e13c409282f90a06009407683770c5605bc0ce888700f601cc108c07707aa052a106c1eb03de0cac238420b8a9e1692103c669109108060e18edf012a0dc20ffc58b093507f678680e083ef153c07041f5898a2922016c12d02e5006e00d802c83d3006c1cf41e780361dea0f1c01b0415026e00d809a83c3006c17a41d780360f6a043c01b010d01be00d806e8257006c09540df8036037a0eac01b1f79072e00d8dbe838f006c51241bd8036204a0dcc01b0ff506d600d89308357006c30841a58036174a0d0c01b2251065600d913a8327006c486418980360c720c3c01b1305061600d89de8307006c4f0417180361d720b5c01b160d059e00d89dc82cb006c4f1415b803627320a5c01b13a5051600d8ad68287006c51e4139803628aa099c01b0829048600d8b04823f006c57d411980362b6208bc66d062a0e9a08ac01b062d04460af81c281e7006c0ea40d781ae122407040f180362bd2044c7a71f1a4364044837081df1bdc0d9858b0aaa070a073c3d50001038600d8aec81b335f45f6846b1af5035e46b904d08de0c5403640d58366402a069c42102e5032606482f70c2e115c84740c988b6088c30b40c186e20512059c0bb02bd029e22585ef09520c4a050c311034d019603287450b161bc43f187250be6096c00d80e1014228f40ee80251305028600d80650b161d1437887250d3e3d9448687e30be602840d68497014e183420281f5018a13ac229860b227a121428e85232389029e2d7873b1d520dfa050c01b0e8a01943f186f10b161c94347865301c2028457d8aed094a2bd2050c0650de21d1472b406580360db4050802b00c9028600d80cf06da260c0ee8a3d01331f6406940818036434203bc01b13d1019600d82ed0102033c011820b160e077c207898301e62b6200dc09900ee048400d8065082e21d423185de80e7016c0c7807c80c70d7c1ad8d148007000c031807319dd018e0318ed28007000c0318da2813f31041458c7281330ae400d83f700c90246218841309b60cca039c28700010196078839b00ee01948218091014201cc17680a7047a0e4a039c0a100ee019404c80d500e608f404f407380ee0354821809100e6001c1c980a786360a82050c4030571027e048800717ce0a0c61a4065813201dc06a9043019e0244238842d05da04c404f82b900ca027c03b80cf0132024406a8471085a04c40ac82f10aae13ba04fc077019e026404880d508e210b409882ed20860e7420b82a122fa386c0be852f0e81026603b80d501220f047e6862a80f701ec0008c8904fa324a045cd3b04fa35d203fc3d5043501f603e84bf17e901f6141828917a901ee1e4843280ef048472d405b80b60a0c13d8d7680cb100c15040638512060a02dcd2b051234fa027cc5905063132022cde11abe09fc67c40438086356c13f8cf680870a2c1418cbc80731bc43a582770e0100b61f083cb1449007636f86e10e45005607c80471d21002615884e6800b16141bc4001800a0004004801b130500262998121000200144c140018012)) (q (ReplayFast.packedGroup 6 0x17cc02d8dd701b2327c023864d021e318206ccddd028e46a43cd8eb11cc23474117835680b7025403f8069003617cc2ea803501b2051c02d80c1087637ba02dc00b00360c8408a8a390be604c40c3806900d6117c03a846d09de016c614818281b3002c098818700d20364070846d1946011c326803a81b3002c034806b026200bc651801b0baa01bc151803501b230e416b83d71905036600581310193043c0c3402f803218f42d18069008e00bc32680af15e2153c787848b0a4a037a060c4ff235101fe04a806b0016000414a81a3050203046a8807f0262061c063808d054600d400085e305ae02cc183407f80020a04005806b052a35140368d47093a01fc092823303120c1c15183dc81831d1417680c1027a082c07040c185da1d14098818701da02340c3409580d6002c5e08ce319d6025406080c90bde04c40c3808d00d6338c04a80c100162f0406485ef04660c1c03782a304921104098812b041e119a064c0011756135c3fb8c3f1d6204941198189060e0a8c85140c180d6338c04a800119722f04005806d019a11b4300821d108620dc31d806f054619ba04ac06b19c62f04005806900da339c190813108da061c2d180e11346043c098863d187e04ac3268047012a160484784dd058102ce86490a280d7012c03585c30c7a0dc40a6804b00d6193407c8187020202a614a808d821e112a045c6f10e5101de188827080d7012c080806b00ee3afc2fc808c80ef0404071406b8b12224c035810b1e52144c0b8406b801604c477881010cd2048c003400b80160404005806b00f617ac03b851d0a4a044424580e080ef002c035807b0bee17ac045800700da221c38b80bb00ee038426f90190122143c0cf4077801601ac03d85eb0bee030404881170166413413c8076812301ec2f585f70b46221c867808fa21e1232045c00b00d601ec2f9917b110d01ee010888680d7061c06480ef1af6002c0348d7f199a2fb4190817b235e17cc6c2806b0632011c2ce8c9280d7061c05480fa80d317ac00dd1af02f60c82005c00b00360322005c01b030e152c08d801b0b1a05cc034808b192601ac2a58ccd006a061c03d87a10f12023c6b8919f00ea002a047c1870e1203ec1a5817507d1022e0568187038203ec17181a68017333401a8c9300f61e843c48237000233342f18035075a1714284800b029101ee0008373199901ae000817300d208546c1801b043e33342f1854b006a030421d803080d3006c0b9821f00d20384060854b1a1e02b41cb818701c201d46498059199a00d40b98001229e1e6c3d08eb10f12053c8cf8149228a35c409b85ed0d16055c6c186092146084c15182c706b2215c4bc40698a96343c02c8001199a00d400d8173015a117c18c80471926453c3d18779208d006e00d809100d60144034806c8037024408483951e5203fc05d80230036206c228809b02e2449c38e807b0b1a069c0b9407b811e04d41a681a700f5006e0488f29003604ca03dc00101b201ec0c7808a826b0824121806c8267075c1bd41099e52001a06ccbed04fa2f62035c0e10a960dec035846f23ca00c2048cf8d01220002035c54b000201ac06c4091872a109c048406980d200041ca842711a2024602b81d480d300040348c091816127407840698002038406c8287012201a41bd40918be2090c070800101b209f409e8395017604cc08485970c96024419e4133845a038400080d9021a04d406781331baa376c2648d1c827b35142358d46826b000400281d48037006c09a413388d600dc6f2837b048608b46d98d1f00b20ac42bc41238a26026a08ac5830e3e001a088cb31170611b45c3410b9cee001a077c10d023603ba07ec1d9004503be59880fd064205ec07791af0ec617dc08b40fd8002152c13e804901f22f62076c10d0c7a19342c28c29008e008c0618075211e2cdc07040eb854601ba071c1d50001037e19081b70e2e3572064c187064603ea060c4a117d902ce6a4846d1a8902ae5e78c1118160f3c5d440a7823a061a04dc171011b1bc43b3407f9a8a135c628407788da338a02dc05b194501ae1bd828700d311ac671405b9bae14046f740578072078a029c10f18d100ee606810f18c900860128071235d005e2fa8025110e005c8d7400980920e540d6802706e23e3400480211e7e297c10382c0804306fc0d881b304e6002412180491f1a009c1ca83710432171c02982a3067a06bc0d685730ace008402b803b00d2016c649406980ae00cc02d8d0f1b0642443d48787233e053c6b883432289016e0a583d500ee3df439386a50e8a037a01dcbef17ee2f345da8beb212200ec3d487ad0f0e1f6c8cf83831f662fa202bc057176a06345f540578322015a010c00904863e34011893b05122982004c1b1009206cc13985b71f1a009c1ca8371043218d40d7833d00a60a8c0d685730ada159c010825707220d1c1a483a31aba038c73f851f1cfa038425b808d0e8a016c0348289001232bc0358c2e801300242368cab00d7062c06f4009986200245e9406980d201ac273908b17ee36440558d9e80d72f342368d1080d336746b98bf3192e363407e8d9a80b7016c27380679822376c2368dec80b72f3c68e846d1a4100a60d981af035a15cc2b8839502e6080c1028f8d06e2016c01080290432095c19d83491e2a2ccc17b865101c6) (ReplayFast.packedGroup 6 0x18e09686850176162c0f78463091a1d0c22a82cf07ca121a02ec0f508e100763528871003a3bd422a83a90651016e8b1858b09121bc47744059847e12248b1884880ab46bc02f8eda806704340c4810d0982162c0198f4902fd00ce08684c100b6130402a810d006611442c580590c9a01040d2812b007e21c4342857f0395016e2d184510032006c2f585f50912025c06890ed063101661e6810d098212e4225856f0226357401f829480ab0b441698e3480671144019823d047e0974291875a806708f411f84888063031c27582d105a605a2015c3971d21009e0ee8186803f00ac0c34011804a061a000c58d02e602b4000801f006200442c5802701ba06b47c682c0804f05cc056858d0022162c0d38fcb072a09ac48b84b48023015401981590062007c2c68173015a3d8c7c28011032a06a401383bf03c101560198031003e00040b980d31ec6087c7048c1f0136019400140338062152c003801f0002061c2c68173015a00cc2e883d101e6046c28783d504d2062c0a540338002007c16081730066165c226403382e6000400f82c108161002018c00100f205ca00fc0010c7a05cc056839502be030c2c28c290b2600040c381c3103e0dc401f80070a96046c134818b04223f2c07a86a50e8a007a008c173015a034c0ca8270800316340b980ad11a201cc000808503c63ca42c281a7221e2eec3c283a3017202d406983c702f1000603988d1017e05cc0568395091e0dc40af848d038600c42c2833100220174000403191a201cc0868395069e0e340188033010a11d424681c30b0a05b2019c173000e152c144828b199209a4019806300b2015465883e9187900c60b980ad0b1a0d3c1d1802706aa2344018805b01d2297c88782191e7e147c28880670ebe138c2cc83791c49019e03981e280b701cc05f839506e2070c2c281e2806300041ca812f010a0274126837b02aa0384795803108d2016a031c18b027642f2013c5c9004e18ac1d282711ea60544287810680bb02041ea82110272076c0a2405b99a20a1467b403d97be0a0c01e40538912038432e803d0516066a01ecc271c0500ee01d846f08d22f0c1458c20807700dc1458cf51a022f1c26b8c42806f30bc2358e04805f11bc2348c2105062f72009c48901c22ebc2378469175900460b680248017362c2368d92800f001c005823b1f1a008c5308007069a001c1a08011006e0004009800b000e01ac11f8227047630246088bfd179e30346098bf908561784351863703ca1b340514011800e0d04005806b047e01b40988189054600dc0008227047600440c8802f0256150c1ba815900c6056a017c00b00d6001c11f806d0262061c08780370002089c01781d1007500de00380358bee006a009c007002617dc3064013801601ac003823f00da04c40c482dd054605f4231822704760004128801317b22ff45e78c0d0c72029402e908d0f523a0c13383bb0686304c3668fa68027002c003806b047e01b4098822702fa062415184630002032412840119b6a36c483f8d16800f01ac005800700220b64119806f00d90046005800708c6004400980370bde04c401a40378016001c231801100260a5403580010bfe00dc183805908d6124c5d540358016001c2318013052a061c0d2808c802717ac30640118016001c035806d0262062400883210c1a17cc340917b09d50046035806d001603ac003846300020a54066830720fe17fa003c06b00160044009806d026200d400382d1031100d6005806b002601b40988011059a08bc0b0862b0b7e03e431e8047044a0cb41a740078026004401a800b00d601b40988189059e02b400383fd0b1e072c2908a42800f002c035806d026206241678007030e1664614859b004601d4070848b06ca14ac2b98742800f002c035806d0262061c00385851852008c03a81fc806b01ac6048bc118222f3c3798ba880270044035800b002608cc01a8c09178230445e7803d0bd2062416880a6806b002c009818700220624168805303120b440c38035021e30fa01ac23303120a8c16880690002061c01790a30cb21ea2017c10f188d004e0058125026200441888233219e00040558011001604c418881610c6a433c119812503de01ac009802f020a3752017c03700020494098810d049208cc0178d1f18c6016416480d8805f11ac26b80e10c0a03fc011401380160494098806b1bb637946348055062209248678db907ce0002008c07f00d201ac0088ddb00fe0254005806d00ce04c4070801b005e17cc0dd80c11bf1004603f809500d6002c01a8c0917b217a431d801300da3034190813100de180400c85bb00360a8c2f98c1300b608bc0d582d505ae2ff4603839917520ce40528bf907760d6c008405b806a01fc005806b012a004c036801b0be6304c09885bb0642302401e85e9179e095402d80a7a14e2ea202dc01900161c0c0358c09025619341cc8047176e21a41d98bf8802701ac604803d0bd22f640058013049208cc5fe8bcf214e0edc5d4879b02563ac41b48c068027002c0868131024a302c5d484a9014a08cc0098bce806b01fc035805b00da025400580a70bd2037c0c3818904660a8c08e80350166347a06fc06b00da17ac03d40d99a3e36cc84881911b81029e2f58dd500f6029a02dc07f012a01ac005813100de01a40c3801b0546))) (q (q (ReplayFast.packedGroup 5 0x1cc02b8717002600140bd91af0bea17ac06b80070aee168c5498073002a0fd43998151039a0cdc0e34015817e07fc093858b02b2070c10088350ae2447a009c17b0ec9003601181d9028500160028013015a0034188826c801b0014098858b002602b414d80170e52015400e80730042001c0f78e91001a014c01980ff1e52078a002c013002e0084003801d030e45bc002818905a2003c087809e800b004c056801701ea00541e880050061005600a8012802f004c01080ad0ec6005c098802a804304b403c401780261d8c056829b0c620b3c74e82cd0c8a41bc23181ef0b16005c00980ad00561d8a00bc1b3017e195c748813f1e6221aa009c01d006e004c096802d02f6017c01080170bee00f2016c013025a00dc00e85ef005a00ec0174013802600dc78c403d800e011424480e117be09fc0cd403b80b20384028803d000d004e01d85c30c7a0104326831906e202bc0328187006e007402380430bde00b401781f3047a01645e28051021e004a023c187087a31dc0f9823d021e2f12021c17b006e00742c58717003617dc110916b10d5010631e8187006e00742c580490096011c01f85ef038605ec02f80b10312011434b80128077019401b801d0b1600642e1803b008210f42f7871b0e2e062402180f702ba0b02021c1ad23da04a2020c5c3003201241918f308077162c2e1808905823a6c0c44037826201bc01d8047063202bc0ac803709d60b1474d82c0806f0c7c01b403b806e006c2f985f70b76162c1ab8355071a03540e14037806e00ec42e85fd10921ab473f403b826200dc31e8367008202a40c34037800a04c401b806f09de0bac22883cd0b161bc41f98d5d05821ff41248092806f01bc09881eb047a01240028f8d03cd00be6af8e0b05063782016c23f0bdd007600e80e1005a061c26880f0805b0074260802d0b4600bc3228a930b220a6c138830d059a0b3c7488e9d027e123c23080611e0900be017802d003a038401b85eb0bea04b4003803b008611ac67a827f1ab1010e1d8800680771924003403780f600b2017c311005a17dc8d786430b4618b41f5860d003a08fc11e804d00a20384260807302a207a40e781bd0e960d8c02480e4805b0074070803b005a0144017402d81c200b4003829508d611bc06691e5008500be11f823d000e00bc14b803708d60a0c6ac403b8076162c5498055809a028201dc01d01c2162c0968125015a118c003829b0e523bc401d80338b160a6c39386db016a01da00ec4c10066061c096801d00e2015200ec033030e3ca403280bb098204b402c805d017e458c02d913f003a026c38a8063052a234427b82490881) (ReplayFast.packedGroup 4 0x20cc0328c291e1e0a9a000c0010e96001c002858b00061c9c0b980ad0535000e18f8001800e00142c58065000220cc31780030dee1c942f9801a8003001c00480050002003c00d85eb0bea004c867800b09d6290c2908dc48027006c2fa85eb01ae13bc521855723b60b02007c001000e00142c68173001e193c0a8400f800e00140b980ad0b1a00042c58e310dee002405b800f02a217ec00583f501b6290a007c58d02e602dc48b840d03e2097a000c007000a000437a871701a500060038005000201a40038009000a162c38d87630aee07e46ae80190b76012c06b84ef1486155c16081ad230a3d0c24c4007800e00240c3800522de0c8c01a807d0236043c027400b89120384003800b002e003c2358bf3050a2f1a007c4d91b19002e24480e1000e003c009846f0956002a009c4af000d003e234846d001d00260098005001205cc2c58015069a022a00ac013000a00240b98049072a162c0e18371010a00a2004c0050026162c00a81c3003a0024000401d802a162c0e18013000a0e5423a40158b16004c056829b0e5200141a680008027001400a8091002500562d18a930026185400a8630802f33e41428d92802b04bc7488a930835004e0bd91af0be6168c039858b1f52004c04180568027004c002817b235e17ac2d1808f0072)) (q (ReplayFast.packedGroup 3 0x160048003019e02640074001800a0464000800b001a039c0b54005800a00260098002800b000c4838003038a032c01181df16c2033a001c00500ca0024001801f03c600163c78005028604840b580f1002e06843a28585206e16847628011023e07dc26086550da9005e0a18c2901f9005608681fa802701cc0c3400f80ca021a006c00103a9002e00083208013050c0d08120800b000c0c380010049000e0a1810d001a30a401380ce8003000c000800900f1000e00180050cca000401f80090b161bc46ae400787f2008c1c08120800700040048103006a00242e18001007e18f41b8858b03860c6400281f90e2e) (q (ReplayFast.packedGroup 1 0x60008003035a064c004816b000a30a40618f53018a02f4278814702a6047c27980070e8a1d7c762801503ed001e0018ec70f1e0fe4003876f0241) (ReplayFast.packedGroup 0 0xc00480010d2a008c1be80031c32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31336 : (runProg 6 (evenMask 217) (s31336,get4 s31336 0) p31336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h56 h70 h78 h84 h90 h94 h102 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31336 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z922 84),Z5049,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u127 Z1607 127),Z6844,(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u49 Z2576 49),Z7813,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3875,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1102,Z5489,Z1102,Z1102⟩,⟨Z1880,Z7199,Z1880,Z1880⟩,(R u127 Z2833 127)⟩,⟨⟨Z347,(R (R Z4498 u56 56) u120 120),Z347,Z347⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),(R Z5780 u32 32),(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,⟨Z2175,Z7480,Z2175,Z2175⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z558 107),(R Z4863 u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1423,Z6554,Z1423,Z1423⟩,⟨(R u109 Z2356 109),(R Z7656 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R (R Z5231 u56 56) u120 120),Z980,Z980⟩,⟨(R Z1673 u94 94),Z6865,(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R (R Z2653 u20 20) u56 56)⟩,⟨⟨Z189,Z4044,Z189,Z189⟩,⟨(R Z1143 u94 94),(R (R (R Z5547 u32 32) u56 56) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1965 u6 6),(R Z7259 u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2983⟩,⟨⟨(R u16 Z373 16),(R Z4628 u102 102),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1267,(R (R Z5848 u56 56) u120 120),Z1267,Z1267⟩,⟨(R u107 Z2229 107),(R Z7534 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3201⟩,⟨⟨(R Z614 u80 80),Z4922,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z6674,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7683,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1029 84),(R Z5275 u32 32),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1778 u102 102),Z7076,(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u70 Z285 70),Z4206,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1163,(R (R Z5676 u56 56) u120 120),Z1163,Z1163⟩,⟨Z2049,Z7418,Z2049,Z2049⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u65 Z446 65),Z4736,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1341 90),Z6182,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2250 43),Z7596,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4962 u56 56) u120 120),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1505,(R Z6784 u94 94),Z1505,Z1505⟩,⟨(R u113 Z2512 113),Z7753,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1064,(R Z5446 u102 102),Z1064,Z1064⟩,⟨Z1840,(R Z7138 u94 94),Z1840,Z1840⟩,(R Z2782 u120 120)⟩,⟨⟨Z328,Z4336,Z328,Z328⟩,⟨Z1185,(R (R (R Z5728 u56 56) u102 102) u120 120),Z1185,Z1185⟩,⟨Z2084,(R Z7453 u94 94),Z2084,Z2084⟩,Z3096⟩,⟨⟨(R u78 Z503 78),Z4804,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1368,Z6422,Z1368,Z1368⟩,⟨(R u109 Z2314 109),Z7619,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3318⟩,⟨⟨(R (R u16 (R Z798 u14 14) 16) u32 32),(R Z5015 u32 32),(R (R u16 (R Z798 u14 14) 16) u32 32),(R (R u16 (R Z798 u14 14) 16) u32 32)⟩,⟨Z1572,Z6813,Z1572,Z1572⟩,⟨(R u49 Z2528 49),(R Z7782 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z953,Z5210,Z953,Z953⟩,⟨(R u127 Z1611 127),(R Z6849 u94 94),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2588 49),Z7832,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3976,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1110,Z5496,Z1110,Z1110⟩,⟨Z1886,(R Z7218 u94 94),Z1886,Z1886⟩,(R u113 Z2924 113)⟩,⟨⟨Z351,Z4544,Z351,Z351⟩,⟨(R u84 Z1228 84),(R (R (R Z5792 u56 56) u102 102) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2179,(R Z7492 u94 94),Z2179,Z2179⟩,Z3173⟩,⟨⟨(R u16 Z571 16),(R Z4868 u102 102),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R (R (R Z1439 u20 20) u26 26) u32 32),(R Z6585 u94 94),(R (R (R Z1439 u20 20) u26 26) u32 32),(R (R (R Z1439 u20 20) u26 26) u32 32)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7663,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1017 84),(R (R Z5254 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1677 u80 80) u94 94),Z6871,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R u84 Z2664 84)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4068,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1151,(R (R (R Z5562 u56 56) u102 102) u120 120),Z1151,Z1151⟩,⟨Z2006,(R Z7264 u94 94),Z2006,Z2006⟩,(R u90 Z2988 90)⟩,⟨⟨Z386,(R (R Z4658 u56 56) u120 120),Z386,Z386⟩,⟨(R Z1279 u26 26),(R (R Z5864 u56 56) u120 120),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2234 107),Z7561,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u45 Z634 45),(R Z4929 u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u84 Z1457 84),(R Z6739 u94 94),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u49 Z2491 49),Z7711,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3797,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z1033 84),(R (R Z5294 u56 56) u120 120),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1782 u102 102),Z7089,(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u113 Z2719 113)⟩,⟨⟨Z300,Z4220,Z300,Z300⟩,⟨Z1167,(R (R Z5694 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2054,Z7423,Z2054,Z2054⟩,Z3063⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4748,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1348 90),Z6302,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2270 107),(R Z7600 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u127 Z3291 127)⟩,⟨⟨Z750,(R (R Z4975 u56 56) u120 120),Z750,Z750⟩,⟨Z1510,Z6789,Z1510,Z1510⟩,⟨(R u113 Z2516 113),(R Z7769 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1070,(R Z5456 u102 102),Z1070,Z1070⟩,⟨Z1849,(R Z7142 u94 94),Z1849,Z1849⟩,(R (R Z2786 u102 102) u120 120)⟩,⟨⟨Z332,Z4350,Z332,Z332⟩,⟨Z1189,Z5750,Z1189,Z1189⟩,⟨(R (R Z2098 u102 102) u120 120),(R Z7457 u94 94),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,Z3102⟩,⟨⟨(R u43 Z519 43),Z4810,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1387,Z6438,Z1387,Z1387⟩,⟨(R u109 Z2322 109),Z7623,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5019 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1589,Z6818,Z1589,Z1589⟩,⟨(R u49 Z2532 49),(R Z7786 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3684,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z959 u20 20),(R Z5214 u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u127 Z1617 127),(R Z6853 u94 94),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2605 113),Z7841,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4012 u32 32),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1125,(R (R Z5503 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u45 Z1892 45),Z7228,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2958⟩,⟨⟨Z359,(R Z4580 u32 32),Z359,Z359⟩,⟨(R u84 Z1233 84),(R (R (R Z5819 u56 56) u102 102) u120 120),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2203,Z7505,Z2203,Z2203⟩,Z3182⟩,⟨⟨(R u16 Z582 16),(R (R Z4885 u56 56) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u90 Z1443 90),(R Z6594 u94 94),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7670,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3460⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨(R u84 Z1021 84),Z5265,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6878,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u84 Z2674 84)⟩,⟨⟨(R u65 Z231 65),(R Z4092 u102 102),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1155,(R (R Z5581 u56 56) u120 120),Z1155,Z1155⟩,⟨Z2026,Z7399,Z2026,Z2026⟩,Z2999⟩,⟨⟨(R u70 Z395 70),Z4684,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u90 Z1286 90),(R Z5994 u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7572,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4934,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1467,Z6744,Z1467,Z1467⟩,⟨(R u49 Z2499 49),(R Z7734 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1037 84),Z5304,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u107 Z1815 107),(R Z7098 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2731⟩,⟨⟨Z309,(R (R Z4237 u56 56) u120 120),Z309,Z309⟩,⟨Z1177,(R Z5708 u32 32),Z1177,Z1177⟩,⟨Z2062,Z7427,Z2062,Z2062⟩,Z3073⟩,⟨⟨(R u78 Z486 78),Z4773,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R u90 Z1355 90) u94 94),Z6350,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2274 107),(R Z7604 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4998 u56 56) u120 120),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1516 u94 94),Z6800,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2520 113),(R Z7773 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3559⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,⟨Z1091,(R (R (R Z5469 u32 32) u56 56) u120 120),Z1091,Z1091⟩,⟨Z1859,Z7158,Z1859,Z1859⟩,(R Z2810 u56 56)⟩,⟨⟨Z336,(R (R Z4356 u56 56) u120 120),Z336,Z336⟩,⟨Z1193,(R (R Z5762 u32 32) u102 102),Z1193,Z1193⟩,⟨Z2102,Z7464,Z2102,Z2102⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u107 Z542 107),(R (R Z4822 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1400,Z6454,Z1400,Z1400⟩,⟨(R u109 Z2326 109),(R Z7634 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5031 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1599,Z6823,Z1599,Z1599⟩,⟨(R u113 Z2552 113),(R Z7790 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z968 84),Z5219,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1658,Z6857,Z1658,Z1658⟩,Z2628⟩,⟨⟨(R u84 Z184 84),Z4032,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u70 Z1133 70),(R Z5522 u32 32),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1939 u102 102),Z7234,(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2973⟩,⟨⟨Z363,(R (R Z4606 u56 56) u120 120),Z363,Z363⟩,⟨Z1241,(R Z5829 u102 102),Z1241,Z1241⟩,⟨(R u43 Z2217 43),Z7527,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3189⟩,⟨⟨Z605,Z4895,Z605,Z605⟩,⟨Z1449,Z6606,Z1449,Z1449⟩,⟨Z2475,Z7677,Z2475,Z2475⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1025 84),(R Z5271 u32 32),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1754,(R Z7044 u94 94),Z1754,Z1754⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z239 65),Z4112,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1159,Z5660,Z1159,Z1159⟩,⟨(R Z2044 u111 111),(R Z7414 u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u1 Z408 1),(R (R Z4712 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1306,Z6014,Z1306,Z1306⟩,⟨(R u43 Z2245 43),Z7577,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u109 Z660 109),Z4957,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1475,Z6758,Z1475,Z1475⟩,⟨(R u113 Z2508 113),(R Z7738 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1041 84),Z5419,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u107 Z1828 107),Z7114,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2757 u56 56)⟩,⟨⟨Z323,Z4244,Z323,Z323⟩,⟨Z1181,(R (R (R Z5713 u32 32) u56 56) u120 120),Z1181,Z1181⟩,⟨(R Z2074 u56 56),Z7433,(R Z2074 u56 56),(R Z2074 u56 56)⟩,Z3087⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4781,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1360,Z6406,Z1360,Z1360⟩,⟨(R u107 Z2278 107),Z7613,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3306⟩,⟨⟨(R u16 Z782 16),(R (R Z5008 u56 56) u120 120),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1541 u26 26) u32 32),(R Z6809 u94 94),(R (R Z1541 u26 26) u32 32),(R (R Z1541 u26 26) u32 32)⟩,⟨(R u49 Z2524 49),(R Z7778 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3582⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,⟨Z1096,(R Z5483 u102 102),Z1096,Z1096⟩,⟨Z1875,Z7167,Z1875,Z1875⟩,(R u127 Z2827 127)⟩,⟨⟨Z343,Z4404,Z343,Z343⟩,⟨Z1200,(R (R (R Z5770 u32 32) u56 56) u120 120),Z1200,Z1200⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7474,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u107 Z551 107),Z4854,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1409,Z6482,Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R Z7652 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3357⟩,⟨⟨(R Z906 u20 20),(R (R Z5043 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1603,(R Z6830 u94 94),Z1603,Z1603⟩,⟨(R u113 Z2556 113),(R Z7794 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 (R u84 Z923 84) 90),(R (R Z5051 u56 56) u120 120),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u127 Z1608 127),Z6846,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2577 49),Z7819,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z172,Z3878,Z172,Z172⟩,⟨Z1104,(R (R Z5490 u56 56) u120 120),Z1104,Z1104⟩,⟨Z1882,(R Z7206 u94 94),Z1882,Z1882⟩,(R Z2836 u120 120)⟩,⟨⟨Z348,(R (R Z4500 u56 56) u120 120),Z348,Z348⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5781 u32 32),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2176,Z7483,Z2176,Z2176⟩,Z3158⟩,⟨⟨Z559,(R (R (R Z4864 u32 32) u56 56) u120 120),Z559,Z559⟩,⟨(R (R (R Z1434 u20 20) u26 26) u32 32),(R Z6574 u94 94),(R (R (R Z1434 u20 20) u26 26) u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32)⟩,⟨(R u109 Z2358 109),(R Z7657 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,Z5232,Z981,Z981⟩,⟨(R (R Z1674 u80 80) u94 94),Z6866,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,(R (R Z2654 u20 20) u56 56)⟩,⟨⟨Z194,Z4056,Z194,Z194⟩,⟨Z1148,(R Z5549 u32 32),Z1148,Z1148⟩,⟨(R Z1967 u6 6),(R Z7260 u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2984⟩,⟨⟨(R u70 Z380 70),(R Z4632 u102 102),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1275 u26 26),(R (R Z5853 u56 56) u120 120),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2230 107),(R Z7535 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3206 u94 94)⟩,⟨⟨Z615,Z4926,Z615,Z615⟩,⟨(R u90 (R u84 Z1454 84) 90),Z6694,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R (R Z2485 u80 80) u111 111),Z7684,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1030 84),(R (R Z5281 u56 56) u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1779 u102 102),Z7077,(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4208,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1164,(R Z5682 u102 102),Z1164,Z1164⟩,⟨Z2050,Z7419,Z2050,Z2050⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z449 65),Z4740,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1342 90),(R Z6198 u94 94),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2251 43),(R Z7597 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4963,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1506,Z6786,Z1506,Z1506⟩,⟨(R u113 Z2513 113),Z7759,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1065,Z5449,Z1065,Z1065⟩,⟨Z1841,(R Z7139 u94 94),Z1841,Z1841⟩,(R (R Z2783 u102 102) u120 120)⟩,⟨⟨Z329,(R Z4340 u102 102),Z329,Z329⟩,⟨Z1186,(R (R Z5743 u56 56) u120 120),Z1186,Z1186⟩,⟨Z2093,(R Z7454 u94 94),Z2093,Z2093⟩,Z3099⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4805 u102 102),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1371,Z6426,Z1371,Z1371⟩,⟨(R u109 Z2315 109),Z7620,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5016 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1583,Z6814,Z1583,Z1583⟩,⟨(R u49 Z2529 49),(R Z7783 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3674,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z954,Z5211,Z954,Z954⟩,⟨Z1612,(R Z6850 u94 94),Z1612,Z1612⟩,⟨(R u113 Z2602 113),Z7833,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z176,Z3984,Z176,Z176⟩,⟨Z1113,(R (R Z5499 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1887,Z7221,Z1887,Z1887⟩,(R u113 Z2928 113)⟩,⟨⟨Z352,(R Z4572 u32 32),Z352,Z352⟩,⟨Z1229,(R (R Z5798 u56 56) u120 120),Z1229,Z1229⟩,⟨Z2195,Z7495,Z2195,Z2195⟩,Z3176⟩,⟨⟨(R u16 Z576 16),(R (R Z4872 u56 56) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u90 Z1440 90),(R Z6586 u94 94),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7667,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1018 84),(R Z5258 u32 32),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6872,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2668⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4080,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1152,(R (R Z5568 u56 56) u120 120),Z1152,Z1152⟩,⟨Z2021,Z7274,Z2021,Z2021⟩,(R u90 Z2990 90)⟩,⟨⟨Z389,(R (R Z4660 u56 56) u120 120),Z389,Z389⟩,⟨Z1280,(R (R Z5869 u56 56) u120 120),Z1280,Z1280⟩,⟨(R u107 Z2238 107),Z7568,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u45 Z637 45),Z4931,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1458,Z6740,Z1458,Z1458⟩,⟨(R u49 Z2492 49),Z7719,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3799,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z1034 84),Z5295,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1784,Z7091,Z1784,Z1784⟩,(R u113 Z2720 113)⟩,⟨⟨Z302,(R Z4224 u102 102),Z302,Z302⟩,⟨Z1168,(R (R Z5698 u56 56) u120 120),Z1168,Z1168⟩,⟨Z2056,Z7424,Z2056,Z2056⟩,Z3065⟩,⟨⟨(R Z483 u26 26),Z4749,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1349 90),(R Z6314 u94 94),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2271 107),(R Z7601 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u127 Z3293 127)⟩,⟨⟨Z764,Z4977,Z764,Z764⟩,⟨(R Z1513 u94 94),Z6793,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2517 113),(R Z7770 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1083,Z5459,Z1083,Z1083⟩,⟨Z1850,(R Z7143 u94 94),Z1850,Z1850⟩,Z2787⟩,⟨⟨Z333,Z4352,Z333,Z333⟩,⟨Z1190,(R Z5756 u32 32),Z1190,Z1190⟩,⟨(R (R Z2099 u102 102) u120 120),(R Z7458 u94 94),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,Z3103⟩,⟨⟨(R u43 Z521 43),Z4811,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1388,Z6442,Z1388,Z1388⟩,⟨(R u109 Z2323 109),Z7627,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5025 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1593 u32 32),Z6819,(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u113 Z2549 113),(R Z7787 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z960 u20 20),Z5216,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u127 Z1618 127),(R Z6854 u94 94),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u113 Z2614 113),Z7851,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4016,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u70 Z1127 70),(R (R Z5504 u56 56) u120 120),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u45 Z1899 45),(R Z7229 u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2968 u26 26)⟩,⟨⟨Z360,(R Z4582 u32 32),Z360,Z360⟩,⟨Z1235,(R Z5823 u102 102),Z1235,Z1235⟩,⟨Z2204,Z7508,Z2204,Z2204⟩,Z3184⟩,⟨⟨(R u16 Z584 16),Z4886,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1445,(R Z6597 u94 94),Z1445,Z1445⟩,⟨Z2435,Z7673,Z2435,Z2435⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1022 84),(R Z5268 u32 32),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1731,Z6879,Z1731,Z1731⟩,(R Z2675 u120 120)⟩,⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1156,(R (R Z5582 u56 56) u120 120),Z1156,Z1156⟩,⟨Z2032,(R Z7402 u94 94),Z2032,Z2032⟩,(R u43 Z3009 43)⟩,⟨⟨Z398,(R (R Z4694 u56 56) u120 120),Z398,Z398⟩,⟨(R u90 Z1287 90),Z6005,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2242,Z7573,Z2242,Z2242⟩,(R u127 Z3246 127)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4935,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1468,Z6751,Z1468,Z1468⟩,⟨(R u49 Z2505 49),(R Z7735 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨(R u84 Z1038 84),Z5305,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z1818 107),Z7101,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2734⟩,⟨⟨Z310,(R (R Z4238 u56 56) u120 120),Z310,Z310⟩,⟨Z1178,(R (R Z5709 u32 32) u102 102),Z1178,Z1178⟩,⟨Z2064,Z7428,Z2064,Z2064⟩,Z3075⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4774 u32 32),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),Z6354,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2275 107),Z7608,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5002 u32 32),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1517 u94 94),Z6802,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2521 113),(R Z7774 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z1093,(R Z5473 u102 102),Z1093,Z1093⟩,⟨Z1866,Z7159,Z1866,Z1866⟩,(R (R Z2811 u56 56) u63 63)⟩,⟨⟨Z340,Z4360,Z340,Z340⟩,⟨Z1194,(R (R Z5763 u32 32) u102 102),Z1194,Z1194⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7468,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z545 107),Z4823,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1403,(R Z6458 u94 94),Z1403,Z1403⟩,⟨(R u109 Z2327 109),Z7638,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3352⟩,⟨⟨Z883,(R (R (R Z5032 u56 56) u102 102) u120 120),Z883,Z883⟩,⟨Z1600,Z6824,Z1600,Z1600⟩,⟨(R u113 Z2553 113),(R Z7791 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z969 84),Z5220,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1660,Z6858,Z1660,Z1660⟩,(R (R Z2650 u20 20) u56 56)⟩,⟨⟨Z185,(R (R Z4034 u56 56) u120 120),Z185,Z185⟩,⟨Z1134,(R Z5532 u32 32),Z1134,Z1134⟩,⟨Z1949,(R Z7248 u94 94),Z1949,Z1949⟩,(R u90 Z2976 90)⟩,⟨⟨(R u16 Z370 16),(R (R Z4608 u56 56) u120 120),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u84 Z1244 84),(R (R (R Z5832 u56 56) u102 102) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u43 Z2225 43),(R Z7531 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3195⟩,⟨⟨Z611,Z4896,Z611,Z611⟩,⟨(R u90 (R u84 Z1450 84) 90),Z6638,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨Z2478,Z7678,Z2478,Z2478⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1026 84),(R Z5272 u32 32),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1755,Z7069,Z1755,Z1755⟩,(R u49 Z2694 49)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4116,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1160,Z5661,Z1160,Z1160⟩,⟨(R Z2046 u111 111),Z7415,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u1 Z414 1),(R (R Z4714 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1335 90),Z6118,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2247 43),(R Z7588 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨(R u109 Z663 109),(R Z4958 u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,Z6760,Z1477,Z1477⟩,⟨(R u113 Z2509 113),(R Z7740 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3821,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1044,(R Z5421 u32 32),Z1044,Z1044⟩,⟨(R u107 Z1830 107),(R Z7128 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2769⟩,⟨⟨Z324,Z4246,Z324,Z324⟩,⟨Z1182,(R Z5714 u32 32),Z1182,Z1182⟩,⟨(R Z2075 u56 56),Z7438,(R Z2075 u56 56),(R Z2075 u56 56)⟩,Z3089⟩,⟨⟨(R u78 Z498 78),Z4782,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1361,Z6410,Z1361,Z1361⟩,⟨(R u45 Z2297 45),Z7614,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3309⟩,⟨⟨(R u16 Z784 16),Z5009,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u32 32),Z6810,(R (R (R Z1542 u14 14) u26 26) u32 32),(R (R (R Z1542 u14 14) u26 26) u32 32)⟩,⟨(R u49 Z2525 49),(R Z7779 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3585⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1097,(R (R (R Z5484 u56 56) u102 102) u120 120),Z1097,Z1097⟩,⟨Z1876,Z7189,Z1876,Z1876⟩,(R u127 Z2828 127)⟩,⟨⟨Z344,(R (R Z4408 u56 56) u120 120),Z344,Z344⟩,⟨Z1201,(R (R (R Z5775 u32 32) u56 56) u120 120),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7475,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u107 Z554 107),(R (R Z4855 u56 56) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1410,(R Z6498 u94 94),Z1410,Z1410⟩,⟨(R u45 Z2334 45),(R Z7653 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3359⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z5045,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1604,Z6833,Z1604,Z1604⟩,⟨(R u113 Z2557 113),(R Z7795 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u84 Z924 84) 90),(R (R Z5052 u56 56) u120 120),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1609,Z6847,Z1609,Z1609⟩,⟨(R u49 Z2578 49),Z7823,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3879,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1106,Z5494,Z1106,Z1106⟩,⟨Z1884,Z7215,Z1884,Z1884⟩,Z2893⟩,⟨⟨Z349,(R Z4514 u32 32),Z349,Z349⟩,⟨(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R (R Z5783 u32 32) u56 56) u120 120),(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R (R Z1226 u20 20) u32 32) u56 56)⟩,⟨Z2177,Z7485,Z2177,Z2177⟩,Z3169⟩,⟨⟨Z565,(R Z4865 u32 32),Z565,Z565⟩,⟨(R (R (R Z1435 u20 20) u26 26) u32 32),(R Z6578 u94 94),(R (R (R Z1435 u20 20) u26 26) u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7658 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,(R Z5248 u32 32),Z988,Z988⟩,⟨(R (R Z1675 u80 80) u94 94),Z6869,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,Z2662⟩,⟨⟨(R u1 Z206 1),Z4062,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1149,(R (R Z5555 u56 56) u120 120),Z1149,Z1149⟩,⟨(R Z1969 u6 6),(R Z7261 u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u70 Z382 70),(R (R (R Z4636 u56 56) u102 102) u120 120),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1276 u26 26),(R (R Z5858 u56 56) u120 120),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2232 107),(R Z7536 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z616 u80 80),(R Z4927 u32 32),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u90 Z1455 90),Z6698,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R (R Z2486 u80 80) u111 111),Z7696,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1031 84),(R Z5286 u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1780 u102 102),Z7078,(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4212,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1165,(R (R (R Z5683 u56 56) u102 102) u120 120),Z1165,Z1165⟩,⟨Z2051,Z7420,Z2051,Z2051⟩,Z3052⟩,⟨⟨Z455,(R Z4741 u32 32),Z455,Z455⟩,⟨(R u90 Z1343 90),Z6218,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2252 43),(R Z7598 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3264⟩,⟨⟨Z724,Z4964,Z724,Z724⟩,⟨Z1507,Z6787,Z1507,Z1507⟩,⟨(R u113 Z2514 113),Z7765,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3843,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1067,(R (R Z5450 u56 56) u120 120),Z1067,Z1067⟩,⟨Z1843,(R Z7140 u94 94),Z1843,Z1843⟩,(R (R Z2784 u102 102) u120 120)⟩,⟨⟨Z330,Z4346,Z330,Z330⟩,⟨Z1187,(R (R Z5747 u56 56) u120 120),Z1187,Z1187⟩,⟨(R (R Z2096 u102 102) u120 120),(R Z7455 u94 94),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,Z3100⟩,⟨⟨(R u90 Z505 90),Z4808,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1383,Z6430,Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z7621,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5017 u32 32) u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1584,Z6816,Z1584,Z1584⟩,⟨(R u49 Z2530 49),(R Z7784 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z957 u20 20),(R Z5212 u32 32),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u127 Z1613 127),(R Z6851 u94 94),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u113 Z2603 113),Z7838,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3992,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1119 u6 6),Z5500,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1888,Z7223,Z1888,Z1888⟩,Z2942⟩,⟨⟨Z353,(R (R (R Z4574 u32 32) u56 56) u120 120),Z353,Z353⟩,⟨Z1230,(R (R Z5807 u56 56) u120 120),Z1230,Z1230⟩,⟨Z2201,Z7497,Z2201,Z2201⟩,Z3179⟩,⟨⟨(R u16 Z577 16),(R Z4878 u102 102),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z6587 u94 94),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7668,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1019 84),Z5263,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6873,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u84 Z2669 84)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4084 u32 32),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1153,Z5569,Z1153,Z1153⟩,⟨Z2022,Z7279,Z2022,Z2022⟩,(R u90 Z2991 90)⟩,⟨⟨(R u70 Z391 70),(R (R Z4678 u56 56) u120 120),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u90 Z1281 90),Z5903,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2239 107),(R Z7569 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u127 Z3239 127)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4932,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u84 Z1459 84),Z6741,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u49 Z2495 49),Z7722,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1035 84),(R (R Z5299 u56 56) u120 120),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u43 Z1789 43),Z7095,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2725 113)⟩,⟨⟨Z305,Z4234,Z305,Z305⟩,⟨Z1175,(R (R Z5702 u56 56) u120 120),Z1175,Z1175⟩,⟨Z2058,(R Z7425 u94 94),Z2058,Z2058⟩,Z3067⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4769,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1353 90),Z6326,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2272 107),(R Z7602 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u127 Z3294 127)⟩,⟨⟨Z767,(R Z4992 u32 32),Z767,Z767⟩,⟨(R Z1514 u94 94),Z6794,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2518 113),(R Z7771 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1089,(R (R Z5460 u56 56) u120 120),Z1089,Z1089⟩,⟨Z1853,(R Z7144 u94 94),Z1853,Z1853⟩,(R (R Z2808 u56 56) u63 63)⟩,⟨⟨Z334,(R (R Z4354 u56 56) u120 120),Z334,Z334⟩,⟨Z1191,(R (R (R Z5757 u32 32) u56 56) u120 120),Z1191,Z1191⟩,⟨(R Z2100 u120 120),(R Z7459 u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3104⟩,⟨⟨(R u43 Z522 43),(R Z4816 u32 32),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1391,Z6446,Z1391,Z1391⟩,⟨(R u109 Z2324 109),Z7628,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5026,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1596 u32 32) u63 63),(R Z6820 u94 94),(R (R Z1596 u32 32) u63 63),(R (R Z1596 u32 32) u63 63)⟩,⟨(R u113 Z2550 113),(R Z7788 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z962,Z5217,Z962,Z962⟩,⟨Z1619,(R Z6855 u94 94),Z1619,Z1619⟩,(R u113 Z2616 113)⟩,⟨⟨Z182,(R Z4020 u102 102),Z182,Z182⟩,⟨Z1128,Z5506,Z1128,Z1128⟩,⟨(R u109 Z1930 109),Z7232,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u16 Z361 16),(R Z4584 u32 32),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u84 Z1238 84),(R Z5825 u102 102),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2206,(R Z7513 u94 94),Z2206,Z2206⟩,Z3185⟩,⟨⟨Z589,(R (R Z4890 u56 56) u120 120),Z589,Z589⟩,⟨Z1446,(R Z6598 u94 94),Z1446,Z1446⟩,⟨(R u16 Z2455 16),Z7674,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1023 84),(R (R Z5269 u32 32) u102 102),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1742,Z6880,Z1742,Z1742⟩,Z2681⟩,⟨⟨(R u65 Z233 65),(R (R Z4106 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1157,(R Z5653 u32 32),Z1157,Z1157⟩,⟨Z2038,Z7411,Z2038,Z2038⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z404 u80 80),(R (R Z4696 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u90 Z1290 90),Z6006,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2243 43),Z7574,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u109 Z657 109),Z4952,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1471,Z6752,Z1471,Z1471⟩,⟨(R u113 Z2506 113),(R Z7736 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1039 84),(R (R Z5307 u56 56) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u107 Z1819 107),Z7103,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2754⟩,⟨⟨Z320,(R (R Z4239 u56 56) u120 120),Z320,Z320⟩,⟨Z1179,(R Z5711 u32 32),Z1179,Z1179⟩,⟨Z2067,Z7429,Z2067,Z2067⟩,Z3076⟩,⟨⟨(R u78 Z492 78),Z4779,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z6366 u94 94),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2276 107),Z7611,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3302⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5003,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1528,Z6806,Z1528,Z1528⟩,⟨Z2522,(R Z7776 u94 94),Z2522,Z2522⟩,Z3574⟩⟩,⟨⟨⟨Z159,Z3863,Z159,Z159⟩,⟨Z1094,(R (R Z5477 u56 56) u120 120),Z1094,Z1094⟩,⟨Z1869,Z7160,Z1869,Z1869⟩,(R (R Z2812 u56 56) u63 63)⟩,⟨⟨Z341,Z4362,Z341,Z341⟩,⟨Z1195,(R (R (R (R Z5764 u32 32) u56 56) u102 102) u120 120),Z1195,Z1195⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7469,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z547 107),Z4824,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1407,Z6470,Z1407,Z1407⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7643 u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3353⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R Z5038 u56 56) u120 120),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1601,Z6825,Z1601,Z1601⟩,⟨(R u113 Z2554 113),(R Z7792 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z970 84),(R Z5225 u32 32),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1669,Z6859,Z1669,Z1669⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨(R u84 Z186 84),(R (R Z4036 u56 56) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u70 Z1137 70),(R (R Z5538 u56 56) u120 120),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1955,Z7253,Z1955,Z1955⟩,Z2978⟩,⟨⟨(R u16 Z371 16),Z4612,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1251 u120 120),(R (R Z5839 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u107 Z2226 107),(R Z7532 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3196⟩,⟨⟨(R Z612 u80 80),(R (R Z4898 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u90 Z1451 90),Z6658,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R Z2482 u111 111),Z7680,(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1027 84),(R (R (R Z5273 u32 32) u56 56) u120 120),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1756,Z7070,Z1756,Z1756⟩,(R u49 Z2700 49)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4194,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1161,(R (R (R Z5668 u32 32) u56 56) u120 120),Z1161,Z1161⟩,⟨(R Z2047 u111 111),Z7416,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z4716 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1336 90),Z6122,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2248 43),Z7589,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨(R u109 Z664 109),Z4960,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1490,Z6780,Z1490,Z1490⟩,⟨(R u113 Z2510 113),Z7744,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1057,Z5426,Z1057,Z1057⟩,⟨Z1833,Z7133,Z1833,Z1833⟩,Z2778⟩,⟨⟨Z325,Z4248,Z325,Z325⟩,⟨Z1183,(R Z5715 u32 32),Z1183,Z1183⟩,⟨Z2080,(R Z7444 u94 94),Z2080,Z2080⟩,Z3092⟩,⟨⟨(R u90 Z499 90),Z4799,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1362,(R Z6414 u94 94),Z1362,Z1362⟩,⟨(R u45 Z2309 45),Z7617,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u16 Z786 16),(R (R Z5013 u32 32) u102 102),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1544 u14 14) u26 26),Z6811,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u49 Z2526 49),(R Z7780 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3873,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1099,(R Z5485 u102 102),Z1099,Z1099⟩,⟨Z1877,Z7190,Z1877,Z1877⟩,(R u127 Z2830 127)⟩,⟨⟨Z345,(R Z4476 u32 32),Z345,Z345⟩,⟨Z1204,(R Z5776 u32 32),Z1204,Z1204⟩,⟨Z2155,Z7478,Z2155,Z2155⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u107 Z556 107),(R (R Z4860 u32 32) u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1411,Z6518,Z1411,Z1411⟩,⟨(R u45 Z2335 45),(R Z7654 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3382⟩,⟨⟨(R Z908 u26 26),(R (R Z5047 u56 56) u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u127 Z1605 127),(R Z6839 u94 94),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2558 113),(R Z7796 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3671,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z936,Z5208,Z936,Z936⟩,⟨Z1610,(R Z6848 u94 94),Z1610,Z1610⟩,⟨(R u49 Z2579 49),Z7825,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z174,Z3881,Z174,Z174⟩,⟨Z1108,(R (R Z5495 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1885,Z7217,Z1885,Z1885⟩,(R u49 Z2902 49)⟩,⟨⟨Z350,(R (R Z4540 u56 56) u120 120),Z350,Z350⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z5784 u32 32) u56 56) u120 120),(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,⟨Z2178,Z7491,Z2178,Z2178⟩,Z3171⟩,⟨⟨Z568,(R Z4866 u32 32),Z568,Z568⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z6582 u94 94),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u109 Z2361 109),(R Z7659 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1016 84),Z5253,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1676 u80 80),Z6870,(R Z1676 u80 80),(R Z1676 u80 80)⟩,(R u84 Z2663 84)⟩,⟨⟨(R u1 Z211 1),Z4064,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1150,(R Z5561 u102 102),Z1150,Z1150⟩,⟨Z1996,(R Z7262 u94 94),Z1996,Z1996⟩,(R u90 Z2987 90)⟩,⟨⟨(R u70 Z383 70),(R Z4640 u102 102),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1278 u26 26),(R (R Z5863 u56 56) u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2233 107),(R Z7538 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z617 u80 80),Z4928,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u84 Z1456 84),Z6735,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u49 Z2490 49),(R Z7701 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3795,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z1032 84),(R (R (R Z5288 u56 56) u102 102) u120 120),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1781,(R Z7086 u94 94),Z1781,Z1781⟩,(R u113 Z2718 113)⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R Z4216 u32 32),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1166,(R (R Z5689 u56 56) u120 120),Z1166,Z1166⟩,⟨Z2053,Z7422,Z2053,Z2053⟩,Z3061⟩,⟨⟨Z459,(R (R Z4747 u56 56) u120 120),Z459,Z459⟩,⟨(R u90 Z1347 90),Z6298,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2269 107),(R Z7599 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3276⟩,⟨⟨(R u16 Z732 16),(R Z4969 u32 32),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1509,Z6788,Z1509,Z1509⟩,⟨(R u113 Z2515 113),Z7768,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1068,(R Z5454 u32 32),Z1068,Z1068⟩,⟨Z1847,(R Z7141 u94 94),Z1847,Z1847⟩,(R Z2785 u102 102)⟩,⟨⟨Z331,Z4348,Z331,Z331⟩,⟨Z1188,(R (R Z5748 u56 56) u120 120),Z1188,Z1188⟩,⟨(R Z2097 u102 102),(R Z7456 u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,Z3101⟩,⟨⟨Z512,(R (R Z4809 u56 56) u120 120),Z512,Z512⟩,⟨Z1385,Z6434,Z1385,Z1385⟩,⟨(R u109 Z2317 109),Z7622,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5018 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1586,Z6817,Z1586,Z1586⟩,⟨(R u49 Z2531 49),(R Z7785 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z958 u20 20),Z5213,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u127 Z1614 127),(R Z6852 u94 94),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2604 113),Z7839,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z178,Z4004,Z178,Z178⟩,⟨(R u70 Z1124 70),Z5501,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1889,Z7224,Z1889,Z1889⟩,Z2946⟩,⟨⟨(R u16 Z358 16),(R (R (R Z4576 u32 32) u56 56) u120 120),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u84 Z1232 84),(R (R Z5812 u56 56) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2202,(R Z7503 u94 94),Z2202,Z2202⟩,Z3181⟩,⟨⟨Z579,(R (R (R Z4879 u56 56) u102 102) u120 120),Z579,Z579⟩,⟨(R u90 Z1442 90),(R Z6590 u94 94),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7669,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1020 84),(R (R Z5264 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6874,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u84 Z2670 84)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4088,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1154,(R (R Z5577 u56 56) u120 120),Z1154,Z1154⟩,⟨Z2025,Z7283,Z2025,Z2025⟩,Z2993⟩,⟨⟨(R u70 Z392 70),(R (R Z4680 u56 56) u120 120),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u90 Z1283 90),Z5978,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2240 107),Z7570,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u127 Z3241 127)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4933 u56 56) u120 120),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1466,Z6742,Z1466,Z1466⟩,⟨(R u49 Z2496 49),(R Z7733 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1036 84),(R (R Z5303 u56 56) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1807,Z7097,Z1807,Z1807⟩,(R u113 Z2726 113)⟩,⟨⟨Z308,Z4236,Z308,Z308⟩,⟨Z1176,(R (R Z5703 u56 56) u120 120),Z1176,Z1176⟩,⟨Z2060,Z7426,Z2060,Z2060⟩,Z3070⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4770,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R u90 Z1354 90) u94 94),Z6334,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2273 107),(R Z7603 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4993,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1515 u94 94),(R Z6797 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2519 113),(R Z7772 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1090,Z5461,Z1090,Z1090⟩,⟨Z1856,Z7152,Z1856,Z1856⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z335,(R (R Z4355 u56 56) u120 120),Z335,Z335⟩,⟨Z1192,(R Z5758 u32 32),Z1192,Z1192⟩,⟨(R (R Z2101 u102 102) u120 120),(R Z7460 u94 94),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u43 Z531 43),Z4821,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,Z6450,Z1397,Z1397⟩,⟨(R u109 Z2325 109),Z7629,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5030 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1597 u32 32) u63 63),Z6822,(R (R Z1597 u32 32) u63 63),(R (R Z1597 u32 32) u63 63)⟩,⟨(R u113 Z2551 113),(R Z7789 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z967 84),(R (R Z5218 u56 56) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1656,Z6856,Z1656,Z1656⟩,Z2626⟩,⟨⟨(R u84 Z183 84),Z4028,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u70 Z1131 70),Z5521,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u109 Z1931 109),Z7233,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u16 Z362 16),Z4604,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u84 Z1239 84),(R (R (R Z5828 u56 56) u102 102) u120 120),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u43 Z2211 43),(R Z7522 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3186⟩,⟨⟨Z599,(R (R Z4894 u56 56) u120 120),Z599,Z599⟩,⟨(R u84 Z1448 84),(R Z6599 u94 94),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2456,Z7676,Z2456,Z2456⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1024 84),(R Z5270 u32 32),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1748,Z6883,Z1748,Z1748⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z237 65),(R (R Z4108 u56 56) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1158,(R (R Z5659 u56 56) u120 120),Z1158,Z1158⟩,⟨(R Z2043 u111 111),Z7413,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨Z406,Z4700,Z406,Z406⟩,⟨Z1293,Z6007,Z1293,Z1293⟩,⟨(R u43 Z2244 43),Z7576,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u109 Z659 109),(R Z4956 u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1474,(R Z6755 u94 94),Z1474,Z1474⟩,⟨(R u113 Z2507 113),(R Z7737 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3818,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1040 84),(R (R Z5308 u56 56) u120 120),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u107 Z1827 107),(R Z7109 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2756 u56 56)⟩,⟨⟨Z321,(R (R Z4240 u56 56) u120 120),Z321,Z321⟩,⟨Z1180,(R Z5712 u32 32),Z1180,Z1180⟩,⟨(R Z2072 u56 56),Z7430,(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z3077⟩,⟨⟨(R u78 Z496 78),(R (R Z4780 u56 56) u120 120),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R u90 Z1359 90) u94 94),Z6402,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2277 107),Z7612,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3303⟩,⟨⟨(R Z776 u111 111),Z5007,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R (R Z1540 u14 14) u26 26) u32 32),Z6808,(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,⟨(R u49 Z2523 49),(R Z7777 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3581⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3864,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1095,Z5478,Z1095,Z1095⟩,⟨Z1873,Z7162,Z1873,Z1873⟩,(R Z2813 u63 63)⟩,⟨⟨Z342,Z4364,Z342,Z342⟩,⟨Z1197,(R (R Z5765 u32 32) u102 102),Z1197,Z1197⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7470,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u107 Z548 107),(R (R Z4845 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1408,Z6478,Z1408,Z1408⟩,⟨(R u45 Z2330 45),Z7648,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3355⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z5042,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R u127 Z1602 127),Z6826,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2555 113),(R Z7793 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z971 84),Z5230,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1672 u80 80) u94 94),Z6863,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,(R Z2652 u20 20)⟩,⟨⟨(R u84 Z187 84),Z4040,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u70 Z1140 70),(R Z5544 u32 32),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1964,(R Z7258 u94 94),Z1964,Z1964⟩,(R u90 Z2979 90)⟩,⟨⟨Z372,(R Z4626 u102 102),Z372,Z372⟩,⟨Z1254,(R (R Z5843 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u107 Z2228 107),(R Z7533 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3198⟩,⟨⟨(R Z613 u80 80),(R (R Z4899 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u90 Z1452 90),Z6670,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R Z2483 u80 80) u111 111),Z7682,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3491⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3773,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z1028 84),(R Z5274 u32 32),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1772,(R Z7073 u94 94),Z1772,Z1772⟩,(R u113 Z2708 113)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4196,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1162,(R Z5670 u32 32),Z1162,Z1162⟩,⟨(R Z2048 u111 111),Z7417,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u65 Z440 65),Z4724,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1337 90),(R Z6134 u94 94),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2249 43),Z7593,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4961,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1503,Z6781,Z1503,Z1503⟩,⟨(R u113 Z2511 113),Z7752,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1063,(R (R Z5427 u56 56) u120 120),Z1063,Z1063⟩,⟨Z1837,(R Z7137 u94 94),Z1837,Z1837⟩,(R (R Z2781 u102 102) u120 120)⟩,⟨⟨Z326,(R Z4332 u32 32),Z326,Z326⟩,⟨Z1184,Z5722,Z1184,Z1184⟩,⟨Z2082,Z7449,Z2082,Z2082⟩,Z3093⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4801,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1365,Z6418,Z1365,Z1365⟩,⟨(R u45 Z2312 45),Z7618,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3317⟩,⟨⟨(R u16 Z795 16),(R Z5014 u32 32),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u32 32),Z6812,(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,⟨(R u49 Z2527 49),(R Z7781 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3595⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3874,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1100,(R Z5486 u102 102),Z1100,Z1100⟩,⟨Z1879,(R Z7193 u94 94),Z1879,Z1879⟩,(R u127 Z2831 127)⟩,⟨⟨Z346,Z4496,Z346,Z346⟩,⟨(R (R Z1222 u20 20) u32 32),(R (R (R Z5779 u32 32) u56 56) u120 120),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2174,Z7479,Z2174,Z2174⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z557 107),(R Z4861 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1413,(R Z6534 u94 94),Z1413,Z1413⟩,⟨(R u45 Z2337 45),(R Z7655 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3385⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z5048,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1606,Z6842,Z1606,Z1606⟩,⟨Z2575,Z7798,Z2575,Z2575⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31336 ok31336)
