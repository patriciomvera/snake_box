import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s33455 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 125683) (lf 12254925841450) (lf 3589)) (node (lf 4167839247) (lf 14182429793324) (lf 4167839247) (lf 4167839247)) (node (lf 15718443557) (lf 8456229068233768) (lf 15718443557) (lf 15718443557)) (node (lf 32401365649) (lf 16385203297294) (lf 32401365649) (lf 32401365649))) (node (node (lf 27015844487) (lf 198933) (lf 13491047004196) (lf 27015844487)) (node (lf 15829951401606) (lf 10464704606224) (lf 15829951401606) (lf 15829951401606)) (node (lf 8740170285) (lf 23118512172) (lf 8740170285) (lf 8740170285)) (node (lf 111257) (lf 58488888) (lf 111257) (lf 111257))) (node (node (lf 23529856651) (lf 219457) (lf 8386960908909616) (lf 23529856651)) (node (lf 8200149541) (lf 8458424870280208) (lf 8200149541) (lf 8200149541)) (node (lf 30791799493) (lf 16520084232244) (lf 30791799493) (lf 30791799493)) (node (lf 61196997) (lf 16373517940744) (lf 61196997) (lf 61196997))) (node (node (lf 40184467) (lf 213919) (lf 40184467) (lf 40184467)) (node (lf 15179472429) (lf 14588963235864) (lf 15179472429) (lf 15179472429)) (node (lf 28105348749) (lf 15420836846656) (lf 28105348749) (lf 28105348749)) (node (lf 123597) (lf 11289068849166) (lf 123597) (lf 123597)))) (node (node (node (lf 13351210519684) (lf 64868023) (lf 27959271480) (lf 13351210519684)) (node (lf 42286745) (lf 26220199990) (lf 42286745) (lf 42286745)) (node (lf 5588619561984085014) (lf 15415736565800) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 109141) (lf 14523474927652) (lf 109141) (lf 109141))) (node (node (lf 71179) (lf 199973) (lf 8174891259944998) (lf 71179)) (node (lf 7661177353) (lf 7259544870211600) (lf 7661177353) (lf 7661177353)) (node (lf 17062723119) (lf 8459665578967084) (lf 17062723119) (lf 17062723119)) (node (lf 104091) (lf 6694669693491208) (lf 104091) (lf 104091))) (node (node (lf 10876100105) (lf 215375) (lf 31165806648) (lf 10876100105)) (node (lf 8468586027) (lf 11565306236952) (lf 8468586027) (lf 8468586027)) (node (lf 54365831) (lf 14180660314166) (lf 54365831) (lf 54365831)) (node (lf 64872167) (lf 11291505739788) (lf 64872167) (lf 64872167))) (node (node (lf 41758343) (lf 19344943120) (lf 41758343) (lf 41758343)) (node (lf 15183667729) (lf 7893140329486366) (lf 15183667729) (lf 15183667729)) (node (lf 28105873095) (lf 14183088823368) (lf 28105873095) (lf 28105873095)) (node (lf 6597218146260130862) (lf 7331837491841038) (lf 6597218146260130862) (lf 6597218146260130862)))) (node (node (node (lf 43326085) (lf 128757) (lf 7329778860313636) (lf 43326085)) (node (lf 5262036981152760836) (lf 26894700608) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 7664849433) (lf 8459665042096168) (lf 7664849433) (lf 7664849433)) (node (lf 60951) (lf 28363487270) (lf 60951) (lf 60951))) (node (node (lf 4830535838627795972) (lf 207147) (lf 6908254392180778) (lf 4830535838627795972)) (node (lf 31317117577) (lf 19344156688) (lf 31317117577) (lf 31317117577)) (node (lf 25683648159) (lf 14042147094574) (lf 25683648159) (lf 25683648159)) (node (lf 30257295568) (lf 11288263542792) (lf 30257295568) (lf 30257295568))) (node (node (lf 28089589385) (lf 211297) (lf 16383181627452) (lf 28089589385)) (node (lf 14910508559) (lf 20417898520) (lf 14910508559) (lf 14910508559)) (node (lf 27030030985) (lf 13768878751802) (lf 27030030985) (lf 27030030985)) (node (lf 32407670441) (lf 11426239368204) (lf 32407670441) (lf 32407670441))) (node (node (lf 29167530645) (lf 13421544225816) (lf 29167530645) (lf 29167530645)) (node (lf 12186746441872) (lf 12528184224798) (lf 12186746441872) (lf 12186746441872)) (node (lf 10892384785) (lf 8459670142369870) (lf 10892384785) (lf 10892384785)) (node (lf 29679209) (lf 6274932737073172) (lf 29679209) (lf 29679209)))) (node (node (node (lf 43855495) (lf 204035) (lf 7330466055086116) (lf 43855495)) (node (lf 5299825134215644166) (lf 14595960645708) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5660817894048289818) (lf 15416273430572) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 8670640303869078) (lf 28366108720) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 6316368399) (lf 220471) (lf 12255704933424) (lf 6316368399)) (node (lf 25144153739) (lf 15412515340304) (lf 25144153739) (lf 25144153739)) (node (lf 11263474171670576) (lf 24981304372) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 117443) (lf 12112896221192) (lf 117443) (lf 117443))) (node (node (lf 7330463521249416) (lf 209257) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 32123999911) (lf 14176633782296) (lf 32123999911) (lf 32123999911)) (node (lf 28089931) (lf 14593526638650) (lf 28089931) (lf 28089931)) (node (lf 120523) (lf 18806239244) (lf 120523) (lf 120523))) (node (node (lf 95899) (lf 14182426123294) (lf 95899) (lf 95899)) (node (lf 32529540754) (lf 8458839066191902) (lf 32529540754) (lf 32529540754)) (node (lf 15192072721) (lf 15346491738124) (lf 15192072721) (lf 15192072721)) (node (lf 63283889) (lf 16787446986772) (lf 63283889) (lf 63283889))))) (node (node (node (node (lf 9735) (lf 125653) (lf 16378094476330) (lf 9735)) (node (lf 10069198377856014) (lf 26218102830) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 15719492117) (lf 14041341782056) (lf 15719492117) (lf 15719492117)) (node (lf 32405562001) (lf 29969381396) (lf 32405562001) (lf 32405562001))) (node (node (lf 22720877189) (lf 213273) (lf 16789594470436) (lf 22720877189)) (node (lf 7661178405) (lf 8454714018508816) (lf 7661178405) (lf 7661178405)) (node (lf 21723960603692) (lf 8458016311513132) (lf 21723960603692) (lf 21723960603692)) (node (lf 42523) (lf 31197024312) (lf 42523) (lf 42523))) (node (node (lf 27829026447) (lf 204101) (lf 13080607617074) (lf 27829026447)) (node (lf 23801976461) (lf 14587889494032) (lf 23801976461) (lf 23801976461)) (node (lf 8036632798268098) (lf 27681922100) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 117413) (lf 8386955540200456) (lf 117413) (lf 117413))) (node (node (lf 55913093) (lf 215423) (lf 55913093) (lf 55913093)) (node (lf 8737021457) (lf 6063278089326622) (lf 8737021457) (lf 8737021457)) (node (lf 54893253) (lf 16521157978176) (lf 54893253) (lf 54893253)) (node (lf 117421) (lf 12113702576142) (lf 117421) (lf 117421)))) (node (node (node (lf 9703941) (lf 64612584) (lf 26348652604) (lf 9703941)) (node (lf 30241275537) (lf 16518894641206) (lf 30241275537) (lf 30241275537)) (node (lf 24608853655) (lf 7261747114709032) (lf 24608853655) (lf 24608853655)) (node (lf 6128983214411523092) (lf 28362962980) (lf 6128983214411523092) (lf 6128983214411523092))) (node (node (lf 37558923) (lf 208165) (lf 15965226037286) (lf 37558923)) (node (lf 14107828777) (lf 11564232495120) (lf 14107828777) (lf 14107828777)) (node (lf 17062196791) (lf 14179586566190) (lf 17062196791) (lf 17062196791)) (node (lf 25475661) (lf 8383657005292552) (lf 25475661) (lf 25475661))) (node (node (lf 10884489741) (lf 212309) (lf 14319173532728) (lf 10884489741)) (node (lf 14911036967) (lf 11840167893016) (lf 14911036967) (lf 14911036967)) (node (lf 9816541705) (lf 7895067696074806) (lf 9816541705) (lf 9816541705)) (node (lf 60657319) (lf 21511567372) (lf 60657319) (lf 60657319))) (node (node (lf 7656975881) (lf 13425300239376) (lf 7656975881) (lf 7656975881)) (node (lf 5480322201191731216) (lf 6415534129699870) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 32132931215) (lf 15420039413832) (lf 32132931215) (lf 32132931215)) (node (lf 32409245359) (lf 21513664532) (lf 32409245359) (lf 32409245359)))) (node (node (node (lf 51726981) (lf 33349183) (lf 11704338502692) (lf 51726981)) (node (lf 5263726381305709572) (lf 30115938368) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8739115545) (lf 6556273498151980) (lf 8739115545) (lf 8739115545)) (node (lf 111303) (lf 14523744937002) (lf 111303) (lf 111303))) (node (node (lf 53811851) (lf 201009) (lf 6697285597029418) (lf 53811851)) (node (lf 8174891678910600) (lf 16512031156240) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 25684434078) (lf 16516057694254) (lf 25684434078) (lf 25684434078)) (node (lf 15491735330976) (lf 6203875186985992) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 21647137417) (lf 218465) (lf 8176268870715454) (lf 21647137417)) (node (lf 23802500775) (lf 20434151448) (lf 23802500775) (lf 23802500775)) (node (lf 28104297097) (lf 15418152484922) (lf 28104297097) (lf 28104297097)) (node (lf 63296229) (lf 11701117277196) (lf 63296229) (lf 63296229))) (node (node (lf 14864921996436) (lf 14044985595928) (lf 14864921996436) (lf 14864921996436)) (node (lf 16516476129424) (lf 13765120655390) (lf 16516476129424) (lf 16516476129424)) (node (lf 15192072783) (lf 16521161662548) (lf 15192072783) (lf 15192072783)) (node (lf 29676113) (lf 7330463907602452) (lf 29676113) (lf 29676113)))) (node (node (node (lf 9804452357) (lf 222127) (lf 12254093272100) (lf 9804452357)) (node (lf 23532490375) (lf 14596229081166) (lf 23532490375) (lf 23532490375)) (node (lf 25684694683) (lf 7893829403307052) (lf 25684694683) (lf 25684694683)) (node (lf 25473609) (lf 14526162438192) (lf 25473609) (lf 25473609))) (node (node (lf 10611334663) (lf 212283) (lf 23638077488) (lf 10611334663)) (node (lf 12805221734026) (lf 7261743893483536) (lf 12805221734026) (lf 12805221734026)) (node (lf 102083) (lf 26862452788) (lf 102083) (lf 102083)) (node (lf 124651) (lf 7330462296989704) (lf 124651) (lf 124651))) (node (node (lf 13380115) (lf 216433) (lf 13380115) (lf 13380115)) (node (lf 25681546895) (lf 20434157592) (lf 25681546895) (lf 25681546895)) (node (lf 61710027) (lf 14045636759616) (lf 61710027) (lf 61710027)) (node (lf 62772907) (lf 15961736378380) (lf 62772907) (lf 62772907))) (node (node (lf 49100435) (lf 26213940254) (lf 49100435) (lf 49100435)) (node (lf 7664330261) (lf 16513913905182) (lf 7664330261) (lf 7664330261)) (node (lf 28105874065) (lf 28356671500) (lf 28105874065) (lf 28105874065)) (node (lf 30729779) (lf 12254120535076) (lf 30729779) (lf 30729779))))) (node (node (node (node (lf 75397) (lf 33353331) (lf 15966582919216) (lf 75397)) (node (lf 21650812559) (lf 26220194868) (lf 21650812559) (lf 21650812559)) (node (lf 8470687283) (lf 12529510149160) (lf 8470687283) (lf 8470687283)) (node (lf 8459670569719952) (lf 28366159920) (lf 8459670569719952) (lf 8459670569719952))) (node (node (lf 27022140041) (lf 220441) (lf 8599302482993188) (lf 27022140041)) (node (lf 6587436553) (lf 7469963909544976) (lf 6587436553) (lf 6587436553)) (node (lf 8740697655) (lf 8458291189422124) (lf 8740697655) (lf 8740697655)) (node (lf 6237280849675981850) (lf 29985120316) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 7259959083474570) (lf 214345) (lf 13080607619122) (lf 7259959083474570)) (node (lf 45438605) (lf 10878095211544) (lf 45438605) (lf 45438605)) (node (lf 8036632797480068) (lf 16522768597044) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 118375) (lf 8388192490790920) (lf 118375) (lf 118375))) (node (node (lf 14430743) (lf 30115938339) (lf 14430743) (lf 14430743)) (node (lf 6588486161) (lf 8455815409192990) (lf 6588486161) (lf 6588486161)) (node (lf 14321218848908) (lf 32245342272) (lf 14321218848908) (lf 14321218848908)) (node (lf 15195756111) (lf 13075775780878) (lf 15195756111) (lf 15195756111)))) (node (node (node (lf 9710085) (lf 64082136) (lf 32791128124) (lf 9710085)) (node (lf 15414813339792) (lf 14044994508858) (lf 15414813339792) (lf 15414813339792)) (node (lf 16930540709014) (lf 13766476992552) (lf 16930540709014) (lf 16930540709014)) (node (lf 16796599297172) (lf 14527769911332) (lf 16796599297172) (lf 16796599297172))) (node (node (lf 40705675) (lf 204071) (lf 15965226039334) (lf 40705675)) (node (lf 23800925861) (lf 7470925982226448) (lf 23800925861) (lf 23800925861)) (node (lf 8470158879) (lf 6556823522405422) (lf 8470158879) (lf 8470158879)) (node (lf 65119) (lf 12116138418184) (lf 65119) (lf 65119))) (node (node (lf 9575653213215752) (lf 210263) (lf 14319173532732) (lf 9575653213215752)) (node (lf 8468059687) (lf 7470927055968280) (lf 8468059687) (lf 8468059687)) (node (lf 14112033289) (lf 8458292531599414) (lf 14112033289) (lf 14112033289)) (node (lf 12674084653025352) (lf 6203738284902412) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 9857679021583380) (lf 14044983498768) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 32392961709) (lf 21223204894) (lf 32392961709) (lf 32392961709)) (node (lf 7825252091006094) (lf 8458432923343948) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32138698415) (lf 6203739358644244) (lf 32138698415) (lf 32138698415)))) (node (node (node (lf 10228231) (lf 33342017) (lf 8174478674646052) (lf 10228231)) (node (lf 30646816933) (lf 51182656) (lf 30646816933) (lf 30646816933)) (node (lf 95803) (lf 7893279647489068) (lf 95803) (lf 95803)) (node (lf 126675) (lf 14525355555882) (lf 126675) (lf 126675))) (node (node (lf 27560059533) (lf 202035) (lf 13491852310570) (lf 27560059533)) (node (lf 87595) (lf 12801166832656) (lf 87595) (lf 87595)) (node (lf 17071677) (lf 8458841213675566) (lf 17071677) (lf 17071677)) (node (lf 51747) (lf 7329775102217224) (lf 51747) (lf 51747))) (node (node (lf 28093784717) (lf 200035) (lf 28093784717) (lf 28093784717)) (node (lf 25682075303) (lf 12802240574488) (lf 25682075303) (lf 25682075303)) (node (lf 8177645701663940) (lf 7895068232945722) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 63296201) (lf 8385581687526412) (lf 63296201) (lf 63296201))) (node (node (lf 79387) (lf 16518886776856) (lf 79387) (lf 79387)) (node (lf 5516420955310679586) (lf 15414394388510) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 15187876425) (lf 14523467587592) (lf 15187876425) (lf 15187876425)) (node (lf 63299305) (lf 7330601346556948) (lf 63299305) (lf 63299305)))) (node (node (node (lf 9808654857) (lf 199949) (lf 8597240898675748) (lf 9808654857)) (node (lf 31048683143) (lf 15421668114516) (lf 31048683143) (lf 31048683143)) (node (lf 13081846043802) (lf 8457054238831660) (lf 13081846043802) (lf 13081846043802)) (node (lf 56994505) (lf 15972895346736) (lf 56994505) (lf 56994505))) (node (node (lf 21378702987) (lf 203069) (lf 15966568214576) (lf 21378702987)) (node (lf 16105367754378) (lf 13763255767056) (lf 16105367754378) (lf 16105367754378)) (node (lf 13578310213) (lf 30089969716) (lf 13578310213) (lf 13578310213)) (node (lf 117349) (lf 18269368328) (lf 117349) (lf 117349))) (node (node (lf 47003283) (lf 202101) (lf 47003283) (lf 47003283)) (node (lf 8386960926004390) (lf 13764329508888) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 105037) (lf 16519547359296) (lf 105037) (lf 105037)) (node (lf 63297229) (lf 8386956077071372) (lf 63297229) (lf 63297229))) (node (node (lf 40708749) (lf 16518890971176) (lf 40708749) (lf 40708749)) (node (lf 15719492147) (lf 7470929203451944) (lf 15719492147) (lf 15719492147)) (node (lf 32405562063) (lf 14522663851022) (lf 32405562063) (lf 32405562063)) (node (lf 8813030826419378) (lf 14315704852516) (lf 8813030826419378) (lf 8813030826419378))))) (node (node (node (node (lf 99975) (lf 126707) (lf 13080633310258) (lf 99975)) (node (lf 7824008820896918) (lf 28505319476) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8470160935) (lf 13766462832680) (lf 8470160935) (lf 8470160935)) (node (lf 109267) (lf 58540092) (lf 109267) (lf 109267))) (node (node (lf 7048438653193348) (lf 217375) (lf 12116922753062) (lf 7048438653193348)) (node (lf 14103629321) (lf 11564213096464) (lf 14103629321) (lf 14103629321)) (node (lf 8740695599) (lf 14179330726956) (lf 8740695599) (lf 8740695599)) (node (lf 108235) (lf 15352412020804) (lf 108235) (lf 108235))) (node (node (lf 2285640201) (lf 212301) (lf 7331430006815794) (lf 2285640201)) (node (lf 45435533) (lf 6415121007530008) (lf 45435533) (lf 45435533)) (node (lf 54366919) (lf 8457055581008950) (lf 54366919) (lf 54366919)) (node (lf 62771943) (lf 9776971914252) (lf 62771943) (lf 62771943))) (node (node (lf 40185479) (lf 10877022256144) (lf 40185479) (lf 40185479)) (node (lf 15179471377) (lf 7048715393062942) (lf 15179471377) (lf 15179471377)) (node (lf 6020121941324106766) (lf 8458294947518536) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 15195741743) (lf 16374323247118) (lf 15195741743) (lf 15195741743)))) (node (node (node (lf 39129733) (lf 128747) (lf 6203878945082404) (lf 39129733)) (node (lf 26147) (lf 16518895689786) (lf 26147) (lf 26147)) (node (lf 8739122741) (lf 7895478133890088) (lf 8739122741) (lf 8739122741)) (node (lf 45591) (lf 14522670142502) (lf 45591) (lf 45591))) (node (node (lf 53302923) (lf 197931) (lf 8177090283216934) (lf 53302923)) (node (lf 31319216807) (lf 11976533105680) (lf 31319216807) (lf 31319216807)) (node (lf 5733016363415923758) (lf 7894104549651502) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 114335) (lf 5851894024521736) (lf 114335) (lf 114335))) (node (node (lf 23794622093) (lf 221527) (lf 14319978842172) (lf 23794622093)) (node (lf 14914706987) (lf 6415533324393496) (lf 14914706987) (lf 14914706987)) (node (lf 5912387393181747208) (lf 8458842287417398) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 12674084653010984) (lf 7329638200133644) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 21649239701) (lf 15419373043728) (lf 21649239701) (lf 21649239701)) (node (lf 23801975441) (lf 21239457822) (lf 23801975441) (lf 23801975441)) (node (lf 107089) (lf 8459669873934412) (lf 107089) (lf 107089)) (node (lf 16524813900974) (lf 7329639273875476) (lf 16524813900974) (lf 16524813900974)))) (node (node (node (lf 43848327) (lf 199939) (lf 12116654317604) (lf 43848327)) (node (lf 85543) (lf 15420057501768) (lf 85543) (lf 85543)) (node (lf 8471209515) (lf 23102253100) (lf 8471209515) (lf 8471209515)) (node (lf 114327) (lf 15971283161130) (lf 114327) (lf 114327))) (node (node (lf 7189451020506244) (lf 210231) (lf 16790399776810) (lf 7189451020506244)) (node (lf 5372023466279846922) (lf 13763241607184) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8740172337) (lf 16516061388846) (lf 8740172337) (lf 8740172337)) (node (lf 6381115388755739682) (lf 6696731277808648) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 28097979017) (lf 199017) (lf 28097979017) (lf 28097979017)) (node (lf 32128197295) (lf 8457051554477080) (lf 32128197295) (lf 32128197295)) (node (lf 8177645701663880) (lf 7895480549809210) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 120427) (lf 6908250365648908) (lf 120427) (lf 120427))) (node (node (lf 15480331) (lf 13425303909406) (lf 15480331) (lf 15480331)) (node (lf 32664022707) (lf 13765134815262) (lf 32664022707) (lf 32664022707)) (node (lf 15187876369) (lf 14526151952392) (lf 15187876369) (lf 15187876369)) (node (lf 32409244337) (lf 14313536385044) (lf 32409244337) (lf 32409244337)))) (node (node (node (lf 4758337233298133510) (lf 211217) (lf 15964957601828) (lf 4758337233298133510)) (node (lf 31052353159) (lf 30115953760) (lf 31052353159) (lf 31052353159)) (node (lf 17205014647962) (lf 14179318136876) (lf 17205014647962) (lf 17205014647962)) (node (lf 115417) (lf 29977245746) (lf 115417) (lf 115417))) (node (node (lf 27821153927) (lf 209815) (lf 15966568216624) (lf 27821153927)) (node (lf 6588487181) (lf 8458287431325712) (lf 6588487181) (lf 6588487181)) (node (lf 5840188786643076100) (lf 15420031537204) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30722629) (lf 13074970474504) (lf 30722629) (lf 30722629))) (node (node (lf 11415071237) (lf 205175) (lf 11415071237) (lf 11415071237)) (node (lf 8386960790473870) (lf 7473263518194712) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 11686719445829644) (lf 15420568410176) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 61708973) (lf 12116139991054) (lf 61708973) (lf 61708973))) (node (node (lf 42022028) (lf 23103045676) (lf 42022028) (lf 42022028)) (node (lf 8202250789) (lf 11979751185448) (lf 8202250789) (lf 8202250789)) (node (lf 32401365705) (lf 29967808526) (lf 32401365705) (lf 32401365705)) (node (lf 25579378755636) (lf 12116950016038) (lf 25579378755636) (lf 25579378755636)))))) (node (node (node (node (node (lf 5637) (lf 64349909) (lf 22858987562) (lf 5637)) (node (lf 10069194215795726) (lf 15419380383788) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 15718443541) (lf 11979770584104) (lf 15718443541) (lf 15718443541)) (node (lf 32405562057) (lf 15346493835284) (lf 32405562057) (lf 32405562057))) (node (node (lf 22722974343) (lf 199957) (lf 14315683870756) (lf 22722974343)) (node (lf 15829952974470) (lf 7047339124469776) (lf 15829952974470) (lf 15829952974470)) (node (lf 11122667829094444) (lf 7261747651579948) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 47691) (lf 29980392504) (lf 47691) (lf 47691))) (node (node (lf 27824823947) (lf 222127) (lf 8177091625394224) (lf 27824823947)) (node (lf 6588484109) (lf 14175572630544) (lf 6588484109) (lf 6588484109)) (node (lf 28641168005) (lf 27413485620) (lf 28641168005) (lf 28641168005)) (node (lf 61196965) (lf 6909211901459464) (lf 61196965) (lf 61196965))) (node (node (lf 55913107) (lf 210303) (lf 55913107) (lf 55913107)) (node (lf 8737021481) (lf 8459662894612504) (lf 8737021481) (lf 8737021481)) (node (lf 53843653) (lf 16520352668736) (lf 53843653) (lf 53843653)) (node (lf 123565) (lf 11426507803662) (lf 123565) (lf 123565)))) (node (node (node (lf 68101) (lf 64875241) (lf 31180509240) (lf 68101)) (node (lf 42286737) (lf 13770115551286) (lf 42286737) (lf 42286737)) (node (lf 25683650215) (lf 16515252387880) (lf 25683650215) (lf 25683650215)) (node (lf 15725791765) (lf 15348108648484) (lf 15725791765) (lf 15725791765))) (node (node (lf 3938827) (lf 202021) (lf 6697285060158502) (lf 3938827)) (node (lf 14107824677) (lf 7470651104317456) (lf 14107824677) (lf 14107824677)) (node (lf 17062723103) (lf 15416281317420) (lf 17062723103) (lf 17062723103)) (node (lf 128667) (lf 7327988395808776) (lf 128667) (lf 128667))) (node (node (lf 10884489743) (lf 216399) (lf 31972685880) (lf 10884489743)) (node (lf 6589011471) (lf 6133920906631192) (lf 6589011471) (lf 6589011471)) (node (lf 60657287) (lf 15417615614006) (lf 60657287) (lf 60657287)) (node (lf 62770887) (lf 11428944694284) (lf 62770887) (lf 62770887))) (node (node (lf 48053911) (lf 26210232336) (lf 48053911) (lf 48053911)) (node (lf 5478632320136138768) (lf 8456090287101982) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 32132931275) (lf 8458844703336520) (lf 32132931275) (lf 32132931275)) (node (lf 6597710796860988462) (lf 11291507836948) (lf 6597710796860988462) (lf 6597710796860988462)))) (node (node (node (lf 51714693) (lf 128244) (lf 8174203796737060) (lf 51714693)) (node (lf 5263726381306497570) (lf 27431573568) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8739121705) (lf 15415744446504) (lf 8739121705) (lf 8739121705)) (node (lf 6165082517612825622) (lf 15349988228134) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 9434640309819908) (lf 208171) (lf 7330466860392490) (lf 9434640309819908)) (node (lf 31319216777) (lf 13763241601040) (lf 31319216777) (lf 31319216777)) (node (lf 13150432353438) (lf 14179586572334) (lf 13150432353438) (lf 13150432353438)) (node (lf 15491735330976) (lf 6696318960945160) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 23798817423) (lf 213345) (lf 16795500060732) (lf 23798817423)) (node (lf 14914706959) (lf 14039194298392) (lf 14914706959) (lf 14914706959)) (node (lf 31325523593) (lf 14043757707322) (lf 31325523593) (lf 31325523593)) (node (lf 61198025) (lf 6696456936770572) (lf 61198025) (lf 61198025))) (node (node (lf 29167530633) (lf 13424765463576) (lf 29167530633) (lf 29167530633)) (node (lf 16516476655784) (lf 12803045880862) (lf 16516476655784) (lf 16516476655784)) (node (lf 13040393801) (lf 16520356356174) (lf 13040393801) (lf 13040393801)) (node (lf 15195755057) (lf 12114506833940) (lf 15195755057) (lf 15195755057)))) (node (node (node (lf 52252295) (lf 205711) (lf 8174890991509540) (lf 52252295)) (node (lf 5299825683971458054) (lf 15420594372684) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25684698795) (lf 16515789252652) (lf 25684698795) (lf 25684698795)) (node (lf 25473621) (lf 29976721456) (lf 25473621) (lf 25473621))) (node (node (lf 10611335695) (lf 198969) (lf 6697286402335792) (lf 10611335695)) (node (lf 31590275755) (lf 16512031162384) (lf 31590275755) (lf 31590275755)) (node (lf 99907) (lf 15418152481844) (lf 99907) (lf 99907)) (node (lf 120551) (lf 12112897269768) (lf 120551) (lf 120551))) (node (node (lf 7330465535302796) (lf 203119) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 25681548943) (lf 14588952215576) (lf 25681548943) (lf 25681548943)) (node (lf 54368971) (lf 8459667458015290) (lf 54368971) (lf 54368971)) (node (lf 120491) (lf 13075507345420) (lf 120491) (lf 120491))) (node (node (lf 41760403) (lf 14594742986782) (lf 41760403) (lf 41760403)) (node (lf 16655125669522) (lf 14589768542238) (lf 16655125669522) (lf 16655125669522)) (node (lf 28105874121) (lf 14522663326732) (lf 28105874121) (lf 28105874121)) (node (lf 32407659185) (lf 8599300335509524) (lf 32407659185) (lf 32407659185))))) (node (node (node (node (lf 4650039322884967428) (lf 64342741) (lf 23664291888) (lf 4650039322884967428)) (node (lf 5155429569463331854) (lf 15419380908078) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 15717386773) (lf 15415736559656) (lf 15717386773) (lf 15717386773)) (node (lf 8459670569720008) (lf 28363014180) (lf 8459670569720008) (lf 8459670569720008))) (node (node (lf 27015844485) (lf 214297) (lf 8175853064191012) (lf 27015844485)) (node (lf 5513169417) (lf 10464720859152) (lf 5513169417) (lf 5513169417)) (node (lf 21723557161004) (lf 13767013863468) (lf 21723557161004) (lf 21723557161004)) (node (lf 63051) (lf 28369779772) (lf 63051) (lf 63051))) (node (node (lf 6132957785691270) (lf 206149) (lf 14317562916914) (lf 6132957785691270)) (node (lf 46488235) (lf 8459661820870672) (lf 46488235) (lf 46488235)) (node (lf 7473132551373956) (lf 15421642156084) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64342725) (lf 7331836686534664) (lf 64342725) (lf 64342725))) (node (node (lf 14588969297028) (lf 217471) (lf 14588969297028) (lf 14588969297028)) (node (lf 15183667759) (lf 6555859302240286) (lf 15183667759) (lf 15183667759)) (node (lf 28105345677) (lf 28487231552) (lf 28105345677) (lf 28105345677)) (node (lf 105133) (lf 6697144399978510) (lf 105133) (lf 105133)))) (node (node (node (lf 18092549) (lf 64612568) (lf 27959271484) (lf 18092549)) (node (lf 42283665) (lf 26220231734) (lf 42283665) (lf 42283665)) (node (lf 25683644055) (lf 7472853348814888) (lf 25683644055) (lf 25683644055)) (node (lf 32939281045) (lf 29973575716) (lf 32939281045) (lf 32939281045))) (node (node (lf 40704651) (lf 197927) (lf 13078997006374) (lf 40704651)) (node (lf 14105727497) (lf 6133919832889360) (lf 14105727497) (lf 14105727497)) (node (lf 8471207455) (lf 15416541866030) (lf 8471207455) (lf 8471207455)) (node (lf 24422989) (lf 7328538151626760) (lf 24422989) (lf 24422989))) (node (node (lf 10884489737) (lf 217429) (lf 15969252575288) (lf 10884489737)) (node (lf 8468585999) (lf 7048714587756568) (lf 8468585999) (lf 8468585999)) (node (lf 10890808841) (lf 8458017653690422) (lf 10890808841) (lf 10890808841)) (node (lf 8671741968485542) (lf 14315162738700) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 7656974857) (lf 19344147984) (lf 7656974857) (lf 7656974857)) (node (lf 5480322201191206928) (lf 6556271619103774) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 27836386959) (lf 16519551049800) (lf 27836386959) (lf 27836386959)) (node (lf 32409243343) (lf 14315164835860) (lf 32409243343) (lf 32409243343)))) (node (node (node (lf 6907426824589445) (lf 6885977045520137278) (lf 6696735035905060) (lf 6907426824589445)) (node (lf 23264053893) (lf 32263430208) (lf 23264053893) (lf 23264053893)) (node (lf 5622748059043647512) (lf 11980291202092) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 126681) (lf 28364533802) (lf 126681) (lf 126681))) (node (node (lf 38083205) (lf 203057) (lf 22832771114) (lf 38083205)) (node (lf 15965644998792) (lf 19360409616) (lf 15965644998792) (lf 15965644998792)) (node (lf 25683385502) (lf 23386947630) (lf 25683385502) (lf 25683385502)) (node (lf 52837) (lf 11425701448712) (lf 52837) (lf 52837))) (node (node (lf 23794621065) (lf 220075) (lf 8177093504442430) (lf 23794621065)) (node (lf 25682075307) (lf 12527362665496) (lf 25682075307) (lf 25682075307)) (node (lf 31329718981) (lf 16517668307002) (lf 31329718981) (lf 31329718981)) (node (lf 61197001) (lf 6696731814679564) (lf 61197001) (lf 61197001))) (node (node (lf 14863981684872) (lf 14182424550424) (lf 14863981684872) (lf 14863981684872)) (node (lf 91699) (lf 14039999610910) (lf 91699) (lf 91699)) (node (lf 13040393745) (lf 16522772275296) (lf 13040393745) (lf 13040393745)) (node (lf 29676081) (lf 12251945788436) (lf 29676081) (lf 29676081)))) (node (node (node (lf 5509489161) (lf 198921) (lf 12254094320676) (lf 5509489161)) (node (lf 31050257063) (lf 15420862808142) (lf 31050257063) (lf 31050257063)) (node (lf 33738815147) (lf 12530063273004) (lf 33738815147) (lf 33738815147)) (node (lf 25473561) (lf 15350796159024) (lf 25473561) (lf 25473561))) (node (node (lf 10615537167) (lf 215355) (lf 13080339181616) (lf 10615537167)) (node (lf 16105367754923) (lf 7472850127589392) (lf 16105367754923) (lf 16105367754923)) (node (lf 104131) (lf 27400372276) (lf 104131) (lf 104131)) (node (lf 120515) (lf 8174887233413128) (lf 120515) (lf 120515))) (node (node (lf 39660179) (lf 218023) (lf 39660179) (lf 39660179)) (node (lf 32128196263) (lf 7472851201331224) (lf 32128196263) (lf 32128196263)) (node (lf 54367883) (lf 14183076237376) (lf 54367883) (lf 54367883)) (node (lf 65918635) (lf 16374054811660) (lf 65918635) (lf 65918635))) (node (node (lf 49100427) (lf 26216529960) (lf 49100427) (lf 49100427)) (node (lf 15718443571) (lf 11842312230952) (lf 15718443571) (lf 15718443571)) (node (lf 30253883081) (lf 29967284236) (lf 30253883081) (lf 30253883081)) (node (lf 64875251) (lf 22053679140) (lf 64875251) (lf 64875251))))) (node (node (node (node (lf 99973) (lf 31254071) (lf 16378899782704) (lf 99973)) (node (lf 25677872783) (lf 26221245492) (lf 25677872783) (lf 25677872783)) (node (lf 7664854567) (lf 12804388058152) (lf 7664854567) (lf 7664854567)) (node (lf 8459670569717904) (lf 29976772656) (lf 8459670569717904) (lf 8459670569717904))) (node (node (lf 27022144137) (lf 210207) (lf 6204154091426854) (lf 27022144137)) (node (lf 14105727527) (lf 8455126335372304) (lf 14105727527) (lf 14105727527)) (node (lf 8740697647) (lf 14041891772460) (lf 8740697647) (lf 8740697647)) (node (lf 114379) (lf 31999188028) (lf 114379) (lf 114379))) (node (node (lf 7259959083474566) (lf 216393) (lf 14317562918962) (lf 7259959083474566)) (node (lf 23801973389) (lf 8455127409114136) (lf 23801973389) (lf 23801973389)) (node (lf 101959) (lf 30097850420) (lf 101959) (lf 101959)) (node (lf 29151847) (lf 8599298724896776) (lf 29151847) (lf 29151847))) (node (node (lf 14433815) (lf 32263430179) (lf 14433815) (lf 14433815)) (node (lf 15179471401) (lf 11566111543326) (lf 15179471401) (lf 15179471401)) (node (lf 106063) (lf 7262026287585352) (lf 106063) (lf 106063)) (node (lf 15195754063) (lf 13488094214158) (lf 15195754063) (lf 15195754063)))) (node (node (node (lf 18098693) (lf 128635) (lf 13494560786494) (lf 18098693)) (node (lf 18979) (lf 14182433463354) (lf 18979) (lf 18979)) (node (lf 16929599868054) (lf 7473128226723880) (lf 16929599868054) (lf 16929599868054)) (node (lf 45651) (lf 15352403632164) (lf 45651) (lf 45651))) (node (node (lf 44899979) (lf 207143) (lf 16377544472614) (lf 44899979)) (node (lf 22726658697) (lf 7893138450438160) (lf 22726658697) (lf 22726658697)) (node (lf 17062194735) (lf 12530315455534) (lf 17062194735) (lf 17062194735)) (node (lf 48671) (lf 21510518792) (lf 48671) (lf 48671))) (node (node (lf 9575653213214728) (lf 213335) (lf 15968447265852) (lf 9575653213214728)) (node (lf 6319525391) (lf 7893139524179992) (lf 6319525391) (lf 6319525391)) (node (lf 14114132489) (lf 14043233949750) (lf 14114132489) (lf 14114132489)) (node (lf 12674084653025320) (lf 11288799365132) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 5047131659050690568) (lf 14182422453264) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 23802499729) (lf 14039999604766) (lf 23802499729) (lf 23802499729)) (node (lf 8389164252632206) (lf 7895895282591820) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16524813913294) (lf 6274108103346196) (lf 16524813913294) (lf 16524813913294)))) (node (node (node (lf 10231303) (lf 29672001) (lf 8385584908751908) (lf 10231303)) (node (lf 15691170269828) (lf 14045667956808) (lf 15691170269828) (lf 15691170269828)) (node (lf 8471737907) (lf 8456229605104684) (lf 8471737907) (lf 8471737907)) (node (lf 108183) (lf 14526160865322) (lf 108183) (lf 108183))) (node (node (lf 45423237) (lf 205107) (lf 14316489177130) (lf 45423237)) (node (lf 7931189803) (lf 7471888054907920) (lf 7931189803) (lf 7931189803)) (node (lf 8740696625) (lf 14591916025902) (lf 8740696625) (lf 8740696625)) (node (lf 54887) (lf 8174200038640648) (lf 54887) (lf 54887))) (node (node (lf 28097979021) (lf 202083) (lf 28097979021) (lf 28097979021)) (node (lf 23802498703) (lf 7049676660438040) (lf 23802498703) (lf 23802498703)) (node (lf 7614145052117128) (lf 8458018190561338) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 63296169) (lf 12113433092108) (lf 63296169) (lf 63296169))) (node (node (lf 8140307) (lf 26212367384) (lf 8140307) (lf 8140307)) (node (lf 5516420680164066322) (lf 16513910210590) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 10891858449) (lf 15348101308424) (lf 10891858449) (lf 10891858449)) (node (lf 63299281) (lf 8597238751192084) (lf 63299281) (lf 63299281)))) (node (node (node (lf 4757210232804084740) (lf 206093) (lf 22027464740) (lf 4757210232804084740)) (node (lf 24607805063) (lf 16521179750484) (lf 24607805063) (lf 24607805063)) (node (lf 17205419664554) (lf 12804941181996) (lf 17205419664554) (lf 17205419664554)) (node (lf 111317) (lf 16383601597488) (lf 111317) (lf 111317))) (node (node (lf 23526186635) (lf 205117) (lf 13080339183664) (lf 23526186635)) (node (lf 88621) (lf 7262018771392528) (lf 88621) (lf 88621)) (node (lf 11427678725) (lf 32241647668) (lf 11427678725) (lf 11427678725)) (node (lf 30724709) (lf 13074970472456) (lf 30724709) (lf 30724709))) (node (node (lf 7400970914441363) (lf 205173) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8385998717799566) (lf 7473126079240216) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 10891856397) (lf 26876612672) (lf 10891856397) (lf 10891856397)) (node (lf 63297197) (lf 10189557213198) (lf 63297197) (lf 63297197))) (node (node (lf 42281613) (lf 26216561704) (lf 42281613) (lf 42281613)) (node (lf 7126927893) (lf 7893141671663656) (lf 7126927893) (lf 7126927893)) (node (lf 30253883025) (lf 15347297571854) (lf 30253883025) (lf 30253883025)) (node (lf 125557) (lf 15964972306468) (lf 125557) (lf 125557))))) (node (node (node (node (lf 75403) (lf 126695) (lf 16791485081650) (lf 75403)) (node (lf 7824008820896910) (lf 30115938356) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 5586648824694721558) (lf 14041341788200) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 108227) (lf 15346766466084) (lf 108227) (lf 108227))) (node (node (lf 7048439726935172) (lf 218399) (lf 12116923801638) (lf 7048439726935172)) (node (lf 7663276581) (lf 11564216242192) (lf 7663276581) (lf 7663276581)) (node (lf 8740695583) (lf 7895890987624492) (lf 8740695583) (lf 8740695583)) (node (lf 128723) (lf 5990982246471688) (lf 128723) (lf 128723))) (node (node (lf 6581132813) (lf 216397) (lf 8386961177345074) (lf 6581132813)) (node (lf 12117892221068) (lf 11565289984024) (lf 12117892221068) (lf 12117892221068)) (node (lf 60658375) (lf 12806283359286) (lf 60658375) (lf 60658375)) (node (lf 64869095) (lf 5780426305054732) (lf 64869095) (lf 64869095))) (node (node (lf 48050839) (lf 13421542128656) (lf 48050839) (lf 48050839)) (node (lf 8737018385) (lf 7189452882466846) (lf 8737018385) (lf 8737018385)) (node (lf 6020685853485732878) (lf 14045649868872) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17074804303) (lf 7331425174977550) (lf 17074804303) (lf 17074804303)))) (node (node (node (lf 43324037) (lf 128699) (lf 11429459545124) (lf 43324037)) (node (lf 84517) (lf 24997557283) (lf 84517) (lf 84517)) (node (lf 7664855593) (lf 14178793856040) (lf 7664855593) (lf 7664855593)) (node (lf 42567) (lf 15347303863334) (lf 42567) (lf 42567))) (node (node (lf 72205) (lf 199979) (lf 12117459623978) (lf 72205)) (node (lf 31317118601) (lf 7471063421180944) (lf 31317118601) (lf 31317118601)) (node (lf 25684700847) (lf 8457054507267118) (lf 25684700847) (lf 25684700847)) (node (lf 115297) (lf 5992631513925640) (lf 115297) (lf 115297))) (node (node (lf 28089589389) (lf 210267) (lf 15969252575292) (lf 28089589389)) (node (lf 14910510607) (lf 11977606847512) (lf 14910510607) (lf 14910510607)) (node (lf 5912387943877872648) (lf 8459666921144374) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 12674084652486696) (lf 8174063136557068) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 20574972553) (lf 16518884679696) (lf 20574972553) (lf 20574972553)) (node (lf 32392960681) (lf 6556821374921758) (lf 32392960681) (lf 32392960681)) (node (lf 10892384841) (lf 15420576284748) (lf 10892384841) (lf 10892384841)) (node (lf 16524812852398) (lf 8596276678510612) (lf 16524812852398) (lf 16524812852398)))) (node (node (node (lf 52236935) (lf 201607) (lf 12116655366180) (lf 52236935)) (node (lf 7394316839) (lf 16519569137736) (lf 7394316839) (lf 7394316839)) (node (lf 5658706694147429402) (lf 13766999697452) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 126663) (lf 16383600024618) (lf 126663) (lf 126663))) (node (node (lf 73231) (lf 213303) (lf 7331428933073962) (lf 73231)) (node (lf 5372024290913567754) (lf 14038120562704) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 17070649) (lf 24444431412) (lf 17070649) (lf 17070649)) (node (lf 118501) (lf 6907837511914504) (lf 118501) (lf 118501))) (node (node (lf 28097987217) (lf 201065) (lf 28097987217) (lf 28097987217)) (node (lf 32124526223) (lf 12802256827416) (lf 32124526223) (lf 32124526223)) (node (lf 8177645701662856) (lf 8458430507424826) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29152811) (lf 7330462833860620) (lf 29152811) (lf 29152811))) (node (node (lf 81563) (lf 26213908510) (lf 81563) (lf 81563)) (node (lf 25012299410) (lf 7473126884546590) (lf 25012299410) (lf 25012299410)) (node (lf 15192072777) (lf 14527762571272) (lf 15192072777) (lf 15192072777)) (node (lf 32409232049) (lf 16787446984724) (lf 32409232049) (lf 32409232049)))) (node (node (node (lf 4758337233298133508) (lf 215313) (lf 16377276035108) (lf 4758337233298133508)) (node (lf 12530342776454) (lf 32263437424) (lf 12530342776454) (lf 12530342776454)) (node (lf 8740173365) (lf 14591636570156) (lf 8740173365) (lf 8740173365)) (node (lf 59093657) (lf 15349991373874) (lf 59093657) (lf 59093657))) (node (node (lf 23529857679) (lf 211265) (lf 16378886649904) (lf 23529857679)) (node (lf 8199099941) (lf 14038133676048) (lf 8199099941) (lf 8199099941)) (node (lf 5840189336398889988) (lf 16519547359284) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30722597) (lf 13487288907784) (lf 30722597) (lf 30722597))) (node (node (lf 11422413333) (lf 215971) (lf 11422413333) (lf 11422413333)) (node (lf 90673) (lf 8458425944022040) (lf 90673) (lf 90673)) (node (lf 11687544482993164) (lf 16520084232256) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 123621) (lf 21512091662) (lf 123621) (lf 123621))) (node (node (lf 40446092) (lf 26217578540) (lf 40446092) (lf 40446092)) (node (lf 8202250773) (lf 11979754331176) (lf 8202250773) (lf 8202250773)) (node (lf 28105347729) (lf 15349981936654) (lf 28105347729) (lf 28105347729)) (node (lf 13096641922902068) (lf 22322116646) (lf 13096641922902068) (lf 13096641922902068)))))) (node (node (node (node (node (lf 9733) (lf 64349909) (lf 13079559568426) (lf 9733)) (node (lf 10069198377858070) (lf 16518892019756) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8201194005) (lf 12529507526696) (lf 8201194005) (lf 8201194005)) (node (lf 30253879953) (lf 14522665423892) (lf 30253879953) (lf 30253879953))) (node (node (lf 27017941639) (lf 206101) (lf 15964957603876) (lf 27017941639)) (node (lf 86569) (lf 7469551592681488) (lf 86569) (lf 86569)) (node (lf 11122667829094444) (lf 7472853885685804) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 47643) (lf 29981968440) (lf 47643) (lf 47643))) (node (node (lf 23529856647) (lf 198981) (lf 8388197859500080) (lf 23529856647)) (node (lf 8200149517) (lf 7895887229528080) (lf 8200149517) (lf 8200149517)) (node (lf 30791801541) (lf 15420836846644) (lf 30791801541) (lf 30791801541)) (node (lf 125669) (lf 7331424369671176) (lf 125669) (lf 125669))) (node (node (lf 40184453) (lf 211867) (lf 40184453) (lf 40184453)) (node (lf 6589010449) (lf 15413596962840) (lf 6589010449) (lf 6589010449)) (node (lf 27567950477) (lf 27681922112) (lf 27567950477) (lf 27567950477)) (node (lf 63281837) (lf 11701385712654) (lf 63281837) (lf 63281837)))) (node (node (node (lf 3412485) (lf 64344793) (lf 32791128120) (lf 3412485)) (node (lf 59064991) (lf 14044993460278) (lf 59064991) (lf 59064991)) (node (lf 25683650199) (lf 22581641256) (lf 25683650199) (lf 25683650199)) (node (lf 6128983214411523140) (lf 28362960932) (lf 6128983214411523140) (lf 6128983214411523140))) (node (node (lf 11278859) (lf 204069) (lf 22295900198) (lf 11278859)) (node (lf 14103628297) (lf 7892863572529168) (lf 14103628297) (lf 14103628297)) (node (lf 8471211567) (lf 16515792953388) (lf 8471211567) (lf 8471211567)) (node (lf 17209720673434) (lf 9776435043336) (lf 17209720673434) (lf 17209720673434))) (node (node (lf 6581131785) (lf 221519) (lf 32779565112) (lf 6581131785)) (node (lf 14911036971) (lf 6415395885439000) (lf 14911036971) (lf 14911036971)) (node (lf 8106588688450694) (lf 16517131436086) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62770855) (lf 11703822603276) (lf 62770855) (lf 62770855))) (node (node (lf 48049799) (lf 13424763366416) (lf 48049799) (lf 48049799)) (node (lf 5480322201191733288) (lf 11840989452318) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 28105873039) (lf 14595405686856) (lf 28105873039) (lf 28105873039)) (node (lf 6597710796859939886) (lf 12253580518420) (lf 6597710796859939886) (lf 6597710796859939886)))) (node (node (node (lf 43330181) (lf 33355375) (lf 6204153822991396) (lf 43330181)) (node (lf 5263725831013024772) (lf 27700010048) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8739121689) (lf 16515256082472) (lf 8739121689) (lf 8739121689)) (node (lf 111315) (lf 14523476500522) (lf 111315) (lf 111315))) (node (node (lf 38083211) (lf 216367) (lf 8174891796815914) (lf 38083211)) (node (lf 12117354301576) (lf 14587878467600) (lf 12117354301576) (lf 12117354301576)) (node (lf 25684438190) (lf 14591905005614) (lf 25684438190) (lf 25684438190)) (node (lf 30257295520) (lf 7329637663262728) (lf 30257295520) (lf 30257295520))) (node (node (lf 28093784719) (lf 215393) (lf 16386402865212) (lf 28093784719)) (node (lf 5444222897855681574) (lf 15413589075992) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 29180138181) (lf 14181197185082) (lf 29180138181) (lf 29180138181)) (node (lf 61197993) (lf 6204150601765900) (lf 61197993) (lf 61197993))) (node (node (lf 11015690987656) (lf 13425302336536) (lf 11015690987656) (lf 11015690987656)) (node (lf 16516476655760) (lf 8457052359783454) (lf 16516476655760) (lf 16516476655760)) (node (lf 15187877449) (lf 8459670947676244) (lf 15187877449) (lf 15187877449)) (node (lf 29679185) (lf 12114507882516) (lf 29679185) (lf 29679185)))) (node (node (node (lf 6977933276680327) (lf 206083) (lf 8385997225615396) (lf 6977933276680327)) (node (lf 5299825684776764422) (lf 16520106008652) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 25684698779) (lf 23118506028) (lf 25684698779) (lf 25684698779)) (node (lf 23374409) (lf 14525357128752) (lf 23374409) (lf 23374409))) (node (node (lf 10615529999) (lf 201017) (lf 7330605104653360) (lf 10615529999)) (node (lf 25144678027) (lf 19360415760) (lf 25144678027) (lf 25144678027)) (node (lf 35395) (lf 16517668303924) (lf 35395) (lf 35395)) (node (lf 124647) (lf 6697143594672136) (lf 124647) (lf 124647))) (node (node (lf 7330465535302792) (lf 205711) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 32128196267) (lf 15413589082136) (lf 32128196267) (lf 32128196267)) (node (lf 61709003) (lf 15418160365626) (lf 61709003) (lf 61709003)) (node (lf 65920747) (lf 13487825778700) (lf 65920747) (lf 65920747))) (node (node (lf 41760395) (lf 15419376713758) (lf 41760395) (lf 41760395)) (node (lf 8202250803) (lf 8459663699918878) (lf 8202250803) (lf 8202250803)) (node (lf 30253883085) (lf 14523468636172) (lf 30253883085) (lf 30253883085)) (node (lf 16593398636720) (lf 11704364717092) (lf 16593398636720) (lf 16593398636720))))) (node (node (node (node (lf 69253) (lf 64342741) (lf 23664293936) (lf 69253)) (node (lf 21650814607) (lf 16518892544046) (lf 21650814607) (lf 21650814607)) (node (lf 5552520258781471764) (lf 16515252381736) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 7895689420968080) (lf 29973626916) (lf 7895689420968080) (lf 7895689420968080))) (node (node (lf 22722978441) (lf 217369) (lf 8386959298296868) (lf 22722978441)) (node (lf 14103629349) (lf 6062589015505936) (lf 14103629349) (lf 14103629349)) (node (lf 21723960600620) (lf 7473128763594796) (lf 21723960600620) (lf 21723960600620)) (node (lf 38427) (lf 29980392508) (lf 38427) (lf 38427))) (node (node (lf 7258857692533894) (lf 211273) (lf 16379155083314) (lf 7258857692533894)) (node (lf 23264578189) (lf 15412523221008) (lf 23264578189) (lf 23264578189)) (node (lf 8036082504795268) (lf 16521157978164) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64342693) (lf 8387367857063944) (lf 64342693) (lf 64342693))) (node (node (lf 77335) (lf 219519) (lf 77335) (lf 77335)) (node (lf 15179472401) (lf 11566095290398) (lf 15179472401) (lf 15179472401)) (node (lf 54893197) (lf 16522768597056) (lf 54893197) (lf 54893197)) (node (lf 16524141238444) (lf 8385994272825358) (lf 16524141238444) (lf 16524141238444)))) (node (node (node (lf 9705989) (lf 33081643224) (lf 31180509244) (lf 9705989)) (node (lf 59064985) (lf 26221248570) (lf 59064985) (lf 59064985)) (node (lf 13081309170838) (lf 7895065817026600) (lf 13081309170838) (lf 13081309170838)) (node (lf 16796599297220) (lf 14525353983012) (lf 16796599297220) (lf 16796599297220))) (node (node (lf 44898955) (lf 200999) (lf 13491315439654) (lf 44898955)) (node (lf 14107824649) (lf 11839091005456) (lf 14107824649) (lf 14107824649)) (node (lf 17062196783) (lf 16516057688110) (lf 17062196783) (lf 17062196783)) (node (lf 49759) (lf 11291504691208) (lf 49759) (lf 49759))) (node (node (lf 9575649051678728) (lf 218453) (lf 16795500060728) (lf 9575649051678728)) (node (lf 14914708015) (lf 7189452077160472) (lf 14914708015) (lf 14914708015)) (node (lf 14114132549) (lf 13768356040758) (lf 14114132549) (lf 14114132549)) (node (lf 119401) (lf 15964430192652) (lf 119401) (lf 119401))) (node (node (lf 9855475836790792) (lf 19344949264) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 23802501801) (lf 11978412153886) (lf 23802501801) (lf 23802501801)) (node (lf 32132404879) (lf 7473270497516620) (lf 32132404879) (lf 32132404879)) (node (lf 32409243311) (lf 16789066016788) (lf 32409243311) (lf 32409243311)))) (node (node (node (lf 69127) (lf 33350241) (lf 6907841270010916) (lf 69127)) (node (lf 30781297317) (lf 33062947) (lf 30781297317) (lf 30781297317)) (node (lf 10981929802819624) (lf 7048854711065644) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 111255) (lf 28364535850) (lf 111255) (lf 111255))) (node (node (lf 45425293) (lf 197939) (lf 13079533875242) (lf 45425293)) (node (lf 15966585310344) (lf 12526288923664) (lf 15966585310344) (lf 15966585310344)) (node (lf 8740698681) (lf 8458016579948590) (lf 8740698681) (lf 8740698681)) (node (lf 54885) (lf 11425702497288) (lf 54885) (lf 54885))) (node (node (lf 28089588361) (lf 221537) (lf 8599305972654142) (lf 28089588361)) (node (lf 23802500751) (lf 8456776676568088) (lf 23802500751) (lf 23802500751)) (node (lf 31325522569) (lf 24997560378) (lf 31325522569) (lf 31325522569)) (node (lf 61196969) (lf 6907838048785420) (lf 61196969) (lf 61196969))) (node (node (lf 14864921996424) (lf 14594741413912) (lf 14864921996424) (lf 14864921996424)) (node (lf 7933291059) (lf 14177439088670) (lf 7933291059) (lf 7933291059)) (node (lf 15187877393) (lf 15346490689544) (lf 15187877393) (lf 15187877393)) (node (lf 29663793) (lf 12251946837012) (lf 29663793) (lf 29663793)))) (node (node (node (lf 9804456457) (lf 200969) (lf 7330603494040612) (lf 9804456457)) (node (lf 24606232199) (lf 16520374444110) (lf 24606232199) (lf 24606232199)) (node (lf 25145726619) (lf 12804924929068) (lf 25145726619) (lf 25145726619)) (node (lf 23368217) (lf 14527773057072) (lf 23368217) (lf 23368217))) (node (node (lf 4865508142411944966) (lf 217403) (lf 13492657614896) (lf 4865508142411944966)) (node (lf 16103756617354) (lf 7895062595801104) (lf 16103756617354) (lf 16103756617354)) (node (lf 100933) (lf 27669332020) (lf 100933) (lf 100933)) (node (lf 124611) (lf 8385993467518984) (lf 124611) (lf 124611))) (node (node (lf 47000211) (lf 199029) (lf 47000211) (lf 47000211)) (node (lf 32123997839) (lf 7895063669542936) (lf 32123997839) (lf 32123997839)) (node (lf 61707915) (lf 14595394670656) (lf 61707915) (lf 61707915)) (node (lf 61707947) (lf 16786373244940) (lf 61707947) (lf 61707947))) (node (node (lf 42284693) (lf 14182428744744) (lf 42284693) (lf 42284693)) (node (lf 8201201189) (lf 6556135522326568) (lf 8201201189) (lf 8201201189)) (node (lf 32401366729) (lf 29972569102) (lf 32401366729) (lf 32401366729)) (node (lf 64349875) (lf 22053681188) (lf 64349875) (lf 64349875))))) (node (node (node (node (lf 71303) (lf 33353271) (lf 23932727346) (lf 71303)) (node (lf 25677346447) (lf 51150900) (lf 25677346447) (lf 25677346447)) (node (lf 8470687271) (lf 8457053701960744) (lf 8470687271) (lf 8470687271)) (node (lf 8459670569193616) (lf 58540088) (lf 8459670569193616) (lf 8459670569193616))) (node (node (lf 5921439234722948) (lf 213279) (lf 11704606938150) (lf 5921439234722948)) (node (lf 7661178377) (lf 10877037722640) (lf 7661178377) (lf 7661178377)) (node (lf 8740697631) (lf 7473266202549292) (lf 8740697631) (lf 8740697631)) (node (lf 128735) (lf 32002333756) (lf 128735) (lf 128735))) (node (node (lf 7259959083209862) (lf 221513) (lf 16379155085362) (lf 7259959083209862)) (node (lf 46488229) (lf 10878111464472) (lf 46488229) (lf 46488229)) (node (lf 20746823) (lf 32245342260) (lf 20746823) (lf 20746823)) (node (lf 27577895) (lf 11014211902476) (lf 27577895) (lf 27577895))) (node (node (lf 40185491) (lf 51182627) (lf 40185491) (lf 40185491)) (node (lf 8737020433) (lf 6133921711937566) (lf 8737020433) (lf 8737020433)) (node (lf 14919441935) (lf 7473132521691208) (lf 14919441935) (lf 14919441935)) (node (lf 17075330639) (lf 14312731080718) (lf 17075330639) (lf 17075330639)))) (node (node (node (lf 18106885) (lf 33355323) (lf 14319999819844) (lf 18106885)) (node (lf 20003) (lf 14594750326842) (lf 20003) (lf 20003)) (node (lf 16930540702870) (lf 7895340694935592) (lf 16930540702870) (lf 16930540702870)) (node (lf 45639) (lf 15971281588260) (lf 45639) (lf 45639))) (node (node (lf 53288587) (lf 208167) (lf 6909215927991334) (lf 53288587)) (node (lf 31317118629) (lf 8456088408053776) (lf 31317118629) (lf 31317118629)) (node (lf 17062194719) (lf 12530331708462) (lf 17062194719) (lf 17062194719)) (node (lf 115423) (lf 13490527963144) (lf 115423) (lf 115423))) (node (node (lf 19499129481) (lf 214359) (lf 16380765699132) (lf 19499129481)) (node (lf 14910510631) (lf 8456089481795608) (lf 14910510631) (lf 14910510631)) (node (lf 5912387943877872708) (lf 8458429970553910) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 6489131342348980264) (lf 11288800413708) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 9857679021583368) (lf 14594739316752) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 32392961705) (lf 15414394382366) (lf 32392961705) (lf 32392961705)) (node (lf 8389164252630158) (lf 8458845240207436) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16524813913262) (lf 11289873106964) (lf 16524813913262) (lf 16524813913262)))) (node (node (node (lf 37556871) (lf 197891) (lf 8596691142857764) (lf 37556871)) (node (lf 30645766788) (lf 14183106911304) (lf 30645766788) (lf 30645766788)) (node (lf 8471737899) (lf 11980307455020) (lf 8471737899) (lf 8471737899)) (node (lf 114375) (lf 14527771484202) (lf 114375) (lf 114375))) (node (node (lf 53811845) (lf 212277) (lf 15965762910250) (lf 53811845)) (node (lf 5370334616419582986) (lf 8457050480735248) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 17071673) (lf 8459665847402542) (lf 17071673) (lf 17071673)) (node (lf 58983) (lf 6204150064894984) (lf 58983) (lf 58983))) (node (node (lf 23798817417) (lf 204131) (lf 23798817417) (lf 23798817417)) (node (lf 32124526247) (lf 7190414149841944) (lf 32124526247) (lf 32124526247)) (node (lf 8177095005538440) (lf 13768892911674) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 61182633) (lf 12113434140684) (lf 61182633) (lf 61182633))) (node (node (lf 8140299) (lf 13423424854046) (lf 8140299) (lf 8140299)) (node (lf 5516420955041973266) (lf 21239463966) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 15192072781) (lf 29966233608) (lf 15192072781) (lf 15192072781)) (node (lf 63299249) (lf 19879981076) (lf 63299249) (lf 63299249)))) (node (node (node (lf 4758337232222555140) (lf 197903) (lf 13078728568868) (lf 4758337232222555140)) (node (lf 31052357287) (lf 28505341012) (lf 31052357287) (lf 31052357287)) (node (lf 17205419664538) (lf 13766999703596) (lf 17205419664538) (lf 17205419664538)) (node (lf 56994457) (lf 16385212210224) (lf 56994457) (lf 56994457))) (node (node (lf 27821153931) (lf 201023) (lf 13492657616944) (lf 27821153931)) (node (lf 6588487205) (lf 7473125005498384) (lf 6588487205) (lf 6588487205)) (node (lf 13578312261) (lf 33062964) (lf 13578312261) (lf 13578312261)) (node (lf 27576901) (lf 14311925772296) (lf 27576901) (lf 27576901))) (node (node (lf 76309) (lf 207221) (lf 76309) (lf 76309)) (node (lf 8386960926004366) (lf 8458288505067544) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 11687544482993220) (lf 14183613110336) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 120525) (lf 11291506264078) (lf 120525) (lf 120525))) (node (node (lf 21515282572) (lf 13425307579436) (lf 21515282572) (lf 21515282572)) (node (lf 15717393957) (lf 8456091629279272) (lf 15717393957) (lf 15717393957)) (node (lf 32401366673) (lf 15348102881294) (lf 32401366673) (lf 32401366673)) (node (lf 15733664309) (lf 16789606033444) (lf 15733664309) (lf 15733664309))))) (node (node (node (node (lf 99979) (lf 126647) (lf 41973816) (lf 99979)) (node (lf 7824008820894862) (lf 32263430196) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 5588619561984091174) (lf 14178781265960) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 124627) (lf 14522669618212) (lf 124627) (lf 124627))) (node (node (lf 7048439728771718) (lf 220447) (lf 6697147621204006) (lf 7048439728771718)) (node (lf 6587435529) (lf 7048438636105744) (lf 6587435529) (lf 6587435529)) (node (lf 17062723127) (lf 8458840945240108) (lf 17062723127) (lf 17062723127)) (node (lf 108187) (lf 6202088480577544) (lf 108187) (lf 108187))) (node (node (lf 10876100109) (lf 210255) (lf 25517652024) (lf 10876100109)) (node (lf 89647) (lf 7470652178059288) (lf 89647) (lf 89647)) (node (lf 52792967) (lf 13768341880886) (lf 52792967) (lf 52792967)) (node (lf 61198023) (lf 5991532539160588) (lf 61198023) (lf 61198023))) (node (node (lf 41758355) (lf 13423421184016) (lf 41758355) (lf 41758355)) (node (lf 15183667753) (lf 7259821627168798) (lf 15183667753) (lf 15183667753)) (node (lf 6020685853485730830) (lf 7895482428857416) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17074802255) (lf 8175850111400974) (lf 17074802255) (lf 17074802255)))) (node (node (node (lf 51712645) (lf 65922747) (lf 11429460593700) (lf 51712645)) (node (lf 7125357093) (lf 24997561914) (lf 7125357093) (lf 7125357093)) (node (lf 7664855577) (lf 8458840408369192) (lf 7664855577) (lf 7664855577)) (node (lf 60999) (lf 15348109172774) (lf 60999) (lf 60999))) (node (node (lf 6044260869) (lf 203051) (lf 12117460672554) (lf 6044260869)) (node (lf 23800924809) (lf 7893275889392656) (lf 23800924809) (lf 23800924809)) (node (lf 25684700831) (lf 12805209617454) (lf 25684700831) (lf 25684700831)) (node (lf 12391577405141072) (lf 6203737748031496) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 21647138441) (lf 212315) (lf 16381571008572) (lf 21647138441)) (node (lf 8468057615) (lf 7259958260816920) (lf 8468057615) (lf 8468057615)) (node (lf 5912387943877871624) (lf 15417623494710) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 63296231) (lf 8385169370662924) (lf 63296231) (lf 63296231))) (node (node (lf 21649239689) (lf 19360417296) (lf 21649239689) (lf 21649239689)) (node (lf 32392960657) (lf 12528167971870) (lf 32392960657) (lf 32392960657)) (node (lf 13040393805) (lf 16520087920716) (lf 13040393805) (lf 13040393805)) (node (lf 16455422287022) (lf 6204151675507732) (lf 16455422287022) (lf 16455422287022)))) (node (node (node (lf 43851399) (lf 201987) (lf 6697147352768548) (lf 43851399)) (node (lf 5298136284355380230) (lf 26894728264) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5660817894048293930) (lf 14041878652972) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 102039) (lf 16795916888106) (lf 102039) (lf 102039))) (node (node (lf 4165213707) (lf 214327) (lf 8175853869497386) (lf 4165213707)) (node (lf 5372024291182003210) (lf 14175560040464) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 17070641) (lf 15417615608884) (lf 17070641) (lf 17070641)) (node (lf 120549) (lf 7330049980126216) (lf 120549) (lf 120549))) (node (node (lf 6203464102779016) (lf 202089) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 25681548967) (lf 13764315349016) (lf 25681548967) (lf 25681548967)) (node (lf 104011) (lf 14181209775162) (lf 104011) (lf 104011)) (node (lf 122603) (lf 8174887770284044) (lf 122603) (lf 122603))) (node (node (lf 79507) (lf 13770109259806) (lf 79507) (lf 79507)) (node (lf 32529542323) (lf 8458289310373918) (lf 32529542323) (lf 32529542323)) (node (lf 13040390673) (lf 15352396292104) (lf 13040390673) (lf 13040390673)) (node (lf 63296209) (lf 13076581087252) (lf 63296209) (lf 63296209)))) (node (node (node (lf 20573393543) (lf 216337) (lf 16789594468388) (lf 20573393543)) (node (lf 15829952975015) (lf 5921439209238544) (lf 15829952975015) (lf 15829952975015)) (node (lf 8740173357) (lf 15416273436716) (lf 8740173357) (lf 8740173357)) (node (lf 111305) (lf 21788728) (lf 111305) (lf 111305))) (node (node (lf 27824824975) (lf 213313) (lf 16791205083184) (lf 27824824975)) (node (lf 6051088909) (lf 7473262444452880) (lf 6051088909) (lf 6051088909)) (node (lf 5840189336935760900) (lf 26876612660) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 26511909) (lf 14311925774344) (lf 26511909) (lf 26511909))) (node (node (lf 9714463336047620) (lf 199555) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 8737021485) (lf 14176646372376) (lf 8737021485) (lf 8737021485)) (node (lf 11687544482990092) (lf 27413485632) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 63294157) (lf 14315163262990) (lf 63294157) (lf 63294157))) (node (node (lf 42018956) (lf 13770112929836) (lf 42018956) (lf 42018956)) (node (lf 15719494197) (lf 7048854174194728) (lf 15719494197) (lf 15719494197)) (node (lf 32405562061) (lf 15352397864974) (lf 32405562061) (lf 32405562061)) (node (lf 13096641922902068) (lf 16377557605414) (lf 13096641922902068) (lf 13096641922902068)))))) (node (node (node (node (node (lf 5639) (lf 125669) (lf 14316510158890) (lf 5639)) (node (lf 10069198377858062) (lf 26217610284) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 15719492133) (lf 22565382184) (lf 15719492133) (lf 15719492133)) (node (lf 32401363601) (lf 29969379348) (lf 32401363601) (lf 32401363601))) (node (node (lf 20573393541) (lf 211225) (lf 16377276037156) (lf 20573393541)) (node (lf 6587436581) (lf 7891764060893200) (lf 6587436581) (lf 6587436581)) (node (lf 21723960603700) (lf 7895066353897516) (lf 21723960603700) (lf 21723960603700)) (node (lf 42571) (lf 28374507576) (lf 42571) (lf 42571))) (node (node (lf 27824823943) (lf 200005) (lf 23906512946) (lf 27824823943)) (node (lf 8199096845) (lf 8458837187143696) (lf 8199096845) (lf 8199096845)) (node (lf 28642216581) (lf 16520352668724) (lf 28642216581) (lf 28642216581)) (node (lf 117445) (lf 8175849306094600) (lf 117445) (lf 117445))) (node (node (lf 55915157) (lf 213375) (lf 55915157) (lf 55915157)) (node (lf 15179472425) (lf 16513108598808) (lf 15179472425) (lf 15179472425)) (node (lf 53843597) (lf 15421642156096) (lf 53843597) (lf 53843597)) (node (lf 117453) (lf 8174475721856014) (lf 117453) (lf 117453)))) (node (node (node (lf 5509637) (lf 33081643224) (lf 25543343164) (lf 5509637)) (node (lf 30241275545) (lf 15419383005238) (lf 30241275545) (lf 30241275545)) (node (lf 33201942195) (lf 7191378370007080) (lf 33201942195) (lf 33201942195)) (node (lf 6128138514200037396) (lf 29973573668) (lf 6128138514200037396) (lf 6128138514200037396))) (node (node (lf 11279883) (lf 207141) (lf 14315952304166) (lf 11279883)) (node (lf 7663276553) (lf 8455813530144784) (lf 7663276553) (lf 7663276553)) (node (lf 8471211551) (lf 23370688558) (lf 8471211551) (lf 8471211551)) (node (lf 25475669) (lf 7328125834763272) (lf 25475669) (lf 25475669))) (node (node (lf 10876099081) (lf 211285) (lf 13494536666168) (lf 10876099081)) (node (lf 6589009423) (lf 6556133374842904) (lf 6589009423) (lf 6589009423)) (node (lf 102985) (lf 24460689462) (lf 102985) (lf 102985)) (node (lf 64868007) (lf 12116139466764) (lf 64868007) (lf 64868007))) (node (node (lf 78361) (lf 12801167619088) (lf 78361) (lf 78361)) (node (lf 5480321169996402704) (lf 11978409008158) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 28105870991) (lf 8459669337063496) (lf 28105870991) (lf 28105870991)) (node (lf 32409245391) (lf 21513662484) (lf 32409245391) (lf 32409245391)))) (node (node (node (lf 51718789) (lf 33353327) (lf 11704337454116) (lf 51718789)) (node (lf 5263726380768838660) (lf 28505319488) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 7664325145) (lf 11980288056364) (lf 7664325145) (lf 7664325145)) (node (lf 114393) (lf 15348110221354) (lf 114393) (lf 114393))) (node (node (lf 45423243) (lf 198961) (lf 8385998030921770) (lf 45423243)) (node (lf 15966585310372) (lf 15412515334160) (lf 15966585310372) (lf 15966585310372)) (node (lf 25684438174) (lf 15416541872174) (lf 25684438174) (lf 25684438174)) (node (lf 30257291424) (lf 8174062599686152) (lf 30257291424) (lf 30257291424))) (node (node (lf 28097979023) (lf 217441) (lf 7331843934292030) (lf 28097979023)) (node (lf 5444222897855681550) (lf 16513104898072) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 31327621829) (lf 14593515618362) (lf 31327621829) (lf 31327621829)) (node (lf 31333388969) (lf 11701116228620) (lf 31333388969) (lf 31333388969))) (node (node (lf 7610840062175368) (lf 26212335640) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 16516476653712) (lf 12803062133790) (lf 16516476653712) (lf 16516476653712)) (node (lf 10892382737) (lf 15421650026580) (lf 10892382737) (lf 10892382737)) (node (lf 29679153) (lf 6697145205284884) (lf 29679153) (lf 29679153)))) (node (node (node (lf 70153) (lf 207763) (lf 8597103459721252) (lf 70153)) (node (lf 24607806119) (lf 27431599180) (lf 24607806119) (lf 24607806119)) (node (lf 33738815155) (lf 12530047020076) (lf 33738815155) (lf 33738815155)) (node (lf 23374361) (lf 15349990849584) (lf 23374361) (lf 23374361))) (node (node (lf 10611334667) (lf 205113) (lf 8175030041076784) (lf 10611334667)) (node (lf 31590276779) (lf 7191375148781584) (lf 31590276779) (lf 31590276779)) (node (lf 101059) (lf 24997557300) (lf 101059) (lf 101059)) (node (lf 118467) (lf 6908249828777992) (lf 118467) (lf 118467))) (node (node (lf 7330465535301768) (lf 209263) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 32123999887) (lf 16513104904216) (lf 32123999887) (lf 32123999887)) (node (lf 53843595) (lf 16517672001594) (lf 53843595) (lf 53843595)) (node (lf 62772939) (lf 14312462645260) (lf 62772939) (lf 62772939))) (node (node (lf 49102491) (lf 16518888349726) (lf 49102491) (lf 49102491)) (node (lf 7664330277) (lf 15414402269214) (lf 7664330277) (lf 7664330277)) (node (lf 32401366733) (lf 15348102357004) (lf 32401366733) (lf 32401366733)) (node (lf 31255155) (lf 12116681580580) (lf 31255155) (lf 31255155))))) (node (node (node (node (lf 71301) (lf 126583) (lf 13080364874800) (lf 71301)) (node (lf 25677872795) (lf 26218134574) (lf 25677872795) (lf 25677872795)) (node (lf 93751) (lf 22581635112) (lf 93751) (lf 93751)) (node (lf 8458639374389392) (lf 28364587050) (lf 8458639374389392) (lf 8458639374389392))) (node (node (lf 27017945737) (lf 218393) (lf 8177090014781476) (lf 27017945737)) (node (lf 7663276583) (lf 10877021469712) (lf 7663276583) (lf 7663276583)) (node (lf 97855) (lf 7895341231806508) (lf 97855) (lf 97855)) (node (lf 63003) (lf 28374507580) (lf 63003) (lf 63003))) (node (node (lf 7259957204161670) (lf 213321) (lf 16791473516594) (lf 7259957204161670)) (node (lf 45438629) (lf 16512034856976) (lf 45438629) (lf 45438629)) (node (lf 8036632260609156) (lf 28487231540) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 60132005) (lf 8177086256685064) (lf 60132005) (lf 60132005))) (node (node (lf 8139287) (lf 221567) (lf 8139287) (lf 8139287)) (node (lf 8737020457) (lf 7189178004557854) (lf 8737020457) (lf 8737020457)) (node (lf 53840525) (lf 30097850432) (lf 53840525) (lf 53840525)) (node (lf 122479) (lf 19074674702) (lf 122479) (lf 122479)))) (node (node (node (lf 18094597) (lf 64606424) (lf 31985818684) (lf 18094597)) (node (lf 59064977) (lf 13770116599866) (lf 59064977) (lf 59064977)) (node (lf 16930540709030) (lf 8458015774642216) (lf 16930540709030) (lf 16930540709030)) (node (lf 14872050501780) (lf 15349987703844) (lf 14872050501780) (lf 14872050501780))) (node (node (lf 53287563) (lf 202023) (lf 14315952306214) (lf 53287563)) (node (lf 5335924988247820296) (lf 11839094151184) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 17062196767) (lf 23386941486) (lf 17062196767) (lf 17062196767)) (node (lf 48719) (lf 11703821554696) (lf 48719) (lf 48719))) (node (node (lf 9575653213215756) (lf 221525) (lf 13494536666172) (lf 9575653213215756)) (node (lf 14911036943) (lf 7259820821862424) (lf 14911036943) (lf 14911036943)) (node (lf 10890807817) (lf 7473130105772086) (lf 10890807817) (lf 10890807817)) (node (lf 15194165801) (lf 5992632050796556) (lf 15194165801) (lf 15194165801))) (node (node (lf 9857674860046344) (lf 26210238480) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 23802501777) (lf 11978428406814) (lf 23802501777) (lf 23802501777)) (node (lf 8389164252632262) (lf 7895482965728332) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32409231023) (lf 5992633124538388) (lf 32409231023) (lf 32409231023)))) (node (node (node (lf 3936775) (lf 33350209) (lf 7330053738222628) (lf 3936775)) (node (lf 23129574020) (lf 33064512) (lf 23129574020) (lf 23129574020)) (node (lf 10981929802289176) (lf 7471067179277356) (lf 10981929802289176) (lf 10981929802289176)) (node (lf 108231) (lf 29975148586) (lf 108231) (lf 108231))) (node (node (lf 53813901) (lf 199987) (lf 13079533877290) (lf 53813901)) (node (lf 15966585309320) (lf 8456775602826256) (lf 15966585309320) (lf 15966585309320)) (node (lf 8740698673) (lf 14042160207918) (lf 8740698673) (lf 8740698673)) (node (lf 58981) (lf 6696456399899656) (lf 58981) (lf 58981))) (node (node (lf 23798817421) (lf 197987) (lf 23798817421) (lf 23798817421)) (node (lf 32124526251) (lf 12527378918424) (lf 32124526251) (lf 32124526251)) (node (lf 31327621769) (lf 7261749530628154) (lf 31327621769) (lf 31327621769)) (node (lf 31332864681) (lf 7330050516997132) (lf 31332864681) (lf 31332864681))) (node (node (lf 14864921995400) (lf 15419375140888) (lf 14864921995400) (lf 14864921995400)) (node (lf 5514450355327091730) (lf 14589757521950) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 13040392777) (lf 14522662278152) (lf 13040392777) (lf 13040392777)) (node (lf 12955629020815408) (lf 6697282644239380) (lf 12955629020815408) (lf 12955629020815408)))) (node (node (node (lf 9808650761) (lf 206089) (lf 8386134664569892) (lf 9808650761)) (node (lf 31052354215) (lf 27700034638) (lf 31052354215) (lf 31052354215)) (node (lf 33737762475) (lf 7894104281216044) (lf 33737762475) (lf 33737762475)) (node (lf 59093717) (lf 15352406777904) (lf 59093717) (lf 59093717))) (node (node (lf 4866635143709463558) (lf 198973) (lf 14317294481456) (lf 4866635143709463558)) (node (lf 16105367230090) (lf 8458012553416720) (lf 16105367230090) (lf 16105367230090)) (node (lf 11428729413) (lf 28476211252) (lf 11428729413) (lf 11428729413)) (node (lf 16661580728514) (lf 7330599735944200) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 47001235) (lf 200053) (lf 47001235) (lf 47001235)) (node (lf 32128196239) (lf 8458013627158552) (lf 32128196239) (lf 32128196239)) (node (lf 8247326714725514) (lf 15420031537216) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 123627) (lf 8175849842965516) (lf 123627) (lf 123627))) (node (node (lf 42284685) (lf 15419379335208) (lf 42284685) (lf 42284685)) (node (lf 8201201173) (lf 11842315376680) (lf 8201201173) (lf 8201201173)) (node (lf 28105872017) (lf 15346760698894) (lf 28105872017) (lf 28105872017)) (node (lf 65922739) (lf 13078754262052) (lf 65922739) (lf 65922739))))) (node (node (node (node (lf 75399) (lf 13167629817138230) (lf 23932729394) (lf 75399)) (node (lf 7821947101064334) (lf 26894700596) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 15988453943) (lf 12804404311080) (lf 15988453943) (lf 15988453943)) (node (lf 43603) (lf 55394364) (lf 43603) (lf 43603))) (node (node (lf 7047339141565572) (lf 215327) (lf 6696735304340518) (lf 7047339141565572)) (node (lf 14107824679) (lf 6133644954980368) (lf 14107824679) (lf 14107824679)) (node (lf 17062723131) (lf 8458428628376620) (lf 17062723131) (lf 17062723131)) (node (lf 114331) (lf 16385215880254) (lf 114331) (lf 114331))) (node (node (lf 74257) (lf 211277) (lf 16791473518642) (lf 74257)) (node (lf 46488205) (lf 6063277284020248) (lf 46488205) (lf 46488205)) (node (lf 20745735) (lf 12806267106358) (lf 20745735) (lf 20745735)) (node (lf 29150759) (lf 6202226456402956) (lf 29150759) (lf 29150759))) (node (node (lf 41759383) (lf 10464705392656) (lf 41759383) (lf 41759383)) (node (lf 15183667757) (lf 11840973199390) (lf 15183667757) (lf 15183667757)) (node (lf 6020685853485732934) (lf 7895344989902920) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17075330607) (lf 15962004813838) (lf 17075330607) (lf 17075330607)))) (node (node (node (lf 37032581) (lf 128755) (lf 16795511613520) (lf 37032581)) (node (lf 22051) (lf 15419384053818) (lf 22051) (lf 22051)) (node (lf 8668436843023510) (lf 14041354901544) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 61017) (lf 15972892200996) (lf 61017) (lf 61017))) (node (node (lf 44906123) (lf 220457) (lf 8175853332626470) (lf 44906123)) (node (lf 23800925833) (lf 11839110404112) (lf 23800925833) (lf 23800925833)) (node (lf 17062190623) (lf 12805193364526) (lf 17062190623) (lf 17062190623)) (node (lf 114383) (lf 14315161690120) (lf 114383) (lf 114383))) (node (node (lf 21647138445) (lf 218455) (lf 16793084132412) (lf 21647138445)) (node (lf 8468059663) (lf 11840184145944) (lf 8468059663) (lf 8468059663)) (node (lf 5911824443228325896) (lf 14180672904246) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 12673603213496360) (lf 6696319497816076) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 9857679021582344) (lf 15412515341840) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 32392961681) (lf 16513910204446) (lf 32392961681) (lf 32392961681)) (node (lf 8389164117101710) (lf 14595942557772) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8460704723606702) (lf 11289874155540) (lf 8460704723606702) (lf 8460704723606702)))) (node (node (node (lf 39654023) (lf 199555) (lf 6274934884556836) (lf 39654023)) (node (lf 30646815364) (lf 14595423774792) (lf 30646815364) (lf 30646815364)) (node (lf 8202774059) (lf 12530044397612) (lf 8202774059) (lf 8202774059)) (node (lf 126687) (lf 15352405205034) (lf 126687) (lf 126687))) (node (node (lf 53828237) (lf 219445) (lf 16378081343530) (lf 53828237)) (node (lf 5372024291182269986) (lf 12801183085584) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 17071665) (lf 15416549752878) (lf 17071665) (lf 17071665)) (node (lf 58987) (lf 11700580406280) (lf 58987) (lf 58987))) (node (node (lf 28093784713) (lf 207203) (lf 28093784713) (lf 28093784713)) (node (lf 25682075279) (lf 7471889128649752) (lf 25682075279) (lf 25682075279)) (node (lf 8177644761352328) (lf 14043770820666) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8460291869348008) (lf 6697144131543052) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 15482395) (lf 26213902366) (lf 15482395) (lf 15482395)) (node (lf 25146779283) (lf 8458014432464926) (lf 25146779283) (lf 25146779283)) (node (lf 13040392721) (lf 28355622920) (lf 13040392721) (lf 13040392721)) (node (lf 32409244369) (lf 13076581085204) (lf 32409244369) (lf 32409244369)))) (node (node (node (lf 4758337233296296964) (lf 206095) (lf 14315683868708) (lf 4758337233296296964)) (node (lf 31050256007) (lf 16522790363232) (lf 31050256007) (lf 31050256007)) (node (lf 17205419660442) (lf 14041878659116) (lf 17205419660442) (lf 17205419660442)) (node (lf 59093705) (lf 29977243698) (lf 59093705) (lf 59093705))) (node (node (lf 21378702983) (lf 203071) (lf 14317294483504) (lf 21378702983)) (node (lf 8200149547) (lf 7895337473710096) (lf 8200149547) (lf 8200149547)) (node (lf 11428727301) (lf 14183076237364) (lf 11428727301) (lf 11428727301)) (node (lf 27576869) (lf 15961199505416) (lf 27576869) (lf 27576869))) (node (node (lf 11415071251) (lf 203659) (lf 11415071251) (lf 11415071251)) (node (lf 8386960926002318) (lf 14039207417880) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 5984022775292528652) (lf 14595931543616) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 120493) (lf 11428945218574) (lf 120493) (lf 120493))) (node (node (lf 42022036) (lf 23102248995) (lf 42022036) (lf 42022036)) (node (lf 15717393941) (lf 11842331629608) (lf 15717393941) (lf 15717393941)) (node (lf 30253882057) (lf 28357195790) (lf 30253882057) (lf 30253882057)) (node (lf 15729994293) (lf 11704633152550) (lf 15729994293) (lf 15729994293))))) (node (node (node (node (lf 99987) (lf 64874167) (lf 25543343160) (lf 99987)) (node (lf 7824008685366414) (lf 51182644) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5588619561984091158) (lf 14591099699240) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108179) (lf 15347303339044) (lf 108179) (lf 108179))) (node (node (lf 7048439728771716) (lf 198949) (lf 7330466323521574) (lf 7048439728771716)) (node (lf 14105727525) (lf 7189176125509648) (lf 14105727525) (lf 14105727525)) (node (lf 8740691487) (lf 14591647590444) (lf 8740691487) (lf 8740691487)) (node (lf 128715) (lf 9638996088840) (lf 128715) (lf 128715))) (node (node (lf 6581132809) (lf 213327) (lf 27938289720) (lf 6581132809)) (node (lf 6589011495) (lf 8455814603886616) (lf 6589011495) (lf 6589011495)) (node (lf 60661447) (lf 14043220836406) (lf 60661447) (lf 60661447)) (node (lf 61197991) (lf 6202638773266444) (lf 61197991) (lf 61197991))) (node (node (lf 48049811) (lf 13423689620496) (lf 48049811) (lf 48049811)) (node (lf 15179469329) (lf 7470927861274654) (lf 15179469329) (lf 15179469329)) (node (lf 6020685853350202382) (lf 8458432386473032) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17074789935) (lf 8386956345506830) (lf 17074789935) (lf 17074789935)))) (node (node (node (lf 39131781) (lf 65918651) (lf 6696460157996068) (lf 39131781)) (node (lf 13569905189) (lf 26221280314) (lf 13569905189) (lf 13569905189)) (node (lf 8739122713) (lf 14591110719528) (lf 8739122713) (lf 8739122713)) (node (lf 36375) (lf 29974097958) (lf 36375) (lf 36375))) (node (node (lf 10346570253) (lf 204075) (lf 6697148158074922) (lf 10346570253)) (node (lf 31319216805) (lf 8456225847008272) (lf 31319216805) (lf 31319216805)) (node (lf 25684696735) (lf 13767268139054) (lf 25684696735) (lf 25684696735)) (node (lf 30255981217) (lf 11288262494216) (lf 30255981217) (lf 30255981217))) (node (node (lf 23794622089) (lf 207763) (lf 15970863194172) (lf 23794622089)) (node (lf 14914706983) (lf 11977623100440) (lf 14914706983) (lf 14914706983)) (node (lf 31325523653) (lf 16517135130678) (lf 31325523653) (lf 31325523653)) (node (lf 32407670473) (lf 8596275604768780) (lf 32407670473) (lf 32407670473))) (node (node (lf 21649238665) (lf 26210270224) (lf 21649238665) (lf 21649238665)) (node (lf 32392958609) (lf 8456777481874462) (lf 32392958609) (lf 32392958609)) (node (lf 15187877453) (lf 14596210993230) (lf 15187877453) (lf 15187877453)) (node (lf 123505) (lf 6696732888421396) (lf 123505) (lf 123505)))) (node (node (node (lf 52240007) (lf 203659) (lf 6908253586874404) (lf 52240007)) (node (lf 5299825684777029154) (lf 14183643782220) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5660817894048293914) (lf 14179318130732) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126615) (lf 29976719408) (lf 126615) (lf 126615))) (node (node (lf 4165213703) (lf 219447) (lf 12255703884848) (lf 4165213703)) (node (lf 25144679083) (lf 14587878473744) (lf 25144679083) (lf 25144679083)) (node (lf 17068593) (lf 16517131430964) (lf 17068593) (lf 17068593)) (node (lf 124645) (lf 8385581150655496) (lf 124645) (lf 124645))) (node (node (lf 7329364009621640) (lf 207209) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 23533014671) (lf 14039194304536) (lf 23533014671) (lf 23533014671)) (node (lf 20748875) (lf 8458842824288314) (lf 20748875) (lf 20748875)) (node (lf 128747) (lf 8597100238495756) (lf 128747) (lf 128747))) (node (node (lf 79499) (lf 14044987168798) (lf 79499) (lf 79499)) (node (lf 32528492178) (lf 14040012724254) (lf 32528492178) (lf 32528492178)) (node (lf 15187874321) (lf 14521858017292) (lf 15187874321) (lf 15187874321)) (node (lf 63296177) (lf 14313536387092) (lf 63296177) (lf 63296177)))) (node (node (node (lf 22720877191) (lf 220433) (lf 13078728570916) (lf 22720877191)) (node (lf 15828877659782) (lf 6062176698642448) (lf 15828877659782) (lf 15828877659782)) (node (lf 8202775085) (lf 16515789258796) (lf 8202775085) (lf 8202775085)) (node (lf 56988313) (lf 55343160) (lf 56988313) (lf 56988313))) (node (node (lf 27829019279) (lf 215361) (lf 7331429738380336) (lf 27829019279)) (node (lf 8199099917) (lf 7895474912664592) (lf 8199099917) (lf 8199099917)) (node (lf 28642218693) (lf 15420568410164) (lf 28642218693) (lf 28642218693)) (node (lf 119525) (lf 15961199507464) (lf 119525) (lf 119525))) (node (node (lf 9716666117399556) (lf 201607) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 6589012497) (lf 8458838260885528) (lf 6589012497) (lf 6589012497)) (node (lf 54893259) (lf 14596199980096) (lf 54893259) (lf 54893259)) (node (lf 63294125) (lf 16376747580430) (lf 63294125) (lf 63294125))) (node (node (lf 81439) (lf 14044990838828) (lf 81439) (lf 81439)) (node (lf 7664323093) (lf 7893279110618152) (lf 7664323093) (lf 7664323093)) (node (lf 30253882001) (lf 16383592684558) (lf 30253882001) (lf 30253882001)) (node (lf 25579375077428) (lf 12117486886954) (lf 25579375077428) (lf 25579375077428)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd87fa7559e260b6a3963f685c217188c623788da13c63eb77a8472777846e76ea3ea755808a12b8e1a8fe643b11b9dba90dce1218784a190cc5e68e4642f0248e1e12a642b42f915d909c01e8ea64231f487d6755a41a78949132449dde907ddea1f29df9906c08a905ce1a12b63db2d68d49244e3da755808a8ea9dea8f69d56244a2a23f6a3fb8fe9e25244c61e76e85e6243a3f68f7917242b91de2449df9904cebe903cec23524913243891277463df243a3de774640b464874a3df8f86788a4073ae8f698fdddba8fd9dd1900e3da75582da8e59e268ffddea8fec7fa77e63f78d186422119e098fcd1564be918d13ce2a20b6808a6ed9bba13ca3ef2758d4913ccdde01084f23778042410834a21a63eb8fb8e1a8fa63ef12b801e008a3ee1f08dd217763ef12b80820ba88da0fd63eb789880677a63e73868fda12b80221ef491326e89118f7e3de8f8c63275163db8f69de98f7c14a17c85a98ecceba788490f77aa3b2755890e8f6c7f677e63d3456a3bb4bf9175243c90e8dfc5623fd51ef1a485d53fdc62a8e4490f2439df919ec66219e9db9243cff6782890e7898e1a18a91ee22888a68df9ddd47bc62a7688ff6782a3ba76e867a77a899a20a846a8f4a3ca1a7869a7889d4e38b80a6132915e42f91ee8f5d09225c63d318a890e7898e1a00784ad431d0c646963cb3b185d98dec3c223a467b18e867e19ea3798eec62a77a8ff6782899a768890e7898e1a11a866222a92128edc14a17f92db24185aa8ef91dd3fdddfa3fd862a6ed9bba4b69dba3b1869617585da23488d68d652db2439e26386862a17f9213751910702084ad3fde36618a98b1243dda28ec9d5618a91062439e1e15f8e068e284a678580460208c467518fbe8ee49fb1aba3b5243ddea379a3b2755852e38a92da39b8a4e8f28ffe4b990c648492e242f91e23998ff67778fe624389f98f3c9ce0248e1e28649fb18a8f7e3848f1a3ae8f82788490f8ec9d562b8890e78589ca01989f9243c62a2438fde42163cb3108c4678592df27380923878a1d4b6c62a379a3b275592b642d92de4b68ffd243ddfa2078b1e751a366243891a22885fe1f19dba00da3c73b185dd441e3b2755862a44192db31192d9441dda218a91064b6de16442c09238784ad441d10a15f9e1e38a8de6142846a8ec9d5601992da3df8e664ac92b642b90b645591062ad80120bf52db442857e7878e2a18a850a11a92da42b915612f8ab618e80a6753a3b78ed9d6d4b6cde64b68ffd442e3b2755862a77aa38a7858df2311a3c6787a3ca3ff50cf43391098f2c52e38a846a4b692de42b90b645592b612f8e6618e8f7e1e163c718aa3c338184a18efd2fa45c63bb77e8df2272a3663ff92e24b990be43191e2484891a27e85fe2b89dba3b18f193fdc46a8ec9d5618a9dea0b48fd220987a646690ae4b6a3ba8e29e1637c8c463fd63bb18a9dea209846a3f4a3b275582d21e9919e42d915a46690ae4ac850a15f9e1e3798e2a2ad8e6612f80a675b8f7e18e9d4e8edc2861e263b318aa3af022a3ab38484ad8e9d15a4bf919d8e8c29e75b639f32688698e6e3120fd50e749f90e58e5cfda1f0639338484a18e3c696174638b0248e1e12963873b681721776383386a37f3f687c200884ad4a9d0be4a98db18dedd4e78881663b485d9361ccde361637711b80a619984c18dcd0f28dbd30a44942270f0907623b4223088802a089635f7629dfa2029d55784e296268a27d574d5d28d79e122e88b7658055d38db9e125778b7e574636f8db9b322e09b3d8dbcbb22e69b258dae36a89489a288f636b26a89b6898636777e89b677a63630ee83c21f0635f2ef8ba62e39b61784d5e657c8b8a5735ddb0288e2a1305dbf76f9e1277286727765e1319286427845dbf76a9dbe1969db18d6c17235263573238c8a058816a3526353059a34f3b185e18d2cc7e0d952274b592258d1dda2774863e76e41ef07ba32d8d0cd6a30c8cde330633f149850e763633b35aa33733c8d898cccd6a2f28ac62d8632f0ed842d2a5cd6e8bb4a7f2a58a7e330632b7359cd2330632723187c637485e18c8c8f28c7d07e41e8ddd8c6e2d210f83ca0104ab738a84c52aacab63248aa93b3c9ce3158e162884ecb3b38eca35263172b48d4a3b28b6d8c4c3ba0ef80418c3ccfe0e6630b4a18e774c0925139cce763658e718c1cabe2bb63032b58b6d8bfccee35a8bd636062fb35b8a322b18bc62d862f741da2f316f88ed8bbca322da62eb35a8bee36062e77649dc214b9dd53ddced21784f733dd8dc63dc62e30daa2df449930a44362db34083998b5d1364a593190e7c5d217683c23b58eda352438b0e78c9a0e248e705b85dd238c8e635188e18b4c33a0f1843d8b3c6da14162cb3718db6067819a3c662c73ba8f0e37762c33bb8f1237762bf0f384318aec872248879a20f62b724da2ad8acc3b610c62af0c98409055c1560578d498aac08a12b62a711b867222a85ad8a8c2da1ef629f1198489) (ReplayFast.packedGroup 6 0xd850637287c5755c63a755850600b80ba1f19d4e37486468d75d5718e8dc639285e2788864a76e4a23382849a762804601a80620169e167559d462738c5628863ff1198df620384858fdd1464bb91e224163e311985ea16a635f1789db942bc14a1269d8a782846642b85aa22a9df942fddd214d9de942dc02e1ed50af44f849a762805a119917a42f91a242b9da242da3de12050b745e90be46890ae768917642d915a44f849a762805a782849a76284668ff9e268f8a29e36584be20788327778fda8a8a35d8f8c49a762a3df1449de942bd13e1269d8a0169e0a42b9e1e38fa3de7778a7e8fda29e8f8a41e1428fda3c18dfe3ab904a2a989d28b063e338f849a762a3e2907de262009de9902cfa23ab63f71269d8a37d8dfa7899e168f8cfda273a2c129fce3e1269d8a1199bb66ee84921208de237d8dfa1429e267858fda2738dde3b98eae4118a7e21480c214063df44f849a762805a11988b2907849236792131e891df2089de9466c7da77e50af44f849a762805a37ba29e1519de93b3c0c614049133948cc1243c08e3b348db3f6a2a1126c90e774891214292129179dba11ba46e15a9dea787a4921269dfa26c88da78288aa8f7917245d90ae42d918e1d287463e19e223928632751823675386da90248db924a3e22439dd2244a46e77a9dfa26c849a15a9e1e9179dba484850a052a48a126a49291ba45e76e846e484a4828f785b277788a23ad88461ed87ba788802e37286d6141449b9179dba243a48e8fd9dde236a4a6243a45e923a3f67779dba207846e484849a91d8dae1e8919a42b91de77e6477929a45e9249dba11b9212126863277e9d46052a47616d64a72439dd226f9de9414d0523259061922d17242b918e92264939249df9926d1964aed2ee4ae648f91ba45e76e890e9239dd1925c3d60f48041924c90e7749dea26c921212698b1923c64a1919e22753a2cf39280ba8b3648b3e5874991bc9121429dea768a46e782882a126890e77489a69179dba11ba34692284be923915591bc912243859a381a45e8d19212126a492925988e12b86de020a46d925de222439dd2917a34677a891292592121429dba768a48a3ada4a242b918e92664a311b915645c84c2927c00e16c649724389be77464939229dea917890e8d19da276e846e48489121429dd29249e223ada496130800e16c917242b918e928a45e7888912243a346484850a774a49b3e38749925e45e76e9e223ad846e484915a42d917692664932439dea1269dd29259d4e18c9dfa75182c226c823656050e34bf90e1922c90e77aa45e8d19dd2369a48a927917242b918e924a4a326c9df9927e45e76e846e484a49b92685b1924ddea768a49220a9e0a244a48a38b9e22917890e8d19212142849a77487469279d4e08da3e1927c6de6536493922a45e76ea492926c14a8f864932449da238b9e223699dea917890e8d19dba11b9212142849a77485b245c917642b90b6471915a12e80a6753a4969249e09925e45e243a3461269dd21b789be65364932698899922dda238b9e2236989122439dea917a34676e846e484850a1269dd29228082751a46e623814a1b785b27829172269882a923d0ae4718899922c912243859a38184ad921de221b79d4d920e45e76e846e236a3dd91fd07623c647b3ad9e2191dd17291cd0ae477d1de241646b3748f6942ad0aa00564631968749917c61e77a8912142890e774a46a917856a3819da212b808291b86c678289a68ed915642b8ec6477a462484849a228890a77e646f7519212126890e7749d4e0b08236556645f91a861e4848912126890e7749e1e16686c27888f86917646b187a3ca919c61e909645318ea3b60299e0a91484c142cd0b2005646300785dd917cfca631645b1099d6d915c46a18e84be13088320299e0a1b19d4d484ce12179890e7749dfa1829211914ce2e1b29e218edc63a11a882a12f84ba38b80a678886ce75352eb2738a232c78a21448cb06352491390c891277a50d34be9199433c36a3fed0d244842ff3fe82fe43392e93ffce1212a4da31b59e09244ddfa8ed9e262439dd226ca4467518ffe3668da237c9e168e2861e76e891205285b245c90ae4779dfa12689193ffce123ff84a94b8c9ce2884fff2439dd277e89b28ed9e2612680920229e167558c4624691e242f92e23ff644f38c8ead912d2ca4b96447020863212763b78ed861e8fa644302e84fd90fd2fe464643b7889d4e0598f75908ce3e78763eb38684a18edce1a1289dba3869dfa8ed88a222b9dde8e5802212a491376e890e774a346191891202e9d4d8edc6327519dfa76e846e386849a2439dd212a801a24489ba8ed491376e890e774863a8d1864a13f8e4a788449b1268912228a3ea77aa422777a3827898806755808a0b684ae36f87c18faddea8fa9dde12689122289dfa1fd87fa7559e268fec2da8e563eb126861e2449dba236c8ae77e44f34be9155126c46e11c9dba777a43a77aa3ea1269dfa)) (q (ReplayFast.packedGroup 6 0x77c67a077a3fe77e41df001804619e88de76e81de77e48df056a38d077d1ca19ea40229f913e4be917201181de233c6b291e88cd077d1ca19ea40229f913e4be804623782723db9e223ada4a2768884602e81dd3dbc2720018faa1e248df472867a9008a7e44f92fa45c8046001849a76284666ee9d4e053a48e768884693b85b67888e4a3ea85063db802e03187c62d88dbe2c38f19233c49a762846618e86ae16c814e75348cb39290b519ec0462319dba1269d8a77e85f62289dea1fc91ca29f913e4be917292d88ca23380061199bb66eea4b219e85aa050814e2379d4d472c04677a849a76285121519da243a9e1d19edbba6ed804623388ca92c88c676e800618e867a00a815275386761999e227688e4a211850519ec63a2379d4e19da3b219e48df09ca4d206c467b19d9e223eaa4e23c6466f05685d9011c66e19ea4c2751849a7629bb66ee83c277e85f676e88de92ca3a219ea4c2751800677a849a76284660569dfa06c87f201180867858ec637e85da1a4a4e67689156144a4dd471c63a1a4a4da76e489b77a849a9459d89214ca7e77e467b782800677a849a7629dfa1fc899a62c466f782800677a849a6eea40219b850a19e859677e899a8ff8a7e44f92fa45598da4fd88aa76ea4e647b85d2625a41e00a801e0598956214a31a5cb467b142a4020019dea1269d8a15c9da220a867a47189aa226466f4729e0a0019dea1269d8a11997da14485468a99da27879dba2619d4e19b814e77e899a8ff88aa59385aa624888245d86aa4bf9e2247aa3d55f6de0a001a3e276e9dfa8ff88aa5f663e3920a40200197d58a9c00677a849a76285121519da27878e3e8a952db02e8505472ddfa8ff9dea782899a900800663688aa76ea3e21428a7e44f91424be92fe45591ca4b663e377a899a001a3fe63688aa76e849a76297de8f885121759da2371a2a58ffc49a9299d898f8c99a1269d8a5f798da14488aa768869276e51c711991c647392fa4b2915645284be12e8d96000848d8a9c692174802a13f52db0d3a402782800677a9bba93985d2175802a007803600e81663748ed21f19d4e788881e0cd8686225a31a624892a5ca50eb2118e3e15c86a213e50af3ada4a1246de2275385b73ad867605385b1077c5b614140070019da2077898678780ba1a9891a1859dba1799dea1269d8a77e87f242b877216d85062078846782899a94245b702e90ae2469dea1269d8a1fc8a7e44f92fa45c8dca1378e4a7888eb68a99e0a16d803691645b71269d8a11987c622885b6050a45942bc91a77a849a76287f229f913e4be917213f84f639288468f849871a98e3e15ca441246ddea1269d8a142854690884fd077c006768861676e9d4e077866e19d9e0a7888e4a93d850a77e85e677a849a76287f229f91464bb91e226d8919077c61676e814e0019da293c85e677a849a762846677e87f24b690ae1a8884629f913e4be917243a85b216a8eb62289e223ea8e4a3db85062c9809a07783fe2614a7f1269d8a1198a7d42bc5e61269d8a1199e0a22a85aa45c92fa42ba5014b6ddea1269d8a77e87f20019da21859dba179846614285467878e3e93d9e0a26688aa4b640071859dba1799dea1269d8a144a3fe0019d4e945a48f0298666119a48e1308d963698486933a4fd923c466455915a4be92fe44f91761218d9a93f63ff1269d8a14485e61199e0a20a9dfa1fca48e4be913e29fe3fe1208a22789400777a849a7628512944861676e800678886ae93c85e677a849a7629dfa8d987f29429e1e3eca50d001ddea1269d8a14485e61198eb619a8e2e92884be4be915a44f92fe45d85b20018a7e945c7f277e651320786ae75b842626551e74b291e5943ce323da650b1198dee121a50722691424bf91c993ce4f2940c62e75164ff053866616c64a319a8e2e92864fb8d9890993dc6a221184f993bceb21269d8a11985b616c88aa18ea4ee78264f33ac861676e85e677a849a7628466016814a3ae9dfa78887f229f913e4be917216d85b28a988a218e866a7829da293bc8469074a7f1799dea1269d8a11984921208dee1449e1e29f9da193ad03a33e8eaa416632721187c68c98dca00a8505939c49a76286921a59da278285128ed64bf059a4bd938ce0a42164df4be913e123648f455917292364db1269d8a17d84668a985aa788814e1ad9d4d935cda613264d3006a45b9168215933e3be44f64cb3f687bd931cfde1ef521749f9215930c49a762860e77e64bf1a685d992ec4f244f64b71269d8a119863a1aca47a16b64b32c38d4992bca362ac64ab1469da12c2cb0a352648377e849a762860e9209d45929c60e17d9d4676ea4830568ec6920649302984c9923c66222a85ae16a8da600384c9922ce36377648318485dd91dca3a010646f2728c4627d645f00b87bd42dd0b6141641f3718dd2141802e1f14da30538da18f8de22782a2a73ada2a5368c49a762860211985b28f88eb622a8da27885d5718e9d568d7c02a) (ReplayFast.packedGroup 6 0x77781de7898fd21269d8a1fa8046782863a119847e76e800e76886a62329d4e05385ba45e92ee4689211003c47e76e800677781de7898fd21269d8a1fa8046782863a11988321e891a64b2916245f85ae75386b67888eb638b800d16bc14e029a4d616e447f0019dde0779e263f4849a76287ea0119e0a18e84661a686921a79d4e7689e2220c80a638b87a28e984c9077c046782863a0019dde1269d8a11986d60778de23658dfa37b9e167878fbe11f869a1a486163b19d4e7688f1a20c80a62c784ca7519dfa455860e22987da268a47111fc6d60778046782863a0019dde1269d8a76e88b216b9d4e1a99da2246883245e92ee11f491b0119e0a0019dde22c863a246447f3678d96119915e46884be11f87a116bc04678280067779dba22c8972788849a76286d618e846605385ba45e91764bb92fe77a915e47a909216b49731b581de3658046782863a0019dde1269d8a119869e1aa86b676e9da275388b220c80a605384ca8f485b91b5c046782863a0019dde1269d8a1198da62329da220c86d6788869e1ad9dba75388b202984ca45692fe45d891b9369df91b5c006777804678286d62299df91b5c63a1269d8a11988ca7688da60019dde0119e0a20c8eb676e869a75380a6132915a4bf919e36b86d5232c6921aaa47a76e41df0119e0a0019dde07791de0119e0a18e8006777849a76284662329e221a786aa1ad9dba7689d4e22c80a605385ba45e92ee457a3de12e48cb36a8046782863a0019dde1269d8a1198e2e76886921a99dba75388b205385ba45e92ee46886d746687a116bc046782863a0019dde208a4e626a9dba22c8971077ca2216b9e1e77e80467828006777849a76284661f681de17d9dba1a686927539da202988321468ab692e848d16bca220119e0a18e8006777849a76284663ef9dfa1f681de17d860e76e9d461a686927539da2029883213291564be913e179848e8e8850a1e441df0019dde1269d8a1f6804678288a618e8466124913e4be915645c85ae4719dba768869a20ca492753400f132800e16e4047011849a76281de1a8a3de76841df011849a42f9d89011c006777849a76284660779da21a886ba1b586d27749dba7889d4e17a85b645e92ee4518045077ddfa0779dba0019dde1269d8a1f685f60779dba1269d8a214a48e44f9d4e4be86de42b9e21077c006777849a76286961b29dd27888e2e91591564be913e3688006777849a76280474668851001c49a762846677a80067748536011a40247288ca44f92fa45581de768891a29f9e0a3669dba1b1a4527534d9b29f9e0a24681de768804690091ca232913e4be9dea1269d8a0019dd214d90ae923a48529fc91a18e81de768804690091ca232913e4be91724559dea1269d8a0019dd214d846620aa3b612f84ba76e8da6927491b77a849a76280067748536077858a246a346011a4025fc491b2468a7e753491b0779da2011a40247288ca44f92fa4559dea1269d8a0019dd214d8466193a48e0299dba1308e2e7888f760569d4626f90e9077c04690091ca232914a4b292e644f92fa45c8006774849a76284660779e0a2119d56246a41e8d792da1789d4e76e814e16d85b27888d9a36b8e4a141802e1f18fda3fc9e25246c1de782804690091ca232913e4be91721269d8a11986ba1b586d22469db94b6c0ba233859e13d51cb0019dd21269d8a368c60277e41df77a800677489a601181de18e8da276e86be75390ea42d9d4543ac0469009dea1269d8a0019dd214d90e942dcec605686221774da3077863a77a800677489a6011a4021269d8a14d85ea232913e45092fa4bf9172464874a42d86da7538da277e50b74729dd1077ddea0019dd22698046900849a76285360779dba17a864223291424bf91921d290b6472cf8e78850b7392800677481de76e864277a89a61269d8a17a8536011a40223291424bf91921d28f7e90141df77a800677489a6011a4021269d8a14d81de29f9d4e42d815a75190eb181823623289fa1d150b7011a34d29fc0468d449fb90f9141077c0460019dd2196865690e404777a849a762800677488a20119e0a2699dfa1fc86028fd81dd233ce3e4b648cb77a849a7628006774853621441df77a849a762800677485361fc8a7d011c8a22319dea1269d8a77e87f20019dd276e85ea26c85368fd8a7d001ddea1269d8a945849a76281de751805a472846600188a2930848245192ee478a4fa77e400777ea3fe4728a7e44f92fa45092fe4ad915642d9dba43a9e222338fb21269d8a2329da29239d4e011800627e48cf2329dfa8ff91ca8d9800612685965f748cb77ea3fe4728a7e44f92fa45092fe4ad915642d9dba43a9e220119172233884623250eb011917223391ca1269d8a1198eb692885b67689d4e21190ea02e85067878e2237b91ef3e08e6542dd1ca01180061269d8a119869617485d600d81663748ed21f1a3267539e222079da21a080a612e4f6f3928f69237c16e352467b3b185d5))) (q (q (ReplayFast.packedGroup 6 0x8b45117115819606288330108f760ca838d0dbc36e20c4d8b35a845e785436f35a96523668cf24778d8a360955e1128b72035972e359836e8079d462f898ea63b98f23368a2a2af81c62cc923a4c2921a43c910e29d826215491150dbd652366a54a3668d6a33c91de55798fe1cf965203587923608d8a112972e0c7836e3598b728ba8bd663b98f22af81c609890f24c2912648e84122cd90926405117112a5460da50633969051316c2ea0fa4c4f06783f120cd6523668c4e95298fa9459652366955e03593f641898ea2ee883240e903640c98ce0c88c6235398f64049bb920cd06263a8cd63568c5a318883231f928a4bd92224458a760d68e5a4178ce694f98f5316d3f635398f63398c59418ccd633e8ea2417906240e98ce0c8836a444930262c9252468651794598fd954c346260843f35c843d313d8fa3668c4e952c88e62c4c4f4fda51663fa54a63a80e2313a54f63d8ce6316901240d90326eedbba4144c4f95298ea94f8c4d952d3f633e8ea2303905e4188cb640d90322a88e166ed65470c7972d950ca36330653f0bd98b194ecd7207b818a09a80420cea32d94dc19e0fa65334fd82ea0c483060d8831a0c7972e35c844607ba50994bc4063468b3194aca322f78ab1949c07204da52300b83155f6c322318ccd6356836a5f68831316cc324048c62316904e0c48e02947cf022864c4f3538c2e335835a44493024948c4e277a439924c2ea0bda491946cede25c65174269901944ccfa3a8904d468ccd63f9901263d8c2e35391a1942c1e2010650701b81298f7cc32406a3dd940c1960c483e993ec3ee0fc83120c1a4f7062804193ccd6e28c8cc193bc806205a0e5078cd7207864e72a18cc1751cd6a75164df3818ead936cd660c78409935cb8691e64d341c906e37764cf42890a665264c34bd922192dcdde25c903241364a7270a4020da64a33bd9bb58bbcf5e8bb649f40e905d924cc6263d445335a8452785648f90292198bbcd72084a2ed921cc2e313648331692e62808f1991eca2a29d64733398c61916c73e09864578ab9901432c01649f90c9914c31e0d8643f03583698abcd6625aa2ad90ecf0263b525b4a5925943fd20643f64235f590f5902d30a48e62a71ce873655a436f366813a77080d603796550d6c36e31c8359210c966210444f35a844e8a964035f591fd318cc3231852e730c92e54b4d2d64b463ff3268cbe41563f740d8e7a41363e31459dc18f7ca0231663b78ed9055318d01231863d742799418b9e142156a2e58edcef63b79711210c4b621063b32f68a95462d2d646263a735c83460f3843d217cac6352485b2168cbe21763a30c78d8542fcd7242f638f047a30d8d9e3120fa634f04380fa01063470eba33720f88be46d91d34c091d18c9cc2e2778c498b7c06e06c51b34c291b18a9ccf6362606b28a92634c29262321603f1e5883d807cd6a3018cee3605f371f69fd5789d316491d2d64915e230368369785cc123635deb0bd835d43ae31e43a5ddf30e8d4943ac97623a88ee1ec90e9774ce3e3ab5dbb06283f1768d06e4215d572fa8b69753d03a4155d472fe8d816eece926edcede37757ef036835d5fac9de81a57e73348bba35e513b48191395f7e03a81888027f64d9b5f78d9a41497ee428909e5f997ea35a8cf23ee8d815fccd4642157e344b883e46ed2f646e57db4a297d74bd91155c4d03640c8ddd593d076421513744d912558bc67687d530730c8c614b9c9fe31652db06792932f48ac62c8521f80f89b2807521330c8c5947ad2964a451df1178d89003ceba3e8800d472e2de0d8413f0c78dad04ec13a006813d471ce3237fa409470ce5a41751a70368a6d468c2f6314519f1e6a221466cd020e44d9b36697ed45fc87a20f51374c2928129fcd0229f41ef0d081ed078c3ca078842d366d13658b8d9a5f7513744d97125f7894640497e23588fe65f591632229161361ccce30b8d8545dd2064704d9b366917335a845a8cd516330b8cce0c782f60d8910e444930a4c09126494840a3428c51457d03a455ccfa3a8905d451d30a4c151375f79136428844a5f9513735ca3365f990a25f7511f0da87f60d750eb1738ddd42fc97a0d1a2bd42bc4ea21b4f770c283020104ecf35a8d89378ca322ac4daf359892a0eb8409368ca7a367d2524c0921d366d0a25f94d8731483622b6d2524c091112add2524c0912929fc3360e44a23071826125cd0024038ddd246d29644d4913449930a47d48cb2b68d49214cd6a36148333358d79122c06a12246d73388c5d16ec6467cd45af3b48f69132ce523b3449340d891111fcdd20b887c1077cdc6002c0b213f40071269d8a0029dd23688005011d2964474007226800a77480467828006777849a7629dea2088536269a506214400f37f8f19002c046782863a0019dde1269d8a11981de78987ea37d8fd200388a222c9dba1a686921a79d4e7689e22029883238b84ca455915a4be92fe44f919e1e9800a9208491003c006) (ReplayFast.packedGroup 6 0x63a98f228a97d975bc1ee0d1a5095f6d2ca06d81d65f682b95facce68cb8d5263b90122c492113c8c2be20b836e4fd8f2203f81120a6a3653c8cf222b3d65233582be0db8d4e35e928639d8c529218fe627697ea63a89de2b398ed5faccfa3aa93ee2ab530b0ba930a3c8e47263d4acb0c6831e8af972d0afc82e3638aca20b9f560af98f681096520c498b221e98ce40e8f2240584ae7f887f28154f23339a06e484905a2008e0212b9fe12b2c36e20b965281083560ba9d6e048811203f82be63d93f6339a312317930694d8a533858a190afd8fa0af97ea3539652335882e0db9d6e35e81224a1928a63a8e7693097d6314835e3f98c7e3c842bf63e8d4e5948cd635e836e03397ea4a18e769218aca63b9282902a36e20b82be294972d5facc42810882e0db96524fd82ea0d59d6e03f8112048a31263aa5365fa64832b18b5d8a7cf322ce57eb63b8a165fa47578a789fa1d5633f3468b31436c3c20fb42bf4a092869028e7692189da2b289ea63b98ea06792da2c890da0af98f22ae81b62cc604320ba0418c6ccee36063172b6835d776c4ce21a58973378d815f9d7f20fd53f32af8b2d4fbccb6416530332d905d4bdc08e28650db2898a2a63c81fa40bcac62d84fcf2b6a4853c8d06229d4acb27689de27a98e927bcafe35249eb3aa8aa920bd652111845e5cb98fa0c78cd62b282ae27a98f620ba31927acaca0ad82ae594845e63e84465cb831e33989ea27b8db3404921127bd65263b8d528cb928a5f58cd68a9836e3aa8a02281a31527acaca1178ace63e482f5948cd663d8d4e8cb92824a1928a39d97d62b398ee36c882e62598e920be40a8db8c2e594831e359822e0db850a4fc93ee2938c0e2f78cfa3aa8aae63f98f22898abe4b292622cb809e07390da9218c520d889ea27b8fce20b4db363d965227697e52b3cc02945482f3c98f2a3c88db240b927620b90ca0e9a4d92b2d65211798fa33584465cb831e0db93028cf8ce662c8aca63b8d528cb8c624a297d60d782ea1ff93063179d8a405807a0488a192b2d65211798fa111972e0c78ce662c9dda335836e4fd819e2b2827a03f811204892f63178b220c18ace0105ddb335922a3fea4920d74acb0db9dda3a9877e2b2633f594845e63e8cd6111972e0c798f68c6cd4e8cb928a5f5a53e0d7530311798fa111972e0db80ce7768ea61df930263d8ce62b2a31a8cf921231790160c4a3158cfc36e1df8ea68f3859d8c6cce62ac8cb64554acb339836e4fd819e8c692123178b2240190160c483062b28ace12b8dde01084e2164631b0db8a0e282a31712b859d4c0d65233593018a9d8b2339836e5949012924a4720d8831221e8a1a6338e9a40e9059776c45e755e51663e5303353a32e4a092868dba40a39d930263a8a5263b989727797e794fa485294d6524c098ea033831e0db819e4c2a4862768a524b698f24b281b607582c25f6c766625530b94f96514c0c0ce594831e08b836e14293f24fb8a4e33e8eaa94a8ab22aa98f228989da4b2a48607381d2436c04e0bb80ea42c90d94bfca322a852fb22097d94bdd8ea276807a3838a6e2868a2628a8b062d898f14bcc0b633052ef0cf80414b5caea2cb92cf902922d4b2cd5e94b52c330ca4814abc44694e52ab35ca319210d02a210516335991614a8cd6e8c5529f204a4ed1c7c71e8a9529735b9d55481cd5a5f9448b37e8489477cd6a47749f311aa4fd1eac5228cf47a714c9dd9103cd6610344bb11a84b911cc4721e947a311c87a11e7c4721ea45b311c879d130c46a13044bf11a84bd11bc46e16c45ab11b85a9272c9ca27c49f727289f5121c4661214b333578b31314cc2e3144c4b30b8c49105cd6610544073598405104cd66104509735890952cfcd5e2cf4b3b3578b392cbcd5e2cb4b373578b35123c4661234483119848145bd20645b52674a5926542ed2ee42e52734bf927142cd2fe42c520f4bf920d450d2fe45052374b5923543ed2d643e526b4bd926949bd30249b52334c0923146ad30246a4d234c28d2147cd1f24b3527f47c92c143bd27e43b50df49f90dd40bd2ca40b51cf4b291cd49ed2fa49e50ab4be90a940bd2f240b4db34aa8db149ed29e36c52774ab8db149cd2a236c4d2349d8d2149bd27a3484c8749c8c8549ad26a321526749b8c85430d2663214017430801542ed0ba005654738a84c711a84c58e9c326102cd66102632f3358d7b3568d794b9cce24b963030ed84428bbc32e10c62b7359a2b58bacd0292762d32f6a2ed1b5cc321b545b711b85b507bcd7207b62bf35ca32d8accd6e8c04a132738a11287c9ce2874fe330e8fe10b9cc3e0b94d8f35a8d8d360cd6a3604c5f30c8c5d2b7c9d62b74a172738a15286c9ce2864b6335b8b61364cd6a3644a4b2748a492d9cd6e2d94b5f35b8b5d2dacd6e2da4b6f35b8b6d762c49a7625e170cda2d910ecd7210e5bbb35ca2b110bcd7210b525335ca2bd10ccd7210c443735c843548ec97a8e9522333ba2e9449cd72)) (q (ReplayFast.packedGroup 6 0x7a4608b3c18ef612b5e6317d85fa7aa5e5f797a0b679885fe8225e5f9a39e5e182a0919a3c5f217b9e69948c01a948668b00780360c566871e6a0318e8cd4e8e866830c791ca936667f02392e163fc0da63f667b3558c5138dce3a38d8cc199dcd4e31466732e88da199bd2322bd666b3c08f0606c6663384a661999cd56361666318c84ad997c3220d8665b277a485995d07623ca3bb188a3c9496c07e0c551af49691ad281e3ba46446d728183121b5665344da605993c0d60d64ab72ad8409992ccfa3a88aa1991cc020b06643007812d5faccca5fa663f035826198eceaa64566370848b6d98cc71a098662f3aa8c2922fcf02647435f0d7911e0da87d222f662b0bda62721e8361988d1b2443661f3d7a61b2f38b65985cfbe41466138a887be0fd803600881b1983c0de098660b2768b2197dc96e97d66073538d79980c9de89c65ff1eb804197ec96297dc1c210462af255840d3a7c31e0bd887a0d88d864438d0a8dba2ad3a3ce8e3a78ddd97ce36e59865ef382a5eb3ae8ddd49dd27648589c9979c01e064a399924c1c69248b35978ceaa41765df17388ed976c1c609663170718405598c3ae8c553f74fd966233599354fdccce33196650afd3f60af8cf63b382be11693f5975ce0e28643cb0f2820610b65d30719d6d4c2cc4a4c28af9973cd568c1930a31252cf4b38af5755e53e1015bb73858a114fdc2be4fd98fb0c3a47163dca322d74cbf041833296448cb0c28d02972a5ba4038cbe3288cae40d839a25ca4d20418f768c488c963bcabe34858eb0218a150e4cd0296e8cbe0e453f763d9bb663a98fa7558f0263b89de3538cc62e78d7a4a18e763128fe60af93f6972cd028ed65c73858a1d970c1c610365bf28a93f196ecd0296dcea641765b307c804196bce0e28765ab080820a010657b28aa579969d13635e438b0468389968c32e07881ee3dd47b31ec8fe1967cc9232e83953a6ce9a377659b3f9964d965cac62db65933408395387ce1e4b85bb76ed9d55963cbae35e5bb74fd8ea24149156400900e40d9bb5962ccbe0e66587491928d959e5663146577921a56739da54f4a18d7994fcc7e2cc651725383ae8e948330cc8831942cf2a2ce8b3631fa4933468405915ca32308643b3ae8f198fdc0b216363df3a990510afc2be8cea509368c9de3558da29216317257a4d9640c0862864c5b05d8c5963fc31e071835e63cd7d6490420f083a2bd62cc15206c572f2f6a439468ca2a07191a249056538c58c51557c3468af51a39308a7535fe4c229b42bf63f98b24fda54e62ca53e2dc91a20af98f90dbcc7e0da42bf62c836e3a98c2e59498fe63a8cda94f8b720af955e35f8be2112905e63c972e4078d5e28a81c60c7a51563fd8b294f8c068fd58db137904239558cf338a3dd62cdd5611298b294f9d5635f98ce63d9012484a56642158cf594972e0af98b263ba53e7558d6a63f8b725578cce355a49263a80da277a576328901e40e98ce640896a96098da0eb906a915912e246a4c24c68a7a3e09095960c3c241da56995dd6520af955e0368cce94f8d7e2dc905e396a52e3f99055924d8b263b96520c7a53e7558d7e63f8b720af955e0db8bd63aa98f24178abe071903a633990225a8f2a95d58b3755844a94f9d562fb98ea2f298f228a965233682be55780da35f8b725cb831e07192425f5835e92498b195fc0aa04b657b07192c995dc4122cda573491913195bc2f6361656b4218d4a3828ec23c6656741c8e0e3c665632c681b1957d3022ab655b2b68359776c982776655717288ed952c15606c653f81ba50994ec07204b653301b8b2194bca7a367cd9e312651749a924344b92424b2650b0af955e59498fa335a3f663a80da2ee9d5694298ee35492064a2a4c25f5a51693f98f5945c2be5578bba468650b3c09d55468c36e3a991a193fcce691c90120ba92120d789da31f8a6d93bc06e06c802a04b51a346898b193aceca2d68add90eca322d863f70af98fa557836e4fd8eaa75598b28fd98f64688bae90e63f733ea3de404a3678fda2a79349085468d6523358d4e35e90524a18e764685d6f28a8b3149cce6649c92b50afc2be2dc9d6e8a98d8d4bbc34a4bb62a71179d6d81bccf236060433248d817d5ce0e4b85d6f63e82be0db9f5663f8ea63c098ee2e78b7a63a9d6e63c5f572ed8b9263a98f20488cfa3aaa52975bc12233ea5295fac9de92197db2ba930b48d92552b2c1ee09d818a0658ac93c8c1960fe42bf0af8acf33c91dd2b2e2be20bc33a01042bf63e930a0af435310b83ce26242bf59482be2b3928a5f58cd620b835203382822b2835d2b3e32e35397ea63d43533c8965233582be20b93f62b398f60c4830662c97ea4a297d694c887a6339d6e5cb83520c7835d0d4d3f620b83120c1965262c8cd60af97ea4a297d694c887a6339d6e5cb836e4a0a40a8db8ce60d49f565f690128a992115f6cce62f78eaa93a98f24058c5612b8aae1678a260a997d97d5cbf62f4819e) (ReplayFast.packedGroup 6 0x2f9845e36352ff2f692fd70fc4ce25d8869315cc5628748bb404964d22dc8ba34788b53a6ce8a3a64ed30598ed29d95beb7239bea727860270f5beb17b9be9723dcc671185f67236843006802a06c52eb0218e0e4ba683f2e99add746dc5e74686027334f533d68f52377683b26484ce219683742d86ba23a68337199caf72b85f6748673b35b8d6a9ce681b35b8d728eec01a007822970cce3e1588e06129801a13f5c030758f3e7005c2b23b9c27056a3b9706e81a70a47a77099c321809c1911ac46a1e9682f26588e9a0ac0b204a66d39b48e65a09c5de37580416fac5ea7155bd76fa9bd5a08c15a174681f3818082129681b26f9c25a05c58a3665bd77469cce26c9d056f3c2861ab82216f0e8126f39bd61809bc1a04e812711860a7156813181860e731680f4f7a34da02c3ae9366807381858201d84a59fac5769fa680345390de03967ff3aba7fb3718f19281c5f22815cbf1618fc61e45bab3ef87916e9ce4a1405b9b6ea9b9a71185426e95b9b15385366e65bab72f9c4e14e9ba99fdca9e04c44ef37384ee01067f338f85019fbc0b202a86e59f3cd7251694a225793b56f6c1c66f65c7f35ca7ce71fa7ba721dc865ea5c7f9f38d725de9a4e71ec95e68b5c3770d9cbe711851271e5c379fb9c3614d9c7d9fbc51e1439c4d9face3e02c85019f9cd729e9a7e625b895a5e167e735c97aa2559a999f6c2921185c7739284f96f9c19a0fc5bdf6f7868219a9be56f7dbde19d9c759e9e7a69f667e325b9a99661d98607195719f7c94625a99659f6cd729f6997a25197559f6cd7224a892e5d764bb38f84fd740c23202780e56fde4ba9e75beb7409cc62669cbd196e7da6fd865a6fa5bf76fd9ccd9f6dc0274b865673a67d73349ad99f3cd729f3a7d3251893a24b97759f3cd729f39a3624a97819f3cd7224889365e34d2b34b8d2a35c898e265a7cb16f88f19f1dc3226d9c299f0d3e642893dd9efc95e612572724b97259eec96a25497859edcd7265b975a25799959ecd5369ebd54a4289551744c0a29e45c872539a996fac63a1a1867e6fa9d1271e5bf718e865e1949bf67449c859eace4a13f67a735c894224f89265e3677f02884c59b5cd6e35c81529b55d0326789a674066d709aa77d3e1cdee3e18e269b584859e8cf863898e699e7c0a61a0a7919e6c94660b679738c8d6e3ae8fa23d9679338b84c1614c992218584f61698522de984d9e3d282981ccc6981678b610983a2de98359e1c4c239aa78349f91699dfc0aa086677b392a4419ddc05a1205d1335b8d7205980ba08a483b20e9d1272f853e7136773340905d738c7f61ffa11120ec83a7388546711483b14d855271b483720e8c8220d676f33e8d0204d676b05986be17664bf3b1861692f4a070528eb6192874e281846d8fcc0a68fc67671b385d98fcce2a193874e8fc84c17e5e7667e5880a83467671f787da7da676328a8b862cc62177e89fb283b87e688567579d59b322e19b61836c7fe1f4a0ad7e8e7627e887fe83667631f387d27dc675f0b7884a1ef5b272ea9b259d6cb7e2e29b2d6c9cb922ed9b259d5cb7a2e79b3d9d4c0ae0dda74536ccce636c674f3d58a3e2d74a9b2a68e0201e8a1d976cb82976530b332930994dcdfe382904d44dcc6a31f8d7a44d8409940c1ae0fd43eb0c38cea3179306385a5020faa5360628a1a04788320e3674b11190d99c7c07a3808a9a286618b3b18e121878f19828c30e3175d8f828a0f2821852a76360a382885121509da5828ddee145a151764dd9214f85261559d71764e0a2152851a76460a39c79d797afe0ce1839ebd7aedeba86aa10a17aa1f17aedeba17b86028285ebb83185f68625e7779da10a7b4860687c5e779d29eba1809e759d2c60e182a0c59d1c07204d67439d0a10617e9ecd9d0c5fe17d9e717a7e1a67a7860e827673f146852682d41631068162085673b2c68c219cde17e82e85f687967333e48e69959ccc6959672f43f9299994ccc6994672b2f28d819c9de4a17d9e419c8ced2175671f14ca0719c6c57a12767172cda7133418d799c3c5a6802670b0f083f599be66e4a14d0f44c924644b8d660718a2a49a8d0e2cc67070f083f19c0c4d639566ff32e83422d8a6fb2b580419bdcec22b766f33388ab19bbc64e7fe66eb01f80863174f230c48f219b9c3b60fc64fb8c4a4f99b8c3be0eea6df04480fe01066db054821d4abc2c60b281964ab66d739aa6d349f91519b3c3ce10d66cb29081f22d866c702083f99b0c19a0fe5e8b9b09e8a1f987de7f666c37d2a02e2029fd1998c08299866bf44da32d93dc19693d66bb40a883d9adc7ba3f78fda42166b30ce9bb99abc3b60fb66ab37b87559a9d0de4af66a32d48c219a7cabe2cd669b41d88e99a5c3d21ef482f0d0882d9a4c1f610d606b357a0699a3cbfe3635f473748f194c2cd5627793097a2df521f69f45472c326472a3a563fca2a63f51af31491ae2065e638f19e5f797a68e798a17a1839e899a3c5ea1818602)))) (q (q (q (ReplayFast.packedGroup 6 0x6c14c570238c55658c9366586a1323e8902673516b47c91699e6c92a9e64a4b2928cc1a3dc97665656af25da8f5127c08a12756ab5ab96a9a83c32624d8411a82d9fa2409915a81c2ba0b381b62dc8b319f4c9469f46a0324a89466aa69ff1808f85a7ec52274469f724f894659f49a726689a680669f3267a04da7bc1fe3d79295a7aca2a2dd8a6da79c0ba14069e3492913a101502f2f4902da77c9566655a9f6a78bb62e19ab56a7da9e2e49aa5a76cd420fc629f28aa29da75c0aa01069d3014848d63ae5ae2c84b172c598e9a31e372098683ba0e8861a2fcdc2010596324f99611c7c71ea31a8be55365c30eba5c1a73c1562b769cb02e821596fcb7696f49ff27fa0a1a71e52294e69c33278d49a6fcbca3644a0b282a88935fcd7e4a269bb06b83f1a6dca2aa665c7b25a9c79a24c3c2a2469b33508b5da6bc976133876a1bb699b0718abea6669ab1cd9881186c61a96c46d7179a5490fac3360e5438f33f84560c386d60e3a0a227383e9a69c9768bc43eb8c483e959ec1c20719679a68caba49b699f48d8ae9a66c41295ca98da65ceda2b76993071825da63cb822cc65d32e98abe974698b117a8cd4c1ccde4c1698733b8a322f58aa591dc9d291d45cf41d88ee8bd85ce3c666eb43c8261294ccde9ba8a51a60c94624f9979a5fc18e4bb697b2ec817e2bd4c773598abe0718b82a30840631da35b49b91290e7e35a0e769772af8a6969ec94624d9a79a5ce97266a873a5ff69731c1871662057e395ca69d472c31e472a3a61f797e1a5bcbde2a5696b066877218d696735183f5a58e24a202a0f97e5df96839a20e1f99fa9a57c9d62b58f75a56c58a233859da55e8b23dd685b37389d237589d6a16695307f8c15a53c15202a8215a52d63a0379509387ca922a3859e024c092387694728598ea02383f9a50ca16284a3ce01e8e0216756af27796ada4fce0e284693b9088261a4dc08a12a693387fa6a2880692f0548215a4ac2da1f04c5f6fa8155294ccde4c18a523174d070f88d492bec1721784af32bc8d062be692787487de86f69233258c9a219691f070871a7c5691b0228315a45cc963268861a44c0aa04a690f5c089de5b8433f216886a0cf87c1a42c4e621a690738580864b8484b213884a33069033238d497a2e3967a268ff932a65596cc15a06c41eb07aa5b1a3ece1a12a68f716f86e9a3ccf5e07f8b65541cb9e2eb95058fde3f616768ef255a8093b9cee637763f78fd812da3ac17ea39c1c21bf825da38c1c66ae689f2f6a89da37cb7a6c143430ed9bba10d81520d068db5148041915caae9158aa9a35ce0e99f68d32d98b6e28c8c29a26cb9e5774ceb33aa899a28c3ae68c52c318b81b128eca3aa2848c323f85a62304ce333892c17d1e2a236f9f45a33c3c26f967d324d892a68d57839f497825e34f333cca69da32c01a0078215a31c71e1ca8d99a30cabe071840695c8b31a2fc73a1cb8d999f2c3c241da7c90c1c3060c48041a2ec3c225da2f5a2dc3ee49683f18bcc3c28bc68b30ef818e0fc68af2748c36330483332688310b9c32a0b968ab3288c3a1f08865a29dfba8978c4689b578324a9781a28cab22a98e024b855ff02a806e04c4d9f2ec8baa2df95fd29acc2e355926d03dcd9e29a40f303c800203d689f3d798f50e3c332042838da26c30e4c166cf25fa6cd494c97e49468975fc9be5a24d0da9c1807e9f9d0768bd88ee17281b110ec34626084399f7cd4210b665b355a6590d0c3420b580415e0c92224b97813e1c53e3e143eb11583e98fcc5268fc6673332a6712b2c2a22b265a3111a5a1368ccca3685cbf0ac9cbd9eec93a9ee67b725ba7dd9c6e71a9ed67576c9a7559d6cb929d66567353a565738c80673865fb0c9a5f9315ce16315671b18ea7e5122c0769c64467119848995dccc6353a575317ccde31741ef11181ed9becb6a2d98a429be64eb0ed84420fb4b2f2e18a2a2cb4a83352816a93a4a4b02d8a8229252d72af92d5a18cbae2bea8629816633036a631487cabe9d8499f487899a267a0159a4c4460eda691a23cb6e30552133399211a22ccde484688705f9309a20cd6ea1d685b3da8b6d15ec57a1295d93303a85d1eadd92a1687aa821853a769674327389d233f8aad7a7e7427a7687f0358c6197ce5f24935e2f0709e2d234c8d2352687b2e99309a1dc9d630da845a1cd07635265c3257a5c1a1bcb729928f02a1ae86a2de8b9e52a686b52f8b8652960a333aa0a1a19c9d630d83b6352666f3548b7a2afa66e981686348d928da17c9ce274811e33f8aa5980cb76980685b7649dd68318516850664b27389d2992681f15fa81da15c3ae994621b886a85342690a65288ddda13cd0230d89d240e833633066539948409886e21a377684b2738db1a11d076703c3c23525c077019c121fc9c0d88accfa978621b524909e53c60df837a21a83d87da891621b1f387ca84360df837a21a1fca2299d9d486277948d727d4ce52e89de53a5c8f07a8ad62d84be7) (ReplayFast.packedGroup 6 0x9c4aaaa283a7622ae822e99da7a63538cc640e891e0cd886a4a18e7663e8d0235d84ce1398a4a309a60a0e58a1e94c813127fc95e24a894e6c589fe69367a727f9ac22519a8d9c6c4121038c72a91641f902a36ea934a4b4a0aaaa071929a43f8a4a9e68ceb1cda60d292d29a43f8f0a6094a0fa809a8127fd03a247833621a88623408c328288cea27f830e28390061f0839600b813213384de9078a4999de7d271e9a99996d132a8d924631a8b393c2c0de09887223c282bd3cccb7e3cc57839f497810f4ccc699d42e70f482e51ecd03e1ec6613332a65957fc26a57f641f9e9a7192beceda2be635f21186ba231a35e90785e1232e3629844393232839193ec11aa034d0f2e38d0d3c8cf2293e66ff0cea6fd95ecb8e95e652f332a52d3a7ccce3a7565333396518e7e39e417682f036835d9c4c3fe35d822e118650b04e8005924ce86413643f4159ddf40da4d1482ccd2482530331e9095482cbba071a711385c1c62e5a6064a0a40a924aafe31f8e15480cce64049d4d47ac88e90f50ab324930105ec17aab084563c08a2f28b90a2429961d28bd5ca42695c5064ccae40d9032a1da2c505eeac2064964e3c0817a42890a653d90028b1903638ca77105eceea593817a8ba8e329e5a87625c417b593900263e83c241d83fe05e8d6e217a876ab2a82e1b1cf628b14193ab084565938f023ba8f1606490a242994f665298fa400a2c61ca9b9268a903635389021b19a7e8ba920a3a6878a622888687446c724d887227091f6480aafe47a9b862f1aab9064d0763c58eea3c38f0259383c235d83fe0af98fa40086c60cd903a8ba8a2e6f58d6e2b1885ea70a8767778c9e0648e9a38fa4821e290aa8e488662c688c67975bd7abb909a2f09b0a9429b1528bc3363ba8f0e3c0891e28b886a38fa2191b1d0760f083fe05e8d6e21786c6a70417b3c0817a4269bd6abbdb066c4a7b72e5a50babfa78d05edb0a6c59b222e5a6064a0929a43f81796f5d09a25a9a49482c33625da8ba70f81921e49bd6a1d50ab23b886a059a9c91b1eaca0eac8ea23c86c626541930cd83c241d897606488ee0ea886928bc336247886a0f0907623b9b22525896e66481920eac5ca1398f769c2417b2f08d4e902a36e0f08ae2071aafe942891e9ed949e5269a4e8bd83260afaaee10192ca1cc83aa0e98a2ea64817605ea70a42a82ea67a920a959a5763fb89c9a78c1c6a788b35aaed0a6aae671328aa711385d0922ce4a1f2a6807a2878e164166aff2e5aaa9940c3c294067b79ed9a4e2589995ab7ce8628d8aa1ab0eac23c0aade5c390a65b46adfab08f0242690a25b36ad333eaad1ab0eac20f08d760ff8f02118819e41d964e9c28fe63c5a3aeabf88ba400aae2ac0ab064299b16a8a888eab79849ac1db226e4888aa8a6b038a888ea247ab024299b16693887aa8a6b036c891626e46aff3c08f16ab083fe35d8462067a70a8eb964e3f98cd642690a2a8688ba4009b123a7aa2a692888eab79845abee21a53d6af73d88b6dabcc2f69596aef2e581c6334920628a92829c4a40a4b26aeb3ff8635a39d29a43fa8e5ab9d0364176ae300f80260c56adf3baa2c63a684de16382aa1656adb0b6a919615ce9a167554755180da6156ad71358599ab4ce864176acf0e788edab2cc3e30e87bdab0eac23c090a24299a29ab1c93e251995daa5c1d6aa56ac33c099ea42699e5aafca3e2d864932e5a36e902aaaa424a491210c8822106abb4819b55a89e2fa1ad8bc5a85ea26a859ae1a89cbb6a896ab73a687721676ab3035aab197fcea22aa419306481aa4bb886a21884e697f52fb03892f9734dcd23526ab32208369aabc03200e89d20858b613a4ce924146aab902a36e071a33f104840e31fa33daa9c31e1046aa393da399aa7c2ea9c26a5725daa5643a6a9b3228aa1186c0821866a9724f8411aa4c19a9c249572559a2daa3c93e1c481c27c563ef30da3edaa2c72a0976a8756caa832e59ad5a9dea7656c8bc26b86a7f74785f672a6a7b2ee8b8656e6a772ee8bb657142e71eb82e52f4c1fe2f48ac62d969c32b1a9c22db69932e5a991a9ccb966c26a6f1ca87363666a6b0338395986cac6986485f35b885d755cb96071a40a8db8d1e3459d55987cac6987650b071a509a99c2ea05da709a98e68a9c26a5f135858da96cb1a2c38b5d982c2ea0f9a60a9216a5713a86eda94d20e4ad64932e5a491a93c1c69248c7e2ce62af0eba2ada92c0de29d4bc72b18bc663d6a4303682619c4d1328db92464a0a7122cc468f255868d963cb963548d7a4a0a36e902aa418c7cd529635ddf377a31e7776a473428d79a90cabea8fc1c6755468f1bf85a61a36a3b4a0a32da8dd1328db92464a0a7158abc1c28ab6a3328f9295a8bcf026756a2b0bda3a1a85cbb6a855e1f787a11e145a171079c1e63dd6a272e49ad5a88ca3e33062d78b58415a87c75e0af68df2eaa8dd962cc969626557925a55601050af25d90ada81c176a816a1b3c09495a85cb86)) (q (ReplayFast.packedGroup 6 0x44ba36e5f591f678889c2626874280798a5627c8ba59398aa6278fe68c3c94645855d796f8cd235495d510bc29e09c842d8b8cce646062cb4558131834c0d6333a2e2a025cfb150852a81e529f85785128414edb3b6929ea585bcf203a0d161dc7e283e47eb1fa87d6200a0d51fae0e61faa20d584c57e8f0560f2e989de94b560b115a2ca9c155fb1099bcd27dc04e3798a6231189f6a948e6d0d0c07e0d048630cd886156fd5ea56f55a70f395a557acbfa58290a258455d79618d79562cbe281b4bfb584958a2fea339569c97e8bd558b427960d55dccf2558c44a3b3554725ea301548c34661d550b41d83c292ca7054dac982a80518390f9085042c332042a30d0b5c3720b58315432d0ca4604bfb112845a54895be9bb8bfa5698f023c195ea5588ede593a01e575950a33695220c7936a81b89722f88fa63f08fba562961257e888a2519cfa55195760888f3e1be81d67c65cfb28a8cda0c78d664438ffa8dba40a936a5be344908e32155470d8836a0ba80ce551a70a135a6621644bfb80795d65428cda0c78d6636b913244e924681b8bfa2f8958a57a95fa222a5be28a96124239cfa32166ef56f8f0655889025624efb3be8ddd35fccd228a8b8635f8d79809c2f621ea559269cdfe414499fa7c899e269a0397d6c6be38fa4415b5d6d67d4a062201a0395b5d6d67d387fa7d656d71fd881281255475b5954603880d657556d7a5296d533dccf63645ff31798f197bfcb2a3e29b8522cdbf681388a622ca0056e1db066e090a26e15ef33718ead6fdc8a622ba009030c4ca14080c2330448f6fd848d0d4c3522655eef7bba0269bb9efd7bbdeee19786827fc5eef7bc86527bb683fa0f95c1aaedade2e39b0188bc61ea0160e3806850e7fd5fa7838a22eaae880e1f69fa5838eac2838a1121fba0d5838c7de204a0e1ab0df667db87e27dd6abb88b9f9a1fa9fc188bc81620287e688b6a7787aa102143a159a9ae91202aa3020866a4f37b848d11cc82611c6a4b144848d997c87e9976a470c98411788ccda7884aef48c8e762bb43c70f1842da90dce63526a37111a2bda80c346084a9470ed843d75acae231089dea519d69956e55a98442fb0b482f9915e8be9158c29a64ca362ab698300e802606c690f3af9085a2fccfa33c8c29a19cad22db6857a1587361cf9991a15d57e1ce95719dfe42e12a8e062ab672f9cb825d805c59e16380b21415fb77eda01511cc4f2434a77e36a8471a03e8be12a67d305985d1316cfda1ee4aef277a6123168aed0d0c3e60d067a7027804a08c80e9272cdea11a89ca4839159526cdfa450920e526848d892dfda17aa005887c98a6ee4ed73b585dd83ee0fa838a22e1fca21d83ee0fa84487ce89260fb1f287da83e67630c9a8559c4cb72994667735ca86598cd03a70f4e9340d903237789723a4660b3b18ebe23b65333409055916c076811ce0612a41470518181808e0b283c852681d60177f39fd61549fe510dc3b610d5fb77ed853e14da0457ede022151a0157daced61755e270ed84466f95d57902a36ea8f58ef3578d5263b5bd7a4396ed6dfcbbe98c5a6f2eeaa4131fccba10b4b3f104840e31f8c823468d1e2cf9e264255a434a0a71961dc44a6ee549f008801a1ef8dca140549b0bd89f549dca622725137187a3a93c2c22ea9d9ade2ef9b193b6dfaa7ed880e7da4d233b685d9283d076ab346c70eb892a103468f1b1840608b817a9c48d220eb98fa3c582be3c08a769818bc2a9d9b228be8bc641a895e06d8f1e103913244e918a4c7868e4259992407902a3c983362834a776c5909a6c446c79c492828db8f0a945a2ae340929a43f928a930840635b822e05e98fa3c582be3c08f260cd903aa13a2ea4158e5a3f9900229daa761b14a7740ea2fa93c8a0e3aa8e8630fa442a2a46c72b1913642687326659ae66c58cd295982ea0e580ce29d826228981b61b18b6d44dc3ae6c89b126b8895e3318d4e95991360baaa6a29d4f27693909a6924f0b05e8d236a6909a3c09a95283e2fa2f186da1b78869101c4062e58bc228390a22f08b963c09b8531cc8722704a0f3c09b05101e7121018a0e9818c7242898fa6df4c7363e9afd283c17a9c4840627f92824a2a36e9308a0e0eba5161028c7231f8d224289a6e429a2ea6e18e5a3a98ea261daa4a6d04d238dba5166c29a42426a2ea6c18e5a3a98ea260eaa4a6b54a0f05e84066a290a26ae49ff27f895e24a9b0927fda8a2519ab9101e71208b817a63e84069818a0e27f8f026f590a2287d0a66e44a0f6b090a26a34407071a712340822e05e8d662b892824a6a36eaaa9d5690790fe2478a0e0eb89fe945a2ae970892a1018c2e3539a4e526949e665831a348903a21a8ac2133984a2879ae64559b223c9873ea64826201280ce0e582ea959a57649d99e9287cf0a037a45a6c84a0f4a0aaaa907817a99d903a2878a0e4558a4a25190a66b3527737c8fea49d4a4b6a68f2a6a54a1fa6090926a64a0f4a0a40a071817a) (ReplayFast.packedGroup 6 0xc4cce636c901291c904e380a5120c4a51d649ccd69449916038a34a64951cb25a902a0c8906a1e691c9aa8c322aac636736c9012383a365851c94a8516a6b2f698f5583c0de5835e8b01f83ed583cd565834d4743683ee35183ba7a2908570adc2a9c16a53071a41e9ba43672b683659c5ccd6035870a2e581ca09890f243ea40a4a3a715649cf026496a0759b98ca64f98e6a74ccce5a6634740a832624d88f641a879a8d1596736c8e0e65951cb0eb91c9a4ec0daa4e9e219eacd5235e66030ba82f691c99358cdc2ea0bda47264f51cb472a3358ddca4ea4fa60143bc09e29880ea9a98e71076c666029a37607690ee45967873ae8faa3c6646f66499aa42899b1912c6aa9ea446b3898e6a4ac84f219a84692c2c0862c2a54957fc06e0a5815257f86b69128bc606c4067019a46d11cc5e644242d30b48471912c6aea9a58931468e2a029a7853fccdf6298854a624914a454a44a49f8ff236a8e6d526d2b64af949a43780eda72ce2a13068a34289595978c5e6128457b01d8579969c07a9754e633798e61968d5da56c90a2578655f9579fca183a005957c5fe17e9fd9903ce6e9a980ed8ebe3ae0fe5e4b179a3ad3f4c7ee3f49e4a18285f28015e4b79485ee7926403179a3a93f4c7ee3f49ffd892ea5239c4fd379385fe80647ef99887eea7485ee89247ef9989ffe7f2860280142ff31180660b48fd21fb82fd4aae5aa4aa638f07ba4f58cfc12616563070cd9c3d8b2e402270569b24a83aeac4530f1a9a9c933dc45a33d4d1f4c3912a25ba5f65a68f2e3208d1e4255a7f48f912a8cf5a7733ea55d69cccfa40ea5e169ad09e68943070c1a47110ec1f610e439328a8abea81a3050c3d1720c38392678542f28a8b8e2ce439393a91720c3943696884420cba2be0c0830a96aa302689909e688839269d898a785903a02aa2c90c3d42e93a830e687942e69aa4ea50fa5a25655a6b50b9a6a69ca4ea0c0830a0ba84420cba2be8c08b9650f9a7e429a5663f999fa68aa5aa5938ea28ba898969fd9ea50bda7293a83020c284420cba2be8c090a250b822e50a99d296a909a6798ea28ba898a69de706054a66950bda7293a9a7650ba5a25615a7742895820cb84428e35a6b69a9a766845a7369a9a726849a6a69c9a7742899d969ce4ea0c0830a110832e8af9a7e4289a7250aa5aa6535a7369f9a722e18a2a93a82ea110832e8af81b63cf9a762ce906648f8e760f4a2af3f9908569fda722e1a4ea110832e8af81b650fa5a256599ea4299a2a98183924a6981e43f8ce969dda722e18a2a93a82ea110832e8af81b68c0891e3cf8b3a48f924639d93160f490963f9901e94c5a7393a830e68790a26775a6b45ca302110832e8af8212083820669c9a6a50d8f7669d5a6b69a84420cba2be081820e4289a7e50a8f7569fda72110832e8af82128c09a77436898969cda7669a84420cba2be081820e45c90a250d9a7169dc4420cba2be081820e50a9a733dd8a7d69ad43e110832e8af82060838f76110832e8af8212110a3024368a7e2625a6324d894e6a541030408116aa85a578a888e9692cbca2c85a333aaaacd66fc736098577f3cf90955a6c1c225b840d567e2ae2eba5a5244c9c2244813d514c3c290352a369f9a4aac2977e4289a4a2519a764a8a33a0f6a47269ca8a266f52a369d8ace567ab0232d8ca23259a4a5149a6206d81c669a92a245c8d825a68bd640d9a5625c8cda5939a3204f912e5f5ab05698da76ac5845e116959e5a6ab1a6989a4a251831e104913243e912e5f5ab023258d822dcab1e6958bd669aa9f231aab07ac199bdac7c0da78889be0986b1b69289460c78412ac0901e32592229ca9a5669a8cda3436b178ce9a75ac2eb0a55d9a75ac0eb0269dab0bac29a49ac4c88aac3c2f69a06b0b4289a7dac1da4a222a4520ba82f691c9a71ac0d9be55d977e6929a7e251a8a269c8cde4049055a28da4a45c969a22291620bd8cce3f9a682593a8a19b3c1f69b360d30c78892834634f380904d466cd020628196ac080fa8d38f760ca9199ac0c8320e66aef2568f3e41a90958d2c9de2e7a612495925e4898ffa8d28a6dab3ccfa2ac6ac3386a93549dcdea49d63bf36a84c527cc4f28efa37636989f12a1ccaa3248cba3278e361618a863ab6a03a80a08214c9e1da80c4761529e1d9e0c4428af44c3130a78239969f3251831ea6669d37ffa01a17d9fcda70cd6ea7069bb2e7a605a58eaca8a88fde352694bab28d499bbde5e90fc6360af420f0cc820d659e47236c831228659638e18ec623785dd4b9cc224b98c2562acc3a1f0589f0cbaa355ddc3c2a6e471f1c782be5dd98461cc95355ddc7221c995c505ac16a087575362798aa5dd89265d458ab24889325d558a70ed93b68c458a30cc92f1627c92a658589ba738d49624cdf6a74564765b975a2539965555d8a25559172591555755598a1623c3c2235839d5cacfe645855578ce844a5ca831e11795560af988e222989e624892a36b88f6))) (q (q (ReplayFast.packedGroup 6 0x53854671e6892288453db40e97314f0d0765cf539711183ed4d9d48a4d9974253553675cd939652289ce009803235a94de42794da362a01e8ce8f02a1d8db24d994aa04b844a52f946653480da4f0892e83489de4f69e064ce898d5d1c3c226357375cd948a5d0d0a2537573f35c83ce8fb573b35aa8755cdd172535573335a8cf2a2b566b160a459599d03a35c8346a2b565f3768dc23758dce886565b334a4d5595cec69da564b1e284ce1e44f4b9cb8d793d1d9ae2499ac9369cf463698f4955bc92a6b34eff0c7956d3b9cefe3b9556b47c9185556c32298943673328366984555728a89de2afa9ea9238b31548e84a8d9551b760852281e54ff4049085503c98254854030369401502c512878533b40e93394ffd03a96d53fb1118c4d45fc3221e6917d469c9de46953ab07eaa354ceccf296d51a31ad8789312c32e9e04bfb0cb9251104c41255d9665276c34640e9dd9104c9da1048bfa46897452fec4125998cf2751a01e5cc97364eaa06e8eda3662dc8c122f88fe65cf951a5ce8d562778cca2af8a2a312a5ce49392569029226a638232a7a4413276966633c84122fe9d464ff82be251a3b68d98fe664698ba45891725964bfb27684122fe91a342782bd2fed7422768d625998cf259a99220c792229ca8d82644992e2dc8bfe3368a2a55a80da07191a24908e5a417901e343926a344a315104c4122fe82be27696664278ace55a4bfb10489da5998cf20af89465d093fa632933a8eda3663f98bfa45895594fecd8a53f46c73449269104d6661048ae208b86c680799651b1c6c62c9966662589da30798ce0af909e502924b404a2e11b1c2be5999896276909e1b18a4e659441310489da599a06e0af909e49286c6036966681b89da0af909e1b193fa64e98c6500c88a8d253fb276966633c82be251a06e2f8940264aa3b65ca98bd1b1d6661b1940d492c9da5998cf20af894681b8b7208b8ae22c9a9f2635aaaa31a910e49293fa6428c1e8ed972a62d524b27696660af909e807993a6318ceb22282f691446c78078be264144132769666104a01e0af9666427917259a4413599841245c9655104c412276966681b917259782be2f8909e59a44132e9a5d2492913a43f82be07189da5998cf235d909e251aa0e33a86c61048b3e366831a3cf9556592903a70f905e3a998e1592d66645c96495fbccda5fb58d728aa9f1632cd8a599574b0718b8e28a831e63c9e21105c31e070a372105574345c9665190c642191865686e46437ce86427c3566f2e391a155bccda03691a1503d666644a2fe64b49db5998cf2558974a45c966e0c782be477956e5039742276964e415a3b6639903a652892a04f98d6263874244b887e87597d61e49e2298e49db5d0966633c95625d291720af966e81b940e35a8fe6404993e632aa06458888a41d83c22689cfe27689ee95a57435998cf2558974a45c940e0af8d6a414905e404900e4008ca240daa06377a4d251440f733289de2dd8a2a03d5667643831234095665d082be428940e599590f5d0a4ce0af58df1f787f620f58d32eba651630ca9e30a57430af994642799420c494063409566599e51a8ed520b071920aabf9a41559d03639e905d472d03640c91c94fdd3f6877a14e143a0ed4fdd3f6830851e82053f7144853684f51cb97b8fc922fcd6e33048430c888410d8c87a47243130d882be651909e650966650198c222288be8f7a3b6325831122fc2be403836259999464279942630a602222a3d64fd98d2455990e22f90765d098de23da03a7ea8446948a53a55980da77848bf40398d2651a3d664d909e65098c2222a602455990e645905e3238c8a22f83c23c08d4a6479bb62ae8d56277a55a5fa8a6689548bf8f59946427994240398d24559936630888a980990e3f9974263788f66499566036835a4448e7622f5927111a039645d40627658d3651909e6509406630a6023288cae407903a40d8e92634a4d20c8a65e514910e63791b28ae49db39ea5190d8c2be8f590a2429966e64f994a0d898ca222a336276956e6458fe6959ab122e58cfa3a892fe64c591750398ca8cda3de8ed8d9a3259925276d0a259b98ca8cd89da5d2888a1119f4e9a2991663988f680e591711183b6593a6ce9c190be400a2a299549db59b98ca222993e8e8a59aa8143630af90a259b90a6652a3d664f93f6276a67e35398ca222a33695da4864978ffa9978362635831a40e9156645ab122e1aa3607e993199fc2be428a3d65d2aa060af90a2429994a8f58e0e3c0a67e4b880869c263d736c89ce8f590a2429a36665263d736c89ce651a3668f54e0336c901241489ce380a2e17cde02a7cda039ac4d56e2ee99158dce3726df6367339a36549dc05649d6b0b21fa2ca7886b07854853e84c6b0373e9d99aace1367c4866685e614712da1459a0cc3e30c8d3aa2d651f0eba6815d0d8c263797425a699358d2c2f695648bf650a67a22f4313501831264da602366a51264380e295688bd) (ReplayFast.packedGroup 6 0xaa7a565482d0a24ed513b35d8dd63768dce370a21a44e51af428941146ace5e91e517b3768dc235d8dd6373a21a3c0913b53d90a252550c303599bd3fbcdd63768dce370a8513fac3269944f3b869a186180a09d2cecf061044aef0eb831ea30444f0728b350eccdd63768dce37083b1101e04e6fda0310c4c1c641a8b9a0c4431b336a82d03dc4060c680f6524440711380f64e38406113803e00989ce36c83164d980f65238b9650aaaf28ab8b96abc8fe600f88a237687c2a59a6627e9443b53994d252b440710180f65284407113831a03d9366524938e4d78cd610193b610e94420c8902a4ed94924d980263758dda3738dc200c844662993fa521a21a52594d2a1a8d5e2738abe354909a5258db25238c2e534948228a8aee430443b5248cd63758dda3738dc20d1966633e948228a8b86111a2be10e81b65048f3e8868b3aa86a40a5218f374a094a5101c44e03d938e0c684065244e633559489101c31e25783ae0ff831a4d98dd63768dce3708cd6936a36e4a094a6886840531dcc824254c6788693cd2cce21a50e494f83e894e6f387e9253e0fa1fe87e9113cb32113831a03d93660098dd6376803a3738dc200c935e25393b66298442886949699a83f1253d4922e589ce0eb8326253a652828948d2ccc44e340831a03d88a24d9803a00c94924d79442a139666528a7ce4ed821a41a9bda2cc868e52141270498eaa9d04b333548abe2e58d5e0eb81c669fa58e319926d113c31a03d844e4d9481b2738db24f1444f3758dda3738dc2206844d29ad4922e1a78e523481b5248b862738db25238d4e3758dda3738dc2886aa1a521a7662af881a48b8ae9206c9ce36c948e30ba40a48781b662794a24ed906a0eb98ed113d48276483b388694950c6d17203d831a55d93b50c6c0f64d9831a4e383b22b3935d0ecc9ce36c948e35583ae0ec906a52843b30c78c750c6c3ae03d93660ec81c652194d64e394960c78b9a8c5913249190fa48883190ecd48633c881a4d7431b5208a2a0368b3a3e382610c4d13a4c791324918f2a25793022ce40f74d989ce0c483b248280f62cc844e4e18db24f6939a0c68dae44a8a6a398939129ac3ae3578abe29a906a4e94e633c08c874e093a12ccd3660c483b248280f645c83ae35789ce36c939a4e9a51641a912a42793a2535a9764e4481b2ff8d81113d17203dc3b24828c860c493664e7844e53c948a41a8abe0eb8d5e3758dda3738dc23558a6a44aa21a8ada5c253b944e4dc903a8ba9d9294c8e5a52c8fe603d444f32194c65978f0253b43b332183124d994aa11394c2110957653b83b23c094c50ecd5760cba78235ca84e228a30226281f64dc944e50d879a21c88f618e86ae06d89ce82894e20ed94f241a9322340a8ae407803e37687c635789c62af8b824c490963ce8f362068fee3fa927a4a992b245e83b248f91b653643b335594ee4748a6a2bb88b60ec94b2398846e3a8872a873481b273a0a25388d562af832e9e081b650d91ae2cc923e46a931620651af273a0a25388c6a46b93170baa4e94c4d3124c591ba49194db94fa2b9530d5764e754ab24b892252a444f0c4844e4e0d09e4e9444f3758dda3738dc2113a2194cdd09e4f4520b32193ca0c491724e04c87321920a42893d1482d20a228892a0eb90a2429933652f8026376803e370a65298183264a1945639d94f6a13903a96ea5321f0943e12a93e63f988860f49cee1f99c4d4cdd3662dc8b862e5a86e52da85e4dd520b0c4917742893a5321d0a235c83122288dda00f93a6a1384421f1945650f88721e6a0290c4c9ce3758dda3738dc24cd9576886831233590a252f94f636ca86e981928a5f58c86959a5769978fe6515903a9448f027274c870bd943d0c4d33655d948a3768dc23758dce4cd957688694ee30b8cce53c94c24d994b228a8dda3708dd6373a21a53b834e357802600c8c8651383124dc812e2e380da45d80063c08c1945dd37253c9366375803a37380325058f7a0878f3e0729d510c4d4f22289366375803a3738446789843a0c485de5058f7a1698f3e8044c8753c892e0c8902a321917648254c324b89ce2748cfa3a896662ab944e033832221f902a0da910e46c920b45f94352fcc9ce36c94e52c8cc0699244072738db210194ca2fc94c1101c9ce36c89d6101920a3c0819e539a7122c8520b2738db24dd95be2fce86e99444074d9803a00c822e2e581c64828406086a6067be94ae2fc94e5529cb7a9ea533752993664cd94be4d99336333969a50f54a74d993d24cdd0a2427906a4cd813e0eb912a44b91325f590fa529948a333969a50d54a74278d5e2738cf281b91de2dc94a64dd8db253694e652d9222a5d94c9529cd5e273a01e53594a653693622af8db229a95e9536c31e071ab1d529cd5e27394a636c8abe29a94ad4cdc9ce4f293ce36c8ace3c0a01e4f193364ef93ba50093ad535ccf275154d3303a64952fc9ce36c94e9522c9ce52254ab53c94560d193d9522cdb2)) (q (ReplayFast.packedGroup 6 0x10989921ab82861e2861610986ae4cf932a0f682861e3878aa3295fa35b8dfe0e08ad62358c9e2d7a62e30e8c363bc8e992b5c3da1168ad630f8c320c54ad735b88d50e0c4261ab89960f68286a3295fa35b8d322758d3e2b58ad22d588f24bb903e0b6884a0e084628d08315253d876253533f1ab8e32901532b1ab842626482861ab878a18ba7094c8ceda73887f21fe9f754c7c02a00e81528e648d73529076264446f3ad866a744a3d211b48d323588d1304c56e304503f40fa4894c4d3121c4874266a531355e871658552cb2849bb68d351af50792ca46b94154b2d2ca4bed58a00552cb504941a427941d4acd2b252594121c6935d4acd2b250687124dd52b31c587424cf52af5d49645272c0562724df30129d010bfcdf20bf41cf33681cd4a9c8728d1507b30f90794a3c03a9794e633548e61083c442083521f09aa94d019cdf20194f372758f35482e85a005517b189a81d05cc172a654d2305c8d210afc7121bf82bd44eccda93f50c72e0a8c142cc4464ab50af354a861387ce1ea50507b329a8a9409cd565fa4f37aab801535fd04242b4d7b2519c7934ad03638fa771344d0f243ea36e4a3a719334c4ea21a47b341e87b1318c9ae91840ef0d580ed304c0b29124b2302192ea2c7a6f29754a6b1b6a7790b8c2e28e548eb83c853281d483b20e88ea830852684748eb146850e881483b85ca13e14fa08120dc83620ea2e6154854e769483b20d9d9684c8556854483720d883a148852677b483b20d9dc214ca1e120dc51e14b852a775481b20d881a808851e14ba0c520dc836ac18536151a14120de07681c8552821481b143851a502443b2de96010e9d5065438ba65b643934648749074c1d27fe864a7fb41d3194863e80441cf2e398fd03dc44a42f401707380f600581d24ec4017005973a0e480f6516439303d8392074947d0e4c01635a839203d909ea1d8d6aa1389ce4e2947236ca06e5358b2251a8c12509946251794024d443930059366009803e00e80320e483a6a36909e51543a751594d65128b225118d8a4d28a2aa7c91724e1439300580f64d9832624d81d281b83925358b223049462517a9b64d4439303d947e4279471074d73a005c01653c8016524801607393ca03d946e4d98dd600e8dce00c89460e4948aa1d81d2a1d943631083c200f939eab8a8b60bda70a1189c12066890250143930f08026376803e3709076a1d94361ef88ea23c899634a869650184ae1e989026f09c5673c83e61f99c11074c1d2505822a3de9c01074d03a25da84e8c19d064f7888650d41cf55d80f60058d72a1d946d005d3663758dce45e881a0058f3607383920e981d23de843a1e7c44642f443b0748dce00c85061118d522de94d252e8cd2074941e375803a5758d7a4a0a40a48781b619d86827bb9fee1de85d90e9cd763758dda3738dc2abe439303d947d073c0f64a9917a20680163cd936642881ce4288f3e50481d325fa691073cdda3708d763758dce88689ce5258db2534948296fa40a29a401744e801648293d1005d36603d917a20694d2a1a843a4c48d5e4ac883a005948252194a25108a2a334832625a902a52992828db9262344a3a5005d17a20694d2a1a80f64d98d5e27190a2533932a52e94563548a2a334832624d8d7a4a0928a8db91b290297d6aa592ca8e9941e07481ce34483a61db926240983924e992fa21fa65e0da804e42c801645690c69e488361e782f652f439352e8cd25338d5235e928648c928290289ce115a0a272783920338d7d20ed4d220e8cd60c7931e31890a253394ba5298a2a4a0a36e902aa964b2941e06da9ad318c31e42894ce52e93e635480e22248c614c7c31e335834e0098dc200c948252194a228a8d525298b3e4a0928a504a36e902a4c21db92ca06da9ae5ab93d604d84a6038a47a31885521519d7920ed4d20098dc24c7948252194a24e38cd22cfa84e0cd94a6504a6324a2876e4f5a4c212a9b9a20e80ce396a4794c7d03a53489ce42893a636ca84e96e9c9e50f93e62219d094c4d4d24c494ba42894814c4d5d63cd443b10e8f3753390a2521443b534a86a4d9a84a3c794d23df8f364c4a40a4a094a69818cd210e53133c794d296f8fef42894b93cdd482523a5be961a605319ccd296fa40a3cd481b45e9312319803200e821a3fb8d7603d936627389d22068c1a33e8ea22ab80ce206931e4c893b1096d29a43f82594c7c9ce36c931e4c8c02600e8dc2a1d8f0612ba66a3f09bc2104531f2e5946251aa6064a690fe976817e3c193e9206c9ce36c8b96992881a0719f426fea876518946a277945d206c9ce4ef93b220693ba2779d32a1d4c674d98fee35d8dd63768dce370931e0718c654c7cd76308803200e821a4d98fee2e580f63758dda3738dc26fea21aa1d94714c4d3c24c4531733e8aa14c4c0f64acd47e4a9d0a2516527b33e8aad3fbd3623fb927a4dd4b3f0758f3e25ba65a2cf527b4d980f64d48b7a2738db256f802600e964e3f9a66a) (ReplayFast.packedGroup 6 0x288e2a37989f672992de293a40d050c0e66e783560009c3a34c8c32327a38a7298c4658e852a1569c7272c9c3226186aa3ef9cb62db97025bf8f2a5bc40e70009c3a122800218a9c39000c00272540cb01e9f55019ca4e04e4053194a9f9004ca62272400311d800271c8012726805272289b218085360198e3e032914a45091ce46480e61d1863a0509be2197818372d8c3a30d8dfe97a414338f9c9a72289b2233a44220785762259b9e0d59c0a70783e690f40e77079c8a0509be202e9c9a26c80e618e86da1d28f8e72d414308b823608f82466f19b9e72a806e02c85769fd40e738f84fe14185762079b9e225824a0d581866f140cb0149c8a14d9c9a18080121e88481019c7a2707800271c80ca6e780b20149c8a14d8012726860272c8dee121914e4398c3630c8c3e019807a0398a927d592ea0109caa2b89bc6050825206040670329b9e0149c8a726860272c8476729806601ac63610440670009c7202c805272285360049c9a1808dee121914a473806e0a483e67028066293812e0d38069019c05272285360049c9a1808dee121914e485800271c8c3a30da9fe0199cb672e8e4a97b40cb72c80527228536726860211d8c32033859e366848e12e8635014c0120009c7230e8c360149cb63928c126e78eba3778dfe3828e0e72c9cba3fc9ca5014c0ca01484be0009c723288c8a16c800a38f905d16cdc9a26d9b9e1509849014c0120009c72142856e15c9b9e72c805237b8e26a93915249f91ed032c5b212f9c9a0009c7226d80ca20a8e3e15c800a6e785425fd8f3e60e482b3288c8a41740cb3c78d3232780ca2db45b34249ca112fdc9a0009c721a89ca22668d3a34d88ee32986a610f9be23278d321aa8b6e72d84be16c90925ea45b327f895e7078b2a0719caa0ad95c912fda8a5e18a4a071876e56844bb2938a622999ca62c59ca9123c0520048536120914e437800271c8f860279cb629a9be1027c09e08f80e9061c3e670240e701e8c3296b406b26f889d000c002004c7f27264003000851230c85b245390de0048dfa37d8dee7299cba72c92ea2a69bc66e7805a0288d9603a80e629383563159c09004c002004806a032c382707406b16c84ba2099c9230e881e30f87c672688a245291e6032401320a9bc6004806a0a49c1d01ac5b212e88267248c3a2078c3e1f19c9a228914a479806a032dc8a26c8602241406b004851216c8186729806a6f8848e72d800212e88267248c3a2078c3e1f19c9a228914a47986b22429349004c51216c8186729806a6f8848e72d80a612e88267248c3a2078c3e1f19c9a228882a6f1914a479913e43484f212c8c9e3299b9e0328a16004824208f9caa7079c8a12f8fb61e2890b1798909004d32a0044a1730d8c3e93d44bb7269c1e20a9bc616c8186729806a45291ce44f84f214489b622583e670283566e782924d89be2029848e95184ba72d9cb218e864e7228fb2161878d20ac82a05d8d3a30c8c3e0fd83f201c837e0c548a701c8c3630c8c3e0c5980a62b837e041a95520ac5b20619ca601a914e43790e6000851212c9b9e0288d9603a9c1e6e78a5e72a8d9605d806a11d8c32726860e20a82b60e095be6f889de051482b18da815061d15249f914e43790e6000851230c882a6f1805a36a9c9a18388a66e780a236580ea2938a162b88185229cc322a69cb238a8df272a88a6293a731229cd3230c88a537ccc322a48b122854d9708c8d9536ac002144807a0239b9e70280a20d5932a37c8d970929be2707838272248a763a8a15004c012702482b30c92e916cc82a1448c32365400314484b230c8ca2329886a16c800245691422298d9737e9ca64ba9bc69dd860e72648a7000915a4508ca232984b221a85b220aea4a1e8c0620169c0a6f180130f99c1d000cca232984b221a85b2728882a1448c3200490d244f800295184c672c8d96a92806a0149ca62a69b9d000c51230c8002028aa4aa939b9e37e9cb22a69ca516cc7ceab29c91004dc9a728882a3288ca612c886a1448d3a34d8c3a30f87f223b87c672488a616c87a2004a3bd12fc4b234e8d3630e8c3e3288ca618e936623b886a72887c620a9c9212f88a636a87a14d9c3821ac9be29e79cb54d8c06e30d8c3e054a9d5242c9b6242534b1e0878a1619cb237b8e2a3df85129b4aa4d4cfcc8aa40532b14580521ff8356a00aa494c7ce2e9e7916b45a8f414c3cdb636e8f694b0cbba2f09b313b6cc323524b4b00c803a08548d7332a3250e0c6ae10989920f095fa4b08b4a35b838230ca8710e0d2c23f084261ab89920e08286a32878a1e38eda235a70a4c7921e189930e16548d710982861ab88d6a3283154c8d3222ec8baa57653235738bc26cb52c31ab828610995fa2648eda118989636086ae235a8ca0c58c8a0f090769c2a35621792c13b6c4261ab89960e0a2e92d5cd6e3278b563524ad7344825d0e0cfbe0e0494f3b693227389f6e2009fc11fac94e1faa0f9235c02e00d82150e0c6ae))))) (q (q (ReplayFast.packedGroup 4 0x30e8c3230f8ca6322818223b88f21ef881e2119c7272589b21209bc612182ea123808a0c59b9e3ff839a115824a061859a11695be1fe81425709ca69598a5e03b448f34e8c3230f80760c5848b0df83f1121cd3a12083f5060cc3a30f87c206084827259bc67249c9a0009c3a3288ca61f288660619b9e01d85663ff41830609bc6120c0029989c39060cc3a30f87c27249c9a0009c3a0609b9e01d8ffe1599c7272588261f2800270e80e605d80763ff850a7229c9a1828d3a22983f5060cc3a30f87c27249c9a06081870399c8a09280ce05d9c9a0009c3a34e9c9626c83f630c8c3e3298c8a02283160e6845656041831f29c9503bc0e6722824a01280ee72c852202880ea43584f213180523888181050c00270e8c3a30d8c3202492de442a42e3bc8e8d03bc0e67228522028800270e8c32951916643780ea2938a624b79ca5039c00270e862a0009c3a050a3ea0399b9e0009c3a050a41a702804e142856215f9c727259cb20288e2a0619ca629880ee43584f2131881e209a3e67244187000910a70e41430009c3a3288c8a72e8142061857e4164187000849e70e414372580e66e79c0a013800270e8c323298c8a0d58396050850a158857e71c9cb2) (ReplayFast.packedGroup 1 0x120cd0275341871e6a20d060c93224e99b1050d02249c40ef1878411039cc323278c8a7d5a93e01e8ab1000dc9a0399c8a0009c3a34e8d36)) (ReplayFast.packedGroup 0 0x123cc3e62a4487a208015)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,14317174956040),(2,15828877659785),(3,32139221164),(4,3699591022661129),(5,105667),(17,219929),(20,20218437193225),(25,11565311005257),(26,12117487982636),(36,28507736741),(39,4758337853920645636),(48,2273100658525699920039),(50,28507736713),(57,15971293173957),(59,44911148),(60,9293627408785417),(61,30248103583),(64,7085410270913161),(66,27019784839),(73,27028968089),(78,13766483845257),(79,19662509981209),(80,307630154724473049790828578),(81,4830535838628321796),(85,17209720642187),(88,6133165420781190),(90,7261954095783558),(92,27702433451),(94,14112633700895),(96,8456221539728951),(97,6266949333970485),(100,64854715),(115,2784586084132881),(116,8385585190298159),(118,941559976954068737546),(119,16172475043465),(120,11016496292491),(121,3500961110071516806),(122,7296516234747524),(123,41755271),(131,27824829063),(136,14179607584911),(137,49903274),(150,12425583190874120),(175,23098318353),(180,3588920376148969138697),(181,14590177782404),(184,32932193947),(185,12875144177811),(190,9714466960714244),(191,15721588245),(193,28639302790),(195,41759284),(196,5174608563396165137),(198,389390747597729639674444786705),(207,8672011197443750),(208,13357121612429),(212,6732745409637518),(214,19248976242696),(215,389390747736080220227266423816),(216,2290928897293041177),(217,785376304128700459016),(219,9857681042977288),(224,25682068111),(226,11635106588817),(227,28641145489),(228,7065589270026147880),(231,4511425012463392410),(233,4042272605250820632),(234,4510191635828126863),(236,32271074880),(241,11016496293518),(242,14246448278667),(244,23380216818196),(250,14868009003144),(257,6697285622725691),(258,19662099985430),(259,19662099985422),(260,88108),(261,1043558275920834343441),(267,6238580965450381),(268,13078217176214),(269,25543392910),(270,2217325329197302061584),(271,13078081645710),(275,6020684891277516305),(276,32405536401),(281,20075359784997),(282,529930735412725432733193),(283,2001149307240846345),(284,51726893),(287,31590016667),(288,64056985),(289,100027),(290,10603373861001),(291,55407795),(292,8142874722520726),(294,14315832778760),(295,23129574037),(304,1034912775655315754502),(306,26757124263),(315,8139638313653380),(350,15691842407049),(362,10488934797694474),(363,16524812836011),(365,20493313791503),(366,1921889121069324066347),(371,4331491723435663002),(390,14041767813261),(400,4186037186293948975),(406,4295286040600321071),(411,16103756617357),(414,25010198699),(419,7223873149877777),(433,7588219999858734614),(437,2309849608439075244077),(455,16515803979825),(469,529828537933653616107524),(487,25146769041),(489,15348108705837),(490,8174891275718697),(492,32812922551),(506,32795871285),(507,12117486934573),(518,15966584522793),(523,13352958760068),(524,3500433344756781188),(525,15966584508457),(526,4186670920545378345),(528,10915890115400217),(530,4006810751191576243),(532,30254932128),(534,25549431974),(535,17208109275802),(536,16930540709017),(550,14311925770760),(556,13079559566899),(557,11052161512006698),(558,109243),(559,8670227180915862),(560,2898338761683200924186),(562,8528661293389968),(564,7825388855981739),(565,11970670339856969),(566,32931145365),(567,8811376984807051),(568,25550480554),(569,16105367230107),(570,4185192337487710217),(579,32936921749),(580,600638190227451559449),(582,219935),(595,32792193077),(597,3357086085000224287),(604,32944803010),(609,31319215759),(615,25547587649),(617,125157),(630,24607806111),(634,14320680391304),(635,8811376986659482),(636,13689750181400079),(638,156453),(641,2021521471400058893),(642,16798347274957),(643,4006598269088651418),(644,15696548434117),(646,15695473642116),(647,8458834767292481),(648,4902736579635454472),(651,32250053136),(654,1996074744839822970500),(658,8457046042902586),(660,7931148401453197),(666,32122162831),(669,16521154046016),(671,24603865748),(672,4512023976262841487),(673,8460291593298569),(677,16383207117454),(682,15970888681608),(685,23441671205910),(690,14388450632333),(691,115345),(693,896110424189441416204),(694,174873),(695,16108059989642),(699,739295614445572338193),(700,22825623914508),(702,27295046827),(706,2309849607961800417421),(712,8177094602594952),(715,11759152459977801),(716,2236387737540340319796),(717,11759150178276366),(718,123436),(719,4475091802676767),(722,13423693340815),(725,17207704499343),(727,16383207118022),(728,14321487285390),(729,16383207117966),(730,16383207115918),(731,16383071587470),(753,31998188233),(756,16383072362129),(761,59088529),(764,32263430228),(766,12874072276633),(772,32124522121),(786,41759374),(787,27556656273),(788,11970670340647444),(789,32935873173),(790,32932195507),(791,2309632237054532589101),(792,5480325432886974504),(793,7572182309449),(796,5766898775895075376),(797,13449173914909719),(799,13696692466830),(801,16518886752792),(815,22722979975),(820,8671255282409110),(824,8601510926979756),(826,5047133657292357145),(829,59089049),(833,8811376984795789),(835,2649236575264828042257),(836,9612010123181582),(839,14645441341439505),(840,27291900075),(842,60640921),(849,22053726261),(862,12806283623967),(863,8140465103265430),(864,59093200),(865,2092913038010362900),(866,63292049),(867,59089056),(868,30255718560),(870,23129511976),(871,7895474917122637),(872,1876493624525727752),(873,12886153900104750),(875,19662509981206),(876,109252),(888,8177645703238280),(896,213),(901,4475092473757201),(903,7473476685619369),(909,8213862748890262),(920,30115936845),(924,24754071572520),(925,213845),(931,8530729728574633),(932,33215075522),(934,16661581497513),(935,2291915846417923609),(946,16455554409626),(947,59093152),(948,32123213455),(949,17273598334602),(950,17209721459866),(953,16662520235181),(958,8531210906737346),(959,1876317633397928465),(962,8459669328920593),(968,14663328801414),(969,16517127503926),(972,11759356201950734),(973,14319869312144),(974,3753199043803634218),(977,4041781533458072127),(978,896327513966534466572),(980,8531211577296047),(987,16524813884583),(988,32275012782),(989,13352152929414),(1011,9893142582298644),(1012,23666966573),(1016,17212950832818),(1018,1750392832941375002),(1019,13770093269057),(1021,46485669),(1022,221977),(1023,44124804),(1033,2996179539890708),(1035,14252498297486),(1039,8706651596096695),(1044,125160),(1048,125033),(1054,28368793254),(1061,13449173917031486),(1066,118983),(1067,3418735600738828),(1068,7331704637039246),(1069,48846477),(1070,7154040715702963204),(1071,25146769567),(1072,4902735616621683214),(1073,1425851493430864913),(1074,5388629661773728772),(1075,15240887951174664),(1078,49102996),(1079,207625),(1080,201485),(1082,4151347050742374042),(1083,1034911610443835118084),(1086,217873),(1087,221969),(1089,30646815373),(1090,51730597),(1093,3897946379811885190),(1095,5047132006406958088),(1096,8811376985606810),(1097,25543124622),(1101,44911236),(1102,5918588983300076040),(1104,201509),(1105,211839),(1109,64611017),(1111,63279799),(1112,2092665373828857369),(1114,5318195852086909998),(1115,221993),(1116,115353),(1117,13420724519448),(1118,31319214733),(1119,5588619562386745881),(1120,32809005250),(1122,217903),(1126,13353093505677),(1127,3429002803709505077),(1128,8460697057960079),(1129,1549749397164411139404305),(1130,3027304756852862243336),(1131,51207214),(1132,211767),(1134,215863),(1136,64598121),(1137,32139219112),(1138,4458193195590845616),(1140,213819),(1143,59093137),(1146,5047131455040531473),(1148,208751),(1152,109239),(1153,24202299085329),(1154,32263462030),(1155,201541),(1156,64072388),(1159,11978432912009),(1160,59087561),(1161,217929),(1164,213837),(1165,217933),(1166,25146769038),(1168,7568867561991580686),(1169,217935),(1170,59878082),(1172,12874072276630),(1174,14588969297037),(1176,7444104811786046486),(1177,7732335187937758230),(1178,7588219999861902358),(1179,7516303143849202714),(1181,22279223282185),(1182,15969948371080),(1187,27553502854),(1188,14252497773196),(1189,8495816743920270),(1191,3752846776486359593),(1192,32260022326),(1193,4472889954560543),(1194,1792763079078311431300),(1195,6556823548624430),(1196,16518892560433),(1198,203625),(1200,4330647011117537297),(1202,8670227448565957),(1203,11793097599259660),(1204,217969),(1205,1984826306456751172),(1206,27836909713),(1207,28506688165),(1208,15696548432516),(1209,4403972907420982416),(1210,55675533),(1211,13356179985540),(1212,4439367835568378503),(1213,15695473642133),(1214,63292099),(1215,8495405637407428),(1216,13449173914914366),(1217,32808217236),(1218,4087239075467788),(1219,32275024558),(1220,4331348918165078577),(1221,15970888682692),(1223,1035021001272032513551),(1224,4042416641282449992),(1229,13421534020126),(1230,32405548713),(1231,33611420826),(1240,28357499529),(1242,27831131807),(1253,21381064849),(1258,27824827537),(1275,32810053831),(1276,11759150178277958),(1277,7330466345558057),(1278,27556394129),(1279,32403189417),(1280,1533938095216669201),(1283,30247050911),(1291,11759150042456590),(1300,17211468653755),(1305,3429003009732931125),(1314,30115938388),(1318,1705439627506012945386500),(1319,12531013865093),(1321,24202298039885),(1332,32399263377),(1343,128213),(1346,15283963393696),(1350,2996169743511343652),(1352,123605),(1361,25146769049),(1365,813190783305485917192),(1366,9857678894707220),(1367,24603868814),(1368,59093151),(1369,63295192),(1370,188203),(1371,4330008609187724831),(1373,115359),(1378,63292111),(1383,896327513761860304401),(1385,25144679071),(1391,28491950096),(1396,8458432946446417),(1407,3194717643629992585),(1410,16523727811217),(1411,2093335253306593809),(1412,31319218341),(1419,4293623424367744527),(1426,8456848767274640),(1427,125115),(1428,2092913033848825864),(1429,23130361487),(1430,11547633910583816),(1431,58820209),(1432,19670831480345),(1433,29042241183),(1434,61164169),(1435,960818743487814443528),(1438,3717098623224259087),(1450,1959036363857531794456),(1461,32791144501),(1476,33213237442),(1481,3031982555620200478),(1482,4416522781552033305),(1483,16589230019214),(1489,25683377307),(1490,2784589441151505),(1492,6556823548625471),(1501,27563743904),(1503,6885977045511994415),(1504,12806291751487),(1525,215833),(1526,12004203831792708),(1527,16789606004789),(1528,10105484690102798),(1529,64039052),(1531,9856644067895313),(1532,125083),(1555,2069753493726794387496),(1556,4438098926141783190),(1557,4367730937608620168),(1571,4006598337808128171),(1572,1034912703362425965071),(1573,59091664),(1574,2310066203854308979853),(1576,4439367835569164935),(1580,7189451021032068),(1584,4331669022240219273),(1588,896201024909645196305),(1590,8389854532038313),(1591,2861373216079452843029),(1595,7444245754626742810),(1597,16383207118025),(1598,109209),(1600,15695473642125),(1624,8811376980613291),(1625,55941320),(1633,3717098077903404559),(1676,14320680915592),(1682,7930736219359372),(1685,4512127327263077525),(1688,8457046172921375),(1690,15408354591284),(1691,4903334301642531342),(1692,52784809),(1693,31191304328),(1694,7893819194637855),(1703,4330717391811289658),(1737,7262026296771153),(1759,4903897251461734926),(1761,16522793246798),(1769,16448426692230),(1770,16035439792272),(1773,16864779538629),(1774,25543392918),(1776,15348108695597),(1781,3826243860245809688),(1783,7857819604278831),(1785,23261688977),(1786,15348110280749),(1793,15346493843988),(1795,17209720673467),(1798,29976772673),(1801,45700749),(1802,8809174867198106),(1805,15348109232169),(1821,16448428265639),(1823,29979405375),(1825,6555167814090295),(1827,14321486209675),(1831,7473132550814789),(1835,7860431464978981),(1839,16039736072329),(1844,2309849326418641061936),(1854,5851883828957705),(1860,10351839440555529),(1862,7859195341732909),(1877,7442766772962079761),(1882,3608518558708175368),(1883,11757088458445326),(1890,14311925762056),(1891,8174203805159465),(1896,125171),(1902,21515281035),(1903,4294123993434185224),(1908,8460291593556135),(1911,33753516226),(1914,5047133655674399752),(1924,8177093504442433),(1925,24603865736),(1927,2143575159334322085929),(1928,9856648229432337),(1929,45432465),(1931,1625876452191730672140),(1938,43330093),(1943,12117487982637),(1944,3356882414049760301),(1949,8174891000975405),(1954,21515278981),(1959,7330053753970733),(1966,8174891812573229),(1967,2253679091003568709677),(1980,8460429710954664),(1983,8459670142099983),(1997,12254120538165),(2001,8458292549212309),(2005,28507736708),(2006,16034633436815),(2010,17273598859435),(2021,12254117392437),(2024,3753268998083473973),(2025,16791486146613),(2029,15966583996457),(2044,16524141238317),(2053,4187445390393037476),(2055,63292105),(2057,1533938093874491912),(2063,5590769657777778198),(2064,59089095),(2065,31316855428),(2074,7444104398663094806),(2075,115408),(2082,63261316),(2088,55937177),(2100,785159744526801973777),(2102,3212766661833941013),(2103,16379169266741),(2104,6203878411358757),(2129,1755653094604706176553),(2146,32265819813),(2181,7330603511881781),(2182,8530729333014641),(2183,6556823549197974),(2186,64590505),(2187,31317641865),(2194,22348889886760),(2215,6020790444393520654),(2217,32809535682),(2218,30646815381),(2220,16383070510219),(2221,19662508932634),(2223,21516594318),(2224,32541082797),(2225,32541088450),(2226,9891283660206128),(2227,32125832847),(2228,16589229743775),(2229,13479879285156878),(2230,21515021448),(2231,7189451020506249),(2234,60911257),(2235,13078217176217),(2236,17205419663021),(2237,13081845258906),(2238,27836912270),(2239,59088585),(2240,49888921),(2242,181077),(2243,2291915847760100889),(2244,26078940292),(2246,59089097),(2247,24202298038801),(2248,4151347050741060762),(2250,2272847611142675662896),(2251,24202299088921),(2252,15489719176334),(2254,115360),(2255,8176609665829017),(2260,25010198159),(2261,33611390603),(2262,5174431337616544794),(2263,25682597543),(2264,63530651),(2266,27967135809),(2267,211743),(2269,1959109050166869791292),(2270,33604335282),(2271,46485157),(2272,16861283309733),(2273,27295045803),(2275,13352957452941),(2276,45174949),(2277,32932193938),(2278,13351479479428),(2279,16936179691174),(2280,2093088959872381460),(2282,45173380),(2283,23128785036),(2284,16593392079502),(2285,32812413122),(2286,14179607584389),(2288,31317905573),(2289,25009673866),(2290,23399061130),(2291,27432946341),(2294,4512023976263627919),(2295,64086697),(2296,3175323067016826405),(2297,16860746438821),(2298,32928518309),(2300,2021310365301481487),(2301,2143431396337335214212),(2302,32932193941),(2303,125079),(2304,43321389),(2306,211791),(2308,31599469722),(2309,32928516740),(2310,32928516757),(2311,14538715573272081),(2312,144145),(2313,45173387),(2314,203559),(2315,51728549),(2316,44124717),(2317,44912805),(2318,16524812327084),(2320,15828877659791),(2321,44124813),(2323,8460704588861608),(2324,9857679023157780),(2325,2217796524988496421000),(2327,32528492167),(2329,44911243),(2330,16731107871918),(2331,16522784858158),(2332,109204),(2333,13839362495620),(2335,25145463962),(2336,16383207119558),(2337,11969020535539732),(2340,16937801068745),(2341,13356717902980),(2342,185137),(2343,60928183),(2344,32543984834),(2345,416168888682548992158728),(2346,1921456566119264700936),(2347,8178677569393288),(2348,8811376985584781),(2349,8249116917346498),(2350,16035036089990),(2351,46487183),(2352,215881),(2353,33736451730),(2354,32931145362),(2356,33749059778),(2358,19662099985433),(2359,8460291861991589),(2360,128229),(2361,2273154701721233337481),(2362,41759380),(2363,3681986010541005449),(2364,8670227180917398),(2365,13351212358278),(2366,2068796686128627630120),(2368,27563743892),(2369,5921439235773062),(2370,1922070432198116286472),(2371,16524813914798),(2372,33081647817),(2373,38401764895),(2375,1587452561877381652),(2376,28494080647),(2377,7472853366680201),(2378,8177645567419016),(2379,1071787896534284404744),(2380,64612505),(2381,64604888),(2382,7047339814490758),(2384,4439684908055106198),(2386,2309849608442834131588),(2387,28600345604176),(2388,12599194104974),(2389,2309344500429298928772),(2390,1533938094001367048),(2391,11704364718605),(2392,7365372880950404),(2393,7984500744212),(2395,2092913038017704470),(2396,171807),(2397,6677218756628),(2398,6026877271229082641),(2399,7047339143139972),(2400,8459533264451244),(2402,33193800328),(2404,20574709896),(2405,16383072373902),(2406,95861),(2407,26749511816),(2408,15420044120080),(2409,27432946313),(2410,6837815472627332),(2412,7189454645172868),(2414,33080824473),(2417,16864778488452),(2418,32812401817),(2421,27432946308),(2423,8812267649719962),(2424,30645766701),(2428,23450402700825),(2429,10071464107322385),(2430,19661164658193),(2431,16589363972232),(2433,47270111824),(2434,31591069338),(2435,4902736167321215502),(2436,23376050819604),(2437,64086705),(2438,16593392081550),(2439,16589230792334),(2440,159513),(2442,5047133655950176790),(2444,12875149955734),(2445,8388132652801695),(2447,4902734448390578702),(2448,7047339142091398),(2449,4348694951190141064),(2451,9855477985060881),(2452,1750392832935080982),(2453,6591733041797770),(2455,9857680237408788),(2456,84621),(2457,2092666197649927188),(2458,16580758279300),(2459,6677218499084),(2460,2039292057778137096),(2461,65635999),(2462,11970669802986004),(2464,55394456),(2465,3429009538486660661),(2466,28494080651),(2467,30252810385),(2469,16655259887259),(2470,25550480538),(2471,11759150178277902),(2472,4331880128472752271),(2473,185097),(2474,529874654793837889986564),(2475,42024596),(2476,25543392915),(2477,48852147),(2478,5588936221332890646),(2479,19735533101081),(2480,23261685905),(2481,22187944069),(2482,14321487258247),(2483,12874072276625),(2485,29968112265),(2486,7259957204163206),(2487,6837401410671753),(2488,13354301989513),(2489,42024588),(2490,14501465305652232),(2491,12117487982656),(2493,27702433418),(2494,4294759445659458692),(2495,3754291407953403012),(2496,4439931887864602281),(2497,49102988),(2498,49096844),(2499,3428728063509945901),(2501,1985002155293291025),(2503,31326309001),(2504,16448965138603),(2505,3068228997557279244),(2506,30255718093),(2509,3428939870628241453),(2510,16522659831949),(2511,6203733590430247),(2513,7048439730082438),(2514,25140471953),(2515,16592452820682),(2516,13766483585673),(2517,8458432946422353),(2518,7895344994361935),(2519,32530851479),(2520,1750392832942435871),(2521,7473131847715392),(2523,14934711012484),(2524,64606361),(2527,3898195765886259332),(2529,16454610150060),(2530,4042487288117362728),(2533,62771935),(2534,6555846821302303),(2535,20218434833935),(2536,6489096157701104168),(2537,9293627406424585),(2539,7892863564402704),(2540,15415749136400),(2541,3418735867608593),(2542,12803062398519),(2543,5915381028638751),(2544,15419379319336),(2545,58540097),(2546,25145466541),(2548,12805221734031),(2549,7472843820673088),(2550,7892384429972105),(2551,13971570371726),(2552,6548699725979167),(2553,1884997222759372233348),(2554,31320526473),(2555,8385998717784711),(2556,16036109831814),(2557,4204719950711295108),(2558,16523738585260),(2559,4331669296446003368),(2561,31317904009),(2562,19662107328025),(2563,5922332856618116),(2564,15348108646925),(2566,29976239749),(2568,12805221734029),(2569,3356741605425482884),(2570,5922471102452356),(2572,7860431487017005),(2573,4509874494505825421),(2574,4438098926140472470),(2575,4042272049052555840),(2576,14041896524423),(2577,29851489467),(2578,109251),(2579,29847547545),(2581,8456225830493225),(2583,14320680120977),(2585,16386830994574),(2590,4087238671737356),(2591,896327230841352891409),(2593,2092666406639524369),(2594,32808217284),(2595,1135567161026332116225166),(2596,7190693751373968),(2597,32794558609),(2598,2217217242806245169680),(2599,16589230019247),(2600,9908640835600),(2601,4402422449830132796),(2604,45432971),(2605,14590044352658),(2606,25146777261),(2607,16521854556304),(2609,10103418794548232),(2611,25144148113),(2612,2217904611242115932302),(2613,28507736725),(2615,8458418553920064),(2616,3717519052608643599),(2617,6361900659477586444),(2618,4902736442065960465),(2619,19661701529113),(2620,8493755160682129),(2621,4330188732478023726),(2622,32927468164),(2623,2263101257084310198922),(2625,16864779537037),(2626,8668436842228871),(2627,125163),(2628,5921439236297348),(2629,29175148210),(2630,14590714915474),(2631,1755616225094547553809),(2632,29173310630),(2633,6274920389828629),(2634,32529540757),(2635,6132957785692806),(2636,297648173314057422785008925744),(2637,30645766805),(2638,739186787666307326478),(2639,28507738309),(2641,25543126158),(2642,8811375905826458),(2644,2217651881690699473551),(2646,3284824958128168584),(2647,14252218067590),(2648,7824836412650645),(2649,65874060),(2650,11911330875537),(2651,16383071298190),(2652,4331348921386304049),(2653,7516303142908893722),(2654,5984762471740103185),(2655,6838367108799108),(2656,14044990873741),(2657,15489718126728),(2658,30248098449),(2660,8178677567555720),(2662,1425851497592925201),(2663,14959691087254596),(2664,7519155002404807706),(2665,17205015961261),(2666,2217650432795264442897),(2668,16383207115931),(2670,24202297252425),(2671,15490927663776),(2672,8812476094559374),(2673,7472851218407561),(2674,2021313870263504390),(2675,2310066203854309004941),(2676,2995146326294041),(2678,53297292),(2679,6130748004005407),(2680,1016014860589587770385),(2681,15829951401615),(2683,16589228957329),(2685,6132534844603928),(2688,2143575159334315774473),(2690,7048711098106429),(2691,19662508932622),(2692,12798751177261),(2693,8458432382542400),(2695,12186873528364),(2696,4439684908055109270),(2697,14252499100335),(2698,2093088959878151705),(2699,32366428212),(2700,8495819967505038),(2701,21380014734),(2702,28325467693081),(2703,3085761198471752987665),(2704,2310138260894551432240),(2705,19662106279438),(2708,1984404021099373064),(2709,1126029653132766202377358),(2710,16383072373901),(2711,8178672192017060),(2712,14593667700875),(2713,49031693),(2714,16593392080073),(2715,11842315641361),(2716,7256652344754193),(2717,3537025986808805417),(2718,7257889295340096),(2719,7438218999912997),(2720,3718009644050841617),(2721,3718012876016095296),(2722,4902735617156455436),(2723,3428937933191396881),(2724,25144141969),(2726,8177302104280260),(2728,9857678891561489),(2729,19662099984910),(2730,14536653850295825),(2732,3176526907431739439),(2733,2236278239849455100552),(2734,4042487003575779345),(2735,15902170780814),(2736,32927468181),(2737,11965929646111),(2738,55405747),(2739,15970888682632),(2740,64605897),(2741,8178672192017032),(2742,14592597373077),(2743,15903244784324),(2744,28505354389),(2745,60935896),(2746,6204360818235524),(2747,13449173369910831),(2748,4088064381053465),(2749,8141842048179854),(2752,2996169743513440806),(2754,345333391439435594476561),(2755,813190148403008123929)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33455,get4 s33455 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33455 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x581fa3bc92095a6ddc608c9f1159cc94224b97553a3ceee8b08e8ea6456471c49801575d5d644c563b06092a158cc0da0379641567cd52567562f435a6f9076c7d207654472749445233d032233528f00a928d526cae28dd541b2939d69283c3c22834063018949911ac53211a519b333ab0d3d1c4564664aef2e08aed0b4d41a3d141db14a82d1053c14e07655fb37b989157ac0cea80545341f94513bfc92a8344b8f2e38efd4c7cb2a1a0931d575d246530557b0369df9555c88a0d6514f3cf914d541cd6e410aa2153acb4e33054c32af94c1511cdc23769445539c772104530727489d64c154df891a19619d9f1d136c34a1368865536d0a268a54d70058bea43554c32dd9d6d52fc8e29a588ed4e8d3a281554af03588920da54ab1d0a9a90b1dc8e0b1546b2d88015519ce7a3f254632fdaadd517ccca2dd95550f1c3c60b1544b87989be88e4ee740d90323b949232489a362499969248c9322489979511cf52275a636005543b1dd841103cce729a980f150bcea24bf541f3a88cfa4bf541b250892e65c54174279415218d03a218541742999ad504e8663074433260834610c540b033a6e9501c94224e96714fbc4de16353eb3978a794f9ce7698453df44987bd4f6df1258ba1792c0cb0235253c780e89be80653c3150a0b54efc75a10453bb1d0873a55253a36a79ac66a79aa26a78b8a6ac539b0c8887e24ea4a5453c1ca50b45c718d85c66154b7f2dfa69d433c50e841439b45380e243392290ccc3320e653932faa8f13deca363de538b01b8aad4e1cc1e3605383223a64d4d9e8d2308534b34f90854ceeaa298888414cacf161044a0b0eb906a2578a093bed4ea0104ee301b812d29dcee23be4a1f29d8a1d4c1cb6e0054a774288a75287ca1e6c552af6bb9b6e4ab97b642895766d952af4ab9b664289b6d4abdb6e45c96e64c19b6a33c92ae3b3a06e8079a5e1178be26ca887e56f974a6d653074279b6d4abd2ae2b395bd4abd5765ed92ae1d0872a2ce9b694abc94681b8b724279b6a807933a2f89b2a6199b5a03781c6aaaa6e94a5d232953527f1469d9546ac172234514f33680e246a416b05c8d4902fc0be3278d4a2d58169452ccfa04b511799891160b282c10b1c4460b15117998a6de0b04d9b79786363664c7f3d5aa310b2c0763ff42c707e8bea31f82ca3ea82c50b2c1fa3bc8bea44542c70b2806e0b14873452888a21c9631452d82221e963531fc1fa2fa8b664a58d4231f511707e80429bfa7de9b24ff33fc850e145927d3cecf3a44586021819ed9445debe87e4f3b844a0ce1829e7d33fd27287e85ea86c4a3b7d88812833438f3ce838e17d91490e3d14e841411f065811e33f91160e38a3949fddc617d9da949cc5f6180880a7de4c973248c96395521786b865e7c251ef78f9d3a0d59ea543bc05643b4ef32758ef1479e1ea7ac85fe86051cf3d68f5608a51679268751014ddae86b805284a515b74f9ed60149e81454c56a38fa9e5453cf3a17ba0c1452e1a617aa1ed44fd0e644f85f61809ffd44fdfce17b9fc9439dfda80185ea80650d727489d62d7801539fcf5a39f8fc9434c15a177505b32493ed235cd5623550235aa96a5405d016839a19617aa1d1405d01685d8602823501717d85ee82c500b41b900a4214ff33fca12a17aa1353fcc60217da1253bcc9d23bc80153d4cf5e0058f51357cd5ea5d4fb33a0a4d13e1cfb23e19f853ece9263e1cf861fd87d28704f877e287ca7e0464f193a1293bccbea2d84e1b340956625c8e9294c4df7056a825196e3869f485d29c8865a05baa4137cc5a6256a17d379c076a01a4164144db73ae8fa29434dab2eb986d1f9cdaa36d9f861f9a1bd36dc7fe1f39f8136ae0b28369f61365ce7a25c4d473869105311c56a8f048b32778b9e95d45bf16f841121ad54e554909a55247d71f5886a22ca3fa351486b21a87d736587d680b8c461fc87fa7f4aac280d47d71f387d61f287d28189fdaab09f51365e03a80a9f361f787e27d3aac28124c4780aa02e1fd9f49081c2068ac4b17372a4692a6c8e293188ed22cd7de22c880e1fe9fd522ce04a1fc9fe921ac86a5b5a396008a8f921ac08aa4a8dbe12a440710188b221a88aa8004a9388ea0fe2a488021ffa26e8fe9fb92a4e23a83f87ce8884a1760097fe4269805282cb5e2d88f1e06da2d6425425b096a605280c87251949ff1768d2217583d635249575d492ae255894a2589785255c9565de49f73a690510dbccda93097d60db8a6d272d5e26d081c65ec49b342489aa693499b17e85fe714494f36da7f911bc14a14585fa11b490b6d389de6e249076b49b2e4289b35233d0023f848a733e8aa5227e88a2828a023074897253a92a1fa486b22ca02d130ce2a37b84c112ec4ba766482b1529fd91e8c4de21a45a3168817617eaa1e9bb418721e81851d2c77a104474708c9d9912ec4ba85845b3405930514dc08a81144f3199867685944c718d9e5e10444bf771853287c44bb152a079) (ReplayFast.packedGroup 6 0x9b9ca116bce4a1b085ad485d2164f65ca738f8e4e34aa22a4105ca302e8426a4b4553154a1f2874855a771453b14ea0b6771854a87c50ef7719f1287a90ee87c592743b9ef5255c95681358d763599267715c8b2569b1d6e7d0ee7ca59b37229b9d1a1c68666c5c9b149848120ac82a7595c977bd8242815569b8ba8d2a14152f376b92f2780482b20aa0594bcc6724bc423f08f9699649d92687b5907641a019724ca628929275723e2620939ec54bcd2f277c5c8b7229ece08c9f29722c24e0909e314bcc38275940af02b92f1095c256aac58a301da8f90dedcc6730837914ac7568414527411904a93998a112fc4be149852277f451f14a85221479de114addc614aa1d10dec37a8065c7b144850e874596b546996a82d404b028804971cdb6e3f18e69715cb6e3095c3f7599e52093a05566cd09266c5c3b3398cfa4b75997665909a6635c336de9af64289b71707c2b66f65c1312e9b330aa9b31702d846610909a6124f7b33eaace3788f79700c4569a25bfb34a9bf74178cfa04e529f4a7a23d6f8cc2a3a1a4556f1dbc677e5bdb7fd9d661459fd94c8cbbe4c85b6f6dbab028525b6f6db851673ea0e56dbdd821449de1209d56e4a8a23a85588268885b67859a10e1459e0168cd0aa68c57ff6d99b6d39ace6a5ffa242144a1096f3df021459f056f1e106145a15d1a0e27a85686827c95b9f77e9d3e08e9d49661d9868575a5f6979e016e6db6689d9b6f2999df56dad84e6d9ca5a2979dfd6d6e27e841854a77e5b337f69ff6146a0596cad80683587d27db58071f387fe7e657ff6ca8e693eccdfe3ec4543150a10a760855a83945436cc85421519dfd5fdd7f660190a25ff5b33890854a7785b2f8a2a1aa19d9f2d6cac52e146a0e56bbded67a4867678c5ab37b59e8219a9e916a7c4f249ec67e0e0927969fc23276056f38439f021a1a0fd12ec4ba5bc851a14c9d8169ed5661415a635c4905d697ddae16d9d49690ddae780867675256f38429dfe145a16149ed6f27fd467f49e867e859866286b527b867a26a19aa15539ae16281e8546852467f19f867284a406337b8a62028806239a4c1b2db927a3065a377a0823a7c159bf8579d9a0909f0513cc4f2859a12a19d9f0513cd9be13c866a7cc59bf86b86827c259af2eb8b826ce59878a086827ca597343b9dc565ac516771569b5a69ea9649c2427c443870a685910dec3860de8cc104dc02a0078135092c24a649595388694ed591d6461438526842564781e853e858554f5538706a15870a571554f5539646611594b0668411651c9ae69897a5650e27e857a27237aa9c9343cd0e071aaa564fe2767c9a3f2856593b2e7a271193c82e8af46474cf8ca2417463fa738c61095c2567c2863e7c14257191864d092c2560929ecd557c44a55758d76359dfa0919d4964dc58e392a015641d9067bd4a530f98a51410d0421675933424a1e553bd49653d90a253b592f01da8294bbd2ee219592b117a68d03ae5229db404b01280e9649dd3e094849908fc23e74f8236752423f08f824a78c59230ee8315647c9725c4991b4178c9239558a304c813a34098a1645c556148a161644c256815590f324904d642c426118590708f9d65154c55277f854e8904553155855277858ff0d59ee5485d21619286467cc58f34249b2114ec53a7608556842453b14f853a77f551b546853a1439d9963ac29280658e72938c1d0e4c9be0e458e306b8411286ca4e28640572988055635c25608f9f2945ace2e45a9d11318c3de35242fb0d582f927edf267c49f327c8846627e8c61633c67a41d89fd19bc9721ec446b2998469184c61219b58c737f9c2602ca7ea631806e42da496a9558c715d9f59630ca9e62fcfae631409f3ee98c1015c05637a809e9a9a7a13f1cfc62a798bd632c06e0a6a7f5573d5ce4b0cbae4b0443b10e95f115ece1218a8579631ce32160a4dd573d5ce2eaa89962fc2b230a55cf57c8bb657358bb38399011c1c706a154b432d08cc162dccce33a58af01b83f562ae9726109b1a1c3998d52adaf26c389de6b753bb4ee94aa6c6873e61053bb58593ba57058a769e9b1e25a9a45627c5e606c589301ba91161dc5e61e458679d69b3a2e89b5d615cba257b58236bc8bb2570580b54096ba0379635600d80266181c207595b9600d51e5e681ca5d656db03895d9543d50e03796d95fcc2f6333a6795facec62be88de178447f11f8d495f7c06e952523f2af923d55bd7ea5f7956e6c857eb5e997d224b97895f7c9462579a9549bc3ae8d6523f359926e44a923ea8f57b71819fd95d4dec283985fa865504301ba3f5334d042334574f67589de674574b6b889de6bd57438439ed617ea1ad2dfcf2a2df573f5ce953603895b15cec0da0359831292ca4a6a257375cd995a3ca99515cdcf2e3cf9a0d467c98a66599ea6939a9a252919d5cce1d2181a0e51e8d0421e856f3817866a80156e7ab19772250974d5b5c53e7f656af5fca2f55aaddc687b8a5e87a56a7)) (q (ReplayFast.packedGroup 6 0xbfcf8a1d19b226e58dee2ee8b966d58bc66e1421b5468062053875a054821a2c68c2230aa8be06c8b4e3aa80864e2421b053815254680621d683ea0bf846234083e62698cbe0868d6e1078b0e9208826161a59d107c1b24c7806e32983950bfd0d6054875a57f86ae084820a276842210682fe3ba841e43595fe06a86f127acf923e2a2891bccd724aa964630f908292c441f4358e990bfcd7257f894e06c8342021806e23289ea5749d1e89c9fbe889a4120bf89728a143eb053815254680621ab83ea10786f22c3882716590aa02a8b5e08646f3a24a04e817a0563e2956d107d0d60d0a6ad0fad0d6054875a57f86ae3a2a2c60fa95fe06ca89200887c22168d9a20943eb0eda6b26eea302496414f018875a104814e55a86f24c1951a57f83ea38b82422bf8eb610784629dca2ea064898d107cd7210798233529082591ceea3c3a2c65c4961b6438e5555ac0022669bd13adceea4c18e9938bd51a018875a104814e5d093067a78f8a1d199b216189a642a90522da991e6e18eea191cb8270c43eb018875a10490ce053c0621d6951a0538b1a090d36655a8d3e938414f54680621d695fe1bc8eb605384620f983de09085868baa772586898d090cd0296483ea0ca898e1efa47d053c062546875a57f8eb605386f21078d7231283e691c92ea16589a642a905242082422c3864692c42434c7aa9a93b414f35c83fe4c1875a142858637f8e8a053a2c64c7414f7209bae6fb80027499d1e38b82420534eb7018850a3ad561b3288cae064a5813ade05e7fda0063ada05557fd002768525b8ff83ee404925955acf1a3b09365055c1563188ec22c38add546cfc24358fbe0188ede3bd991e8f754177a2a6694eed08218f531f3c683de90452ff7149cc217a8001269ce0a26952c73e092bb8429ed217ea1a949ee0fe86785fa7b14eb73ad8f8a4c79ef5461d0523828ede64750cf9579e51366e0563e2a05d1bec972460409b8389fd9018c06216d809a13180621b9867e1b8826a19a46e709586e62a146e302aa7ee0958a8519acdaa19f98ca3f182be4ee871e3e68a2e2eb8f1670c42bf84d9c7a82d4063026806219a8d9a0af94d63b78ef65fd825609d8ff23f242bf3c184125fd846a0af86fa54d466b0268daa3ee8dfe3b790d63fc446b84da17a19aa1f5018c09a1b9846a366806253582763f2825b37f8ede3fc406302686e611a8d9a054817606d86e23df8f023b78f063bda66aa60a842104808601f806e5488ff23f29eba2dc825a433954aa9ba13682da1f687a9dc67e28e2e01850cf428955261b987ea9b8d523318f49096cb7206d984260d953660f8fd2109825a42b821a2988bda60c4ff339e8d968a94fc787b90ce8574dab591a1369cfa1f119fd96a546a13511ac09a1b98f023c18412797815211a826a8b7446b65a8ff281e409b026846a19f927a2a1467f026846a36a867d3d0c62e09c878119fcf061e082720a197f619fa7060fc83b62644dab3ef846a02684ba09f8f061e0446b11a8daa16d809a3f185b61e48f163d08f123c58eee2dc90d64618dee4ae929e39a52bb4278bb26dd529f70c8ba66d38e8647cc9728a94def4298ded11acdaa16d809a11a8fc70a1827e6f6446b16d87923c5846a3d0dc724a7446b11a8f422f098213d0db1a37bcbae70c4dab02686ae18e8f7e3ef8fc21d8876e1049caa3c08da69eb8a3289f9e9e857a10637ba9ca57f80a277e4a333c08daa61a95222e98b82616987228caace33e80ca4bf4dab4288da9369d84254d98366128bae89890928a044f30fd83b6118409b13c809a144c5122a1e46e168d41666545135fd8fbe12e8f066cc8781026c09a16d85a27c19f021449f1d16ddc0a16d90a6427988516dd8824289889168c5a270485a21d7841202684c26db82960ac8da67bf9741168ce6a026879218b85e616891866db8a864a7823a16d8f8a7b54a8737f8a863f145b713c823a68d9ed67a48e2e2ca8eb616d956a3d051871d190a62f4d09e586474728b9615168ce6a168a166843851289145a302685a208b879237f87463e29b6e2a18fc64a7474718b822e37f87462a18bd23f1cfc62a78afe7154bd32da8bd24a7474708b84f266c87464619a7e79a47471d19e81461c5e638b851676b9a5e3ad918647c8f422c98f1630845a3026846a4ae9b66843a1ae0a585a27b552bb026846a1d784c21048bd23699cbe7074da76f182967a74bd33e29ca1130cdfe2f4a96e9ff446b28b95c1026c4f24c18f7e3ef8fc21d8876e10484c26fc9f066fb9f0a7cc9f027ca9f2e17e8dee1469e3211a9d4a01ba9ca3c08ede3bd809a5c4a54a9db908241344c31db8fc23ef8f7e13c9caa72ca7ae130a1668a2a10e8a095fa2ee8ba63c09869130cf7e13c84c23df8b2a3699872987a3b261a8ba66164da72ca90a22ee8da64b192ba90a8e729e7a16172ccf7e13c984254d9cb2130e15e841a27e02984c172ccbae2e598369869839725dc967595cab3ef8e69728cb2a6c153db) (ReplayFast.packedGroup 6 0x90985d905ac16a379816a38480123e982523e88faa3ae841e822a6625c4808a08f82c29eca5ba05344bb38491f1129cce6401904d11ac3b65d1446717aa1a1094c9d2275946905ac0123e88faa1638169091c24678c416b0048faa3c1816a1198f5e0058251119c4127098d2219e9bc2181a845094cef63ae8f5a47c416b0048fa23ea8daa3bd8eba09597f63d78f5a00591f1029df1208ea1ed028cec6633406342d8ec605a40130048ec6018825207480a253b80a50e4c3c269542477aa82467b3437b94e814d094c01292f93060188ec6029c9a602942371d18a2e2f495c105acf1a382964d028c012028861e384a66244da2aa0078235028cf0202840cb00aa641028c0620288fca3c184120048ec654880ca2fa817205a9bc2181a8461d485de05b9c020fd416b3b18ef653597123f28bea42d9c2609d90761bb88c6233a4a23958c9e32a91a9032c06202880123c1841203281668f182526f0860612180120188f0603281668f1964e3b18ef65c4907625c8e560f08a3e05a42533c1a98246140cb4c19185028cf063bd80123b18fc243595225c480a21daa5ba184a3caa988679029d91e41440a33f090d60048ec63bd80625c4952292f8f06028876e348a3ca19e85122d9802a007907666192e21a080a69db904e25c8e563278caa27f40a712e8aaa6da40a30048062028952292f8fc23c18f7e1e0863a1a582520329caa369a7ae28ca15e65080a67ca42533f084ba66ca7ae36940a3548a4be3f08f063df9c2609492ea18e86961db84ba369a7ae28c99be77e80a265042530a586e5018c01201882523c0861e37f851e3a2a435094c37a004806288b861e37fa18a3ee825299882c2059a3c68aaa709094c012018a18a1868ea61878dfe094437b00480621878dfe15f917a094c4a6007808a08de70a8f1409b09482367ca406312f8dfe0048ec60e4809a3a2837a0a080610dece8a37f8469026c39212f84f20de8f169c78012185862216daa7614384660ab8099119c4223f18ae670c439312f84f20de8f169c7801218585e637f8ec602790d610887462f18fc6841a1ee8a0a15e89c846619491420e4a23d2f1dc322eb929d0dec4f212f8dfe0048ec63c6851e3a28e8640d8e3a2f1837a32fcec6067875211581368f1a70a22ea5250dec71e0de81392f1c4f20048dfe1478e8a3b184be1e482960aa8751239dd2a7489efe6fc47530fca706239450f7aa9e821439e691b9c15a8b746077149cc21819bd1162cdda65444bf12f84f219f858a16d451f3b18f1a57f99528b144f30048ec63ee90d637f8ff112fc0123b18fbe18595fe92f93063a687921e185b61309b6612f9efe7079bc512fdbce75241d32f18cbd018d30647c405318c815295840130188e12014801201da08a41490029058eee6478dce65440130148012074841e16685b5107c4be1d4a1350e1c28a0fe41d30048062014859a0bf414f13c83f9014c012018814e1b980523c583861608eaa107851e0a28c1607f81d22a1451f01880520e18e8a3bb8e1211ad0d647c441f3c5863230a83eb09284221d14387018966a05385b6004851d086c21a107a21a6f883e9086c74653b824a6f88ddd014c01205386e60188e12104a80657f846a1428eaa3a2821a08ba6620e18a8607f8016492a2c60248c161088c1670c8d9a37b805217c89be8654def87a8ae687b4d9b3059eca7b3a756242421b384821a366841e8868eea30a83e9366c74653b824a8b18c29086c082366414f0188ea60bf4013018801237b821a0534def18a877e8e44013018814e15f90aa414862a104857a3848476998a3aa442802669d991e3b78eea3b0878a30a8b5e18e95d27629ece89fa15e8a0a2720048f8205f8745366c63205481b22c690d68b14cbf87d8f8287c4bc73e38f968a2475312f8751014c0523e3a1ae17c9ed52d3c5f276b47536459d99014c3861d4919690a915a17c8051147c51e766a14a153a135093d66a092c24a7719eaa093a1ed11ae392018438711a9ab217c8bc50bfcf068e4414f3fd8063018814e13182fe0e18b4e1b941a306884c50e1cea60e18fc91bcc29a3f241a306886f12f1e12a194a1ad074c1d211a4b4f09b84c606686f1209dade2dd9b011bcd0e610446e309b90e511bc06e99a442310783e90bfc2fe05384c60188b1a3ba95fe4358e9a163441f3e28f9a87d43eb87b8f8e8a042ff0bf806205384c61b981520fa8f123bb858a16386e201b809e3aa8e8a435812e34086f90fac4c606c806e16242ff05384c60188f023c18ef60bf8412a10a9820079bea4bfa54a4208fb2934a5ca1649036944812d0bfc14e131806299a806e3a98591053c062053877e086c766086414f053951a086da9e2a1414f05386ae018875a104951a57f821a5d0956a49e90920bf9e9e0fa8afe3ba841e26a90ce108846e118a7728ba81925e0446f35c8212106801660844231619ec2778a14a839846e865441f6c894a23a692c50facc2230a82123aa90ce8cf8461))) (q (q (ReplayFast.packedGroup 6 0x64ca1f512fc65e144800e12f875615d86f11d5c4be1d5a66216747573a985111d3c8262e78b7a6b546e776b85ea7604467840846687a44bf1b9865e144800e12f856615d8fca0ab84127978ec61d444bf144865e1b984123bc8f7e142822e0b0a6463ee8c0e167a3ce1d18ec612f8ec600384d615e474743b921610686861b889be45986ef37a8e723998a623899e011a1c6867b2405b7b2a10289d805a87a46e73c185111b8e2467b08a06865468789e8a06868465f144800e195cef239286533ae8ef647c461f37e8755016c05a9aa45d75d29b11144c00e144920a16085d6709861b4858a85175c00e144920a1608a864858ec6187861a175a3ca3488e3e393907605b933e417461f003851248285822a192161878f123c585e63b1850a19596f247c8dca38faab60748122969865227e46573b18f128d7858e1379e262654653194a1f61a1a1e5194c65e195a269163d71225c8651160ceba392930e2c58ddd144c00e13484d616084121449306186a6621638ec63b08ebe6fa92fe1acc01293d461b18684c6269851d186d30657fa2c6384856a1598dde0b08ec244285a369d90aaa23458f144930600384d657f897227d451300384d63ae95fe1448dc2654451300384d63ae8f6616085ae14484c657f841225c8dde4d2858e2d882a2439458f3248cb694d4583066800e13585821318ec61b0930625c8f128a9458300384d615a85124c18eee15ec972414451315a8e1213582df3ae90524008669095cf02952416b2e08bae6c040ff0268a9e08f40a71ffa23d01dc6221b9405f9d59b4e6dc8b766e040130ee8d49003c16a186807600380a60048eba269859a163905211b80fe0488112420901240092de379913619a85e63c58dce390905e3228c8e32682de0af9c32144805e91b82569b88a81017cdce08b850a18e8f621d38d9a4639192438805e1b781f62a087a2143a49665192a1017d93e2b9805e7ca42df05a861a00380a6166858e4148de63c580123ae89a6400866a01d811244d81220a082ae30582563d885a24f19991027c2de1ed407700380a605a80123ae809e36d8f6a390857a166858e417a77201d8cfa95f457b004809e36d800e029859a163807605a8eba3da8e4288a857a37991363c5825630a809a0af957d15ec0120278db6003846e029409f00380a605a80123ae823602786ce15e84c638486b202a80761609052400866a390905e9dc91491acceba0928b529a88f663098b1238c868333ea99119fd4ee47c409f05a823600380123ae857a08f809a19f8f123c5809ea2f8c223d8858a92d467f003816a08d857a026823e0298012269867e379858d19fce323aa98be14784c515ec012029800e05a846e38c89a63ae95fe101446f998858d003c0a605a80123ae800e1ad8db63dc8f6a390846e1dc827e09c894e4a4905e70e859513cc2360e09c3d11bc16a004800e468862a18b8eba1ad8f6a3908dce4c38db613c80a5003c01205a8eba0038f6a3908e46482930e3dc8db6029846e18b862a1dc84f3492905e9dc8cfa165a9c6053446f13c8789003c0a605a80121d9875a003861a57f841208d86b21a78eba269a78611b867e15e866a66c8f62309467f26982363ae927a5d489aa3c29e9e3098f6219ad95247c461b05a80a657f80123ae8dfe38c84076548e99003c16a029875a1d98236004800e1d695fe1ac869e3ae89a641490aa9e190822c38b1a11b8b623d98e424178c8a3238c9a4cf87a252f8c628d884064e8400f3ae85869e58e320038f662c38b1a2d88c9232d8c9e41590823189c95107dc0e658424f420933d051ddfa298a271029c146107816a00485b618680a69118eba36d8e323d981fe2d4824e08d461b16d8eba36a867e36d8e3202a86ce3d984c607f8669051c16a05185b50afc61a3e68f9287c41470af841e05146539348fe28b0461b87b8f9689f46136c998650afc2be05a80123ae8dfe38c91c63d982472f78245164c23e64198d62c6a4564ba83e691c42bf107816a16d814605a823610780120afa44608f98c202642bf0048eba05a8e323d991c68be8dfe08d85b6107867e02782523f18bc63e682bd13cd02e253446f33eaa2611b905d12addae17e9d8111bd0363d9441f107816a3fd846e70485b511bc5b61e4862a39a441f05a80123ae8db638c91c63d9aa2616d801236d8dfe9e1862a3ae8e321ad9c72091c25247c414736a80a7384841d017c05e0518ae686989f2857409b091809a029441f36a841e01d84a9106e1aa17c9ed105acf0605a80123ea8ed211b801213c8eba104816a3b48592384a662822801a007802602283fa47c83f610691cd164cfaa3e8841e3e98eba1319eba0e385923c08f7a62e97fe177d83261890a261644f33c1801205a86ce3ea84f211bcde6131815209a846d13cc4120048f5e0058f5a3ae84ba13c451337b9ea9143e2627b18ae689744f30048faa3e8841e3d7816a1b38fa6131838e1648f029e28a321b8a7b105acf0605a44bf) (ReplayFast.packedGroup 6 0x3f807601580b2057a5068ba8d2a140415f00380c203f807601582ca05793061318ec605bc9a615e97126fe415f02c86c26e9a2ea941992e131405703f8076015a44614e825a05b8fca2c69306030800e3bd8f063b795220a684124ba99060f791f239484ea3068d323498d3e0578ade095a3b252785dea0d82b304d9eba29884650a6c0c23c1a7b28e48539015c23e03f825a05b8fca2dc81d24c1807618e80c20038ef63c18ede0bf9522104971214e84c656f953279da77255286ba01594fa0bda575096c07603f80c20038e4a0968fa609498d69ec853a3848eba47c425b0038e4a3ae825a3708589096c07603f80c2096a44614e859221a425b00386c23928eba12e84c501dc0fe030800e0968566269829a0ac93063f282de2c6807612f8ca232b8ee65c484123b08ebe3188fd112fe5ba45590410b7c00e03080fe096829a0ac930613585661ed84c50acd05215984d23e986c209491ca131a5ba4558ee10a6c0fe003825a42a9052269856613580c20a6930615ea4d2400a2c28b18ec6a19841209084c623992fe5f7429b26982dd096c00e13580fe030816e09682473f293063bd8f023b79522091a4b63248cfaa4f8c19096c16e00384d63e98252194416f03f80c2164823503fc0fe3e8930609640ff05b8dfe0038e3e03080fe1aa93061e48eee47c419b10e961503fc16e0038e3e37f8eae030819a4c1823603f829a6358a9602c98c601ba7ea94188e61ba885612082b2149871e730429b4c18b1a09093663bb8245066ce3e37f8eba16284a105bcea603cc00e15d85720308eaa08d80f208f41371b99dc503cd8d6031cb1a30a40c3030829a3ea800e03c81360a98296094819a0319c260a7a44654892ea20a8f7e08b97f66cb9a42649816d0a6c00e03c80c2066813618b85fa0a9829609480c6709829e911829a8ba903a480905241785423f98cfa2859b2e16887550a6dc2691184ca13e8b222538ae220a8a166cb9a4205b85a272440c738f8dfe92e8fbe3ab80c6229829349292e9066c136030829e0a580f2911876e16d882a04d80c218b876e00386aa0a9829e03c84c2815a05e7bf9ef5030c0f204da446030819a12f9c2648582923f2829a14e97f512fc19a0308ef204d800e0a48fca3008bea3bd8ede5c4819606291f22b784ee0ee824f09390510a4c0c23bc8259091c9724d2419b0038656030c1360309c26003920a1608619030c00e03c81360668412030a4460a440c39118e3e37f8eae33e95fe0919306377a4d23b18ec24bf9bea03084e61ac40c338f80c2411a90d091cdfe38f8eba0918f65066c19a04d429316d853a63a82925b5a0590acceee3c485ad091ce4a09191c504dc2b23b78f0203c84be04d877a1dba3921048fc23ef93065488e9215e9052417915631f90826ed8c8a32389fe7a7865e0aa90cd1bbc74e6bc465f1509b9a613405714e865e01586ee26b91651becb4e74f41370ac84be03c86fa04d8fca3008bea8e484c605c84126f08606414908210747b33b7857904dc6fa0ac84be4c180f20038e3e3ee82c2a01a7ea1318dfe3b18dde37f8ec640f8e1a4558d9604d87b28f146fb3c182b114fd56e14342b314f84be4c180f200385b626982b21e18a86185862a3bb94de1289b2e151882684344a338f8eae33e86f90acc9a61a886921d784120ac84a25d497424ae927a3e089aa63c42b31d784121a486a22698e3e3aba3925d4974249e89aa4249b223e29e9e0ac82b626f9e1667a888e5b449bf693a7f2220810a5b448277c0867682447571508a16617988258f981a61e9a42299aaf114fc0f216d84be4c1800e2698756074905242a855262884c63b197124178cfa14f8cbe3c6453f1548f1614f82ae7ed453f14f8b6a0174757269930638f8eae33e86fa3bb8ec631184c514fe1ee841853e89f45af38f91f112fc0f20038e4a12f8faa3e982c200286c20b284c512fc00e3928eba16b84bd17ece4a3ae85af1aa8f6912fc00e16b8e4a3ae84c6384858a47c40f3003850a12f857215b877e1d980f20a99c261d58a866909b2e16885fa2b88b1e724816d17ec00e12f857203c82a61d58766709877e2a19b2e168877215b822e2539b2e690825214289a642a9a3215e9902a19816e0179b9d168c9ea3e0a28105bc5fa89e40f312f877210487661df800e15b8572158850a08b87564c18a86168816e03c8bf668c416f3b185da348816e26990525c4824f093905d03ccae269097525d092ba3e09c9217e8b122c19e9e2d98a666cf905203c8b2a31598fd17edf2619da1a1168c4be1d9877e1d58a864c18772104800e15b8572158850a2099a425d092ba6bb8f821688a4e39c92be437a7a67c285fa7c045a300384be15c877e1dc87564c188261688e0e4bda472a4f482725387b73b18579168c4be1dc877e2538756104800e15b857215897424ae8f824c1857a42a8ec2a1985a20179e9d1d5c4be1d9877e00386f33ae8f6d12ac4aa74f465f65c9f11015e26a7c8805677c4513)) (q (ReplayFast.packedGroup 6 0x69e4077016a3de3a9859e003805602e809a5a6850a3c08f063b7a662548a08a03c900242080921049656906802239284de5599a7601d87be322814e3f2a81a0078f7e08b828a2fa80b24f1a3ba2b78d4a10a83ce46785121b8841a2989a3a674887a5ae40771be9dc5016c00e015809a01d856601680ba15d969a414823e07494ee02fa6d601b81524879362410882e03f8cfa12440bf003807615d805a026823e074805615994ee26980ba5a684c63b197124178cfa0de405b003807626985764148566142805608b80c20a0826a048811209e8ec659582be4f185e65259ae25c4a05a4178ce69719b1201689e62788a5a14aa1ed01dc09a0158076a569a7200384de16780d226980ba0608db62a1823609384c676fa6da0318422435924a93492ea02f93c664496aa6b840bf269816235b80be19f8ec22d74183026805601da95a69c800e137859e03489a636d823609384c64f680c678593c61088f0a6b8957a5b34077003805602e809a15a969a41480d299890120538236906824a3c58075034c09a0158182a569a7200384de167822e269850a36d8a86091884609384c676f827609b84224359e1626796ce6b8924a03492ea5aa9fda439861e814424f3b1a352101858a19b4247269805609184c609d826e10890d64f19b1a6b8924a9348a1e4ba88ce8b19c325d29939091cec6147858a1634183003805602e809a15a969a2a186f2074824609384de4a882560609449095db225b399e6259887a88e424f53b856a4149082400850625c903a3b0905e4cfa362a454247003856a414a66202680560918e4e137905e2658cfa07e842610a82ce0938afe3054247003856a02686f207494ee420805602e850625ca49e3b08c8a323933e10a80cb5148991026c05600386be1b684d602680ca15d856607484c69b5806e0549362414a66a03fd4ee40090828b08255032c00e01586d21b6809a1af80ca16784c63aa8ea6031823643580fe2678f0a77e991287b40ff015800e1af84c626980fe3bb84120f792fe090dbea90440ff13591f1032c00e135856a03280f31ec802682240cb003856a41480561b681d202684d653b901299890028b180760fa409b00380561af809a030c26a15984c502cc68687a409b00380561b486da07f801607d84d613386be269a4d202681d216790521ec857a99890023ba8eee52f910a70c956e69d8c16143409b07d81fe13386d21b686be4548eaa3a984c609d826e108899e4a89b1a6c897a6a85896a898400b0028e4e02ca4ba5a69bf5015c00e03c809a15b8056304930602ca4ba07780c205b409b00380f202c8056030809a00281de92e8dce05b409b00380f202c80560308576159969a08f93060268f063b78e9205784be0328241026c00e03c80b201585765a68566030809a729904269c8505026c0f2003805615d80c208f82464c189a615984c60268ec603f971288a4247030823508fc0b215d969a41485663ae8e4a64d897269c802604b41470f088ed03cc056030800e03c8ef63c08f063b79522104814608f9c26911a842a6092ea92e84fe13d97123928e520968fc22da905241782464208c8a323863e725425b0ac921614e915e5fe423f05180f23c195223b78f02030823e3ef8faa3f0a39266c824756f930615090aa057953e54e8b6a526954108fc14603c8056003823e091a4ba0a642473c1801a00aa08a090e3ca131414703c8ede3c18f023bd8056030800e3a98146a60971247c8e4a39484de090a6163f0905e4208b6a3228c8e326a54a18f807e0d49bba4368955090c0f23bd8ede0308f023c18146a6097129988ea612f4147003805603c8ea63c184125488ede3c080c20518faa158a6163f0930605787b266c9bb65598c8a32380a27a79b9a968414703c8ea600381460948fca39287b1051c0f23a98f0600395223c08f7e01580c23e98246394823e14284123878c1a348874503cc056030800e03c878e4828a8608d858208f9c2648540f301580c205180f218b878903cc0f203098d608d40f305180f20308b1a91589ce3838291051c0c205199b208d414703c805603082420518789090c0c208f8235051cf163c48eee915a8be2739a6103fd0aa30a8c263ba8afe3db8b6d01dce1e91540570158146003856e1aa930603f80c201d8056003814615b86aa4c180fe03087923bb816d051c25a01580c20908f023b78ef6003876a9118fc21aa93061a880fe54891f24ba8e522aa8b6a0519b5a6e689061d399ae57890a257641472aa8f029ec8da61778a320519e11090c056096862e00386aa4c186a203f80c21e4964a135824257f90aa68ca2c62da88ca574a2268a0a26288f882226c425b00380561aa86921a880fe030825a3f0876a1d899b2104a7b28e499b24ae9e9e12a927a5d0854a29990927c095e22caa3b2581425b003805603f80c208d99b209085b61e4862a15042431aa9306135875a15e8eea09042578b1a549057c9a65c4915501dcede05b405700380c2) (ReplayFast.packedGroup 6 0x858b6e3ed8fae1eaa7c24f546870058d6ea1389d630d84ba8c0a84626246831a0975665e894665b46831a0893e9f846835e389425e1439724a89265d742e734083360b989760e5806e955417b0f0817a313467f0ed939519dcc0e97f46730c8a62919bc97633490e919ad06a40a83260eba9a228241ef07b8f21197d5ea787a4aa762433b0ce86ed196cdc65418add195c4dea48465317fa17d18dde4e7948602790461f957a726433461b1a7869a4c1400f0039551092c32209246134eb80410f5c3d6170a47d17ec02200f82da4bb45df27392da005427709d95ce576985658545af2cca4d1168ce8aab543eb7e583ea1fd87ca7d945937ee9f9e1f29fad163c312a0242774b08275162e8c6aa945830d3850a035a50909dc2766d38ba66dc457b069a97d15dd97660a81c298f45730718b7d15bc2f20bb90b915ace7613445538f785433f984a114fc96ea47453b902914d14acd6649ba809147ce8aab9433327489ce2a841070418331144cada5fb450f4148836628881907eccfa07e450340daad1129cbbe12944ff3548d4e4ab44fb3bba2c25c4a49113dc0e236844f385fa20219d9f15139c08e97544d33338c51133c4fa13d8dca91744cb9c2aaea0228635130cd522eba87d12fdc269c244bb2d2920912acb9e6de44a71cfa60d128e9ba8c288d5124c0de4fa446742699e90f1e2d2676433ba9eaa850b1cb966c141fb40da541078cbea0788cba0ce82c5078c1fa07883c510dd02a259977d10acd7670c909a6be44274269a9909fcbae09f44233cfa715106cb82091411f067811d101c25242c423f2dd823d017c612017427708b9321014c276014401330f80110fac7f260143a733e94610e6d032129438741b88cd0dec252445436b7da86590d4ccda0e6411fa17811d0bfc89e4b942fb084801696a42df41fa5dd0b3ceaa68c42bf2e795b10accb966ba429b3928fc903cc92e03c40b3111aa3602c84350a4ccc69f542832e5826109fcd5205f8f4909acbba2eb9ad1096d2a20359a725c8425724a891108fc9de355823d093d23a4f7424b22080e2210a6220da41a30689511013c04e0be4247071aaaa43c817eaa2421f336821d08fca2a4b5421f35582f62778fce33a421b8108b69077d03a0cd8865074c32295b41a356a9592a749525061d1c22e341830c78936ac2416f6d1a9d26a940bb5e080b9058e41e424aaa904dccce77a41233d8a701044c94659c40ff2e68a2103cc95e2569759034d71a9ef9825030c2a61e240bb02e9c86693405b572805a54740bf5e7895e6a340bb35ea7ba5de40b30d18989026d68e5db96626724077565a9d256f405b25795a1015d18a1a2400f58c9861002c00e015805a01d827e1a9856e002407701d8056016a4be00386a60268f0610480b23d080be1e040b3026805a1df800e3ea8fc24358f023b78f0601d805692f86a626180ba8f780b25488e1a05787b240090826ed84de8d5821e9d38d4203081b2505802201f88ca0e08a9a0349b9a24183a69688bae6949aa206199f1034ddfa7efa23e7e8a36a0d59681030c4125d090ce0e094be49e88ca4248922467409b01d800e015805a1a98986026878e0a1882a16d409b003809a137805a01d805692f86a62619052269900219a8eee030409b003805a01d805692f86a626180ba8b38506393905e02680c3104878a09c80bf0a190cd026ccfa2a1a4be1dc862e3c58236a2f84f24bc9c8e02689ea58e8f09026e28219ca1a501dc00e8df805b003805a015809a01d82ca9108dce07780ba92e80be131a3529c1827a05b409b01d800e015805a1af809a13180bf09a98924d8806e9b580be0cd9c9a8ba40bf09a989234aa9e5026c05a0b28077003805a015807602ea4ba29a809a9119c2614e85b63c195223f284124ba82760aca6da2f685dd026c00e016805601d80ba92e809a131853a5958f0616d409b003805a015807602ea4ba026407700380be13a805a01da44601586be29a80ba0308f023c18ede3bd8412034a98247c40d36fa92fe05481fe5358ade93486b1030c0c200380be13a805a01da44601585b614e8dfe3ab8cfa40e86be415900219a8eee104871e04d93c240540c30168076911800e0158a6a16d853a37f81761af826e07f827600584220689b8670c924a4f19b1a99b9b1102fc05a01da44600380561af80baa79a7f214e85b65488f064ba84120ac86821774077015807600386be13184ea38480be3768dd6009a08a65440bf01682fe016800e16d8e1215484a23bba39101dc05600386be131805aa798dca37180760bf800e015805a29a8e128e4a42e3c5821901dc05600386be131805a02ea7f229a80be3f28f0601d40bf01581f600386be131805a38480ba9fc86d2a4d8a6a07484ca91c80beab392de8e48ffe3c5949e70c88e214f40bf003805601686be1318e12a4d8385026c05a15482fe16d40770a2a3ad016c00e015805a01da3de02e809a02c85663c08f0642096568d584c6030a2dd02cd3fe)))) (q (q (q (ReplayFast.packedGroup 6 0x9d98b9e8a389624ed403f00c938d00ec03200994d2520403300994d200c8fee52c40332748016009a9ee46b96a65348d6e273812600c93a64f4a84e1778456828893e2659c9e819403304989d20058026a7b91ae25090a235889d20058026a7b91ae5358f1e5a98bea35b89ce00f803a37380324e793caa13a0a2177812a5138686141899653894c60c9909630b89de332931a85aa28e49984b6295a4fa78141272748016009a9ee5a9812642893ca17794c6522821e50d412b41a848651b41272748016009a9ee46b8ef206d96a653c93d2177893eaa994ce8db8e622e7aa39009c0160098032049812a06c82f204b82ee0db837652c949203683b22f381ae19994f243591ae3ea837d0ecc12a0bc82ee0dd94b20db94c606c9492522940250d437f1c48942758990a77243774be81290dbc2ee04a801656293710bbc2ee4df81b204a82ee3c082f2273802600f803a00c8db23be94ba53394a2500943d0bbd0a20bb42f300589ce50742ef0bb81b2335812a04989ce375803a4d793b65118db23c091ae52394861218bae8c7a67651685e24a0928a419895a451a4c20bc8f1e4258c7a40a94425998cfa46994810bcd35e335a31e4a690fe00589ce00989d600c9306a9a81b604b948203689de69b9db61929e190bbc1b2335812a428935e3c094868c792828db9662121945906cc12a04980164e3958a45d939d04ac12604a8c864e3414b070858904ac25e33c956205289ce005825e04aa98612e81b24d794820368bbe0018bca4ed831e2738016a61948233694a236c84869d9945a77d966244b97d6447942906cc14a097812a06c909e4df41b32738016a61933606c909e52e41b306c888a14941b30c7801635b89d630d909e788910e8db813ea11947d052c9ce005825e04aa98606c85e627194964c9937652d80da0dd93e281b87362248b722f294ca53d8bf2277941a9569dce0db844a0bc82ee1e3861a44b90f64f3863a76d9662099826205285aa06f90c90ddd3762738016097812aa6194b6036949606c837646b92b28ce844a81b93ce2dc81c224f85890dde06e1d68bf20058bca53289cea6194b603689de77d89ba77343332969e0d04accf20498016009803204a812e2f58eaa0cc42fb0bd9555097d65e53b41b31048dd63708f1a06c8b1a81b83b2121965e04c947106ccdd63708f1aa12812606caae2053413323e8009049c12604c801635ba84e9c1825e0cb82fa887425f376803e0058d6ea13812604ca7061f1a33a2738db202e898e097945651fa68650f425f0978376428944d0ddc25e0dd90a24f243770978376428946d0ddc32640a801627589d20eb92a62828b720dd425f00589d627493b6510945a1aa832640a8b7228241271108125094c9ba002412711681320058d6ea13802600f803a37080321218252049868a02e898e3c5841212ba82649e88fa2409425094c0162758dd6274803a37380320858f362db8fa63da41271168132009803e00e8032094825e0dfa80e0498f0630a437f005845a35ba84e04c82520978b72376803e1ef89ce8288d022758c362748f061ac837e0dc83da9158cc2352904616b46b312183f60e88dda00f87be02e898e1b4837750d942250c8fea4eb425f0098dd637084ae0978fc23c6425f121803a7988411094c2520dd90d506cc01627389d669241330058d6e2758c36a11813106bc0162f38f5e435413337081b206b802612b803200f8df6097801610481320be8d6ea1380ba263a04e184dfde17da00916bc7ea3758dda3738dc216b425f0058d0206c825e35ba84e184468b4d794921a393b5184cc36275801635b8c620f981ae376803e1ef8dc200984ae1a290827e9425f116a9bd06cd17209781320be81b24c181b64358b7200e802605d803e00c861250a9436002934626889ba2b5425f04c82fa06c90d62dc89ce82881760058d6ea13917212180ba1aa825e00246ab52493b6510948e9d89459097d30606d90d62dc89ba1ac88f6097946e34493b10bec02600f82fa3124527427943d06ccdda0058d6ea13803e1ef813200e802606ca7ca45c81320058d6ea13898e02e85260948dda00f87be3d78c2a1a2812600e803e00c8026a038a920fa83e61f5452704c83770058b5233d868a1b78f5e35ba84e12180ba376801635ba84e00f87be34089ce0098c3627486aa1b082760cc8aa604985260dd966a1b4c3ea2a446c389886bf88c87ca89446ab376801635ba84e00f87be009803a00c87eaa03812609da29a89887e288c468b50d942a428943d1a1d44e40a94f1199c0164828bce094446f85fa13a1999f1504cc1320058dd62748dce11b8f6aa96446f3c081330098d020058d6e2738c3627480321a1942e11b81321a286aa3cd446f005803a00981b21a18d6ea138dce00c85063a9877611b46b34d188f64d4468b0058d02273803a009868650b9172373803235ba84e1418c3600f89d2a0381321a286ab0cb84429628cc11a2c032009813200589d6274803a) (ReplayFast.packedGroup 6 0x688ace55d9525068c1a22b3961d068cace571894681b82fe06895be2c48db1068d17254487e20ff81a10bfe06e571917254495f20bf96022f595de65995be08780990bfd5f281b8cf22c98abe307852a56f90120bf900a42184fa41c8ce114ac94645c951230b8d5614a95aa1f8d64e5ca809914ad06a14a41eb07a962d17ad50a960432f17c85ea7b1a66283f42ef0bb9b950cacf1213e42ef0ca9ac602682ee6c6432b6c6832a6c6832e5c1809a222882a10495a678999aa4c489421f8881a4a847e36c6832e20a841256987e222e9b890cbc82a1049b1a20883b68c0832e110809a00288f60fca8b26b190da25e92525938302a3f432b0ca97c9208c09a5f29b1a0ca882120bc93a9ae482b0269b1a209c90200248232089b190cac09a22e9b8a00289a25938fe6240916210497060ca8456a33432b00289021048eee3c589a26e2964e3f991625c18252585832a66a96166dc9b8a5938e0a3f9864a1be88264a8a5fa44a8e7623585026d348273409b720cda2ea147850238e878ea4f890a8ca432b00289021048f166dc8eee268964e3f991625c189b63829076a69a7ca6e592a21e5aaca932902a34086fa0c9883e0ca91b646f8e7624688d6a839b4e071a4f26e148230bb9ac5206c97a41d814648ea4be87547e35c182f633399aa24c87e2111a65e4c491125f58e7647f8c7223d89026b184125938f163f9a67a6dc47e366a89325c18322207888a0bd8cce0ed881a4c4a65e5f591fe31c88f60fb87e26b1481b66a89325c1881a6b188f61e69e2610485a622d91d646e917e40a9b95206d0da5c18322207888a0bd83b61f8d64e3f98c425c1a68a236a47e8f28f169999b711f5c8da709a47d1f1c976a4247b70f0907670a47b300087b217b85ea71447b373085f671047ab01f83e292ca5491e4e68a19142e780782e51dec7921de860a17b9d351e4c7aa18285fe1e447ab47b85ee7a3835678e479385d83567de477b74e85fe76a42e74888f19005c0160b9466f005866d1ddc0168e341ef00581ed15ec01615e44fb00584f9057c0160574773005a4b5193c016193475b0058e8d171c01617147570058d951d1c01629d471f0058e191bec0165c446f300589f51bbc01692841eb00581e9040c01604046eb005882d0c1c0160c146e70058f451b8c01695546df0058e911b6c01693d46d3005a6e10d0c0160d046c300588311acc0163a646ab0058ac91a2c0168ed4687005a4d1199c0163dd464b0058971191c0168e6461b005a311177c0168c845af005a2c516ac0168b045270058ddd010c016010450728ea0b512ec87221d8886223969503cc0f2a7797a912dea166b79b022e29b19121d12648ea4c911fc01620b9bb9116c48e11f443b829860e7a843bf7189c66352419b10e83be191819a10ecd9e10e8b922e695ed10ecd9e5798bc26d743bf6e0843a2eb9b6107ec01607e89710e2de26104437f3f0a06d0ddc88a23d82550bbc8f600242470fa9b29079e8b2104409b026976e0979576688409b0979a220bb99e60dd9592079831e0979a2268a89460ffa06e2dc838a02699f68bf92220df9a0e6808c6a07182462afaaaaaa98412443912e44c94ae46e92466068b3669c97364a8898e9f2887e80f409b0e2825e6888cf26798376564831e68a8946336809a680a72a3439a0d026c37656480da0979a2281b8b72026912a44b8e7693097d644e9a1a0ecc8d63f98039026d9e60979a2281b8b720d39a2a25183fe026a4da59388ba3428d1a3f99a1a27797da235438b679825e688a06e2dc8cf20dd9592079831e0d383fe68a901e31b8c7a40a837e4a899f60619a0e9ca9a020e2a36e026a5f6a3d438b036921a44391a644e9a190dfd9e60dd95920c7825e6889a2a251a2fe4889a0ea669a010ddc25e2b39a21079c37609781e50ddda2a251825e688845e56483763c48e0e3c38e0a104a88a680964e686817e67288faa2983e67b143770059a2a251825e688845a5a3831e11795920dd837e33ca06e40090122dc9a1a333838a0f0a60a37783b2443a36eaaaa5f6683995a9ca85cd0ecc25e6888cf252b851e606438b005825e688845a5a3845e5649a2a0dd837e4049a1a4008cf2420894635a99ca3bf981a14789728b1a2c23b09a02104817e23e9ec67458c610dfc25e6888cf24154377005837677790850ddc01632889460979a2235a8fd640e90365c492a28b0945221f841267288fa88e436f8bc84110bcc44a9ab42ef45c968d06bc45606b42bb269908292c8f19097d4da67941e78ce9a2106ce6c210441af00587660468d023d1838a04181e60ae412b41d9f69049c3be76e403f00584563d1a70500ec0162698cf2460403323f8009009c3b611283f1005c01600c825d005c0262f9801500cc016562812600f803a00c89d20058026a7b91ae3bc81b65a985de52493b6521896e3988b9e9afaaa5049c032528403f00c949200e80322748016009a9ee46b96a62fa8d6e27385de00fa84e82889965109486)) (q (ReplayFast.packedGroup 6 0x11183b66739a126818b7a0e283f223e86aa8154b4f0e78d8a671800a23e83890e7c30e043c4469b3a68204383b635c838a9d29076a2d839e0b6a47d2a7c0aa2a74b4b111a6e524cd94e24c8ae2026909e6574b3799887b124cc93265548cf0fb83f201f88cd2ccc3b64fe493365390a2657480326d80091f4d0da9f6a7091f1c9fa94146db40d96190cbc5ee0cb465b34c8659160c22e16045fb00d85f9124cbbe124424b336824919cce8a4fb434b24c88010c0c34a1f141ef3338671043c44607b40832e2a29d013c7d20134053020805103ec45604380fa18683ee0fc83021b64b2b3f685252c7cb8248f436b18e83690d4cb8a0d44b1740086ed2c2d5d6aa94a9b3d58a992c1d0022bad5661bb4ae741b86ed2b8e06e33c8ef63b78fba2b5c6fa41748af0bc802601f844a3c08ece326a2be27f8b39072d96e0729a8922ac8aa22ba1c5146c51a7674acb7929e5d0a6ce3e0a64aa35cf98092a7e53a62b812d18dca9e18d860a5ed4a9f18da01a1839fcd2a6ca3e2a5ce82636487b4a8887a08c49677359cd1252e056795860e7f8480703f90f28dba40a95e47cf7179cf61f39d05027c34602744cf21184cd200c94a2599a9903cc0f21a0468f1a38231198cba26b745bb86d85ba198432b33e83291ffc7fe7dca122201a0ed1ffc7fe7f188027ec47ff1ff88168964a93a548c292a0e0ba3e58f8e8458e3284642bfa0f8bae0af4a7729d95c22ec82ed29dcbae2ea95c50b1ca6a0b195c5101c1f61014a6b29a9b022e695c129acbc22e495b9295cede1c74a3b8fe9f8d28ccfbe8ba47731db8cfa3a88c0e39f8ef63b7877128bda6a6784a233c09f55285e31ea8b444f2e58f3e11349b30c39682481a32e6748b960f1492b3c09a05241c94624a99cd221d94a54b466387fa13e198a1850f3c3ce91f88ee25ea4c91f5c3ce25fa699106ce56149440f8799ec617ca19d097c44607842335c388865b3964e400809a106890209787e214096ce221964e40496fe5ba8d5642882ee81b8b7226c845e35a8fe606883c21f5962625196dea4f89dea1e88d605d924e49583f68db9236a718aea3468aba103a84608c9bb1221d6ce5ac809a23d841b5b390a20bb808e5bfa06e2dc8cf226c845e06887d6589894600e8fe640088861f885ae5ba817e106930a2414887140851e5b7813a58f80de2219de126cd6ce8ce90a20bb49075bd8bd65b7479f111a6ce1e783b635c88769d287b69a08c4e24189b291f47d75b390a255d82ed1a3c88e611466b45c8061082c442082452b240833723f9a95097c9024ca420b42f8669018c2ee0189b22097800a63e9b9223d89026b3932a5939b7a3f990021f884a21409b55018c0620bb90a263e9b11018c2ee428820a0f0964e002833619a97a614a95c6115887605e90da9c188da018a47d19ac3c21108bfa93a87d69b945eb236a47d14ad2a240a964e3f999e6331832625aa7b66c1852a6bda31e2eb928295991b2637452b35b83fe41d83c21a38ac654283f22c690daa588c9e0ea8b610cdd64e4038fe641d83c200f83368ba954619b95c65e9999236d896e9ed9b0635b852a6bd868e542a9c20fc9362785452b07084a22eb9ae2344a8ea104420b0bb90a26a5800a14a820a23f99e5082da964a8895217a81e64ca9af608297a60eb8326254902a3538cc630b8d5a945a65244a912e2dca8de49a8a2619a420b0eda2ee312a4ea262820a19945eb115844257197a61a383260eb98d26bd452b6a584823f999e623f932a1049af61289ae1104c52a10444fb13e8411179c5e617a40631798061283e96a10447ab17987a90b9c5e60b94a0b17990d104ac5e604a4a07a698411030c5e603042bb17982b90f5c3d6104457b15e84110cac32a10444cb132841127fc5e662c49fb179a841107c5e610740a317980a11d4c5e61d449f75ab84111d6c75a10445c717184110dac5e60da494f179894d27cc5e635149eb1798de5279c5e665849e3179a821275c5e68f149d31799649127c5e612749cf179a3c1271c5e690e49bf1798b0926ec5e658449b3179988d26bc5e68fa49ab1799105261d77610449731798ed5258c5e67da4957179a7d124bc5e634849271798a0d246c5e690549139408411242ea9210449071799f45239c5e6a8248e3a6284110e7c5e60e7467b1798679233c5e696c48cb9f2841122de8ce104489fa258411220e8ba10448776f9841121cc5e66ea486b179a3c9215c5e6906484317988c920dc5e69604833179a38120ac5e68f948238bd8411206ceee104463318c841118ac62a1044497125841112bc5e612b4627189841118bc62e10446231888411069c1a610446171858411063c18e104478317987811e1c5e61e145d317985d11e2c5e61e247631d884111d7c75e10445db17985d9170cf1210445ab170841114ac482140900216a44fb41b90820ca408f6258cde91c901236c900a14a908602390722c4a5d613e8ce11f8c5aa104452b383901aa2242ff2ae8af5068c2ee) (ReplayFast.packedGroup 6 0x18386c516cc5b21814773a59a70a0fd8d3a279440349e85fe1b141db8fea3620fd404f1009f7e8669db286481da440804d194c60a17f87721fd9f7917cd1e617c860a868442310886511dcc60a17fa1751c4d1e617b9e991b9c40e1089ead1b1d27a7a585f679b46771bf9e2d18ddc4e7128d4916cdbca1809bbd154c5525cc860e182a0b1154dea67b08602799454387b860e83044c35d0843b10e85fe17d9e7910ddf6217b9f5d0fae3960fa442318285ee7a5440706683a1041c6663408105100e15617fa12d0f1c3c62e28bb668243c767c8b9267b43a3803a05617d9fe10e6dfe6796860e8164343022a6c50cbc3fa0fc8072186430f0f088cd0bcc3420bc42833b0934a3829ff1097c92e234825d09fcfc213142634cf8d81097c92e25888de174424b9989e4a9c2421b00d802262742070cb860282542039198869073e70a548a689046dd5e17d9d59045e432131410f41da94a9a640b304699ea04599e22959682043893208099d202c99b609295223c0980e677855267540b30468a565a080b208099d2036811667899ea07399da043893208b95223c0a93e08f99de675974e603813a128870a3f9a616773420304699ea07399da01ed41e3a88bda33e8de201e952228841cf0739282451a40a0468a565a08116678810e24c80b2453842211399d26038d1669c843666d41cf04681166788a565a08cd628580b1045c11a3c099d633c810e02c822e22b958a81b91725d8980280799da2dc968235999d20c78a2a336818649090c640786c5043c0b208b811a04399e23c088ae45c99d65d8a01e5a099d20c780da2e98cda04599da071966e28a81ce5178b0a39690c62bb82ea677891e0e68cf255983a267085b20b78525045e01e45c8be23d78d82001821a324a9b22a7410f046810e5d880b267a8b3a54899de0458e1667641173538cc602c811a3c099d62eb817e8c7928648c82fea27974e42b410f0c383b602c811a04395226778d4e26c8116053c14e09b8e7a3d6829a1b6414f400900e1bb8f5251941174a690fe4a297d6046968233580b21bd876a60380d6aa899b64daa55267681b60a0410f2dc811a0c3968233583b602c9522677a6064a2929a5f590fe04386f61da980eaa880d666d826206da551043c11a54899de2ce8b720c380b208b8d76043814e0baa68a2b2a56696689d5043c11a54899de0c396820ed817604381aa04699d602c90ae99b83c65d3410f05d8b720469522677a6064a08c2e67a8cd635680b208b810e95499b640a83224988a263c0a66a3e999d6081a66e676410f02c822e080a66902cc11a09f81165d880b21db840611186aa9b940b304681165d8827e11499e209784462cc830e0e2a6e667699d604381961aa89e22de80b290082720e3411704684c267883fe09f84026768bea67a95223c0811667799d6674a93e5d38b9e18d893225ba28e264854259346372fa876e4e48f5e3f28ad21d59349100c11a13099e254899ea6778c2e3318f02675863667494a63199282422908e902a06a63b8402530463704684c2678827e3c099d62de99ea1dc8b3e24c41173a88cfa5488f0294a941e0459f55130cd8a09fc11a56041af3bd81721be915505ccdc605c411b04c811aa2881ae04c8d76428800a20089a25489a1e295969209f97729ed831e6848f0208f9a06130981d09fc13235d800a42881ae09f8b3aa84839f25e923a0898167059886909fc3b604c90a235d95226878cc609481ae9548b3a06d827e24a426f2b9908508fe3de2a68b1506bcb3a06b813235d800a428aa1106bd52204c8d7604683c23c0964e400884291f88ce06b830e1f5886a709a68a05341af295846104cca5604c417337486ed04ccae20468b3a05c84629a08132671a70643690769f187a905ccb3a06b811a2b88172276800a23e99c61f58f025938fda21041730468ae2563830e5a2981603588921ca81ae68995226858cce08f817266e832240a893a4e6aaa223e910e67191b280f87d505cc1ae35c8ae2260936a05c813267141733c0a84605c822508fcc8a30e8ae906bcae20c3968a35c811a5639a2624c8712250800a5489a1633381ae605933a66e8b3a23e8782671897a732892506bcb3a2b895226858802002830e5a283b6046958e23e99c641d8f0259399fe3f99002355817ea1e99f269c99ba210832223c8d8670982ea053411b1b981ae0468b4e0e78d8a5a288020c795223c0964e4009a1667f8fe61bb8d563618e7a0baa70a1f490da18da90609b829e3f2867631f8f1e67c823e68246e70468b4e0e78d7642888025dc96925488f0259390023b786ee6879a063f98756128a3a267e82ea3038cfa28d87d22ac46379c282a2436449f3d58f4e19241af0e78b61046cb4e04681ae1ed84561b983fa12786351edc45622d41af2d3839e1db8a3211589961ed411b0e7877e046845606b9e16265899d2d3cb522d34b632b897692d4cd8a00288fa2ce4b4f6738ae242899c50e7c25e0e78b4e4288b32))) (q (q (ReplayFast.packedGroup 6 0x1ec9bea51482b9032c9f2032420f0e7808300c99e1015d9e2020805648e803300c9a91015c17666387026c78f2e032805608384336a489920dac36a37c420f05da70aa048aca05c80a1015cf7e663870205d80ca6c78f2e404900240e878a1e19a726b780569c1803e9c2800a0ad82aa9a28c5617f860e21aa09a75d8a5e82740576c7998e5e8896e6789a9226483ae41a85a6230833e47684b201540cb663900240e9b1e26b891a215801e008a70a1f09a921748992a4587b637c408305d998e1c09b1e3cb8f7e67880825e8896e08384320328856002a70a19e865110cdb1e66397a225b878a0a1a7066a48956264a70d032c67219280ca1838009032dc4282e9c46032420f16d89ae1e1847a7119c42832a0ba3dc8b5aa118991020d98e1c08f7e6789b1e35c83b60d1808269c85b626b878611e8432710907207e408305d8f7e67890126c39ade020820e0ba82f693a96c9083dade33283b63f9a67a6bc8b321e281662b283f5020c34606d998e493925690290fa0209b0208393aa5b29b7e0b944333df863a3cb87868329c428f68f71100cd0214743cb13e90850e6ccf2147803a0dfd0021f8436310092790cedc5a17d9d150c3c7321cb82e50c0c73a1cf82e50afc51a0af423b1509eb5005c97608985ca41d903a0c08666005a709057c5f21c440e71da876290c80e5003c00e0e695e203596e1039c15e28c80e5046d07625c40e70df876e0ce846208e876203990b63c0830d039cf021da87621db823a0df833a1188fbe3f08ef600289fa1f1811a0d88aaa0398b220218caa28d861a1a189bd0d8c76e1d8876a0f28aa10cec15e0ed8d720d189821db837e0d8a94608e84321da87621ad86a64da8fbe3f0903a21b80b2130843e41386da33e852e3f78746209833914be41292c863d130c4ae123443f35ca4123c093b90e6c00e58c80e204c423b0df82390bcdad22e09ad508ec7621db84c208e8a56118861d08ec4c210f876e1d8863a3df869e1a686923ef8fc21738a56118800a252839a14b82f2293823a78a9e4657e9e4108ec60e08e452f1db82e5130c7620ed86061ab869a0028402084843e1db8faa3f084c27a7909214b4607954815d10fc43e1d845cf2d98b6a350a9da29083f6a57846116cc9a2002458740e8cf2417446b11a83f5156e69a1a5a47d146c51a85b8516783451b152851914bdb1ea9c95c90afc2be84543631a5869aa5142bf81f8532761415f98590024038f521da87620d88f0202c876e3ef8fc23b786ee42aa06e1c786de057800a39589021a486a208982bd10fc00a0f2c90202c42bf0d682be0f29a3e6be89526a1433b0ce83590f2c13a2a89de50d8c76a02c8a5612e435b04e8aa200142f3aae8bbaaa042e701695c908ec23a7ba42df0bd9381093c52e1569d71027c43e093809d012ca624ad92be48390de49d817e01242470919f950b3c586417423f59a905d080c7061c5874222141ef82ca3e284c41d7028820205cc5b2181860a1839c41050c2f20094133016951502ac0aa010405b0168142428823604c88262ce4143050805a2958235050c05a08d9522540958256f82f601695c23538cd608d81d63f984d24978ffa050951e0c7a452abc96522238b720338f0254d82ce0af95b5050d50256095be0bd805a5708d4e08d81d63f984d24978ffa49592264939146902900233593563df83ca05c86ee1d58e22559850242a8c9a56c81ee56682de0b9888e54d87a2636823e276897a3c795ba55c95a22e18b2e28a8ac2596aaee29b8dea05042e7540958256f82f60d642df32680ce2a887a2137865625e859a165883250e41d70028b3a23f964e568405b2b88d76068909e1f48d762b881a2427958233c95622b88d76068909e02395be81b8cf235a951e0c781d601690760f0964e3828fe63a7959a25d88820b785ce0b9a72a27b95b256e8ca60d4a63254d405b35d8ae2068909e547808e56f8cce33c95a201683ae0d89662466959a44a888e40e8e7600e905e54d8fe640086b25fc8eea56d41d735d8ae2068909e547808e56f8cf255c896e07595a241a83aea3b919a44a888e474803a54d88c2400851e1f841d735d8ae2068909e547957225b8f2e0c7808e56f82f681b8cf241d83c25938fe63a7959a075a2fe69c8f72088980254d878e1c39f19075d5725478b7235a95b207595ba9ca95b640988d63468ab5075cb260758c1e3dc82226ff89ed1f4d172540435322383510f2d35a4de90a21f4420f0d184420838a7e0f286651f4d36e33c87d255893311f4d36e4d691724cb87d202395be224934ea749341224d36e4d691724cb87d202395be59393423f9a30e4de47d32b8936d122cc3230fa919024c7d21228c324ca80911f4c47212247bf06380411d6c75a1cd873e6c4475b60f874261e44af34e8d3630e8c3e23b88f225e87bd122e66234e83f630e8c9e322808a1228aae9df8e0612b8759122cc3e30c808a0c5a66234e84891edc57e41746c726685f66ef4403100a096) (ReplayFast.packedGroup 6 0x57f808e33c8d762b3917255da70a5f988323f984c269c851e16b815e0d58f860c381a21ca9af66c4a8866b8435702684420c39f8a7719eaa874835605f9685057c4c611c8aca1de815e08c9bd6408909e23f9681130c46a02e840d12fc9920cf88590fcc3fa64883f10cfcfda0cf8c5912cc51e19244af41795fe40d85ad110c05a565443f15f905110ccdbe3728ead03acce603a43330cc9e0a8a38a628a543330cc9e06299a2910ccca5e0cc44232bc8af62af9afe2779ad5106c7a63419c16708860270b440f10384221b9440b54380d65b643c70f180990eae3620fb82daa2d436b2059f890d4dada0bd96b90cacd6e53a404b37a8049027c09e50189210c5cc9e30e841905ac16a6bc424f763854609342c70b18a6a0bb42d32ea86610aec2d26639c8a6a4422b08a8b5622f41d75c99715043cd7271f898e1f3409b02c8099027d6765a8895a5b4404b2988e2a0128e6d020e56628740571e080e661d4033232862e236a709005c0323df83c259395fe005822691f897e25d836a236a4ca9c290da00d80220a79876118989e10085ad005cf7e593900e57f90760f080326c78ec67fc80561a786961a6855aa70809e6c097a23ca8082005810e2368b0e9c240176c78032015869a0f08f7e41d964e4038ec67fc869ea709b023ca95fe1a5855a02799e222e80161eb96caa2d84621d985b626b847a223a0f5020ccb274b866e62940573df964e4038ec67fc864a1be90760f080326c780565e881d621780826c08caa3ca82ba62983168de86ca1ae9cea39587263a285b50c5c8c620a9d190aeccb2403866d075c0563df964e4038ec67fc864a1be99e241d80323298c3e075a4ca98c85b626b872611e9c41075cc9e32999e20f09b1e8de8d7e0ea86ca1aea5963959b023a28f2a26ba0dd020c0563df964e4038ec67fc864a67890760f080326c785e60ae885e448a70a6c09e4a3ca8082236a37a1b2a0dd020d7a23df99e200c801619c96ca11885b60c783a60d49add015cf7e593900e3b19ff257f90760f080326c78d7225f87d62cc809e0b982121b387326c08a6a3caa20a73989ed00ccf7e02080560c58d720ed832a59380320da9c26075436b593a47e20a839d0cac3160ed8d7266380561c080826c78f2e3df9a92169836a262803219ea18e0008eca3da8e32414431766380561c080826c78f2e10c8056593907600c81fb26580cb10484be0894057020998e3df9b1e07e97a2015964e4ca881a1929af20c5840a26580ca998a18a9c184b213243173df8056170881a1be964e192907622e81fa020890a5828412032aac212584de17e8315015db1e66381fa5e8896e0209a92264932a6bc840a65280565f9908622782ea41b84560ca96ca6b784e6a02921244a93e66c3440b25b8f2e3df82e629d871aa4c853d015cf7e678808207e881a1929082400932a2649a926c7998e5e8896e002994a10298aa7339cca01597eaab0a17e0fda36222a440b6bc90126c399e21928fe6100843d07ed98e6c7840a3df838a0b9871a0208f2e4ca9af229d81fa421906e0ca8c2a8828db641441fb0e2932a6bc8a762068fe640490821929b0e12b81fa05d930a1409add07edaf24049b0e3558fe60ed8d7213183f20fd808a11082ea0c582d65b2848a134801207e92562ae94aaa6744af0ed9c268d485e20fd8c4a9a2440b6638f7e0e282e61c6808222e964e4ca820a6789b0e2068fe66bc96ca33382f61928a765fc925e3fe840a03b955a4e09a4619c85b5102d00241d83b635c822691f84ae0f3a75e0b681fa9c280c67e440833df84c202086160f0964e102820e089a47e25e88d9130cf7e1e299e200288fe6a4964e102820a1e744b31008461020c08218b84c25f983f640083b68d884b1130c2ea6639b1e1bd8f2e170932a6bc84c2421906e0ca9ade4bd8ba24849b0e98492564b490623e744c33df932a6bc862e0ba998e6c79a92256906a3cb8fe6404a3fa6c399e212c838a9b982e61e384425b28cce5fc924e49791463fe90965568c8269197ee69c9add12ccf7e678881a192998e6c79a922568f2e26484b2100886216d9a461e6a14671da23512cd7a24ca9af24049b0e6788fe66c7843f5b2a5f25fc440b6c7998e5e8896e3cb8f7e4049b0e4008fe641d820e0ba841200c87e24ca9af21409ade2358ba249390268db91463468d1631d8409104c996236a379083e70a436862e0a78789032db1e66397a225b8f7e40080321f8800a67890126c38fe619c98aa015932a6bc80ca9c2890a43681760b98462a1e84126b740cb00c8f7e678800a40087e26c7998e5e8896e19c98aa015932a3cb9012a3580ca710a0ca711a0bea118f7236d8e4652a8b464c540cb67890121fc850252aa1d9015c9922a087da2028a3a87140336c7998e3cb99e21c0805608397a203280323df9012002843e709886a059a7069c2a68a11582e61e2867510fc3c2404822691f88461eb839e1e2878600fa8b60aa829e1658db610e439f0f084c6)) (q (ReplayFast.packedGroup 6 0x128881222c419f0f083f6021964d056cdba7bc411f7cf8f827ce40af215843d024c24602187e901cc09207a932a64a819e00284c600089023c08eea3c386fa57f807216b861e0a182b67a780ae12d8cfa3a1a4ad02bcac6aaf407306782aa03e8c4e0fe832e34b86d201c80ad034c0d29e681d5024d32a07a823a0478f02024878a3ba803a421800a14a815a192423b024932a0478f021e28eea42181ea05c800a192823a056c15a25f8145047d32a00e811e41d81ea4ca800a08ec902084c8fe1099a91047c1ea4ca90763c0803a14a8009024c1ea4ca84c6084838e2c38f0202490760478f9a00e800a0948335047d082131821a0f98fd1024c7b26fa8092352811e0c395fe8d887e5047c4c619a83b60478281086c50633f92720da409302484c5084cb1a131400300086c655a412328f8121066c19a02641eb0268172066c19a4298465066ca2e026417300e9329056c3c291f8fda22e839e015840211883a9029c0a683b87f684140a720280a5040d17208c40c72228099021c856021817242080c66f084c627983c2448885e27b8ec63c0815a81b800a04082c62008551056d92a002864a0e9810212d89020f1410308e86021829e71031c85602184c66f08172028908227985ca3b18e0a7fca8469bd80c60408bea0534103131958a1d4871e11840c71f5897e0848485021ce0a02180c60149ff1031d0822158b0e0f9841902ae0c21f6a1c9024dbea1ec87a9021c08621582cd021c0863b18649021c85602180921ec814e7094093021908221594663c08dc63d68f567099bea0f89899021cf02420807e2158e0a3e98fba02180920568c5d024cfba3e98dca371807e62783e22fa989a32b8caa6fa8e562829c2613a86ba0e440873718ca230f87b20c5815a13b9c2501bc5b203c405320680523b18fd20248d3a34b8ebe2068eea02a86d6021806e0408ede61d803a0318eaa91540ab3b1881a01481020a987ed024c1022068ec636e80920a980aa90489aa6fa40ab04080920a9881a3b18b35024c0520fb807e3af8ec24cf81023ba881a3ae8ede27f8ece4d940530408eea3b0881a3ae8ec63b78ebe0a883de086a73a4cfa4123b692ea014809202a803a4d940ab0a887b261d8c9e02a8eaa2ab40930a8803a30a40533278eba014809250441033b08ebe040811f36383de09841033ba8ec22068eba3b18ede36e81ea63d89aa06684063ba8ec207a811e0ee83e204081963af818a0cea4727d588a5047cede2068eea3b08eba07a98f636e89aa066811e9a081963af818a0ce8ec64cf83ee9049bea0a58aa62439085066cec60f78356066829e1ec82410d5cec23b18ebe0efaa7e72ba41107ae6623ba800a3af8ec236e8ede3b1881a0d580123ae81ea0d8800231883a10d8cdba3af8ede3ae881a3b08ec60d580120d881eb00e81ea065827507ac05e07a82750d8c5f60ef83de0e8435735a8d6e305805e26aa8310ceccaa004a4750b3c3e644f4283118913d03ac196062994a1aa83b619386ea10b81f621aa6620e3407301c80e9093c24e763828249f9d7d0a0c54a23a41532ec8bae0bb40ab01b815202a421740ea39d081d64e42d415f11e888e18d411b3d486fa9c08525030c67a0d8404b503917202680b242780322b396925dc8976110803a02399ce6878efe0e6981d00cc09a02c909e4299a2681b8ace00e808e55d95966879772030804a5b9890627d888200c40c3026909e4299a2655d977245c8ace565874202c808e00e80c2241a1e626da1d5030c2260f085be18885aa0fd89329488216aa3404b01299ce013c616089404b45c96920c7809a36b8efe0eb913260792464ef893210581c267e8bee2f59a063cc9a1100ec03a2b8804e81b8d6a42d804a2c68ca220d404f00e8ec6013a06e8ce8ae202380c24039ff22bf91724208d6a1dc9e4a0f6a68aa588d4a275886a1568171030c03a2b8808e35a90860469172030404f00e8ae20238d6a40e804a0139086120811a030e68a1dc404f4038ae200e903a012a06e33c8d6a3b190827fc8bfe2bf84b261da5e205c841d012e06e030900e3b18b1a7fc403b0128ae200e903a03089f2013a06e8ce82a257f8d6a2c690820a0821a55d8c621f08ca61eca83a01540c381b8cf24218b1a94d894e1a14097081a73500ec03a013957626380ba012a33a81b8ae235a89f22c690820a08c620ce8001013e06e8ce804a0a88ae235a9076421a6622c6900e7fc821a51483de0e78ca691f8056030a632932404b81ba33a2b8815e0ad878a01290769c281460f0964e25d85e9012d5762b8815e8cea06e0ad878a18e805614295fe33c809602e87ba263836211c89ea79289ba1ed85623849a761be84ae3ac8eba3078b26012804e7b79e867b89d423e09169013c5fe013404b7b1a25e77ca266012a155025e33a81b815e0ad80562b895fe0238cf235a903a69c89d20b387b600e851e12c907a42085ae3b0845a90492ca13683da0258619057c4c627a8aca045a06e2dc8ae2) (ReplayFast.packedGroup 6 0x18016003c05267840070988009000c00a00480220bb909e00188fa0009ac9001c01200882ee4278006002802e6b24007001800e593402300f802200490a2429800a19a9b7a08c90863f99012287819a240aaf20e2815208d403f00490a2429800a41d9ace00bc8f6066402300490a242985b219a97d208c90863f99012287916206640130018cfa06682420038002014400f40085021f84007091800e001804e00485b201a4013003824641d80060db804e05180ee59390021f8a37a188a70a236867222e8fe600b82ea02098aaa4f83c20109af26c394aa4098aba259400700b8246003964e40087e20668fe60f088ba247801216d800691f86229c282ea008838a58280820bb803e0109af26c396ca39784f500fc2ee42797ce5c291626e3402f00b803e01782ee4279b51017d0a64289b5500fc03e42990a212a403f0bb8ba24279b7500bc04200b82ee0b49af100bcb9e10a4023003824600188ca2a183c291f80ee008801216d819a002823609d8c2a1c280a9001c02200485b6003964e403824620686fa40087e20f09076231a75e132994a998823609d8c2a001806234083027369cdea889899001c00613393f5008c01216d8246003964e40390021f8819a0f088ba41d800a18a862e185a7069c2a47e0e088da9d78882211878e00f82b60aa802a093a44e38e904a2da865a01783be22685161fca14d004c246003964e40087e20f0840200494e64ef862e185820e9c1a47e236838248e8461004c246003964e40087e210088ba00483aa2318022242aada283402340088c620686b241d846225e83ce236802e008a70a04b86321674013091800e59390021f884020f088ba41da47e232862203ba70a19c84120e2a9c6171400f091800e0049086206906e1bc4013003819a091800a40087e2371801209d8c2a01b84b28da8c9a1e8a6b602293be1af8a860ae834a3c9408b09190021f8806e0038dc612c8c9a1e8801230a82768da804208d84023a29012066808a02e83b6a518a9e168889a036809d01bc00e09190021f8801201b83b61008e8a371901212c80fa26293bea9785a2a7186320fd40fb137a9228fe87c20fd802e008812e1658626166406f1008dc64049002118898e0ea865612c401309190021f88dc6404a93e003838a652801201b84d603e898e12c81daa4840fb003824640087e240d8e8a404a93e004806e048805e13594e60e2808a08580b9022e93e8a5a1fe8a38f9609485d501bd01240087e2100994a00a94e60e28e8a40d8dc6264806e1788a0e1259082022802e29184e20de8e5607c8f71022c3f22a1802a0668646186aada12282d6022823e08a82c1022e91601a80420cc856609e846e16e86423e68a5a21ea24d01ac252200a1d5010dae26b9909a6b74013404800e09190021f88402652802a539838a3a290363718fe60668c1635b8a3e0488a86264806e1788a0e12590820fc82ae0a2806a01080122d198da13c82521908f960bb823221e815901ace8a138859900ac02a0078791003c19a091800a16d800e03e8c2a305838a022810e01a905240090121f8903628f8e5607f8f62264806e0af406b09180fa30a994a3058dfe3aba44e38e813a01a934a0a0889d04ec2b60a3a9da2db406b0668dfe913808a002824616d800e03e8c2a0438432a4aa0de3f992f636c8eae38e994a0e2806a420813a21d82ae11581b207b87f21f2a0ad06cc2523e382ee08c868e056db12a8a97a504ecc1635b8d3a35097ea2a48b6d043d94a0fd97e60ee83e9022c24603e8c2a6528c1600385b618a8ffe206808a0d083f65f98d421928a3e0a08e3214340fb00385b6066824603e813a10c810e11d862a998966a14d9d8a0fda3623e18522153a14d043c24606685b600380fa04e8dfe3ab8e3a05686fa10c800a06ca92a0a1904a4fd81de04382a638d9d0e1fc9c610a9e75222682a612ea14e145a0ed0a9c3720c281e61b041df16d81de219834612f875e00182350a1c432225819906ce2169ad87fe885848e412833e0299c06212413b04e862a197862a20685c218ba5a61be8db206c81ff9dca52506cd7e60fd82e2885413b04e883a0b2849903ec00e16d824609d805e07f850e652838a18a875e264806e0af80fa0aaa9da06ca6ca9d141ff6528dfe3aba44e38e8b6a2d781fe350934a2bea9da0fdaac20a1806904ec13a148855685c413b881853284f400f06682460028296003838a652813a0e190521f8903634a905e32682a612e898e02ea2121f687de83aaac216442a713a985104ed05240081d9003c24609d8c2a0a5800e0df9051003c5b60668d2a04e889a102800e4288aa10a5cdfe774400704e80050a0cc160a28b6d001c5820d6800608c90a610242470028246098c9020664247000821306680530848009000d5fe002964e0f0900e7fc89c60148ec6982a7069c2a47e0219e4a9d788da0e0800210e866e21194526f78a85090c00a0f2964e084c21214a423b1a1908507ac64a42141d7))))) (q (q (q (ReplayFast.packedGroup 6 0x8ce800e593804201681e600383c29c1803e232a65500fc00e0f080420fb88da01d82e69c1805a15e907628182da00f81e626190122cea8b6340866a041a2da042878e08080b630a82767069cda21240770038042016a7061888225016c00e0f080420fba70601f90760168076024878a15682da23689769f986e20008d6a45ca5229a08b02214409300383c2016804202183ed01dc0ea0b9405b593800d010c2e6010803a00440434ca800e2ce8042112809e023964e56f8fe6016952a57d95960c78d5601b400f016807656b800e0b94077024805a56b917204c8ae20b9808e01d4093016957654a408b33b802d020e31a00b406b2b7a845018cf56325405309f9e9d013c2fe05f8b3900bc02e0048ae2014804e6d5405f11488ad014c04e022805e01491725b880820ba8062244a70a4368a526d282f667e40630138092578802e1d0805e01491725b8806a0ff80626aa898e029c37600c40930178ace014408300b804e017805245c96e201a8062696893621f808a3df808e6d28cce9479aaa4ca8082593406b013805e01a8051022c02e004802e01388e60138ace578802e02297b245c96e20189a5a21f89361cb82562709aaa47d91fa0f090768db9232a83a2b606d8d0a34689caa5e9b368cc8c9e217408b0179576014405f3df805e00b406300b801201380626aa808a5ec90763df808e00e90864ca8081022c02e01380626aa80f6004406300b8012013802e01887422b395e1018c06201391725b8802e0dd99f9018c06a013c04e00ba33a004404f018804e00b8092117809a1d09585018c02e018808a004406302a8062029802e0248ae2023816d02ac02e0048062029802e2518ae241d808e421972a6d140a700b80ca013802e1d080aa027c45e45c8131013c02e42780e20248ae211280a65eb804e4a8808e593809a6d18fe63a7404f00b80922b8844a5eb8946027999a02980e225d809a222804e220409f00b809e01880c9027c02e027802e018809a004802e2508d762b881a25eb81c2aa9912e5f5808e62d9b45038c02e027802e038806203a97ad038c02e03b80e200b800242780a60dd809903bc02e03acae200440e34279aa5032c0a602ad0a201440a72b88101027c44a0044093004802d022c02e2b8844a42797ad020d1723f9802e0189b4a6cd8d5667e96e20c7806f222a56d01ad5765ec4063427802f00b800201895226b64063674802e014800201895b20208d4e310806e5ae83528cbaaf24a28fe65f5a3de4e09831018c02e000806a1118061020cf0209a406f00b8a56000406b00b800201b806a56c979200b805222e8f022ce9ada6b4826a05f8022981a8e665f406f6a0802e000979201a95b201495220a48f026b4959e008997d01ac02e674806a6a0800a00088fe2ce406b01a9792674806e265964e41d80c901bc02e014817a6b480025938a565488fe640096ba6b6aaf2a8a86ee1d3888e3d58a3e2a5983101ac02e0088001018e6e600b8b3203a9ad2078874d00bccf200b91de56c402f6b981726b4806200b91725ae95765e4831e0bc806a65f8022018817208b8cf24e1406b071a5f63cf97e1018dae645c96ba55d97920c78be656c80626a083ae41a9662257912a44b91d25f5958a0239ada33399d200e835e0e69739018c03a5938fe605c9ad245c96ba55d97920c78b3a2068cf20239ada6748d5695b888e12c9831014c0126b7404f240a239010cb3a000403f06987bd00bdad600b9b3a6d08ae24279b3d00bdad635d801100acb2a17740230088b3a90c8b3a00880e600b802a0459bc21dc402b01080e60088b3a00b803e02c8ae200289023f995223c08ede400802a1d580922dca3620fb82a20b988421c8a2ea610983eabc9635010c0b22b8800a039802e01087f22029f85010c0e600b8ae200280b27d887f682c403f2b880b2002803e0108206086404302c800a00f860217b8042204820682a4043002860202c803e081843500fcf3a2038812141860a78d402f2ce80e600b8e7a021826d00bcb3a0398086414402b039814d008cea642aa3de2698ea63b79002046401705a8bae0ac4013000800a0988b39003c02e00240070c79e21000c0024ca80120018ce633e8c8e322819a000800a240805241d964e0f0885e92c8fe612d83f60ba8081001c00a005800608488fa42990a26b3400700580060034017002819a240802200582ed008c00257f964e22e81923ba804e008802a00f8062426800a06689020108bb600090763c383c222e964e90c85b6397872611e806a0a5808a01b8ca630f9c4219ba4ca156408b35c9c365ea817a21c406f5938fe60f0907627b80a6020406b71ba11e71a89ed018c0025938eea12c404f3ba807212ca431008c02217686b24a38786021403f22e8a1e00a800a0668902010800241d8eea5938fe606483c219a82320bd83d2495922619a8232066800241784b239689ce16d80e2057965a2b19b8500ac00257f850216b40231769c269dc8029004c2ee) (ReplayFast.packedGroup 6 0x1c02600080ba0018023040982d001c0020098736042957681b8b7201581025e3807e0c78022001808e014804e6ab8cce08780aa005a8e1015c09a42799cd013d09e6b04027000a06e01380160099a8601589de0239a8d015c10a02e805668b903a60980d633c804e0d38016019958a001873e01797860c78cda124922a3fe91ea670405f562955e50383460ca80ea6e8404f2dc810a02e98260359a8a01380620018a4a1cfaa5255d9785013da8a33c80260159a2e40e810a03b805e0619785009c10a02e982603580023c080061cf803a63880265e1831e00a804e2f288066a2407b01e8585040cae2043407f65e810a5e3807e05240bb0328001015c05604080ba00180f2427978d040c0ba03c978502ec00204183fe207898e02e8006042a06e2dc81121d0909e51e947600e80520239aae6b081020059abaaaa910e62d8031040c87e0c880da087a93a060836606e81be0408915044e06e04283fe20780ba6a680520239a866a381126a28016036a0266704113071857295caa4501cc08a01c410b00f8109043d09e001410b03e96a242796b5041c0e28ce410315b91e103ec056001407301c8d91001c00603cd57600040ef08b98e5019c22e01940eb08b878d039c22e088400f652800d038c45e00340cb00e8399023d52202340c700e88c9030c03a22040b700e882102cc03a0f540af00e8819028ca4e284402f2a3802d027ce8600b40973a5802d01bca8a00b406b28d802d011c03a1f840070018012068400700f809608c831e0118006000806a41990766a5956e0eba80a44a91d20239b120149af63579b068bf802e0c6809901ac096001823201a8002493803a02390864ca9b123f99af65fc809901adb2208c831e00ea36e46c966297d9a96664907622088ca0db92a21e5891e40a883e21e8099011c096443a36e01192a20c991b2001803a026866a21ea5fa94599926a59b22232902a25aa03d011c04619a8231011c00602580466a5956ea0240470c7803a6c8888297d9991001c09600e800235d800645c8232068956e0119ace81b839a0238b72026982a6af82de0358736458910e446858a3f9816243e81b64d290866ad8576170868628faaf5011c0960008d76068917208c803a04f912e5f5839a023809a62d875a0dd4007000917208c80c6000917200e88e2003823241d90863f9932a0258006220804625188ba81b839a0268b72553806e668987a07080d6162404745c823241d90863f98045001c096000917208c803a41d90863f992a202788ca001804700e932a22e809a01b9b91001c03a000907642188da9c2818e1e5831e238800e206932a35a882e46f8046001802e8bfaaca01a409f41d81f901bc31e458806e2518d566de40975e9803a5f4866a08c8002428808e06897c2025932a593809a5ee8fe62228d565008042074825a00b40975f4800202397c25e990a2068866a08c803a5e2956e026888a23d839a5c882de1cda2c9021c5be23c407b3aa802d01cc02e302800d018cc0600b405700e8b39014c03a4ca404f2fb802d00fd172000403b00e800100ae06e00040172f5802d004cd76000400b33685129214003002964e00080162c1400b00f8002004802a0028b3a42d80520218022998867e013405300080161a2403f00580021a28002004802a0148b3a021802219f867a00f4053000801200a819e2ce4017000801200a800a3228c8e2ce8016067802a2d28b3a00880a200fc07e264840d005cf023b7802a00f801642da6622ce8022013c07e2648095005cc8e322802a41d964e0f081ea626904a0188bea0a640130008b3a00080523c095220048022003908640086ee01583c209280166c59b0e4ab998a13f817e2eb81ae0a4807235b849e28f807a013a74e3528b6e3f081661ec407b4a59b0d01cc02e1089afe14e922d005c05242180023f98f02004800e00580726bc4017015805242180023c0801200880b2003809e66086fe02b826a01e801502bcfe6959aa663318d4e3f98f4aabc81c25af820a5e5409f3f9807305fa87a06b802d015c0524218fe60008f0202c800a23f952200480220039a926a3996e6a69a86353817e2eba87a00b807a6a28abe4b3844d014c00202c800a23f952200480220038d3e41d812a6a49a8e027805601c8f02a599a862eb80ae014409f00080b200288fe548801241d9a8e6a4802204a8d3e00380722b2a96501cc0b223f996e1bf8cc605d80726a1809e07581b6072972e00b407301c81aa90040ab52ba422430409f2eb8d523d2403f111803d024d63660e971a163984900ac09e02a82260398092265809e3bd8ede3ef8faa59390760f0877e02a88f200a84ce213991902ac09e1d280e621a9c260498456073409f02480e601f874a362867a00289921dfa432030829e184407f01f80f1024c44600fa6e501fc1120e58681006c01a0c140772ab802d016e2fe00b40435fc8ada0be403f06281966528d72193847e1dd81f609c8c3e0978fd1003c042)) (q (ReplayFast.packedGroup 5 0x288d5602e97620bd80be005806a02480ca03090520b78fe615a911102fc02a0bd80da05ba02639685865de409300a809e11280ba5d8a06e0068db2028906a03881265e6815e024910e90291464c093f1024c34e0b780ca02440bb81b801a36c80a233c809e038831e598912a44b817a39d97d6029801601199da0338135029c3b200a40a341a809e038844a5e780ba677831e59883ae44a912e05e91d25f59afe0c68015027e33a000402b000810603c800200a803e0448e0204c812e0c780ca051816a035809e04d8139027c02a00f8112053809602f808200e910e446a36e43e9662099806e01c804e02c80aa05d803611a409702080f6070896e162402b000802a041400f00380e2028407704880de33289de583816e05f881648a916e1574047011806b03a80960278239011c076416806a400804501ecd4a014cd322d0805100ac00200a80ee33c9562054402b00a8936207917203b810e023813201e804e3f99162052407b0ff816601880a500ac02a00f80ee043402b000802a01e80ee056407b059807a032801a36c813204280fa22288f604582de5f591fe27080ee2478142054411755d8119042c1660dd8efe04540fb55d8109015c05603e409302480f9047c11e03e4053014a6f505fc49203e40ff03f80f905ec31203e417334780f905be67203e407f01f80f905ac73e03e41671d080f9058cf8e03e415f3ca80f9056c052699415301497bd053c0526be414b0149a05051c05260d413b01499d504cc0524ab412f014979504acba203e41272ec80f9048ce5e03e411b014971d045c052604411301496bd043c0525bb410b0149765040c71603e40f71c680f902fc052660407b02c80fa014807a427999d01ec05203e807a02f909e5ef407b03e874202081c224f858a03680d601e805203e909e61b40ef42780f9020c00203e8bbe2dc808103ad0020278045009c00245c80de03696320409635001c026001403700d8005021c08600140d32818005031c8a29ad40c322880d102fc0f600140bb22880bd02dc0c600140b3030800502ac36e00140a39c18005026c0b6001407f3df8f7101cd076001406f0f08005018c8a226340572ef84a643d80de397a4c2015402f9c28005006c01a383802e01b905e017c0ae1be401f9278995006ce0e2c480a2286801e006405729c8c6a29e404f593800500dc0b60218976236402700da4ca02c4007000800604140230388071001c002042800602e80d60088025) (ReplayFast.packedGroup 4 0x34027040800d004c0ee003c02a000a33a038800e45c96d281b80126c2801655d97aa0c7808e6c58d56277800a0bd99e9004c02a000800e45c96d255d97aa0c780120eba33a038a06e2dc8cf22afa9e2755801a05890f202e80fd004c01200380268ce9b1d009c01201c802a0039b1e67a917233c9576023a06e03890865b497aa6c5801a3f9831e35582f602e9651003c03e00a8036000808e5b1a06e02780e230b844a588800e0eb906a3558b1e5b08016277801a04980ca5a09636009806605a812201d9df61fea52d003c06e003805302c80b6026800701c806e000804e81b8d6a33c89a602b9002001aaca1bea75e01e400f000802a00d917259d803a003807201394fe55da06e33c8fe65b1962205c81c225b8e76235801601a807e039801f007811d00dc00200e809e038844a35a8cf281b801a36c809201b807201389a602b90021be80ba028979e025998a02c80860268036001aaca9d783f60148c61028c02a02780e233c803a81b801a02e809226980ae1be804e3f9807201b81261128d6a35580a20c7809659482ea0bd83f624c817602c80864c2aaca005815502ec0ce0368045028ccf25d880be01a905d024c02a81b801a36c809e038844a))) (q (q (ReplayFast.packedGroup 3 0x7402b81b801a36ca33a0389172005801259f9702070809a01580ca59040170058086041401700c802a0eb80120088082022917281b801600696fa01180960719d56502403300a917200c804a01da33a81b808e03280e20068066004970258c809a77d403345c80360ff806203180c200c4037004969d00ac06e014400700180b5009c0260708036162400f00a8042003404b012800d00cc03200340d7a1e8029033c37600340c3280800d02fc00e500802902cc13e00340a3a7d800d026c9de00a40972af8029024cd5600a4087059800d01ec12a00a407723d800d00dc93e) (ReplayFast.packedGroup 2 0x2b5400700580020c7809e0388006024809a00282ea00780b244a8e76029401f013802e3f981760354007000801600ea06e0068db201e809e03880da009808600499a668780ce01c80aa0348005005c0f200f80160049629005c00245c83fe00580a200a808a008805a039807e59e806a)) (q (ReplayFast.packedGroup 1 0x81b8cf2023801a5f180ba002806a5dc800e3f9904e269805d002c0160008006004809e038808e5f180be5dc4007001800202b89a6022806a) (ReplayFast.packedGroup 0 0xf20058002004800602780e2)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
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
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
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
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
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
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z735:=zu 14 0 [12,10,6] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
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
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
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
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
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
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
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
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  intro h16 h64 h78 h81 h90 h92 h94 h96 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33455 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u126 (R u124 (zu 57 1 [56,59,61] (by decide)) 124) 126),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.1⟩,⟨Z735,(zp true [21,38] [32] 0 1 (by decide)),Z735,Z735⟩,⟨Z1322,(zp true [19,22,55] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2091,(zp false [6,54] [46] 0 1 (by decide)),Z2091,Z2091⟩⟩,⟨⟨Z174,(zb 9 0 (by decide)),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z174⟩,⟨(R Z986 u81 81),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1530,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1530,Z1530⟩,⟨(R u124 bk107.2.2.1.1.1 124),(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩⟩,⟨⟨Z340,(zb 31 4 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),Z340⟩,⟨Z1106,(zp true [7,38,55] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1771,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),Z1771,Z1771⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z486 78),(m.conC 7 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1205,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z1205,Z1205⟩,⟨Z1973,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z1973,Z1973⟩,⟨(R u126 (R u118 Z2774 118) 126),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),bk107.2.2.1.2.2.1,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨(R u78 Z804 78),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1385,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1385,Z1385⟩,⟨Z2155,(zp false [17,23] [40] 1 0 (by decide)),Z2155,Z2155⟩⟩,⟨⟨Z194,(zb 17 1 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z194⟩,⟨Z1003,(zp true [7,19,38] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1581,(zp true [21,47,55] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk109.1.2.1.1.2,(zp false [3,5,30] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z360,(zb 38 2 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),Z360⟩,⟨Z1150,(R (zp true [11,19,62] [] 0 0 (by decide)) u127 127),Z1150,Z1150⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,25] [32] 0 0 (by decide)) u90 90),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1221,(zp true [14,21,47] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨Z2023,(R (zp true [35,38,62] [] 0 0 (by decide)) u127 127),Z2023,Z2023⟩,⟨Z2810,(zp false [6,33,39] [] 0 0 (by decide)),Z2810,Z2810⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R u126 (R u118 (zu 61 1 [60,57,53] (by decide)) 118) 126),(zp false [17,18,39] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z904,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z904,Z904⟩,⟨Z1421,(zp true [19,47,55] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨Z270,(zb 20 4 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),Z270⟩,⟨Z1031,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1031,Z1031⟩,⟨Z1615,(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),Z1615,Z1615⟩,⟨(R (R Z2482 u110 110) u128 128),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨Z386,(zb 47 0 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z386⟩,⟨Z1167,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1167,Z1167⟩,⟨Z1867,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1867,Z1867⟩,⟨Z2661,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z2661,Z2661⟩⟩,⟨⟨Z604,(zp true [11,14] [32] 0 1 (by decide)),Z604,Z604⟩,⟨(R Z1248 u96 96),(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2053,(zp true [38,47,55] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R u64 Z2845 64),(zp false [9,23,24] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 0 3 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z959,(zp true [37,41] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1490,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1490,Z1490⟩,⟨(R u107 Z2241 107),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z308,(zb 26 5 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z308⟩,⟨Z1076,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),Z1076,Z1076⟩,⟨(R Z1646 u16 16),(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u96 96),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z402,(zb 51 5 (by decide)),Z402,Z402⟩,⟨Z1187,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1187,Z1187⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [14,38] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1305 u81 81) u90 90),(zp true [14,41,55] [] 0 0 (by decide)),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2069,(zp false [5,17] [46] 0 1 (by decide)),Z2069,Z2069⟩,⟨(R u118 Z2882 118),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u126 (R u124 (zu 57 1 [59,61,41] (by decide)) 124) 126),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.2⟩,⟨(R Z749 u16 16),(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1326,(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),Z1326,Z1326⟩,⟨Z2095,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),Z2095,Z2095⟩⟩,⟨⟨Z179,(zb 11 1 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z179⟩,⟨Z991,(zp true [7,11,55] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R (R Z1543 u14 14) u62 62),(zp true [21,35,55] [] 0 0 (by decide)),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z346,(zb 33 3 (by decide)),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z346⟩,⟨Z1124,(R (zp true [7,41,62] [] 0 0 (by decide)) u127 127),Z1124,Z1124⟩,⟨Z1778,(R (R (zp true [25,38,62] [] 0 0 (by decide)) u90 90) u127 127),Z1778,Z1778⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(zp false [3,30,54] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨(R u78 Z503 78),(zb 62 2 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1209,(zp true [14,19,21] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨(R u118 Z1981 118),(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u126 (R u118 Z2778 118) 126),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R u124 (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) 124) u128 128),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z812,(zp true [26,55] [32] 0 1 (by decide)),Z812,Z812⟩,⟨Z1400,(zp true [19,35,38] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨Z2178,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2178,Z2178⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 17 5 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk65.2.2.1.2.1.2⟩,⟨Z1007,(R (zp true [7,19,62] [] 0 0 (by decide)) u127 127),Z1007,Z1007⟩,⟨Z1585,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z1585,Z1585⟩,⟨bk45.2.2.1.1.1,(zp false [3,6,54] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z369,(zb 41 1 (by decide)),(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),Z369⟩,⟨Z1155,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),Z1155,Z1155⟩,⟨Z1841,(zp true [26,35,47] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z573,(zp true [7,28] [32] 0 1 (by decide)),Z573,Z573⟩,⟨Z1226,(zp true [14,22,26] [] 0 0 (by decide)),Z1226,Z1226⟩,⟨Z2032,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Z2032,Z2032⟩,⟨Z2817,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2817,Z2817⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R u64 (zu 62 0 [63,54,30] (by decide)) 64),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨Z908,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z908,Z908⟩,⟨Z1430,(zp true [21,22,28] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.1.2.2.2.1.2,(zp false [20,24] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z282 78),(zb 23 1 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),(R u78 Z282 78)⟩,⟨Z1038,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z1038,Z1038⟩,⟨(R (R Z1622 u96 96) u127 127),(R (zp true [22,31,55] [] 0 0 (by decide)) u96 96),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R Z2486 u128 128),(zp false [3,18,23] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z390,(zb 47 4 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z390⟩,⟨Z1175,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1175,Z1175⟩,⟨Z1876,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),Z1876,Z1876⟩,⟨(R u124 Z2665 124),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z614 u92 92),(zp true [11,37] [32] 0 1 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1253 u96 96),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨Z2057,(R (zp true [41,55,62] [] 0 0 (by decide)) u127 127),Z2057,Z2057⟩,⟨(R u64 Z2857 64),(zp false [9,23,39] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨Z156,(m.conC 11 (by decide)),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z156⟩,⟨Z968,(zp true [38,41] [32] 0 1 (by decide)),Z968,Z968⟩,⟨Z1506,(zp true [21,26,47] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk43.2.1.2.2.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z318,(zb 28 1 (by decide)),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z318⟩,⟨(R Z1089 u81 81),(zp true [7,35,38] [] 0 0 (by decide)),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 55 3 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1191,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1191,Z1191⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1310,(R (zp true [14,55,62] [] 0 0 (by decide)) u127 127),Z1310,Z1310⟩,⟨Z2079,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z2079,Z2079⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,bk43.2.2.2.1.1,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.1⟩,⟨Z755,(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),Z755,Z755⟩,⟨Z1361,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1361,Z1361⟩,⟨Z2099,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z2099,Z2099⟩⟩,⟨⟨Z186,(zb 11 5 (by decide)),(zp false [17,39,57] [] 0 0 (by decide)),Z186⟩,⟨Z995,(zp true [7,14,41] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1573,(zp true [21,37,55] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u45 Z2312 45),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z350,(zb 35 2 (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z350⟩,⟨(R u118 Z1131 118),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1782,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),Z1782,Z1782⟩,⟨Z2575,(zp false [3,39,54] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [47] [16,32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1213,(zp true [14,19,55] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨(R Z1991 u110 110),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u96 96) u127 127),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2790,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z2790,Z2790⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R u124 (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) 124) u128 128),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),bk1.1.2.2.1.2.2⟩,⟨(R Z828 u96 96),(zp true [28,37] [32] 0 1 (by decide)),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R Z1409 u92 92),(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2204 u110 110),(zp false [17,39] [40] 1 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 18 3 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.1⟩,⟨Z1016,(zp true [7,21,41] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1589,(zp true [22,26,28] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨(R Z378 u16 16),(zb 42 0 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R Z378 u16 16)⟩,⟨Z1159,(zp true [11,21,41] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1853,(zp true [26,37,55] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R Z2649 u60 60),(zp false [5,17,23] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [7,37] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1231,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1231,Z1231⟩,⟨Z2044,(zp true [37,38,55] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2832,(zp false [9,17,23] [] 0 0 (by decide)),Z2832,Z2832⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),(zp false [17,20,51] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R (R Z931 u81 81) u90 90),(R (R (zp true [31,62] [32] 0 1 (by decide)) u96 96) u127 127),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1466,(zp true [21,22,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.1.2.2.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z289,(zb 24 2 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z289⟩,⟨Z1042,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z1042,Z1042⟩,⟨(R u64 Z1629 64),(zp true [22,41,55] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.1.1.1.1,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z394,(zb 48 1 (by decide)),Z394,Z394⟩,⟨Z1179,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z1179,Z1179⟩,⟨Z1884,(zp true [28,35,47] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u124 Z2671 124),(zp false [5,20,54] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z618,(zp true [11,55] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1276,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1276,Z1276⟩,⟨Z2061,(zp false [3,23] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨(R u118 Z2867 118),(zp false [9,24,39] [] 0 0 (by decide)),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩⟩,⟨⟨⟨Z161,(zb 5 1 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),Z161⟩,⟨Z972,(zp true [41,47] [32] 0 1 (by decide)),Z972,Z972⟩,⟨(R Z1513 u94 94),(zp true [21,28,55] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk107.2.1.2.1.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z328,(zb 29 2 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z328⟩,⟨(R Z1094 u81 81),(R (zp true [7,35,62] [] 0 0 (by decide)) u127 127),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1745,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96),Z1745,Z1745⟩,⟨Z2522,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 57 2 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1196,(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),Z1196,Z1196⟩,⟨Z1943,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1943,Z1943⟩,⟨(R u118 Z2763 118),(zp false [5,30,54] [] 0 0 (by decide)),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u78 Z702 78),(zp true [19,55] [32] 0 1 (by decide)),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1314,(zp true [19,21,41] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2083,(zp false [6,20] [40] 1 0 (by decide)),Z2083,Z2083⟩,⟨Z2942,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R u124 bk107.2.2.2.2.1.1 124),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.1⟩,⟨Z773,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),Z773,Z773⟩,⟨Z1371,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩⟩,⟨⟨Z190,(zb 14 3 (by decide)),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z190⟩,⟨Z999,(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),Z999,Z999⟩,⟨Z1577,(R (zp true [21,38,62] [] 0 0 (by decide)) u127 127),Z1577,Z1577⟩,⟨bk109.1.2.1.2.2.2,(zp false [33,39] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z354,(zb 37 1 (by decide)),(zp false [24,30,39] [] 0 0 (by decide)),Z354⟩,⟨(R u118 Z1140 118),(zp true [11,19,26] [] 0 0 (by decide)),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,28,55] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,14] [32] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1217,(zp true [14,21,35] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨Z2018,(zp true [35,37,55] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2797,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2797,Z2797⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R u126 bk109.2.2.2.1.1 126),(zp false [17,18,23] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [28,55] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1414,(zp true [19,38,47] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk43.1.2.2.2.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 20 0 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1022,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z1022,Z1022⟩,⟨Z1594,(zp true [22,28,47] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,17,18] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z382,(zb 42 5 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z382⟩,⟨Z1163,(zp true [11,22,26] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1860,(zp true [26,41,55] [] 0 0 (by decide)),Z1860,Z1860⟩,⟨(R Z2653 u60 60),(zp false [5,17,39] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z592,(zp true [7,47] [32] 0 1 (by decide)),Z592,Z592⟩,⟨Z1239,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1239,Z1239⟩,⟨Z2049,(zp true [37,47,55] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R Z2837 u127 127),(zp false [9,17,39] [] 0 0 (by decide)),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 0 1 (by decide)),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.1⟩,⟨Z936,(zp true [35,47] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1477,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1477,Z1477⟩,⟨bk107.2.1.1.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨Z296,(zb 26 0 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z296⟩,⟨Z1065,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z1065,Z1065⟩,⟨Z1636,(R (zp true [22,55,62] [] 0 0 (by decide)) u127 127),Z1636,Z1636⟩,⟨(R u49 Z2505 49),(zp false [3,20,30] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z398,(zb 51 0 (by decide)),Z398,Z398⟩,⟨Z1183,(zp true [11,28,55] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1888,(zp true [28,38,47] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2681,(zp false [5,23,33] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1293,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),Z1293,Z1293⟩,⟨Z2065,(zp false [3,33] [40] 1 0 (by decide)),Z2065,Z2065⟩,⟨Z2873,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2873,Z2873⟩⟩⟩,⟨⟨⟨Z166,(zb 7 0 (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z166⟩,⟨Z982,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),Z982,Z982⟩,⟨(R Z1517 u94 94),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩⟩,⟨⟨Z333,(m.conC 5 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z333⟩,⟨Z1098,(zp true [7,37,55] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1754,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1754,Z1754⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z474,(zb 58 3 (by decide)),Z474,Z474⟩,⟨Z1200,(zp true [11,38,41] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨(R Z1966 u54 54),(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u118 Z2770 118),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R (zp true [21,31] [32] 0 0 (by decide)) u96 96),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1318,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1318,Z1318⟩,⟨Z2087,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z2087,Z2087⟩,⟨(R (R Z2968 u60 60) u62 62),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u124 (zu 57 1 [56,59,41] (by decide)) 124),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk1.1.1.1.2.1⟩,⟨(R Z746 u16 16),(zp true [21,47] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1323,(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),Z1323,Z1323⟩,⟨Z2092,(zp false [9,17] [46] 0 1 (by decide)),Z2092,Z2092⟩⟩,⟨⟨Z175,(zb 9 1 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z175⟩,⟨(R Z988 u81 81),(zp true [7,11,35] [] 0 0 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1540 u14 14),(zp true [21,35,38] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk45.1.2.2.2.1,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z341,(m.conC 11 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),Z341⟩,⟨Z1107,(R (zp true [7,38,62] [] 0 0 (by decide)) u127 127),Z1107,Z1107⟩,⟨Z1772,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u90 90) u127 127),Z1772,Z1772⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z492 78),(zb 62 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1206,(zp true [11,47,55] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨(R u118 Z1975 118),(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u126 (R u118 Z2775 118) 126),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩⟩,⟨⟨⟨Z35,(R u124 (zu 59 1 [58,57,51] (by decide)) 124),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z35⟩,⟨(R u78 Z805 78),(zp true [26,35] [32] 0 1 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1397,(R (zp true [19,31,55] [] 0 0 (by decide)) u96 96),Z1397,Z1397⟩,⟨Z2175,(zp false [17,23] [46] 0 1 (by decide)),Z2175,Z2175⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 17 2 (by decide)),(zp false [18,24,30] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1004,(zp true [7,19,41] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1582,(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),Z1582,Z1582⟩,⟨bk109.2.1.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z363,(zb 38 3 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z363⟩,⟨Z1151,(zp true [11,21,22] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨bk107.1.2.1.1.1,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1222,(zp true [14,21,55] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z2025,(zp true [35,41,55] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2811,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2811,Z2811⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R u126 (R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u110 110) 126) u128 128),(zp false [17,18,51] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z905,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z905,Z905⟩,⟨Z1424,(R (zp true [19,47,62] [] 0 0 (by decide)) u127 127),Z1424,Z1424⟩,⟨(R u43 Z2225 43),(zp false [18,30] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R Z273 u14 14),(zb 20 5 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1034,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),Z1034,Z1034⟩,⟨(R Z1619 u96 96),(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R Z2483 u110 110),(zp false [3,17,30] [] 0 0 (by decide)),(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨Z387,(zb 47 1 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z387⟩,⟨Z1168,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1168,Z1168⟩,⟨Z1873,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z1873,Z1873⟩,⟨(R u124 Z2662 124),(zp false [5,18,30] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z609,(zp true [11,26] [32] 0 1 (by decide)),Z609,Z609⟩,⟨(R Z1249 u96 96),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨Z2054,(R (zp true [38,55,62] [] 0 0 (by decide)) u127 127),Z2054,Z2054⟩,⟨Z2847,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z2847,Z2847⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 3 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z960,(zp true [37,47] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1503,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1503,Z1503⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z309,(zb 27 0 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),Z309⟩,⟨Z1077,(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),Z1077,Z1077⟩,⟨Z1678,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1678,Z1678⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z403,(zb 54 2 (by decide)),Z403,Z403⟩,⟨Z1188,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1188,Z1188⟩,⟨bk109.1.1.2.1.1,(zp true [28,47,55] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u118 bk113.2.2.1.1.1 118),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1306 u81 81),(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2076,(zp false [5,20] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2885,(zp false [9,39,57] [] 0 0 (by decide)),Z2885,Z2885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 (zu 57 1 [59,49,41] (by decide)) 124),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),(R u1 Z18 1)⟩,⟨Z750,(zp true [22,47] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1327,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1327,Z1327⟩,⟨Z2096,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z2096,Z2096⟩⟩,⟨⟨Z180,(zb 11 2 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),Z180⟩,⟨Z992,(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),Z992,Z992⟩,⟨(R (R Z1544 u14 14) u62 62),(R (zp true [21,35,62] [] 0 0 (by decide)) u127 127),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z347,(zb 33 4 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z347⟩,⟨(R u118 Z1125 118),(zp true [7,47,55] [] 0 0 (by decide)),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1779,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1779,Z1779⟩,⟨bk113.2.1.1.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z509 u90 90),(zb 62 3 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1210,(zp true [14,19,28] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨Z1982,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u96 96) u127 127),Z1982,Z1982⟩,⟨(R u126 (R u118 Z2780 118) 126),(zp false [6,23,30] [] 0 0 (by decide)),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R u124 (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) 124) u128 128),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk1.1.2.1.2.1.1⟩,⟨(R u78 Z814 78),(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1403,(zp true [19,35,41] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨Z2201,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2201,Z2201⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 18 0 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.2.1⟩,⟨Z1008,(zp true [7,21,22] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1586,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1586,Z1586⟩,⟨bk45.2.1.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z372,(zb 41 3 (by decide)),(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),Z372⟩,⟨Z1156,(zp true [11,21,35] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1844,(zp true [26,35,55] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨Z2626,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩,⟨⟨Z579,(R (zp true [7,31] [16] 0 0 (by decide)) u96 96),Z579,Z579⟩,⟨Z1227,(zp true [14,22,28] [] 0 0 (by decide)),Z1227,Z1227⟩,⟨Z2035,(R (zp true [35,55,62] [] 0 0 (by decide)) u127 127),Z2035,Z2035⟩,⟨Z2819,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z2819,Z2819⟩⟩⟩,⟨⟨⟨Z87,(zl 62 0 [60,58,54,46,30] (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),Z87⟩,⟨Z921,(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),Z921,Z921⟩,⟨Z1434,(R (zp true [21,22,31] [] 0 0 (by decide)) u96 96),Z1434,Z1434⟩,⟨bk107.2.1.1.1.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨(R u78 Z284 78),(zb 23 2 (by decide)),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u78 Z284 78)⟩,⟨(R Z1039 u92 92),(R (R (zp true [7,25,62] [] 0 0 (by decide)) u90 90) u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z1623 u96 96) u127 127),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u96 96) u127 127),(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z391,(m.conC 10 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z391⟩,⟨Z1176,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1176,Z1176⟩,⟨Z1877,(R (zp true [28,31,55] [] 0 0 (by decide)) u96 96),Z1877,Z1877⟩,⟨(R u124 Z2668 124),(zp false [5,20,30] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [11,38] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1254,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1254,Z1254⟩,⟨Z2058,(R (zp true [47,55,62] [] 0 0 (by decide)) u127 127),Z2058,Z2058⟩,⟨(R u64 Z2858 64),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨Z158,(zb 3 0 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z158⟩,⟨Z969,(zp true [38,47] [32] 0 1 (by decide)),Z969,Z969⟩,⟨Z1507,(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),Z1507,Z1507⟩,⟨bk43.2.1.2.2.1.2,(zp false [23,33] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z320,(zb 28 2 (by decide)),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z320⟩,⟨(R Z1090 u81 81),(zp true [7,35,41] [] 0 0 (by decide)),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 9 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1192,(zp true [11,35,41] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1311,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1311,Z1311⟩,⟨Z2080,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z2080,Z2080⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,bk43.2.2.1.2.2.2,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.2⟩,⟨Z758,(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),Z758,Z758⟩,⟨Z1362,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z1362,Z1362⟩,⟨Z2100,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z2100,Z2100⟩⟩,⟨⟨Z187,(zb 14 0 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),Z187⟩,⟨Z996,(zp true [7,14,55] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1574,(R (zp true [21,37,62] [] 0 0 (by decide)) u127 127),Z1574,Z1574⟩,⟨bk109.2.1.1.2.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨Z351,(zb 35 3 (by decide)),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),Z351⟩,⟨Z1133,(zp true [11,14,55] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨Z1784,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u90 90) u127 127),Z1784,Z1784⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [55] [16,32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1214,(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),Z1214,Z1214⟩,⟨Z1996,(zp true [35,37,38] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2793,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2793,Z2793⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.sepC 60 (by decide)),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk1.1.2.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [28,38] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1410 u92 92),(zp true [19,37,41] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.1.2.2.2.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 18 4 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.2⟩,⟨Z1018,(zp true [7,21,47] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1590,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z1590,Z1590⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨(R Z379 u16 16),(zb 42 1 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R Z379 u16 16)⟩,⟨Z1160,(zp true [11,21,47] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1856,(R (zp true [26,37,62] [] 0 0 (by decide)) u127 127),Z1856,Z1856⟩,⟨(R Z2650 u60 60),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z589,(zp true [7,38] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1233,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1233,Z1233⟩,⟨Z2046,(zp true [37,41,47] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R Z2834 u127 127),(zp false [9,17,24] [] 0 0 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R u64 (zu 63 0 [55,47,31] (by decide)) 64),(zp false [17,20,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R Z932 u81 81),(zp true [35,37] [32] 0 1 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1467,(zp true [21,22,55] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.1.2.2.1.1,(zp false [20,33] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨(R u78 Z290 78),(zb 24 3 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u78 Z290 78)⟩,⟨Z1044,(zp true [7,28,41] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1630,(R (zp true [22,41,62] [] 0 0 (by decide)) u127 127),Z1630,Z1630⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z395,(zb 48 2 (by decide)),Z395,Z395⟩,⟨Z1180,(zp true [11,28,35] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1885,(zp true [28,35,55] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u124 Z2672 124),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1278,(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),Z1278,Z1278⟩,⟨Z2062,(zp false [3,23] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨(R u118 Z2869 118),(zp false [9,24,57] [] 0 0 (by decide)),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩⟩,⟨⟨⟨Z162,(zb 5 4 (by decide)),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z162⟩,⟨Z979,(zp true [41,55] [32] 0 1 (by decide)),Z979,Z979⟩,⟨(R Z1514 u94 94),(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [23,54] [40] 1 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩⟩,⟨⟨Z329,(zb 29 3 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z329⟩,⟨Z1095,(zp true [7,37,38] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1746,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u90 90) u96 96),Z1746,Z1746⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z455,(zb 57 3 (by decide)),Z455,Z455⟩,⟨Z1197,(zp true [11,37,41] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1956,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u96 96) u127 127),Z1956,Z1956⟩,⟨(R u118 Z2764 118),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u78 Z708 78),(R (zp true [19,62] [32] 0 1 (by decide)) u127 127),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1315,(zp true [19,21,47] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2084,(zp false [6,20] [46] 0 1 (by decide)),Z2084,Z2084⟩,⟨Z2946,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R u124 bk107.2.2.2.1.2.2 124),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.1⟩,⟨Z774,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z774,Z774⟩,⟨Z1381,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),Z1381,Z1381⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,18] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩⟩,⟨⟨Z191,(zb 14 4 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z191⟩,⟨Z1000,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z1000,Z1000⟩,⟨Z1578,(zp true [21,41,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.1.2.2.1.1,(zp false [3,5,20] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z356,(zb 37 3 (by decide)),(zp false [24,30,54] [] 0 0 (by decide)),Z356⟩,⟨(R Z1142 u94 94),(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,14] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1218,(zp true [14,21,37] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2020,(R (zp true [35,37,62] [] 0 0 (by decide)) u127 127),Z2020,Z2020⟩,⟨Z2801,(zp false [6,30,39] [] 0 0 (by decide)),Z2801,Z2801⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.2⟩,⟨Z883,(R (zp true [28,62] [16] 0 0 (by decide)) u127 127),Z883,Z883⟩,⟨Z1415,(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),Z1415,Z1415⟩,⟨bk43.1.2.2.1.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩⟩,⟨⟨Z247,(zb 20 1 (by decide)),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z247⟩,⟨Z1025,(zp true [7,22,41] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1609,(zp true [22,28,55] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨Z2435,(zp false [3,17,20] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z383,(zb 44 0 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z383⟩,⟨Z1164,(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),Z1164,Z1164⟩,⟨Z1862,(zp true [26,47,55] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R Z2654 u60 60),(zp false [5,17,51] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z593,(zp true [7,55] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1240,(zp true [14,26,28] [] 0 0 (by decide)),Z1240,Z1240⟩,⟨Z2050,(R (zp true [37,47,62] [] 0 0 (by decide)) u127 127),Z2050,Z2050⟩,⟨(R Z2838 u127 127),(zp false [9,17,57] [] 0 0 (by decide)),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 1 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.1⟩,⟨Z941,(zp true [35,55] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1487,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),Z1487,Z1487⟩,⟨bk107.1.2.1.2.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z300,(zb 26 1 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),Z300⟩,⟨Z1067,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z1067,Z1067⟩,⟨(R u64 Z1638 64),(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.1.1.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z399,(zb 51 1 (by decide)),Z399,Z399⟩,⟨Z1184,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z1184,Z1184⟩,⟨Z1889,(zp true [28,38,55] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk49.2.2.1.2.1,(zp false [5,23,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1301 u81 81) u90 90),(zp true [14,37,41] [] 0 0 (by decide)),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2066,(zp false [3,39] [40] 1 0 (by decide)),Z2066,Z2066⟩,⟨Z2876,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z167,(zb 7 2 (by decide)),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z167⟩,⟨(R Z983 u81 81),(R (zp true [55,62] [32] 0 1 (by decide)) u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1520,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1520,Z1520⟩,⟨bk107.2.1.2.2.1.2,(zp false [24,30] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z334,(zb 31 0 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z334⟩,⟨Z1100,(R (zp true [7,37,62] [] 0 0 (by decide)) u127 127),Z1100,Z1100⟩,⟨Z1755,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),Z1755,Z1755⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z475,(m.conC 8 (by decide)),Z475,Z475⟩,⟨Z1201,(zp true [11,38,55] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R Z1967 u54 54),(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u126 (R u118 Z2771 118) 126),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1319,(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),Z1319,Z1319⟩,⟨Z2088,(zp false [6,30] [46] 0 1 (by decide)),Z2088,Z2088⟩,⟨(R Z2970 u60 60),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u126 (zu 57 1 [56,61,41] (by decide)) 126),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.2.1⟩,⟨(R Z747 u16 16),(zp true [21,55] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1324,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z1324,Z1324⟩,⟨Z2093,(zp false [9,20] [40] 1 0 (by decide)),Z2093,Z2093⟩⟩,⟨⟨Z176,(zb 9 4 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z176⟩,⟨Z989,(zp true [7,11,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R Z1541 u62 62),(zp true [21,35,41] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z343,(zb 33 0 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),Z343⟩,⟨Z1109,(zp true [7,41,47] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1774,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1774,Z1774⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(zp false [3,30,39] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨(R u78 Z496 78),(m.conC 6 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1207,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z1207,Z1207⟩,⟨Z1976,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u96 96) u127 127),Z1976,Z1976⟩,⟨(R u118 Z2776 118),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R u124 (zu 59 1 [57,51,43] (by decide)) 124),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.2.1.2⟩,⟨(R u78 Z807 78),(zp true [26,37] [32] 0 1 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1398,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1398,Z1398⟩,⟨Z2176,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2176,Z2176⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 17 3 (by decide)),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk1.2.2.1.1.2.2⟩,⟨Z1005,(zp true [7,19,47] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1583,(R (zp true [21,55,62] [] 0 0 (by decide)) u127 127),Z1583,Z1583⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z365,(zb 38 5 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),Z365⟩,⟨Z1152,(zp true [11,21,26] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1833,(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),Z1833,Z1833⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,26] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1223,(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),Z1223,Z1223⟩,⟨Z2026,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),Z2026,Z2026⟩,⟨Z2812,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2812,Z2812⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R u64 (zu 62 0 [63,60,54] (by decide)) 64),(zp false [17,20,23] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z906,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z906,Z906⟩,⟨Z1425,(R (zp true [19,55,62] [] 0 0 (by decide)) u127 127),Z1425,Z1425⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z275 78),(zb 22 3 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),(R u78 Z275 78)⟩,⟨(R Z1036 u92 92),(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R Z1620 u96 96) u127 127),(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R (R Z2484 u110 110) u128 128),(zp false [3,17,39] [] 0 0 (by decide)),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨Z388,(zb 47 2 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z388⟩,⟨Z1170,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1170,Z1170⟩,⟨Z1874,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1874,Z1874⟩,⟨(R u124 Z2663 124),(zp false [5,20,23] [] 0 0 (by decide)),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z612 u92 92),(zp true [11,28] [32] 0 1 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1251 u96 96),(zp true [14,28,55] [] 0 0 (by decide)),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2055,(zp true [41,47,55] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨(R u64 Z2848 64),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨Z139,(zb 0 4 (by decide)),(zp false [17,23,54] [] 0 0 (by decide)),Z139⟩,⟨Z962,(zp true [37,55] [32] 0 1 (by decide)),Z962,Z962⟩,⟨Z1504,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1504,Z1504⟩,⟨bk43.2.1.2.1.2.1,(zp false [23,30] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z310,(zb 27 1 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),Z310⟩,⟨Z1082,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1082,Z1082⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z404,(m.conC 3 (by decide)),Z404,Z404⟩,⟨Z1189,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z1189,Z1189⟩,⟨bk109.1.1.2.2.1,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [14,47] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1308,(zp true [14,47,55] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨Z2077,(zp false [5,23] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨(R Z2891 u128 128),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u126 (zu 57 1 [61,49,41] (by decide)) 126),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z752,(zp true [22,55] [32] 0 1 (by decide)),Z752,Z752⟩,⟨Z1330,(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),Z1330,Z1330⟩,⟨Z2097,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2097,Z2097⟩⟩,⟨⟨Z184,(zb 11 3 (by decide)),(zp false [17,30,54] [] 0 0 (by decide)),Z184⟩,⟨Z993,(zp true [7,14,21] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R (R Z1545 u14 14) u62 62),(zp true [21,37,41] [] 0 0 (by decide)),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨bk45.1.2.1.2.1,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z348,(zb 35 0 (by decide)),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z348⟩,⟨Z1127,(R (zp true [7,47,62] [] 0 0 (by decide)) u127 127),Z1127,Z1127⟩,⟨Z1780,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z1780,Z1780⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,33,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z512,(zb 62 4 (by decide)),Z512,Z512⟩,⟨Z1211,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1211,Z1211⟩,⟨(R u118 Z1985 118),(R (zp true [31,47,55] [] 0 0 (by decide)) u96 96),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u118 Z2783 118),(zp false [6,23,54] [] 0 0 (by decide)),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R u124 (R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92) 124),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk1.1.2.1.2.2.2⟩,⟨(R u78 Z816 78),(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1407 u92 92),(zp true [19,35,47] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2202 u110 110),(zp false [17,30] [40] 1 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 18 1 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.2.2⟩,⟨Z1009,(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),Z1009,Z1009⟩,⟨Z1587,(R (zp true [22,25,55] [] 0 0 (by decide)) u90 90),Z1587,Z1587⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨(R Z375 u16 16),(zb 41 4 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),(R Z375 u16 16)⟩,⟨Z1157,(zp true [11,21,37] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1849,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),Z1849,Z1849⟩,⟨Z2628,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,31] [32] 0 0 (by decide)) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1228,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z1228,Z1228⟩,⟨Z2038,(zp true [37,38,41] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2820,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2820,Z2820⟩⟩⟩,⟨⟨⟨Z88,(R u64 (zu 63 0 [62,55,47] (by decide)) 64),(zp false [17,20,33] [] 0 0 (by decide)),Z88⟩,⟨Z922,(R (R (zp true [31,62] [16] 0 0 (by decide)) u96 96) u127 127),Z922,Z922⟩,⟨(R Z1435 u60 60),(zp true [21,22,35] [] 0 0 (by decide)),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z287 78),(zb 24 0 (by decide)),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),(R u78 Z287 78)⟩,⟨(R Z1040 u92 92),(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1626,(zp true [22,35,55] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z392,(zb 47 5 (by decide)),(zp false [30,39,57] [] 0 0 (by decide)),Z392⟩,⟨Z1177,(zp true [11,26,55] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1879,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1879,Z1879⟩,⟨(R u124 Z2669 124),(zp false [5,20,33] [] 0 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [11,41] [32] 0 1 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1255,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1255,Z1255⟩,⟨Z2059,(zp false [3,17] [46] 0 1 (by decide)),Z2059,Z2059⟩,⟨(R u64 Z2860 64),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨Z159,(zb 3 1 (by decide)),(zp false [17,24,39] [] 0 0 (by decide)),Z159⟩,⟨Z970,(zp true [38,55] [32] 0 1 (by decide)),Z970,Z970⟩,⟨Z1509,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),Z1509,Z1509⟩,⟨bk43.2.1.1.2.2.1,(zp false [23,39] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z321,(zb 28 3 (by decide)),(R (zp false [23,27,33] [] 0 0 (by decide)) u92 92),Z321⟩,⟨(R Z1091 u81 81),(zp true [7,35,47] [] 0 0 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1731,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),Z1731,Z1731⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,23,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 57 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1193,(zp true [11,35,47] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨bk109.1.2.1.1.1,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z698 78),(zp true [19,38] [32] 0 1 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1312,(zp true [19,21,28] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2081,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z2081,Z2081⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,bk43.2.2.2.2.2.1,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.2.1.2.1⟩,⟨Z764,(R (R (zp true [25,31] [32] 0 1 (by decide)) u90 90) u96 96),Z764,Z764⟩,⟨Z1365,(zp true [19,28,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2101,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z2101,Z2101⟩⟩,⟨⟨Z188,(zb 14 1 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z188⟩,⟨Z997,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),Z997,Z997⟩,⟨Z1575,(zp true [21,38,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z352,(zb 35 5 (by decide)),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z352⟩,⟨(R u118 Z1134 118),(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u90 90) u127 127),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [62] [16,32] 0 1 (by decide)) u127 127),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1215,(zp true [14,21,22] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2006,(zp true [35,37,41] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2795,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2795,Z2795⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,bk45.2.2.2.2.1.2,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [28,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1411 u92 92),(zp true [19,37,47] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,51] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 18 5 (by decide)),(zp false [18,30,33] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1019,(zp true [7,21,55] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1591,(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z380,(zb 42 2 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z380⟩,⟨Z1161,(zp true [11,21,55] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1858,(zp true [26,38,55] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2651,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z2651,Z2651⟩⟩,⟨⟨(R Z590 u16 16),(zp true [7,41] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1234,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1234,Z1234⟩,⟨Z2047,(zp true [37,41,55] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R Z2835 u127 127),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 0 0 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R (R Z933 u81 81) u90 90),(zp true [35,38] [32] 0 1 (by decide)),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1468,(R (zp true [21,22,62] [] 0 0 (by decide)) u127 127),Z1468,Z1468⟩,⟨bk107.2.1.1.1.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩⟩,⟨⟨(R u78 Z291 78),(zb 25 1 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u78 Z291 78)⟩,⟨Z1063,(zp true [7,28,55] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨(R u64 Z1632 64),(zp true [22,47,55] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z396,(zb 48 3 (by decide)),Z396,Z396⟩,⟨Z1181,(zp true [11,28,37] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1886,(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),Z1886,Z1886⟩,⟨(R u124 Z2674 124),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [14,21] [32] 0 1 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1279,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1279,Z1279⟩,⟨Z2063,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2063,Z2063⟩,⟨(R u118 Z2870 118),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩⟩,⟨⟨⟨Z164,(zb 6 0 (by decide)),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z164⟩,⟨Z980,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),Z980,Z980⟩,⟨(R Z1515 u94 94),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk107.2.1.2.1.1,(zp false [23,54] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z330,(zb 30 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z330⟩,⟨Z1096,(zp true [7,37,41] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1748,(R (R (R (zp true [25,31,62] [] 0 0 (by decide)) u90 90) u96 96) u127 127),Z1748,Z1748⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z459,(zb 57 4 (by decide)),Z459,Z459⟩,⟨Z1198,(zp true [11,37,55] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨(R Z1964 u54 54),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u126 (R u118 Z2768 118) 126),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(zp true [21,28] [32] 0 1 (by decide)),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1316,(zp true [19,21,55] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2085,(zp false [6,23] [46] 0 1 (by decide)),Z2085,Z2085⟩,⟨Z2956,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z2956,Z2956⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R u124 bk107.2.2.2.1.2.1 124),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),bk65.1.1.2.2.1.2⟩,⟨Z775,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),Z775,Z775⟩,⟨Z1382,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1382,Z1382⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩⟩,⟨⟨Z192,(zb 14 5 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),Z192⟩,⟨Z1001,(zp true [7,19,35] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1579,(zp true [21,41,55] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z357,(zb 38 0 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),Z357⟩,⟨Z1148,(zp true [11,19,41] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,9,20] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,21] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1219,(zp true [14,21,38] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z2021,(zp true [35,38,47] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2804,(zp false [6,30,51] [] 0 0 (by decide)),Z2804,Z2804⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,bk109.2.2.1.2.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨Z894,(R (zp true [28,62] [32] 0 0 (by decide)) u127 127),Z894,Z894⟩,⟨Z1416,(zp true [19,41,55] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk43.1.2.1.2.2.2,(zp false [18,23] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨Z259,(zb 20 2 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z259⟩,⟨Z1027,(zp true [7,22,47] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1610,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1610,Z1610⟩,⟨(R Z2457 u16 16),(zp false [3,17,23] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z384,(zb 44 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z384⟩,⟨Z1165,(zp true [11,22,38] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1863,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1863,Z1863⟩,⟨(R u124 Z2659 124),(zp false [5,17,54] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z596,(R (zp true [7,62] [32] 0 0 (by decide)) u127 127),Z596,Z596⟩,⟨Z1243,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1243,Z1243⟩,⟨Z2051,(R (zp true [37,55,62] [] 0 0 (by decide)) u127 127),Z2051,Z2051⟩,⟨(R Z2839 u127 127),(zp false [9,20,23] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 0 2 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z957,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),Z957,Z957⟩,⟨Z1488,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1488,Z1488⟩,⟨bk107.1.2.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z302,(zb 26 2 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),Z302⟩,⟨Z1068,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z1068,Z1068⟩,⟨(R u64 Z1640 64),(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z400,(zb 51 2 (by decide)),Z400,Z400⟩,⟨Z1185,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1185,Z1185⟩,⟨Z1890,(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),Z1890,Z1890⟩,⟨(R u118 bk113.2.2.1.2.1 118),(zp false [5,23,51] [] 0 0 (by decide)),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [14,35] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1302 u81 81) u90 90),(zp true [14,37,55] [] 0 0 (by decide)),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2067,(zp false [3,39] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨(R u118 Z2878 118),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩⟩,⟨⟨⟨Z172,(zb 7 3 (by decide)),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z172⟩,⟨(R Z984 u81 81),(zp true [7,11,19] [] 0 0 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1521,(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),Z1521,Z1521⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(R (R (zp false [27,29] [40] 0 0 (by decide)) u92 92) u94 94),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩⟩,⟨⟨Z335,(zb 31 1 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z335⟩,⟨Z1101,(zp true [7,38,41] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1756,(R (R (zp true [25,35,62] [] 0 0 (by decide)) u90 90) u127 127),Z1756,Z1756⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z480 u14 14),(m.conC 0 (by decide)),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1203,(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),Z1203,Z1203⟩,⟨(R Z1969 u54 54),(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u127 127),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u118 Z2772 118),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(zp true [21,35] [32] 0 1 (by decide)),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1320,(zp true [19,22,35] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2089,(zp false [6,39] [46] 0 1 (by decide)),Z2089,Z2089⟩,⟨(R Z2971 u62 62),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u126 (R u124 (zu 57 1 [59,61,49] (by decide)) 124) 126),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.1⟩,⟨(R Z748 u16 16),(R (zp true [21,62] [32] 0 1 (by decide)) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1325,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1325,Z1325⟩,⟨Z2094,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z2094,Z2094⟩⟩,⟨⟨Z178,(zb 11 0 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z178⟩,⟨Z990,(zp true [7,11,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R (R Z1542 u14 14) u62 62),(zp true [21,35,47] [] 0 0 (by decide)),(R (R Z1542 u14 14) u62 62),(R (R Z1542 u14 14) u62 62)⟩,⟨bk45.1.2.2.1.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z344,(zb 33 1 (by decide)),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z344⟩,⟨Z1112,(zp true [7,41,55] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1775,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),Z1775,Z1775⟩,⟨(R u118 bk113.1.2.2.2.1 118),(zp false [3,30,51] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨(R u78 Z498 78),(zb 62 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1208,(R (zp true [11,55,62] [] 0 0 (by decide)) u127 127),Z1208,Z1208⟩,⟨(R u118 Z1979 118),(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u126 (R u118 Z2777 118) 126),(zp false [6,20,51] [] 0 0 (by decide)),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R u124 (zl 59 1 [58,57,63,51,43] (by decide)) 124) u128 128),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk1.1.2.1.2.2.1⟩,⟨Z810,(zp true [26,47] [32] 0 1 (by decide)),Z810,Z810⟩,⟨Z1399,(zp true [19,35,37] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨Z2177,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2177,Z2177⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 17 4 (by decide)),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk1.2.2.1.2.2.2⟩,⟨Z1006,(zp true [7,19,55] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1584,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1584,Z1584⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z366,(zb 41 0 (by decide)),(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),Z366⟩,⟨Z1154,(zp true [11,21,28] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1837,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u96 96) u127 127),Z1837,Z1837⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z565,(zp true [7,28] [32] 0 0 (by decide)),Z565,Z565⟩,⟨Z1224,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1224,Z1224⟩,⟨Z2029,(zp true [35,47,55] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2816,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2816,Z2816⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R u64 (zu 62 0 [63,58,54] (by decide)) 64),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk65.1.2.2.2.1.1⟩,⟨Z907,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z907,Z907⟩,⟨Z1427,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1427,Z1427⟩,⟨bk107.1.2.2.2.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z281 78),(zb 23 0 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),(R u78 Z281 78)⟩,⟨(R Z1037 u92 92),(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R Z1621 u96 96) u127 127),(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R (R Z2485 u110 110) u128 128),(zp false [3,17,51] [] 0 0 (by decide)),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z389,(zb 47 3 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z389⟩,⟨Z1172,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),Z1172,Z1172⟩,⟨Z1875,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1875,Z1875⟩,⟨Z2664,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2664,Z2664⟩⟩,⟨⟨Z613,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z613,Z613⟩,⟨(R Z1252 u96 96),(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨Z2056,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),Z2056,Z2056⟩,⟨(R u64 Z2849 64),(zp false [9,23,30] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨Z141,(m.conC 4 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),Z141⟩,⟨Z967,(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),Z967,Z967⟩,⟨Z1505,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1505,Z1505⟩,⟨bk43.2.1.2.1.1,(zp false [23,30] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z315,(zb 27 3 (by decide)),(zp false [23,24,51] [] 0 0 (by decide)),Z315⟩,⟨Z1083,(zp true [7,35,37] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [25,28,62] [] 0 0 (by decide)) u90 90) u127 127),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z405,(zb 54 5 (by decide)),Z405,Z405⟩,⟨Z1190,(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),Z1190,Z1190⟩,⟨bk109.1.1.2.1.2,(R (zp true [28,55,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [14,55] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1309,(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),Z1309,Z1309⟩,⟨Z2078,(zp false [5,23] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨bk49.2.2.2.1.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.sepC 58 (by decide)),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.1⟩,⟨Z753,(R (zp true [22,62] [32] 0 1 (by decide)) u127 127),Z753,Z753⟩,⟨Z1360,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1360,Z1360⟩,⟨Z2098,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2098,Z2098⟩⟩,⟨⟨Z185,(zb 11 4 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),Z185⟩,⟨Z994,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z994,Z994⟩,⟨Z1572,(zp true [21,37,47] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z349,(zb 35 1 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z349⟩,⟨(R u118 Z1128 118),(R (zp true [7,55,62] [] 0 0 (by decide)) u127 127),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1781,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u90 90) u127 127),Z1781,Z1781⟩,⟨bk113.1.2.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 62 5 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1212,(zp true [14,19,37] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨(R u118 Z1988 118),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u127 127),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2787,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2787,Z2787⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R u124 (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) 124) u128 128),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),bk1.1.2.2.1.1⟩,⟨(R u78 Z818 78),(zp true [28,35] [32] 0 1 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R Z1408 u92 92),(zp true [19,35,55] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2203 u110 110),(zp false [17,30] [46] 0 1 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 18 2 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.1.1⟩,⟨Z1015,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),Z1015,Z1015⟩,⟨Z1588,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1588,Z1588⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨(R Z377 u16 16),(zb 41 5 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R Z377 u16 16)⟩,⟨Z1158,(zp true [11,21,38] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1850,(zp true [26,37,41] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2647,(zp false [5,17,20] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1230,(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),Z1230,Z1230⟩,⟨Z2043,(zp true [37,38,47] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2823,(zp false [9,17,20] [] 0 0 (by decide)),Z2823,Z2823⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R u64 (zu 63 0 [62,55,31] (by decide)) 64),(zp false [17,20,39] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨(R (R Z930 u81 81) u90 90),(R (R (zp true [31,62] [32] 0 0 (by decide)) u96 96) u127 127),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1439 u60 60),(zp true [21,22,41] [] 0 0 (by decide)),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z288 78),(zb 24 1 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u78 Z288 78)⟩,⟨(R Z1041 u92 92),(zp true [7,26,55] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1627,(R (zp true [22,37,62] [] 0 0 (by decide)) u127 127),Z1627,Z1627⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z393,(zb 48 0 (by decide)),Z393,Z393⟩,⟨Z1178,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z1178,Z1178⟩,⟨Z1882,(zp true [28,35,38] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2670,(zp false [5,20,39] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R Z617 u92 92),(zp true [11,47] [32] 0 1 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1275,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1275,Z1275⟩,⟨Z2060,(zp false [3,20] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨(R Z2863 u54 54),(zp false [9,24,30] [] 0 0 (by decide)),(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩⟩,⟨⟨⟨Z160,(zb 3 4 (by decide)),(zp false [17,24,54] [] 0 0 (by decide)),Z160⟩,⟨Z971,(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),Z971,Z971⟩,⟨Z1510,(zp true [21,28,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk107.2.1.2.1.2.2,(zp false [23,39] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z326,(zb 29 0 (by decide)),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z326⟩,⟨(R Z1093 u81 81),(zp true [7,35,55] [] 0 0 (by decide)),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1742,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1742,Z1742⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [3,24,39] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 57 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1194,(zp true [11,35,55] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1939,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z1939,Z1939⟩,⟨(R u126 (R u118 Z2762 118) 126),(zp false [5,30,51] [] 0 0 (by decide)),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨(R u78 Z699 78),(zp true [19,47] [32] 0 1 (by decide)),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1313,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z1313,Z1313⟩,⟨Z2082,(zp false [6,18] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zl 58 0 [59,56,62,50,26] (by decide)) u60 60),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk65.1.1.2.1.2.2⟩,⟨Z772,(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),Z772,Z772⟩,⟨Z1367,(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),Z1367,Z1367⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩⟩,⟨⟨Z189,(zb 14 2 (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),Z189⟩,⟨Z998,(zp true [7,19,22] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1576,(zp true [21,38,55] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk109.2.1.1.1.2,(zp false [30,54] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z353,(zb 37 0 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z353⟩,⟨(R u118 Z1137 118),(zp true [11,19,21] [] 0 0 (by decide)),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,11] [32] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1216,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1216,Z1216⟩,⟨Z2017,(zp true [35,37,47] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2796,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2796,Z2796⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [28,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1412,(R (zp true [19,37,62] [] 0 0 (by decide)) u127 127),Z1412,Z1412⟩,⟨bk43.2.1.1.1.1,(zp false [17,51] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 19 5 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1021,(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),Z1021,Z1021⟩,⟨Z1592,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),Z1592,Z1592⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z381,(zb 42 4 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z381⟩,⟨Z1162,(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),Z1162,Z1162⟩,⟨Z1859,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),Z1859,Z1859⟩,⟨(R Z2652 u60 60),(zp false [5,17,30] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [7,47] [32] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1237,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1237,Z1237⟩,⟨Z2048,(R (zp true [37,41,62] [] 0 0 (by decide)) u127 127),Z2048,Z2048⟩,⟨Z2836,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2836,Z2836⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 0 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨(R (R Z934 u81 81) u90 90),(zp true [35,41] [32] 0 1 (by decide)),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1471,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1471,Z1471⟩,⟨bk107.2.1.1.2.1.1,(zp false [20,39] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩⟩,⟨⟨(R u78 Z293 78),(zb 25 4 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u78 Z293 78)⟩,⟨Z1064,(R (zp true [7,28,62] [] 0 0 (by decide)) u127 127),Z1064,Z1064⟩,⟨(R u64 Z1634 64),(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z397,(zb 48 4 (by decide)),Z397,Z397⟩,⟨Z1182,(zp true [11,28,41] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1887,(R (zp true [28,37,62] [] 0 0 (by decide)) u127 127),Z1887,Z1887⟩,⟨Z2677,(zp false [5,23,30] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1292,(zp true [14,35,55] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2064,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z2064,Z2064⟩,⟨Z2872,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z165,(zb 6 4 (by decide)),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z165⟩,⟨Z981,(zp true [47,55] [32] 0 1 (by decide)),Z981,Z981⟩,⟨(R Z1516 u94 94),(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z331,(zb 30 2 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z331⟩,⟨Z1097,(zp true [7,37,47] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1749,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z1749,Z1749⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z463,(m.conC 2 (by decide)),Z463,Z463⟩,⟨Z1199,(R (zp true [11,37,62] [] 0 0 (by decide)) u127 127),Z1199,Z1199⟩,⟨Z1965,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1965,Z1965⟩,⟨(R u126 (R u118 Z2769 118) 126),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R (zp true [21,31] [16] 0 0 (by decide)) u96 96),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1317,(R (zp true [19,21,62] [] 0 0 (by decide)) u127 127),Z1317,Z1317⟩,⟨Z2086,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z2086,Z2086⟩,⟨Z2966,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2966,Z2966⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,bk107.2.2.1.2.2.2,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.2.1.1.1⟩,⟨Z776,(R (R (zp true [25,62] [32] 0 1 (by decide)) u90 90) u127 127),Z776,Z776⟩,⟨Z1383,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1383,Z1383⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,20] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩⟩,⟨⟨Z193,(zb 17 0 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),Z193⟩,⟨Z1002,(zp true [7,19,37] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1580,(R (zp true [21,41,62] [] 0 0 (by decide)) u127 127),Z1580,Z1580⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z359,(zb 38 1 (by decide)),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z359⟩,⟨Z1149,(zp true [11,19,55] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.1,(zp false [5,9,23] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,22] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1220,(zp true [14,21,41] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨Z2022,(zp true [35,38,55] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2807,(zp false [6,30,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,bk109.2.2.1.2.1,(zp false [17,18,30] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z898,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),Z898,Z898⟩,⟨Z1419,(R (zp true [19,41,62] [] 0 0 (by decide)) u127 127),Z1419,Z1419⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨Z263,(zb 20 3 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),Z263⟩,⟨Z1028,(zp true [7,22,55] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1612,(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),Z1612,Z1612⟩,⟨Z2479,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z2479,Z2479⟩⟩,⟨⟨Z385,(m.conC 4 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z385⟩,⟨Z1166,(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),Z1166,Z1166⟩,⟨Z1866,(R (zp true [26,55,62] [] 0 0 (by decide)) u127 127),Z1866,Z1866⟩,⟨Z2660,(zp false [5,17,57] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z602,(R (zp true [7,62] [32] 0 1 (by decide)) u127 127),Z602,Z602⟩,⟨Z1246,(zp true [14,26,55] [] 0 0 (by decide)),Z1246,Z1246⟩,⟨Z2052,(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),Z2052,Z2052⟩,⟨Z2840,(zp false [9,20,30] [] 0 0 (by decide)),Z2840,Z2840⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 2 (by decide)),(zp false [17,23,33] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z958,(zp true [37,38] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1489,(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),Z1489,Z1489⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z305,(zb 26 4 (by decide)),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z305⟩,⟨Z1070,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),Z1070,Z1070⟩,⟨(R u64 Z1643 64),(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,20,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z401,(zb 51 4 (by decide)),Z401,Z401⟩,⟨Z1186,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1186,Z1186⟩,⟨bk45.1.1.2.2.1,(zp true [28,41,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(zp false [5,23,57] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [14,37] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2068,(zp false [5,17] [40] 1 0 (by decide)),Z2068,Z2068⟩,⟨(R u118 Z2879 118),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩⟩,⟨⟨⟨Z173,(zb 7 5 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z173⟩,⟨(R Z985 u81 81),(zp true [7,11,21] [] 0 0 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1524,(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),Z1524,Z1524⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z336,(zb 31 2 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),Z336⟩,⟨Z1103,(zp true [7,38,47] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1768,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),Z1768,Z1768⟩,⟨(R u118 bk113.1.2.2.1.1 118),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨(R Z484 u14 14),(m.conC 1 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1204,(zp true [11,41,55] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨(R u118 Z1972 118),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u118 Z2773 118),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z724,(zp true [21,37] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1321,(zp true [19,22,47] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2090,(zp false [6,54] [40] 1 0 (by decide)),Z2090,Z2090⟩,⟨(R (R Z2972 u60 60) u62 62),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
