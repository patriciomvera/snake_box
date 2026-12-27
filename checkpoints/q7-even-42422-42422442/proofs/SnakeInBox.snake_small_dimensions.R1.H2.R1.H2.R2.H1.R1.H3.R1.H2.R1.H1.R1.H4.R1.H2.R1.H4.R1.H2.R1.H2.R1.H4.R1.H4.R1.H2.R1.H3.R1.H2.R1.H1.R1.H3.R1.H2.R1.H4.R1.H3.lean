import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s27618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301992559493136) (lf 57349) (lf 57349)) (node (lf 123705863954577) (lf 9150593946049359642640) (lf 123705863954577) (lf 123705863954577)) (node (lf 5033730061) (lf 123151745237036) (lf 5033730061) (lf 5033730061)) (node (lf 130857723298000) (lf 7231979437793722482700) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 40134926016521) (lf 900827138461597726) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044931881915957384) (lf 954846689523925016) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 9003002017000365523092) (lf 1116992771199598646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816747) (lf 882798996190953514) (lf 17114816747) (lf 17114816747))) (node (node (lf 711647915559436422) (lf 116561319460922) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466533) (lf 123151745237020) (lf 1466533) (lf 1466533)) (node (lf 2056347) (lf 9372062995410194464846) (lf 2056347) (lf 2056347)) (node (lf 3473695) (lf 882798990016839722) (lf 3473695) (lf 3473695))) (node (node (lf 1237015) (lf 954842291477118992) (lf 1237015) (lf 1237015)) (node (lf 140200551833759) (lf 9150512888952648220702) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047274535) (lf 7674512142180183867400) (lf 7047274535) (lf 7047274535)) (lf 3539277))) (node (node (node (lf 1204363) (lf 756694357796782104) (lf 1204363) (lf 1204363)) (node (lf 10773348923201055662114) (lf 711652307900809240) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 131405666967695) (lf 1117005965339246636) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007283) (lf 855761998687174670) (lf 2007283) (lf 2007283))) (node (node (lf 110512261243017) (lf 900827139132686376) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403964941) (lf 9371954879332323426328) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728663) (lf 9372062982216054931510) (lf 1728663) (lf 1728663)) (node (lf 8523817025) (lf 1062947379332612146) (lf 8523817025) (lf 8523817025))) (node (node (lf 10035389090457605734408) (lf 139648916504640) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93696104703966975552176150) (lf 1144027563506122780) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827023) (lf 122604942196748) (lf 1827023) (lf 1827023)) (node (lf 3260715) (lf 7674728336952530599984) (lf 3260715) (lf 3260715))) (node (node (lf 13745439023113) (lf 8264898028930557345808) (lf 13745439023113) (lf 13745439023113)) (node (lf 5704851525) (lf 1116985074618040360) (lf 5704851525) (lf 5704851525)) (node (lf 13282196222757233557544) (lf 7674638242969750470664) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3359067))) (node (node (node (lf 4630814725) (lf 954852741401444376) (lf 4630814725) (lf 4630814725)) (node (lf 1035920284480454790) (lf 83565971079192) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6510223377) (lf 4295442478) (lf 6510223377) (lf 6510223377)) (node (lf 16712130803) (lf 7674584206371291693076) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624270987) (lf 136350381572140) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 900812289282998300) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973286937) (lf 1144030862041055290) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 1099008062188847212) (lf 3547567) (lf 3547567))) (node (node (lf 97317584773257) (lf 1117009268907638868) (lf 97317584773257) (lf 97317584773257)) (node (lf 66524816023577) (lf 927828389891768350) (lf 66524816023577) (lf 66524816023577)) (node (lf 942147) (lf 114359947386960) (lf 942147) (lf 942147)) (lf 3424567)) (node (node (lf 972865490711117960) (lf 1116971880478523408) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 98531217785703672605851654) (lf 1144006672785080360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 7674512144379207122956) (lf 15906726059) (lf 15906726059)) (lf 3309929))) (node (node (node (lf 2617368583) (lf 113262784528412) (lf 2617368583) (lf 2617368583)) (node (lf 57728186064937) (lf 1143997876691910680) (lf 57728186064937) (lf 57728186064937)) (node (lf 679955) (lf 1008922871206674478) (lf 679955) (lf 679955)) (node (lf 66528306077753) (lf 1071946882005975076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9664831620) (lf 107214598045750) (lf 9664831620) (lf 9664831620)) (node (lf 26941055115281) (lf 4295344156) (lf 26941055115281) (lf 26941055115281)) (node (lf 778267) (lf 1117015860944044096) (lf 778267) (lf 778267)) (node (lf 3277077) (lf 7674611237864660615206) (lf 3277077) (lf 3277077))) (node (node (lf 15944596496403) (lf 684626312090026000) (lf 15944596496403) (lf 15944596496403)) (node (lf 35738356211759) (lf 9371765731446508404766) (lf 35738356211759) (lf 35738356211759)) (node (lf 7852630117) (lf 950373882396278832) (lf 7852630117) (lf 7852630117)) (lf 3195205)) (node (node (lf 1302559) (lf 927820693310537744) (lf 1302559) (lf 1302559)) (node (lf 114912455598217) (lf 113254932529196) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503584176538450182222) (lf 8707601870102859120652) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 900827137522073616) (lf 155659) (lf 155659)) (node (lf 123156108132496) (lf 83565836730392) (lf 123156108132496) (lf 123156108132496)) (node (lf 12249124504285802479684) (lf 113254932676652) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 129757943038128) (lf 9003056020057410568204) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 79791760605864921497911300) (lf 1008913529518686238) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 7822320290746845429784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 680007) (lf 8265042165009354391606) (lf 680007) (lf 680007)) (node (lf 2007261) (lf 1098971778305130538) (lf 2007261) (lf 2007261))) (node (node (lf 927828394254614662) (lf 136350381572154) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443138197) (lf 113254932676636) (lf 16443138197) (lf 16443138197)) (node (lf 6510321693) (lf 9372063005305799114848) (lf 6510321693) (lf 6510321693)) (node (lf 3195173) (lf 8560145027595900534826) (lf 3195173) (lf 3195173))) (node (node (lf 3691241495) (lf 711647908914774032) (lf 3691241495) (lf 3691241495)) (node (lf 17047216286) (lf 9371900839435329765406) (lf 17047216286) (lf 17047216286)) (node (lf 6912794663) (lf 792721504474628104) (lf 6912794663) (lf 6912794663)) (lf 3457359))) (node (node (node (lf 1597587) (lf 89620398587928) (lf 1597587) (lf 1597587)) (node (lf 15369314469) (lf 9150296712871999160344) (lf 15369314469) (lf 15369314469)) (node (lf 8781650092566125297806) (lf 1144030862041055276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114405) (lf 747685509006147604) (lf 16712114405) (lf 16712114405))) (node (node (lf 7379454317793297612932) (lf 10939121708) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 86865713807388) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630359) (lf 123151745286202) (lf 1630359) (lf 1630359)) (node (lf 211114286383168) (lf 127554087092280) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 114908697059469) (lf 1008916280780783688) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802505322663) (lf 1117015860944044060) (lf 135802505322663) (lf 135802505322663)) (node (lf 12986944728738600517712) (lf 950352989393338382) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522861)) (node (node (lf 48932092846101) (lf 819734300642869264) (lf 48932092846101) (lf 48932092846101)) (node (lf 97926681115941660810297348) (lf 1116985074618056744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241481) (lf 1044909887320424456) (lf 15638241481) (lf 15638241481)) (lf 3375457))) (node (node (node (lf 13221568645) (lf 1116982327987077144) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 900803493190008856) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858284177) (lf 139646432919598) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114783987) (lf 7010555462912068419604) (lf 17114783987) (lf 17114783987))) (node (node (lf 1155085) (lf 107214597963822) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 3087368220) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711885013) (lf 927851479636181056) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 8707628904894762926116) (lf 3326217) (lf 3326217))) (node (node (lf 6493974569610265067656) (lf 1117015863829921888) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11511308765289750265880) (lf 1144001175226777630) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1876163) (lf 950356289807319082) (lf 1876163) (lf 1876163)) (lf 3359035)) (node (node (lf 1946378251) (lf 7600878292670588829712) (lf 1946378251) (lf 1946378251)) (node (lf 1646665) (lf 7822347321140702724136) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 792721504743063564) (lf 16846250155) (lf 16846250155)) (lf 3162479))) (node (node (node (lf 11208351879) (lf 123158389325852) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 7600878297068635340824) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728659) (lf 1144037459110920238) (lf 1728659) (lf 1728659)) (node (lf 136905708437720) (lf 801732003874881574) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 25839664226311) (lf 954870335600754742) (lf 25839664226311) (lf 25839664226311)) (node (lf 11215908654132547092496) (lf 136347495284764) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 614427) (lf 9150512912042392404040) (lf 614427) (lf 614427)) (node (lf 3424537) (lf 7674638259462424887334) (lf 3424537) (lf 3424537))) (node (node (lf 46731190542357) (lf 7822104113566684741648) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823350956079) (lf 1116979577060016158) (lf 69823350956079) (lf 69823350956079)) (node (lf 7852564517) (lf 1099000917779185732) (lf 7852564517) (lf 7852564517)) (lf 3293511)) (node (node (lf 10551960982613777367054) (lf 1143993478645547024) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560226109437932765320) (lf 139646432821292) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911055) (lf 765688906225369100) (lf 16040911055) (lf 16040911055)) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 1008895936393117712) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 83567178907672) (lf 352291) (lf 352291)) (node (lf 12249124504285802430476) (lf 139646432968748) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2007157) (lf 792721504877281294) (lf 2007157) (lf 2007157))) (node (node (lf 84122371432583) (lf 1116999920575774750) (lf 84122371432583) (lf 84122371432583)) (node (lf 128654337392778) (lf 7822347312344609701912) (lf 128654337392778) (lf 128654337392778)) (node (lf 103367511432038938879508502) (lf 8265069186607118663734) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523735103) (lf 936845490254381104) (lf 8523735103) (lf 8523735103))) (node (node (lf 26939175854089) (lf 109964249595968) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443023509) (lf 139646432968732) (lf 16443023509) (lf 16443023509)) (node (lf 15101305045) (lf 74772361183240) (lf 15101305045) (lf 15101305045)) (node (lf 3326245) (lf 855780690384846896) (lf 3326245) (lf 3326245))) (node (node (lf 10268893319) (lf 8264852992934283558928) (lf 10268893319) (lf 10268893319)) (node (lf 1441187619047669808) (lf 92362064101416) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15503777959) (lf 936836692550746120) (lf 15503777959) (lf 15503777959)) (lf 3391829))) (node (node (node (lf 1409359877) (lf 83567178965016) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199943) (lf 756688304174596120) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436465225) (lf 100059450884142) (lf 5436465225) (lf 5436465225)) (node (lf 2007253) (lf 87970862792724) (lf 2007253) (lf 2007253))) (node (node (lf 1006739467) (lf 4496818220) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994347) (lf 1008893184392282140) (lf 34637904994347) (lf 34637904994347)) (node (lf 6510288981) (lf 1008916274136809530) (lf 6510288981) (lf 6510288981)) (node (lf 3227907) (lf 936856485370658884) (lf 3227907) (lf 3227907))) (node (node (lf 97317584773263) (lf 1144024269602144328) (lf 97317584773263) (lf 97317584773263)) (node (lf 35737953558569) (lf 7822176178857304195102) (lf 35737953558569) (lf 35737953558569)) (node (lf 8302034753247350751392) (lf 90170691575844) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3244337)) (node (node (lf 10330573028832560988168) (lf 927820693310373904) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1026930679425286276) (lf 8264961092519480180776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016041) (lf 8560226073697495678984) (lf 16712016041) (lf 16712016041)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 107212987154460) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999399) (lf 1116976278525018136) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101206729) (lf 123151745286190) (lf 15101206729) (lf 15101206729)) (node (lf 9372063017957968363702) (lf 765702107344224292) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3020038157) (lf 123156241842222) (lf 3020038157) (lf 3020038157)) (node (lf 91277957943850287122137102) (lf 109955994976284) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101272217) (lf 1144024264971190336) (lf 15101272217) (lf 15101272217)) (node (lf 3375377) (lf 936838887815708708) (lf 3375377) (lf 3375377))) (node (node (lf 7674638256168252833928) (lf 1144037463741677664) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104751532957909034) (lf 954849988058660894) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990851) (lf 950367284923760682) (lf 1990851) (lf 1990851)) (lf 3375425)) (node (node (lf 10671579275) (lf 9371765723749927010320) (lf 10671579275) (lf 10671579275)) (node (lf 44535120437257) (lf 9371900844932887904296) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639370194860933164) (lf 936836692819181580) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3195253))) (node (node (node (lf 1122313) (lf 139648916504604) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 83567179153432) (lf 128104447402121) (lf 128104447402121)) (node (lf 102762974726248130400632900) (lf 954863182198292534) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 936839992696242214) (lf 2056315) (lf 2056315))) (node (node (lf 43433863553039) (lf 1116999922186387510) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439284424723) (lf 900819985864507420) (lf 32439284424723) (lf 32439284424723)) (node (lf 1810635) (lf 9371900862525073948744) (lf 1810635) (lf 1810635)) (node (lf 3391773) (lf 1044926379994841126) (lf 3391773) (lf 3391773))) (node (node (lf 10182981046450943836164) (lf 756683904920027152) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823216705591) (lf 954849988058808350) (lf 69823216705591) (lf 69823216705591)) (node (lf 16443613413) (lf 630578718380752904) (lf 16443613413) (lf 16443613413)) (lf 3424585)) (node (node (lf 105014166282383) (lf 9371846788543219826704) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663051) (lf 954863182198259756) (lf 1663051) (lf 1663051)) (node (lf 16040960177) (lf 7010555458514021908492) (lf 16040960177) (lf 16040960177)) (lf 13086752803)))) (node (node (node (node (lf 1138823) (lf 1144021517400522768) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 1008889885857382424) (lf 1400995) (lf 1400995)) (node (lf 100948774286038799349235726) (lf 1117002666804314156) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1675403390463279188) (lf 7010528438015769264142) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 92919001325701) (lf 107213658357800) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055131661) (lf 8265096191712208519192) (lf 26941055131661) (lf 26941055131661)) (node (lf 2023641) (lf 9150539923744552026166) (lf 2023641) (lf 2023641)) (node (lf 1148555359906676926) (lf 97867272749106) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 44533509398537) (lf 123158389325888) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772796967) (lf 1117002666804314140) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 1004417075240370184) (lf 778319) (lf 778319)) (node (lf 3326247) (lf 1098975073886732336) (lf 3326247) (lf 3326247))) (node (node (lf 12282224791) (lf 6715371526736136437776) (lf 12282224791) (lf 12282224791)) (node (lf 1614019) (lf 900812289283031080) (lf 1614019) (lf 1614019)) (node (lf 13282196222757368004648) (lf 7674584199774221926408) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 900809545872900120) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 7822176175558769311768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523123217) (lf 954863182198259758) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523800691) (lf 1062937482922655764) (lf 8523800691) (lf 8523800691))) (node (node (lf 10403029131) (lf 116559171977260) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 92362064068636) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510288969) (lf 1117005965339246650) (lf 6510288969) (lf 6510288969)) (node (lf 3318163) (lf 1044949473497514064) (lf 3318163) (lf 3318163))) (node (node (lf 114908697043081) (lf 1117005970372755534) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279136297) (lf 819741997224263710) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 116009886548010) (lf 843877) (lf 843877)) (lf 3277107)) (node (node (lf 7969714099905612644488) (lf 1143993478645383184) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5302198343) (lf 1116985074618155048) (lf 5302198343) (lf 5302198343)) (node (lf 7449976939) (lf 5460875833932270125068) (lf 7449976939) (lf 7449976939)) (lf 3309923))) (node (node (node (lf 1006706695) (lf 10939269148) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128485) (lf 83567179055128) (lf 57727649128485) (lf 57727649128485)) (node (lf 1008921229322158224) (lf 1144024264971190318) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147449) (lf 882795697656070180) (lf 8121147449) (lf 8121147449))) (node (node (lf 79174300680324) (lf 139648916504622) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941189365777) (lf 136347495268380) (lf 26941189365777) (lf 26941189365777)) (node (lf 761939) (lf 1144027563506122816) (lf 761939) (lf 761939)) (node (lf 3490065) (lf 8707718976887310499876) (lf 3490065) (lf 3490065))) (node (node (lf 82814444134824463330082835) (lf 6198790635077291409424) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35738356244535) (lf 819741997492781086) (lf 35738356244535) (lf 35738356244535)) (node (lf 7315726437) (lf 1071972721200316458) (lf 7315726437) (lf 7315726437)) (lf 3506497)) (node (node (lf 1279072873654468628) (lf 1008885487811117072) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135164195684672269221896) (lf 100059182383148) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 69826438324303) (lf 6272631652368769122316) (lf 69826438324303) (lf 69826438324303)) (lf 3252619))) (node (node (node (lf 40133315338245) (lf 89620801339422) (lf 40133315338245) (lf 40133315338245)) (node (lf 128104984289417) (lf 1116976278525132824) (lf 128104984289417) (lf 128104984289417)) (node (lf 9003002018649834406084) (lf 900819985864589366) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089211) (lf 792727003643379754) (lf 2089211) (lf 2089211))) (node (node (lf 87420906365067) (lf 13086752826) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289920815357025861650) (lf 1116992771199516700) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2056403) (lf 8265096221399022469198) (lf 2056403) (lf 2056403)) (node (lf 3522845) (lf 7010555475006696325162) (lf 3522845) (lf 3522845))) (node (node (lf 10268876933) (lf 79168729743376) (lf 10268876933) (lf 10268876933)) (node (lf 34638307647519) (lf 7822320294045380313118) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443547813) (lf 8781280757807751200776) (lf 16443547813) (lf 16443547813)) (lf 3391821)) (node (node (lf 8191210140627843072142) (lf 9371873810140984098832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893197963) (lf 4295442476) (lf 13893197963) (lf 13893197963)) (node (lf 15906709713) (lf 1044912086343680012) (lf 15906709713) (lf 15906709713)) (lf 107212047613968))))) (node (node (node (node (node (lf 155653) (lf 107212047859728) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 9371954874934276915216) (lf 123705863905425) (lf 123705863905425)) (node (lf 7315529797) (lf 136347495383084) (lf 7315529797) (lf 7315529797)) (node (lf 1071986469257216176) (lf 8707718963693170966540) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 40134926082057) (lf 927848736225869854) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044931881915941000) (lf 1008889885857677336) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 729159) (lf 1144014369366474806) (lf 729159) (lf 729159)) (node (lf 2056437) (lf 936842191719497770) (lf 2056437) (lf 2056437))) (node (node (lf 927820697673220230) (lf 123156241842234) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466517) (lf 136347495383068) (lf 1466517) (lf 1466517)) (node (lf 9224371956932425629850) (lf 9150593983432754987092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490079) (lf 1044928579018096682) (lf 3490079) (lf 3490079))) (node (node (lf 1677910035) (lf 1008885487810871312) (lf 1677910035) (lf 1677910035)) (node (lf 12819284126) (lf 9371873817837565493278) (lf 12819284126) (lf 12819284126)) (node (lf 7449927751) (lf 738678308946083848) (lf 7449927751) (lf 7449927751)) (lf 3359055))) (node (node (node (lf 1335435) (lf 878294296514854936) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 711652308303462424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405532717199) (lf 1144027563506122796) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114405) (lf 1044913185855307790) (lf 16712114405) (lf 16712114405))) (node (node (lf 6198790635083801870468) (lf 1008913530189774888) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941055082509) (lf 9372062965723380514840) (lf 26941055082509) (lf 26941055082509)) (node (lf 2023647) (lf 109955995140154) (lf 2023647) (lf 2023647)) (node (lf 8523620417) (lf 104464342564920) (lf 8523620417) (lf 8523620417))) (node (node (lf 79724190736521) (lf 139651063988288) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 1008922871206674460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2089183) (lf 1004407179904008204) (lf 2089183) (lf 2089183)) (node (lf 3309867) (lf 9003056039848619868208) (lf 3309867) (lf 3309867))) (node (node (lf 31337759301653) (lf 9150341744470226436112) (lf 31337759301653) (lf 31337759301653)) (node (lf 6778593349) (lf 1144006672784916520) (lf 6778593349) (lf 6778593349)) (node (lf 16712016103) (lf 7674647250169005228040) (lf 16712016103) (lf 16712016103)) (lf 3391835))) (node (node (node (lf 9463472261) (lf 954870333587488792) (lf 9463472261) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 819738698689380376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750363153) (lf 116553870164014) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114800375) (lf 6494019607249497178132) (lf 17114800375) (lf 17114800375))) (node (node (lf 11476885643) (lf 136352529055788) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810471) (lf 1008898681950502940) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120901657) (lf 1117015860944044090) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 6494019616045590200356) (lf 3178761) (lf 3178761))) (node (node (lf 114909770817673) (lf 1144030864524427348) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524279021593) (lf 954849988058644510) (lf 66524279021593) (lf 66524279021593)) (node (lf 106994141370981130044981282) (lf 950352990869733412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178809)) (node (node (lf 1269787) (lf 1143993478645399568) (lf 1269787) (lf 1269787)) (node (lf 13893181639) (lf 7822320299542938452008) (lf 13893181639) (lf 13893181639)) (node (lf 16846282987) (lf 738678309214519308) (lf 16846282987) (lf 16846282987)) (lf 3342697))) (node (node (node (lf 4765048839) (lf 116559171977244) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 819738698957897752) (lf 57728185999369) (lf 57728185999369)) (node (lf 1745107) (lf 1117009263874179118) (lf 1745107) (lf 1745107)) (node (lf 8121032761) (lf 1098968479770247204) (lf 8121032761) (lf 8121032761))) (node (node (lf 1171471) (lf 900827140072210486) (lf 1171471) (lf 1171471)) (node (lf 35737416605713) (lf 109955994992668) (lf 35737416605713) (lf 35737416605713)) (node (lf 680011) (lf 1144037459110920256) (lf 680011) (lf 680011)) (node (lf 3293461) (lf 8560054953404329705510) (lf 3293461) (lf 3293461))) (node (node (lf 46730922074131) (lf 684626312492679184) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738356211743) (lf 86865714036766) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315693637) (lf 116011227922488) (lf 7315693637) (lf 7315693637)) (lf 3260741)) (node (node (lf 10551960965571011592206) (lf 954842291477413904) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595131529) (lf 116553870065708) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718443) (lf 6494001588452941152268) (lf 17114718443) (lf 17114718443)) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 927848735286345744) (lf 548875) (lf 548875)) (node (lf 123156108083344) (lf 83565970948120) (lf 123156108083344) (lf 123156108083344)) (node (lf 12249052440094292082700) (lf 116553870213164) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7986913395) (lf 738678309348737038) (lf 7986913395) (lf 7986913395))) (node (node (lf 79791760605869319544422404) (lf 1116979577059827742) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884532267569981440010) (lf 8265042148516679974936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 778263) (lf 9150485880549023481910) (lf 778263) (lf 778263)) (node (lf 1941725) (lf 801737501433020464) (lf 1941725) (lf 1941725))) (node (node (lf 1187857) (lf 136352529055802) (lf 1187857) (lf 1187857)) (node (lf 1351829) (lf 116553870213148) (lf 1351829) (lf 1351829)) (node (lf 761941) (lf 116009886015530) (lf 761941) (lf 761941)) (node (lf 3227941) (lf 8707718980185845383210) (lf 3227941) (lf 3227941))) (node (node (lf 3691175943) (lf 711647909854298128) (lf 3691175943) (lf 3691175943)) (node (lf 4362592313) (lf 9150593953745941037086) (lf 4362592313) (lf 4362592313)) (node (lf 15638257831) (lf 801728703729385480) (lf 15638257831) (lf 15638257831)) (lf 3490127))) (node (node (node (lf 7158066364012550996100) (lf 107212584632344) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 9371657641756916432920) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092566125265038) (lf 1117015860944044076) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712114389) (lf 765699907515662356) (lf 16712114389) (lf 16712114389))) (node (node (lf 7379454317793767399558) (lf 13086605356) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11068262641749675245580) (lf 900806791724777500) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 2023575) (lf 136347495432250) (lf 2023575) (lf 2023575)) (node (lf 3162371) (lf 129753110380600) (lf 3162371) (lf 3162371))) (node (node (lf 88520417992841) (lf 1117002666804314147) (lf 88520417992841) (lf 88520417992841)) (node (lf 1107989974220161174) (lf 1144037459110920220) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709890896033) (lf 122605076414478) (lf 123709890896033) (lf 123709890896033)) (lf 3359023)) (node (node (lf 10330428896601853558792) (lf 79168729874448) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 125908377215173) (lf 819747495050919976) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241449) (lf 7674701293364533772296) (lf 15638241449) (lf 15638241449)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 1116999920173121560) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 927825091356885016) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206735) (lf 109955995140142) (lf 15101206735) (lf 15101206735)) (node (lf 16577880247) (lf 7674638249566820237332) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946263563) (lf 13086703662) (lf 1946263563) (lf 1946263563)) (node (lf 91276186993368266130636814) (lf 100059182366748) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14564368537) (lf 954873077803057216) (lf 14564368537) (lf 14564368537)) (node (lf 3293453) (lf 792723698129174564) (lf 3293453) (lf 3293453))) (node (node (lf 7674566190327676371080) (lf 1117015860944044099) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11511308769138242289688) (lf 819741997224280094) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1925351) (lf 950357389318963242) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 3959660571) (lf 7822239221555506102288) (lf 3959660571) (lf 3959660571)) (node (lf 40136939708425) (lf 8265069178910537269288) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 801728703997820940) (lf 15772246187) (lf 15772246187)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 136347495194652) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402149) (lf 8264961083723387158552) (lf 128104447402149) (lf 128104447402149)) (node (lf 1744981) (lf 1144050653250650158) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933528) (lf 91270202982438) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 43431850270727) (lf 1008906383028650038) (lf 43431850270727) (lf 43431850270727)) (node (lf 11879653521) (lf 139646432821276) (lf 11879653521) (lf 11879653521)) (node (lf 1007643) (lf 9371873840927309676616) (lf 1007643) (lf 1007643)) (node (lf 3473689) (lf 8560081975002093977638) (lf 3473689) (lf 3473689))) (node (node (lf 46730922074117) (lf 9150269686876188377104) (lf 46730922074117) (lf 46730922074117)) (node (lf 69823350956063) (lf 1144001175226892318) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778560549) (lf 5239505895649074839560) (lf 6778560549) (lf 6778560549)) (lf 3342663)) (node (node (lf 86441664369572064459407374) (lf 7822320286348798918672) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262138234951729288) (lf 100059853537324) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17114718415) (lf 7010528436916257636364) (lf 17114718415) (lf 17114718415)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 1008913528579162128) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 900803493189877784) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 927851479636181036) (lf 1695823) (lf 1695823)) (node (lf 66528306159701) (lf 855771899660582926) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 92918464454791) (lf 1144003926154002462) (lf 92918464454791) (lf 92918464454791)) (node (lf 128654337392778) (lf 8265069170114444247064) (lf 128654337392778) (lf 128654337392778)) (node (lf 1777875) (lf 9150512902146787754038) (lf 1777875) (lf 1777875)) (node (lf 115457101795695841518534718) (lf 1044931881311469616) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 26939175837705) (lf 113262784528448) (lf 26939175837705) (lf 26939175837705)) (node (lf 134152365310100) (lf 927851479636181020) (lf 134152365310100) (lf 134152365310100)) (node (lf 1843421) (lf 74773166489608) (lf 1843421) (lf 1843421)) (node (lf 3162407) (lf 936845484885475376) (lf 3162407) (lf 3162407))) (node (node (lf 12282175639) (lf 9150296708473952649232) (lf 12282175639) (lf 12282175639)) (node (lf 1597507) (lf 819747494782402600) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1044923083607834632) (lf 1908841) (lf 1908841)) (lf 3424597))) (node (node (node (lf 2483101701) (lf 89620398735384) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 756688304577249304) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6510223439) (lf 100059853537326) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 882793497827508244) (lf 2023543) (lf 2023543))) (node (node (lf 2885787659) (lf 13086752812) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349391) (lf 1116979577059786780) (lf 26941189349391) (lf 26941189349391)) (node (lf 5973385289) (lf 1117002666804314170) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 1044942876427747396) (lf 3252619) (lf 3252619))) (node (node (lf 114910844559503) (lf 954876383787122766) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737953558553) (lf 8264898036627138740254) (lf 35737953558553) (lf 35737953558553)) (node (lf 1013431976714764448) (lf 116009483894820) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162419)) (node (node (lf 10330573028832560971784) (lf 954842291477250064) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412670170696942895236) (lf 9150404808059149271080) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638012073) (lf 8707800026287440527368) (lf 15638012073) (lf 15638012073)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 100066497314844) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 1143997876691894296) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085524113) (lf 136347495432238) (lf 123709085524113) (lf 123709085524113)) (node (lf 2039929) (lf 792723705108496420) (lf 2039929) (lf 2039929))) (node (node (lf 3020136461) (lf 123158389325870) (lf 3020136461) (lf 3020136461)) (node (lf 1450033) (lf 113254932512796) (lf 1450033) (lf 1450033)) (node (lf 16711885001) (lf 954876376337989696) (lf 16711885001) (lf 16711885001)) (node (lf 3408145) (lf 1044925280483213348) (lf 3408145) (lf 3408145))) (node (node (lf 1204243) (lf 1144050655733727352) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 1008893184392413214) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1597603) (lf 950373881993625642) (lf 1597603) (lf 1597603)) (lf 3408193)) (node (node (lf 86871821664394) (lf 79169132642320) (lf 86871821664394) (lf 86871821664394)) (node (lf 57729259970569) (lf 9150593959243499175976) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941739) (lf 1044923083876270092) (lf 1941739) (lf 1941739)) (lf 3277173))) (node (node (node (lf 13745036271623) (lf 139651063988252) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318121808009) (lf 900803493190123544) (lf 97318121808009) (lf 97318121808009)) (node (lf 102762089264516544363790356) (lf 1008906378532044854) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523833403) (lf 1044926383753330726) (lf 8523833403) (lf 8523833403))) (node (node (lf 43433863536651) (lf 1144014371850010678) (lf 43433863536651) (lf 43433863536651)) (node (lf 63225610002451) (lf 927841584031383580) (lf 63225610002451) (lf 63225610002451)) (node (lf 2056413) (lf 9150593976835685220424) (lf 2056413) (lf 2056413)) (node (lf 3440925) (lf 1062940778772758566) (lf 3440925) (lf 3440925))) (node (node (lf 10182981046451145187332) (lf 79167790219280) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34638576082975) (lf 1008893184392560670) (lf 34638576082975) (lf 34638576082975)) (node (lf 15906676933) (lf 7231754255613330292744) (lf 15906676933) (lf 15906676933)) (lf 3457353)) (node (node (lf 8191075032088930599054) (lf 7822347307946563190800) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 647243) (lf 1008906378532012076) (lf 647243) (lf 647243)) (node (lf 16040927441) (lf 8707655913298387664908) (lf 16040927441) (lf 16040927441)) (lf 136352529055779)))) (node (node (node (node (lf 1204359) (lf 107212584484888) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 1116976278524887064) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 1144024264971190316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1675405039932047444) (lf 8560054940210190172174) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 92919001391241) (lf 878301994170105896) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926672416811) (lf 9150539907251877609496) (lf 59926672416811) (lf 59926672416811)) (node (lf 1777815) (lf 9371900852629469298742) (lf 1777815) (lf 1777815)) (node (lf 1148553160883421374) (lf 882803394237464626) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10035389073414974177288) (lf 136347495432227) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424767508531) (lf 1144024264971190300) (lf 65424767508531) (lf 65424767508531)) (node (lf 1040479) (lf 87970326142988) (lf 1040479) (lf 1040479)) (node (lf 3424553) (lf 7231979457584931782704) (lf 3424553) (lf 3424553))) (node (node (lf 12282159239) (lf 756683906530738192) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 927833887449907240) (lf 1630403) (lf 1630403)) (node (lf 13282128667113555558440) (lf 7674593206973476683784) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 900827138058944536) (lf 4630618117) (lf 4630618117)) (node (lf 100616656707719) (lf 8264898033328603856920) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412305) (lf 1008906378532012078) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896951) (lf 1098966279941685268) (lf 7986896951) (lf 7986896951))) (node (node (lf 11476770955) (lf 116561319460908) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060967) (lf 819747494782369820) (lf 61026184060967) (lf 61026184060967)) (node (lf 8120967257) (lf 1144027563506122810) (lf 8120967257) (lf 8120967257)) (node (lf 3326211) (lf 1098992669026058320) (lf 3326211) (lf 3326211))) (node (node (lf 97317584773261) (lf 1144027568137027662) (lf 97317584773261) (lf 97317584773261)) (node (lf 66524279136281) (lf 86865311268894) (lf 66524279136281) (lf 66524279136281)) (node (lf 827459) (lf 10738098232) (lf 827459) (lf 827459)) (lf 3309875)) (node (node (lf 972865490711134356) (lf 79169132544016) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 6912811079) (lf 900812289283194920) (lf 6912811079) (lf 6912811079)) (node (lf 7315742763) (lf 639588116658765836) (lf 7315742763) (lf 7315742763)) (lf 3342691))) (node (node (node (lf 1543577607) (lf 13086752796) (lf 1543577607) (lf 1543577607)) (node (lf 31338833158153) (lf 954846689523777560) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 954876376337989678) (lf 1728595) (lf 1728595)) (node (lf 66528440295481) (lf 936838893184614436) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 79174300680324) (lf 139651063988270) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416622121) (lf 139646432804892) (lf 35737416622121) (lf 35737416622121)) (node (lf 761931) (lf 1008922871206674496) (lf 761931) (lf 761931)) (node (lf 3522833) (lf 9003056033251550101540) (lf 3522833) (lf 3522833))) (node (node (lf 10134659219) (lf 684626311150501904) (lf 10134659219) (lf 10134659219)) (node (lf 35738356244527) (lf 819741997895434270) (lf 35738356244527) (lf 35738356244527)) (node (lf 7852597349) (lf 1098994318964588586) (lf 7852597349) (lf 7852597349)) (lf 3522881)) (node (node (lf 1279072873654468620) (lf 1116971880478621712) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527527676485877768) (lf 3892690988) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826438291535) (lf 6493992581253686394892) (lf 69826438291535) (lf 69826438291535)) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 107212987383838) (lf 40133852209157) (lf 40133852209157)) (node (lf 792726454291169416) (lf 1143997876692008984) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8117540287063797563540) (lf 927841584031465526) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056435) (lf 801734202898137130) (lf 2056435) (lf 2056435))) (node (node (lf 113809185431691) (lf 109964249595962) (lf 113809185431691) (lf 113809185431691)) (node (lf 12282388627) (lf 1144014369366392860) (lf 12282388627) (lf 12282388627)) (node (lf 1728667) (lf 9150539936938691559502) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 7674638261661448142890) (lf 3359007) (lf 3359007))) (node (node (lf 14295441557) (lf 79169132396560) (lf 14295441557) (lf 14295441557)) (node (lf 69823216672815) (lf 9150485867354883948574) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369543845) (lf 720654014831771656) (lf 15369543845) (lf 15369543845)) (lf 3440973)) (node (node (lf 8191210140077751713934) (lf 8265096187314162008080) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1053955576127045770) (lf 109955995090988) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906709681) (lf 1062926485121597452) (lf 15906709681) (lf 15906709681)) (lf 878288798419763216))))) (node (node (node (node (node (lf 90119) (lf 89619861864464) (lf 90119) (lf 90119)) (node (lf 88521290481808) (lf 9372062961325334003728) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436383245) (lf 139646432919596) (lf 5436383245) (lf 5436383245)) (node (lf 130857723101360) (lf 7674728317161321299980) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 79790579942186610048679940) (lf 954870333990141982) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438747504683) (lf 1116976278525181976) (lf 32438747504683) (lf 32438747504683)) (node (lf 974937) (lf 7600959378354602573878) (lf 974937) (lf 974937)) (node (lf 2056429) (lf 1044928582776586282) (lf 2056429) (lf 2056429))) (node (node (lf 927828394321764490) (lf 123151745310778) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2007219) (lf 139646432919580) (lf 2007219) (lf 2007219)) (node (lf 6510321749) (lf 9371954912317672259668) (lf 6510321749) (lf 6510321749)) (node (lf 3522847) (lf 1062942977796014122) (lf 3522847) (lf 3522847))) (node (node (lf 2080579607) (lf 1116971880478375952) (lf 2080579607) (lf 2080579607)) (node (lf 17047216310) (lf 8265096195010743402526) (lf 17047216310) (lf 17047216310)) (node (lf 7449927719) (lf 747685508200841224) (lf 7449927719) (lf 7449927719)) (lf 3408207))) (node (node (node (lf 1597579) (lf 89620398571544) (lf 1597579) (lf 1597579)) (node (lf 10773348921001831055364) (lf 7822131139562495524888) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092566125297862) (lf 1008922871206674476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114389) (lf 8560145012202737745934) (lf 16712114389) (lf 16712114389))) (node (node (lf 7379382255801213173892) (lf 1116999921246863400) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416805) (lf 756691601501437980) (lf 59926672416805) (lf 59926672416805)) (node (lf 1826967) (lf 113254932676666) (lf 1826967) (lf 1826967)) (node (lf 8120967233) (lf 107762877497400) (lf 8120967233) (lf 8120967233))) (node (node (lf 88520417992845) (lf 927851487487967304) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015642841255) (lf 1117009263874179100) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826975) (lf 882782498349154316) (lf 1826975) (lf 1826975)) (node (lf 3391789) (lf 936846584397103154) (lf 3391789) (lf 3391789))) (node (node (lf 31337759301641) (lf 9371702673355143708688) (lf 31337759301641) (lf 31337759301641)) (node (lf 4899512325) (lf 819747494782418984) (lf 4899512325) (lf 4899512325)) (node (lf 15638257865) (lf 882780298319167496) (lf 15638257865) (lf 15638257865)) (lf 3539291))) (node (node (node (lf 10000343173) (lf 1008895936929988632) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 83566776385560) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085573321) (lf 123151745237038) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130791) (lf 8707628896098669903892) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624500363) (lf 139648916504620) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810447) (lf 1116985074618007580) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101272277) (lf 1144037459110920250) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 765702100364902436) (lf 3211529) (lf 3211529))) (node (node (lf 114910844559497) (lf 1144030866671910996) (lf 114910844559497) (lf 114910844559497)) (node (lf 11511056563710617518104) (lf 1008893184392396830) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1892581) (lf 1004407181514620964) (lf 1892581) (lf 1892581)) (lf 3277113)) (node (node (lf 2080612379) (lf 819734300911386640) (lf 2080612379) (lf 2080612379)) (node (lf 15503843527) (lf 8265042157312772997160) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 747685508469276684) (lf 16040943819) (lf 16040943819)) (lf 3260781))) (node (node (node (lf 9597689991) (lf 116561319460892) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826477860678582280) (lf 819738699360550936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1728707) (lf 1144030862041055278) (lf 1728707) (lf 1728707)) (node (lf 1121531563521933528) (lf 765703206855852070) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 25839664226315) (lf 927848737836482614) (lf 25839664226315) (lf 25839664226315)) (node (lf 35737416572945) (lf 113254932529180) (lf 35737416572945) (lf 35737416572945)) (node (lf 1007699) (lf 1144050653250650176) (lf 1007699) (lf 1007699)) (node (lf 3375385) (lf 792724797640802342) (lf 3375385) (lf 3375385))) (node (node (lf 46731190509587) (lf 7379382255796850196496) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823350956087) (lf 954849988058759198) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315693605) (lf 122608297689144) (lf 7315693605) (lf 7315693605)) (lf 3293509)) (node (node (lf 10551960982613777399830) (lf 1008885487811166224) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560262142083443769540) (lf 123151745138732) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943823) (lf 747674507715854348) (lf 16040943823) (lf 16040943823)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954852740864573456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 819738698689249304) (lf 303139) (lf 303139)) (node (lf 12249124497688330010636) (lf 123151745286188) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 7852679219) (lf 747685508603494414) (lf 7852679219) (lf 7852679219))) (node (node (lf 79791760605869320014209030) (lf 1116982328389730334) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11476942986) (lf 9150485864056349065240) (lf 11476942986) (lf 11476942986)) (node (lf 581655) (lf 9371846809433940754486) (lf 581655) (lf 581655)) (node (lf 137455329968348) (lf 96767761121328) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 9346855575561) (lf 139648916504634) (lf 9346855575561) (lf 9346855575561)) (node (lf 2007205) (lf 123151745286172) (lf 2007205) (lf 2007205)) (node (lf 6241820701) (lf 630578720192692232) (lf 6241820701) (lf 6241820701)) (node (lf 3260709) (lf 9002866885365735079978) (lf 3260709) (lf 3260709))) (node (node (lf 10268893331) (lf 711647910256951312) (lf 10268893331) (lf 10268893331)) (node (lf 4362592305) (lf 9371954882630858309662) (lf 4362592305) (lf 4362592305)) (node (lf 16040911015) (lf 87970057486344) (lf 16040911015) (lf 16040911015)) (lf 3539279))) (node (node (node (lf 1089541) (lf 878301993096364056) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 756688303235072024) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 1144037459110920236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547861) (lf 792721505279934484) (lf 16443547861) (lf 16443547861))) (node (node (lf 7379454317793767399556) (lf 4295327779) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11068532859376786292748) (lf 927828389891653660) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 9076798002143725928598) (lf 139646432968762) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3187075) (lf 134151156957240) (lf 3187075) (lf 3187075))) (node (node (lf 97316511015049) (lf 1117002666804314179) (lf 97316511015049) (lf 97316511015049)) (node (lf 1107986125593821334) (lf 1144050653250650140) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622460577) (lf 1004407180038225934) (lf 123709622460577) (lf 123709622460577)) (lf 3457327)) (node (node (lf 10330573011789929414664) (lf 79169132527632) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1026937276696404162) (lf 819747495453573160) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835899561) (lf 7674728314962298044424) (lf 136904835899561) (lf 136904835899561)) (lf 3440993))) (node (node (node (lf 11074117765) (lf 1144021517937393688) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 954846689523761176) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085573265) (lf 113254932676654) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114783975) (lf 936830091722686484) (lf 17114783975) (lf 17114783975))) (node (node (lf 24740957921293) (lf 10939269166) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 3892674588) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101272265) (lf 1008916274136809536) (lf 15101272265) (lf 15101272265)) (node (lf 3162383) (lf 7010555471708161441828) (lf 3162383) (lf 3162383))) (node (node (lf 7674638247921714299016) (lf 1117015865977405536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34638576115755) (lf 86865311285278) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892547) (lf 116009885696042) (lf 1892547) (lf 1892547)) (lf 3506491)) (node (node (lf 3959676955) (lf 8264961079325340647440) (lf 3959676955) (lf 3959676955)) (node (lf 57729259986953) (lf 8265096200508301541416) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 87970325921804) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 136347495456796) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824393) (lf 9150404799263056248856) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933972254741) (lf 100059853570102) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708339416) (lf 855775199403425830) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 25840603766799) (lf 1008913531129298998) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879645328) (lf 100059450884124) (lf 11879645328) (lf 11879645328)) (node (lf 104576584825608356753915930) (lf 8265096218100487585864) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522841) (lf 855775192826708006) (lf 3522841) (lf 3522841))) (node (node (lf 46731190509573) (lf 9371630615761105649680) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638576148527) (lf 900806791725056030) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638241477) (lf 720652915320127496) (lf 15638241477) (lf 15638241477)) (lf 3375433)) (node (node (lf 88521357615247) (lf 8265042144118633463824) (lf 88521357615247) (lf 88521357615247)) (node (lf 8560262142083443769480) (lf 900819985864507436) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960233) (lf 8707628891700623392780) (lf 16040960233) (lf 16040960233)) (lf 3244417)))) (node (node (node (node (lf 1335429) (lf 1116982327450206224) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 927825091356753944) (lf 1351843) (lf 1351843)) (node (lf 61028331806735) (lf 954873077803057196) (lf 61028331806735) (lf 61028331806735)) (node (lf 1675405039932162148) (lf 747675607227482126) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 84122371432581) (lf 1144021518340046878) (lf 84122371432581) (lf 84122371432581)) (node (lf 128654337392778) (lf 9150512885654113337368) (lf 128654337392778) (lf 128654337392778)) (node (lf 1827033) (lf 9371873831031705026614) (lf 1827033) (lf 1827033)) (node (lf 1148555360443678942) (lf 1062946279820984368) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 44531361882121) (lf 116561319460928) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 954873077803057180) (lf 1499191) (lf 1499191)) (node (lf 1810645) (lf 1004407179635572744) (lf 1810645) (lf 1810645)) (node (lf 3211559) (lf 1044931877552980016) (lf 3211559) (lf 3211559))) (node (node (lf 10671546515) (lf 9371657637358869921808) (lf 10671546515) (lf 10671546515)) (node (lf 565315) (lf 92362869407784) (lf 565315) (lf 565315)) (node (lf 57731139051561) (lf 1062937482117349384) (lf 57731139051561) (lf 57731139051561)) (lf 3473749))) (node (node (node (lf 4630585349) (lf 83567380529176) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952419553314) (lf 7379454317788934766616) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5436465169) (lf 900819985864507438) (lf 5436465169) (lf 5436465169)) (node (lf 8523817079) (lf 936836693356052500) (lf 8523817079) (lf 8523817079))) (node (node (lf 2885804043) (lf 109962102112300) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060971) (lf 1144001175226662940) (lf 61026184060971) (lf 61026184060971)) (node (lf 8120901717) (lf 1144024264971190330) (lf 8120901717) (lf 8120901717)) (node (lf 3285391) (lf 1062957274937262148) (lf 3285391) (lf 3285391))) (node (node (lf 88520417976457) (lf 1008919579315667022) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023607) (lf 9371702681051725103134) (lf 66524816023607) (lf 66524816023607)) (node (lf 1013431976714698912) (lf 90170691674148) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195187)) (node (node (lf 88520954912905) (lf 1008885487811002384) (lf 88520954912905) (lf 88520954912905)) (node (lf 1026937276495052932) (lf 92363272175656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835670185) (lf 8781587002582412951560) (lf 136904835670185) (lf 136904835670185)) (lf 3539297))) (node (node (node (lf 13221798021) (lf 107214597963804) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061861) (lf 819738698689396760) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027399313) (lf 139646432968750) (lf 14027399313) (lf 14027399313)) (node (lf 8121147509) (lf 801730904363253796) (lf 8121147509) (lf 8121147509))) (node (node (lf 80999653353768227677749252) (lf 136350381572142) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189365801) (lf 116553870049308) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564270233) (lf 1008919572671742016) (lf 14564270233) (lf 14564270233)) (node (lf 3440913) (lf 1062939679261130788) (lf 3440913) (lf 3440913))) (node (node (lf 3422724115) (lf 1144050657881211000) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957843482) (lf 1116979577059917854) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8929278100447367282850) (lf 1044951123436044330) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440961)) (node (node (lf 1279038238836817932) (lf 900799095143612432) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874249) (lf 9371954888128416448552) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941733) (lf 1062937482385784844) (lf 1941733) (lf 1941733)) (lf 3309941))) (node (node (node (lf 40133852209159) (lf 89620801224734) (lf 40133852209159) (lf 40133852209159)) (node (lf 128104984289445) (lf 927825091356999704) (lf 128104984289445) (lf 128104984289445)) (node (lf 102762974726248130400632852) (lf 1116992771199549494) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8255332411) (lf 1062940782262845478) (lf 8255332411) (lf 8255332411))) (node (node (lf 43433863667727) (lf 1144021519950659638) (lf 43433863667727) (lf 43433863667727)) (node (lf 11289668611578869858322) (lf 954863182198259740) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810587) (lf 9371954905720602493000) (lf 1810587) (lf 1810587)) (node (lf 3473693) (lf 8560226090190170095654) (lf 3473693) (lf 3473693))) (node (node (lf 10268876947) (lf 79167924437008) (lf 10268876947) (lf 10268876947)) (node (lf 69823216705583) (lf 1116979577060065310) (lf 69823216705583) (lf 69823216705583)) (node (lf 15906676901) (lf 7674476113383164837896) (lf 15906676901) (lf 15906676901)) (lf 3539273)) (node (node (lf 8191210140627843104918) (lf 8265069165716397735952) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 614411) (lf 1116992771199516716) (lf 614411) (lf 614411)) (node (lf 16040927409) (lf 855760899175546892) (lf 16040927409) (lf 16040927409)) (lf 878285499884830736)))) (node (node (node (node (lf 1335431) (lf 734173610880778264) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1143997876691763224) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929432590) (lf 954876376337989676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712114419) (lf 7010555459613533536270) (lf 16712114419) (lf 16712114419))) (node (node (lf 110511187435657) (lf 92369916002344) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741897609229) (lf 9371900836136794882072) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728711) (lf 9150593966940080570422) (lf 1728711) (lf 1728711)) (node (lf 9408965512754617893054) (lf 936846589766008882) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10035389090457605750796) (lf 136347495456832) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34638441930791) (lf 1008919572671741980) (lf 34638441930791) (lf 34638441930791)) (node (lf 778271) (lf 116009215295500) (lf 778271) (lf 778271)) (node (lf 3162411) (lf 8707718983484380266544) (lf 3162411) (lf 3162411))) (node (node (lf 6715326495144419672198) (lf 7379454313390888255504) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1663171) (lf 954855485616783400) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 7674611221371986198536) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473751))) (node (node (node (lf 2483200005) (lf 927831143637172248) (lf 2483200005) (lf 2483200005)) (node (lf 819747502366670982) (lf 9150341748868272947224) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6510223433) (lf 1116992771199516718) (lf 6510223433) (lf 6510223433)) (node (lf 8523800679) (lf 6272631656766815633428) (lf 8523800679) (lf 8523800679))) (node (node (lf 13624254603) (lf 123156241842220) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 92362869375004) (lf 34637904994319) (lf 34637904994319)) (node (lf 6510288921) (lf 1008922871206674490) (lf 6510288921) (lf 6510288921)) (node (lf 3350935) (lf 1062977066146562152) (lf 3350935) (lf 3350935))) (node (node (lf 114909770817677) (lf 1008922875703066708) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953443865) (lf 86865713922078) (lf 35737953443865) (lf 35737953443865)) (node (lf 876647) (lf 14966587448) (lf 876647) (lf 876647)) (lf 3326259)) (node (node (lf 972861642219094152) (lf 954842291477266448) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4899528711) (lf 954855485616947240) (lf 4899528711) (lf 4899528711)) (node (lf 7449960491) (lf 7010402336126691033100) (lf 7449960491) (lf 7449960491)) (lf 3178857))) (node (node (node (lf 2617319431) (lf 109964249595932) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999397) (lf 1008889885857529880) (lf 57728185999397) (lf 57728185999397)) (node (lf 696403) (lf 1008919572671741998) (lf 696403) (lf 696403)) (node (lf 8121131113) (lf 1044925284241702948) (lf 8121131113) (lf 8121131113))) (node (node (lf 9664831626) (lf 107214597996598) (lf 9664831626) (lf 9664831626)) (node (lf 35737416622097) (lf 100059182383132) (lf 35737416622097) (lf 35737416622097)) (node (lf 1007709) (lf 1117009263874179136) (lf 1007709) (lf 1007709)) (node (lf 3358995) (lf 6494019617145101828134) (lf 3358995) (lf 3358995))) (node (node (lf 10403094675) (lf 684626311284719632) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244511) (lf 8264961087021922041886) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047258181) (lf 122607358115888) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 10478164980977407000588) (lf 1143993478645497872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485861384) (lf 4295344172) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 61029808201775) (lf 738667308461096972) (lf 61029808201775) (lf 61029808201775)) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 107212987432990) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044931881915957412) (lf 900803493190172696) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 9003002018649834406036) (lf 954863182198341686) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056427) (lf 93469226237994) (lf 2056427) (lf 2056427))) (node (node (lf 87420906365063) (lf 113262784528442) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308953267) (lf 4295442460) (lf 16308953267) (lf 16308953267)) (node (lf 2056395) (lf 9371900865823608832078) (lf 2056395) (lf 2056395)) (node (lf 3408159) (lf 8707655929791062081578) (lf 3408159) (lf 3408159))) (node (node (lf 14295408773) (lf 900799095143366672) (lf 14295408773) (lf 14295408773)) (node (lf 69823216672799) (lf 9371846796239801221150) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074085041038983332) (lf 7674485120582419595272) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457357)) (node (node (lf 88521357598865) (lf 9150539902853831098384) (lf 88521357598865) (lf 88521357598865)) (node (lf 5436432453) (lf 113254932627500) (lf 5436432453) (lf 5436432453)) (node (lf 15906513073) (lf 1071933684510556172) (lf 15906513073) (lf 15906513073)) (lf 89619861700624))))) (node (node (node (node (node (lf 155655) (lf 107212047908880) (lf 155655) (lf 155655)) (node (lf 123156108132504) (lf 756688302966538264) (lf 123156108132504) (lf 123156108132504)) (node (lf 7315431437) (lf 109955995140140) (lf 7315431437) (lf 7315431437)) (node (lf 130857454665904) (lf 8560226075896518934540) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 79791760533807327459983364) (lf 1008895937332641822) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 25841543503883) (lf 1143997876692058136) (lf 25841543503883) (lf 25841543503883)) (node (lf 729111) (lf 7822320307239519846454) (lf 729111) (lf 729111)) (node (lf 2007277) (lf 1062942981286101034) (lf 2007277) (lf 2007277))) (node (node (lf 927828394321764486) (lf 123158389325882) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12013838485) (lf 109955995140124) (lf 12013838485) (lf 12013838485)) (node (lf 794717) (lf 9372062998708729348180) (lf 794717) (lf 794717)) (node (lf 3178789) (lf 1098971775351849002) (lf 3178789) (lf 3178789))) (node (node (lf 3691192343) (lf 1143993478645252112) (lf 3691192343) (lf 3691192343)) (node (lf 139650796011678) (lf 9150539910550412492830) (lf 139650796011678) (lf 139650796011678)) (node (lf 7986798631) (lf 765699906710355976) (lf 7986798631) (lf 7986798631)) (lf 3440975))) (node (node (node (lf 1335443) (lf 107212584615960) (lf 1335443) (lf 1335443)) (node (lf 11342749829) (lf 8264852997332330070040) (lf 11342749829) (lf 11342749829)) (node (lf 8191291231262545068174) (lf 1117009263874179116) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2040053) (lf 738678309751390228) (lf 2040053) (lf 2040053))) (node (node (lf 7379454313395251101828) (lf 1144006675268616232) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416781) (lf 86864371630108) (lf 59926672416781) (lf 59926672416781)) (node (lf 2023623) (lf 116553870213178) (lf 2023623) (lf 2023623)) (node (lf 211114689232992) (lf 114359947362360) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 97316511015053) (lf 954873085252239432) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015642742935) (lf 1144030862041055260) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 1062926485121818636) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 882809985133166648) (lf 3457325) (lf 3457325))) (node (node (lf 31337759285257) (lf 79167924568080) (lf 31337759285257) (lf 31337759285257)) (node (lf 5704818693) (lf 1008898681950552104) (lf 5704818693) (lf 5704818693)) (node (lf 16712016101) (lf 936823494652919816) (lf 16712016101) (lf 16712016101)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 1008913529116033048) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 83567179038744) (lf 1384489) (lf 1384489)) (node (lf 14027448521) (lf 136347495383086) (lf 14027448521) (lf 14027448521)) (node (lf 16712130743) (lf 792714902036152340) (lf 16712130743) (lf 16712130743))) (node (node (lf 7453250302387237781643) (lf 139651063988268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61027123585063) (lf 1144006672784883740) (lf 61027123585063) (lf 61027123585063)) (node (lf 14564368585) (lf 1144050653250650170) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 7010528450110397169700) (lf 3293449) (lf 3293449))) (node (node (lf 114910844690577) (lf 1117015860944044067) (lf 114910844690577) (lf 114910844690577)) (node (lf 11511308769138242404392) (lf 1116979577059901470) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1925349) (lf 950352991003951142) (lf 1925349) (lf 1925349)) (lf 3326265)) (node (node (lf 1946378259) (lf 7379517363785671557136) (lf 1946378259) (lf 1946378259)) (node (lf 8486430125394151096454) (lf 9150485872852442087464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 765699906978791436) (lf 16040943787) (lf 16040943787)) (lf 3309933))) (node (node (node (lf 11208302727) (lf 123156241842204) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824421) (lf 7379517368183718068248) (lf 97318121824421) (lf 97318121824421)) (node (lf 1990867) (lf 1117015860944044078) (lf 1990867) (lf 1990867)) (node (lf 136905708437736) (lf 792724804620124198) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 43431850270731) (lf 954863187500105782) (lf 43431850270731) (lf 43431850270731)) (node (lf 91880723694654925561987088) (lf 123151745138716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1007691) (lf 7822347338732888768584) (lf 1007691) (lf 1007691)) (node (lf 3408153) (lf 7010555472807673069606) (lf 3408153) (lf 3408153))) (node (node (lf 15944596496389) (lf 7600743184681767469072) (lf 15944596496389) (lf 15944596496389)) (node (lf 35738356146207) (lf 1008893184392511518) (lf 35738356146207) (lf 35738356146207)) (node (lf 7852564549) (lf 1099000917376532542) (lf 7852564549) (lf 7852564549)) (lf 3342661)) (node (node (lf 10551960982613777399822) (lf 1116971880478670864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7969930299079227113608) (lf 136347495284780) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718439) (lf 6494019602851450667020) (lf 17114718439) (lf 17114718439)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 954870333050617872) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 83566776254488) (lf 319523) (lf 319523)) (node (lf 12249124504285802479628) (lf 136347495432236) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 9224480056519836713138) (lf 765699907113009166) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79791760605869320014209028) (lf 1116979577060089886) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15704875170) (lf 9371846792941266337816) (lf 15704875170) (lf 15704875170)) (node (lf 974871) (lf 7822347328837284118582) (lf 974871) (lf 974871)) (node (lf 2089087) (lf 882802294725836848) (lf 2089087) (lf 2089087))) (node (node (lf 26939175854093) (lf 139651063988282) (lf 26939175854093) (lf 26939175854093)) (node (lf 2007189) (lf 136347495432220) (lf 2007189) (lf 2007189)) (node (lf 761885) (lf 950352988990685192) (lf 761885) (lf 761885)) (node (lf 3309861) (lf 7010564485504485965872) (lf 3309861) (lf 3309861))) (node (node (lf 10671562903) (lf 7822131135164449013776) (lf 10671562903) (lf 10671562903)) (node (lf 4362543153) (lf 9372062969021915398174) (lf 4362543153) (lf 4362543153)) (node (lf 16577781927) (lf 882793497022201864) (lf 16577781927) (lf 16577781927)) (lf 3375445))) (node (node (node (lf 872488965) (lf 107212584730648) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 6715371531134182948888) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712209) (lf 1144050653250650156) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 801728704534691860) (lf 2007269) (lf 2007269))) (node (node (lf 1138699) (lf 10939269164) (lf 1138699) (lf 1138699)) (node (lf 26941189349415) (lf 954849988058529820) (lf 26941189349415) (lf 26941189349415)) (node (lf 1777753) (lf 954873077803057210) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 882809991307231294) (lf 3219847) (lf 3219847))) (node (node (lf 114908697059465) (lf 1117002671837872200) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974220062870) (lf 756691601769955358) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1013431976714764496) (lf 950352989795991572) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178801)) (node (node (lf 10330573028832560988180) (lf 900799095143497744) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 954873085387358340) (lf 7379517376979811090472) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16712016073) (lf 8560172030501967134728) (lf 16712016073) (lf 16712016073)) (lf 3473761))) (node (node (node (lf 13221601413) (lf 89620801110044) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 1008889885857513496) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027448465) (lf 116553870213166) (lf 14027448465) (lf 14027448465)) (node (lf 17114783927) (lf 747687708834709540) (lf 17114783927) (lf 17114783927))) (node (node (lf 1946296333) (lf 13086752814) (lf 1946296333) (lf 1946296333)) (node (lf 91277957943850287122169870) (lf 4295327772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16711950553) (lf 1117002666804314176) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 8707655926492527198244) (lf 3293455) (lf 3293455))) (node (node (lf 7674638256168252850312) (lf 1144037461594194016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11584834533905444192282) (lf 86865713938462) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925315) (lf 950363986388828202) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 10671579283) (lf 9150404794865009737744) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874309) (lf 9150539916047970631720) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693613) (lf 882793497290637324) (lf 7315693613) (lf 7315693613)) (lf 3178869))) (node (node (node (lf 7305658333200028598407) (lf 136352529055772) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289447) (lf 9371765728147973521432) (lf 128104984289447) (lf 128104984289447)) (node (lf 64327135043605) (lf 927841584031416374) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905574121688) (lf 882796797167697958) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 43432789811215) (lf 1116992774085738550) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 100059853537308) (lf 1466419) (lf 1466419)) (node (lf 1827037) (lf 9150539933640156676168) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 936839987327336486) (lf 3375389) (lf 3375389))) (node (node (lf 10182981044251920580612) (lf 711647907975233552) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576148511) (lf 927828389891932190) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638241445) (lf 6493884492663606050824) (lf 15638241445) (lf 15638241445)) (lf 3408201)) (node (node (lf 105014166282395) (lf 9150485859658302554128) (lf 105014166282395) (lf 105014166282395)) (node (lf 8560262142083443753096) (lf 927841584031383596) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960209) (lf 792710503989641228) (lf 16040960209) (lf 16040960209)) (lf 3277185)))) (node (node (node (node (lf 1597573) (lf 1116999919636250640) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 954846689523630104) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465414) (lf 1008916274136809516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13724918087124272316500) (lf 7010510423617259749390) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 92918464454789) (lf 92369915838504) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055131685) (lf 9371873814539030609944) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777863) (lf 8265096208204882935862) (lf 1777863) (lf 1777863)) (node (lf 1148555360443547838) (lf 1098975076840013872) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 44533509398541) (lf 123156241842240) (lf 44533509398541) (lf 44533509398541)) (node (lf 34638441930803) (lf 1008916274136809500) (lf 34638441930803) (lf 34638441930803)) (node (lf 794719) (lf 950373879711924232) (lf 794719) (lf 794719)) (node (lf 3227943) (lf 1062946276330897456) (lf 3227943) (lf 3227943))) (node (node (lf 10671546503) (lf 756683905188560912) (lf 10671546503) (lf 10671546503)) (node (lf 581699) (lf 92363272060968) (lf 581699) (lf 581699)) (node (lf 66527500509225) (lf 1098966279136378888) (lf 66527500509225) (lf 66527500509225)) (lf 3539285))) (node (node (node (lf 1409392645) (lf 107212584779800) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 7600815246673852039192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412361) (lf 927841584031383598) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147447) (lf 1044923084413141012) (lf 8121147447) (lf 8121147447))) (node (node (lf 9597722763) (lf 109964249595948) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 92361929850908) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973385241) (lf 954876376337989690) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 1098986071956291652) (lf 3293443) (lf 3293443))) (node (node (lf 97316510998665) (lf 1117005968225271886) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772715033) (lf 86864505962526) (lf 31339772715033) (lf 31339772715033)) (node (lf 1013431976446263456) (lf 122606553661476) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227955)) (node (node (lf 720660063086346376) (lf 1116971880478507024) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630279) (lf 1008898681950650408) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 9002947931467330224136) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162467))) (node (node (node (lf 1105927) (lf 13086703644) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 83566776401944) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206673) (lf 954873077803057198) (lf 15101206673) (lf 15101206673)) (node (lf 66528440393785) (lf 90170691354660) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 79174300680324) (lf 136352529055790) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416622125) (lf 123151745122332) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711884953) (lf 1117005965339246656) (lf 16711884953) (lf 16711884953)) (node (lf 3457297) (lf 1098968476816965668) (lf 3457297) (lf 3457297))) (node (node (lf 3422740499) (lf 684626310076760080) (lf 3422740499) (lf 3422740499)) (node (lf 1564735) (lf 1144001175226794014) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1062965521945559082) (lf 1876069) (lf 1876069)) (lf 3473729)) (node (node (lf 10478164980977407000588) (lf 954842291477364752) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485877828) (lf 9372062974519473537064) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 1098966279404814348) (lf 1957999) (lf 1957999)) (lf 3342709))) (node (node (node (lf 13745036271621) (lf 107212987269150) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447385737) (lf 1008889885857628184) (lf 128104447385737) (lf 128104447385737)) (node (lf 134704470204565) (lf 1144014369366425654) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255266875) (lf 1098969579281874982) (lf 8255266875) (lf 8255266875))) (node (node (lf 81605370723237347941498886) (lf 10939269178) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11289920813158002606098) (lf 1008906378532012060) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728715) (lf 9372062992111659581512) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 792726996664057898) (lf 3490077) (lf 3490077))) (node (node (lf 14295408787) (lf 819734300642738192) (lf 14295408787) (lf 14295408787)) (node (lf 69823216705567) (lf 1144001175226941470) (lf 69823216705567) (lf 69823216705567)) (node (lf 16443547845) (lf 8559919828922833928200) (lf 16443547845) (lf 16443547845)) (lf 3375437)) (node (node (lf 8191210140627843104910) (lf 9150512881256066826256) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15772278987) (lf 1144014369366392876) (lf 15772278987) (lf 15772278987)) (node (lf 16040730801) (lf 936825693676175372) (lf 16040730801) (lf 16040730801)) (lf 89619861569552)))) (node (node (node (node (lf 1597575) (lf 878288798956634136) (lf 1597575) (lf 1597575)) (node (lf 10773096719422698307588) (lf 711652306961285144) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100949364644899552838074382) (lf 1008919572671741996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662549) (lf 7010564466812788293646) (lf 16443662549) (lf 16443662549))) (node (node (lf 110512261177481) (lf 107213658521640) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403964965) (lf 9150593950447406153752) (lf 59926403964965) (lf 59926403964965)) (node (lf 2023635) (lf 9371954895824997842998) (lf 2023635) (lf 2023635)) (node (lf 8523817057) (lf 1044932980823097394) (lf 8523817057) (lf 8523817057))) (node (node (lf 10035389090457605750792) (lf 136352529055808) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93696104730989123407855638) (lf 1117005965339246620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 950352989259120652) (lf 1843423) (lf 1843423)) (node (lf 3244331) (lf 9002866888664269963312) (lf 3244331) (lf 3244331))) (node (node (lf 1253401) (lf 7822176171160722800656) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 1008898681950535720) (lf 1613893) (lf 1613893)) (node (lf 13282196222757367775272) (lf 792708304966385672) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3539287))) (node (node (node (lf 4630683653) (lf 927848735823216664) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981128999074) (lf 9371702677753190219800) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5436416017) (lf 1144014369366392878) (lf 5436416017) (lf 5436416017)) (node (lf 8523800631) (lf 738671706507608084) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476787339) (lf 123158389325868) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060943) (lf 92363272028188) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120901705) (lf 1117009263874179130) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 1099005863165591656) (lf 3514795) (lf 3514795))) (node (node (lf 114910844559501) (lf 1008922877850550356) (lf 114910844559501) (lf 114910844559501)) (node (lf 66524816023593) (lf 900806791724892190) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 122608298491966) (lf 942183) (lf 942183)) (lf 3359031)) (node (node (lf 972865490711134344) (lf 1008885487811018768) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5302181895) (lf 1116985074618204200) (lf 5302181895) (lf 5302181895)) (node (lf 7181262891) (lf 720657313635139596) (lf 7181262891) (lf 7181262891)) (lf 3211625))) (node (node (node (lf 4764803079) (lf 113260637044764) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061833) (lf 1116976278525034520) (lf 31339370061833) (lf 31339370061833)) (node (lf 942163) (lf 1117005965339246638) (lf 942163) (lf 942163)) (node (lf 8121131065) (lf 1062939682751217700) (lf 8121131065) (lf 8121131065))) (node (node (lf 9463480452) (lf 100066497396790) (lf 9463480452) (lf 9463480452)) (node (lf 35737416605737) (lf 3892690972) (lf 35737416605737) (lf 35737416605737)) (node (lf 761883) (lf 1144030862041055296) (lf 761883) (lf 761883)) (node (lf 3178773) (lf 765703199876530214) (lf 3178773) (lf 3178773))) (node (node (lf 1220629) (lf 6715299469142098378768) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 9150404802561591132190) (lf 69823350956091) (lf 69823350956091)) (node (lf 7047258149) (lf 1004407182319927344) (lf 7047258149) (lf 7047258149)) (lf 3178821)) (node (node (lf 1279072873654419468) (lf 900799095143661584) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 128107132035269) (lf 109955994992684) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438094895) (lf 7010501415318493364236) (lf 69826438094895) (lf 69826438094895)) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 900809546275553310) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044928033423917192) (lf 927825091357048856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9002984002601856041108) (lf 1008906378532094006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114816755) (lf 855777398426681386) (lf 17114816755) (lf 17114816755))) (node (node (lf 113810124972175) (lf 116559171977274) (lf 113810124972175) (lf 113810124972175)) (node (lf 1089971177395601554) (lf 109955995090972) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1663131) (lf 9150593980134220103758) (lf 1663131) (lf 1663131)) (node (lf 3440927) (lf 855777391849963562) (lf 3440927) (lf 3440927))) (node (node (lf 954846693886673028) (lf 927820693310242832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216607263) (lf 7822347315643144585246) (lf 69823216607263) (lf 69823216607263)) (node (lf 7449944167) (lf 720657313366704136) (lf 7449944167) (lf 7449944167)) (lf 3490125)) (node (node (lf 123705863954585) (lf 9371900831738748370960) (lf 123705863954585) (lf 123705863954585)) (node (lf 7315480645) (lf 116553870164012) (lf 7315480645) (lf 7315480645)) (node (lf 15638077617) (lf 1098955282677432332) (lf 15638077617) (lf 15638077617)) (lf 107212047745040))))))
set_option maxRecDepth 524288 in
private def p27618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38609d80dd81ba004407046af8b820a3a356c4ab03791aae2c5826f1ee9199e24b84991eb517460f883828b73144423e42c7841a092416382348a7b02f406f42bb8f4e1d9215ac39508de0ea2157c5b90ba10a56058810f01a90a26036824280af014c7a9400b801614f414a805705760ad418a8dab0512368a059c6bd0fad002e005853f0a7202cc157826b1b62369c14a8d9d0422091c180830b061a368c6c08db702aa198415d82b5062a0bdc39986ad0f7a1f3c355859e8527199c24c866e80170c046d1800b056a0c54144c2951b3a0844185830d1b0236dc0aa860d0ebe1aba005c3011b4602cc157826b1b620a546ce821105260c2c1868d811b6e18342ad86af0d5a1c743db82890016150a357c0b3055e369c1358db10cc2156c12387bd0f9e1674355c61707923df215ac2af052a367402b8da1042a0ad41598db51afa1634342c06904890abe02b8295055e0aea301c6ab00190aee6d3829300ae36841c78bdc852b02cc12382151b4e0c2c18683011b0236dc6d181550c1a084c3018d9b05760c6417b87350d5e1c5411a82330b0a018414a460380ae02cc10a826b051e17042e386028527015c6d08f8500ae36841858d81052600b401b8d750d0a36cc14d8f6b1b390a4e02b8da11ef20a4c6ba8685809a345c68c80df0d161a1405e4f6f8fa21f7c3df42938616360414986871b6d0a4e30880571b420a646ce85c11a2e057c14983011b460d347b78dac9f1319842cf4f6f87320ed47b78f7e9f0f131c23e475f8d5a1ccc17b434d82aa18342b3846f01a61d7a149c0571b420a646ce8215052502ce02b8da1042a02cc7c3822b002201346ba8299054e0d346ce4f878166015c6d08f858aea3de66d982a7053635d46ce804d1ed702ec06f47d38fba1cca3b1c1b10d831b04376475f8c3205c4397c6b90fa91c5e03684ac8dc7197c30a45bd8ec60b9e3e587d284c30e641da40b3861a36dc02b8da1042a345c1858d811b4e02cc026822b0e1615bc6d68db108de09843308b9d0dc62e82059c2151aea1c2c6d680b3080e36cc2ba85c104560a4e0088292816735d43858dad061a36dc2b3830b1b0200dc23783011b46369c0aa860d00ae368410a8d9d0e2e3dac2ba822b001e02cc35686df0e5e1f3c0b781710c2e033c1a1834105cd02ce059830b1b020c046d18155061a36dc30682131b4e085438e873305120bdc2de83191b6a366c2c682408d6b055430682130ebe1d8c35686b50e661b843e982f70c2e0cec0b74f7580d2090215dc0571b42085415d82b905291c5e6ce80571b420abc159871700d235f238bcd9d00ae368410a82af056a09042c68db48e271f7438946b38d661c5a3ddc5430d7a1eea6d5cd9d1b420abc15883251b55066e0cd832e869b3dd46d94057861636046d382151ef2099c3858dad1f1e0d346d580570456003c120823d0b160c541928db11b4615740aa830d1b6e11bc330860d1f160bda1a6cf791f1e3e1c7c24057861636042bc8db71ef2099c385856f07d23df46d38db10cc2155c2a28f8d1b3a3e3c6d6803f072a085411f824100ae01a46be80b51f220d346d583251b460554306800d0c2e3e243554f919ef23e3c7c24f8d84ce08547c64f8f84ce08541088d9d1f1b3e341158547051d3e3600780110482152c1484f8784ce08541a68d9d051e0a342a3801104550d361a68f869f0b3de413382151f0a004400c822b0a8a09027c3c3011b453e167c2804d1f0d3e2e30b87331f131f743e74f879b2204ec06c4f859ef2099c38582151f0a0c547b585750456003c11e4f859aea0c2c7bc82670e1636b418683011b0236dc2378567007e369c6d181550c1a3e0c39986ad0dbe1f3c0b8816f0c2e034c1a18341172d3de67bc830d1b6d3e0e0aa82f48e731ad439c4f818e661f743a14f799b3608547bc8db104ea15bc385822b009a17ec7b54f799b4e19842ad82510b023de42cc4f7f873201542bd83b09efb11ac2378dad1ef70e6402a857b07653de66d386610ab60c2c6c087bf0d5e1f4430d846b08de36b47bbc39900aa15ec1da4f758b820a4a371c4c908fd1ae635c86e29ed735d47b58dac9ee7197c30b4f718fbe1cd21f7c21304a20c641f7800705ed1b2e3d386ca9edf131c7b6c51508f93dae2038db28e17085402a857b0455172e3ec870a818b172c0628292852b35f46da80bf05293da628884c50a613d9e1088061058208da7b2c6d11ec71f9437d4f618ae61a32083c4910dfe1f6c3cd4105820a00640834f5f867e0cd41a08a2e9ebb01742c082369eb7147c296869509fa10927acc7cd0ee50abe6cd8da1055e36727abc51f099e14ca79fc5211e7d3cce79981fb1eab074401543ef8b0208e21f4c3ef092e0fa27a9c39908ee15dc1da45c38b8a170c2814f5189aa06f27a7c4d5037d3d363d585a18fc21e422cfc5a10a72167a7a5c50d08e6075c7a4c7931e8f1f6c3794f458a12075c2948f438de21f843d54f4187e6102a3c5c67d0aa91afe3f584170d7e1e2a79ec4cd0a3e111479e84f10a5d3cfe1e1842a9e7b0f0c28f8445084d0a562e382949e7714742618185068207a40d88f398df61f943724f3789ae06fa0e0c7030f661faa0dbc1c1093606da79ac0c305253cce0ca81cf03f53cc628e81c51e593cbe05083ea9e5b0d8c795c18903c93ca62838441081502f605c80bd0a05) (q (ReplayFast.packedGroup 6 0x302a829c37f17b91ade00687a70d6d2e563188b94a0a306140d7504f81920532826c36717b1412e06789b8a093033c4d4447d8a2a11f40af81d8a08f14741be8f2aa08b037406784411ba1410e0c28343174541063198637095a064c5f5503da07a2f7281fc0f517b93d3e0c98f4ea07b14741bc8f2a9fa70f0c7e9503b8a1e033c09081df207336d43695037968e2cf428f80ad09a214cc297820313120b942178fe908962cfc5a080812032033c3ba81210db71d7436d50359fae1b52819c783083140c63f287829feb0bb47888ff506d20d845fb502f815a02ac6cf902d80fa020452441b3935e020c4ad41ab8366121c0d54ab78a26165c7f48c0686f70dec55b502b8a26400e28f81ff200540a6321861d0cca3f447be5027830e40961179017064640143a8502389d613740ec50219fae1d5280fc2e505b6269a5ccc4631731407621d85090a2e0fcc80d86d10dae1f943e687830f5e10642418528890b121c2428322a037033c21a811ca033165c25f8081077210e41ed501785b60d841c84ff597b20d945f44fe38d4230b27eac6a51f6f1a8c6174f87893612ac3344f6d8c8a168c33244798d3e30421d5c3ab08f13cfe29186430d2d2e8e0d781b102be05a40418c0b180e2e7623185150c623e1a5cdc22f1dc92e663128f6c972f12dc7fc4b9588c614547f14b2f831e14940fe81f3037e06ec07c8b2e8e7f2f7431f837b045e061c25e83230e7e1f9437281af02be2e460b48c0b0f17189c3c54b2f82ea025255bc22f064528b62238f3e8fd30b6c5f242d185a21fa4396c7cd0e59265e34f8c0c8f133ce40f240ad956e2e5c056851f132e3edc5978b951fea0d742898ba30c9e19e434a8b910bae071428e80ad1fd217ac5cc8b9b077203d40f386fb0e021f943e686ef0f123f5420f84c509a2136c5ce8a2d202b05a40ec4fb7972e02b428f89971fea2e8c32783811f6d404e2878f47819e1ba47a381d682ef05f40bb802aa023033c0eb500f84820cb27f8c64f1f713eae231863108f91e4e22e850d02d23f1437987db0f263fc25d0c51f20052e7e2108104815b2e5c0568ba10d4a2e7a277c4f509de3eaa806c09d1e9d402e28f8fee812b0254048802aa01313540dd474b8fc21d2a803c45d074211c2802c7e50e7d400e2688532a0030ee47ffc7e50f3212427fdc6490c9a15527f4c51f08a213342974fe78eba1d6a7f2c7e91f6b1f343c44b9380fe06c24cbcfe5156e2e4c5cb8fe71ff62cbc5c980ad17422e5c19a86a5173e13342688201173202ac516899705da3ed403f8d9e9fcf2e4c0568ba1172e2adc7f38b2f1e621c043e687890d4a2e7c7eac51f0a3a144c7ea4fe7972602b45d08b97066a3f942928fe7173e07fc1008997145a2adc289852f08a203745cc80ab019e01fc6b84fe5956e2e4c7f48b2f1fca3fec5cb4ffd8df61f943d484330a513fee2578189015a2e8419a8f310df61f9437286a5173e13442628a2d173a3fe60b481ae9fef147c6d94fe5972e02b45d08ff51746148c3528fe49feb02b43508ba09fd32adc0568ba117263fa42578fe7173e133426884c5173228b45ce818706763fce22e850d02d206bc37387e10f223fc61d084729fdf115c29a4fed8baa3fae317868c9fd314947f28fe7815a2e843528b969fcb36cc5cf4fe382f611f2215c44f08553f8632386689fbf169c6c085549fbb12340d64401880211ca7edc07f035936062e9867d0d1922660e7802a912f12e422185288f17118c6c045b988c616e2382c75d0e0902b65cb8627052602b45d1889711321a8c5cf85130a3e133c2d385a30a5e19a42fc86410f161a327ecc7ad1faf1f6c3744fd58a5e10bc22b844b08a2265c5cd8b9907e603bc1dc84189fa717ac2124fad8a2e073429487a90fca06141b98fac9f5f3ebc37d46818d0219fc2aa4fd188ce19fc3074fcf81fe109a7e6c46308f93f2e0c48f9a9ea71d647a981e69f93118c23c4fc78f661ec2056c6270c8602b43344fc583960762056c4af09ae132426784d301593f0e0ec8fc19b6a1b9a6d0c1c5030a36840f24fbf9e7206ba7a6c1851f3502b65cf8b9d173228b428b850508ba2adc0b4843d074211cc7a687d6815702ac00780ac9efb169c7be4fb585ba2e42311c75d0f69187632185230c3a188c33c8fb49f7b05a47c5c45d1f153eee3218fb98a463ede33c86969f6b1a547d9c5e30bce15527d8c4d703753ebe3f287a89f5b1bec0f24fab833207d27bcc4d71ef13ea629281ff1b653e9e0e880f903e53e4625b845d1f213e963d887b30eb13e8e3238fa189a616bc3364401880213b23f1c7e50fc53e7e28f8f8c9f3b0f0c1f64f9b8a3a0d740e681e49f330f747cbc7911f2b1f843b74f938fb61e4a7c8c475035e3e3e3c887e10dcd3e362678db29f1711d47c2c7930fb61bcc0ec4f7d8c86148c2d185550d02178c34a4f79832606ea7b5c5230cf2190c34a85e70bc619a47b4c61d0c4615527a9c7b30e0536d63f086f09b67144c2994db18df61f943a84dab866a3a8a6d1c1c51e6236860ec8d9d8df61f943774d9b8a3e3da26c0c515099211f26bec6431a3318ac68bc4c90cd11f5e25e85288447010411145918b22163c25647658c9e1a5a3afc55b0cba1662144c2170b220a2239ac04b01bd1cce3e987068e3b049c06b42c7863a161416346858b161a1235ec6630b31) (ReplayFast.packedGroup 6 0x413238dc6790a461a542f985f7203e3c52099cd610cf2148c05684010ee6300461581cb067e12fc0998b450a3a0d7414486950c66193c5f98fcb03121bfc3ed879b172a42546128c1f08ba0ee424842898a3a17ac5f28c1f05b6099607a8f52826702b46158597067e19e43b28bf3051219345f282db045e405c3aa87db0e36099404089b5210a04cc2188c1e826719e43b280ad18560cfc29181fd1dea1fa409942898cf21d945f9818f117a148c05686950bce17ac5f2823f183e0b6c1178eeb1dd207f41448439136904ce5f9818f117e22f40568be5047e08bc09981f3039e0744847413382663b9277acbf3117a02b48438be49dd73fdc60f86790eca2fcc45e8523015a1a542f38be5047e08bc774843105113ba62f985f71dd50a2614485f51de9358605684010ee6358460c86a11835358605684010fde072c3e2851f0a2614bc815842f08ae112c81b851d06ba41b435089b918460b94689c0ef207d1fbe60186a118091f167f18c2a8f2330048158b3a8ee73f543b7c6790d531aa43528c188d531a9435481cb0f22193c28b8bf506b21dbc5a38f2b0df61f943d490950ee51dbe28485170ede1d643d987b1112e1dcc84289b68f23148c28b86970d2a0d5c2f587730f521ec43f287b30df61d643b787650d4a1e0e5a38be7184203d40f347738972142428b86a50a5210dc610476f8d4a1cfe5f38bf50e6f0cc480b47038d46306a35fc7d90e6d1aa63528c028b2b1bcc7eb81aa88031dcc2008c0d099e144c28f852f085e1afc523865317f2072c45788b3015a3fa422b844b180e26b40558c0901ba130404185190a1e033c1f98d0d0d521fbc3e587c50b2a13b433886731822190c30e86950be619922cac3f3077214643d187a10fc21f943b787850eee0f6c20b840f0b2a0aba200c6bf0ee602b452385090a2e2fe40e5873f1822148c33c86430d2a175c2f58c090e0613242698c0b180e10dc1dc87d708021ea427387e50f06105a381c643116622bc381473f948e072c339873f17d6417426484d31816301c21e840182d2117425e85090a2e1f5c7a287a90f561f943f087a10f22100239fca47066e1cfa4cbc6430fd7135c82d42899ac23ba414484ac8d7f1dcc26b88af116602b43f586bf181a147c2898f8d0a5e40ac1018b3d20ca26b23f5c4d71ed51c0e30e86688d7f1dcc5fc80ad1822265c4d686bf167a344c26b870320ba2faa381c4b906ee19cc28485170396062431f90470df61bf437f87030fca1f843ed87b30f521e8c3cd87eb0a524234349842f086e0fc427185d71812124429083b70849265e4cb8d13980e34462d78ab69747191c3364ab78c4e0a4a4cbc5090a2e12e444b808108861eb43ed877109ae22bc45986271eda19a414986410b263f7c82a83dc8f3341144d646bf831e07f435f809d1e6d1afe45988af0f12302428b84d7180e10f41dc905d17f2304483e867317d618fc1f98bdd0bbe1afc349478983fa063c29280ff03e6073c0e880951e6d1dce0568c0f132e3ff460685130a3e291c1a184c31fd2301c0418789182219e455b8b3d0eca3fbc5f589ad015618dc0c38d131a222e8c6c686e50dd61f943e687990ee612448309019076e14bc60484990bd63d6a3c4c0ad181e265c7fe8c0d0a26291c2618bf90396146c3398f471fde2cf4821818506ee1e227a3ca47015a3fa46038083068626b40558f4720c2112c3b68c0901ba1f9428783f3019e1e8468684ec9e8f147c29784c5181614340b48f4703553fbe28f82011fdd3ff6523834309862fe40e5869f182219e47fe8b3d20861b943f290950df640f46044ffd8cf2142428b876517d6061c5d186e90fb61eb42948441086626b48428c08932f265c59e8c0f015a3ff48198c0ca07f02048384ffd97f2072c284869f182212ec33c8b3d0a3a42546048ffd207b19e4291851d207a2fac327869706ae40fc0f350958a4617ac845c6950d32193c1c14997932e40ac6064fcf8a4a0f0c2248fce932f303c4cb8c1117f2422c84a50978fc21bc483f5095935a12ec28485170396033c220852921271eac848c7e10de2076a845c18f03fa403433c9085181207f460780ad0976145c0c78525115e22cc6038597087a0ee41f9908b0fca1e0c20c841701c6175c0f98695039e074424c908f812a06fa846c5090a2e072c276845d172a302a845c76d07ae0e84605908989962e523b2c52507021d92843c23f1ddf08bc77750858a4a17ac07f8695094e10aa841d0310ed9420622e8472932f303c8158996a0ff033c0ed507d86ea2f7283dc51f0a6614bc83cc457040941de19f833d14a13e460b48f90a0eb306c8258081024141ce6da8752a0e3406408f87710fb61b52837c0cf024141b64db8c2120d70b9407781e71eca406a834c2e501de3d4e7a98390956f291c0e281e10986410c37386eb0fc21f343788773148e130c55b851320d2131460590158a1a4052834ca470a3e14cc2978205085e114c2268c071812020c833c3b907b54196217851d1fd2112c6038c09010203bc1dc83f3019e046c20c9063a0621b42808c50f202140ce26885130a3e14cc2978203135a10bc28e8fe9089641846038c090eda03bc1dc83f30fca40ca830cfe90896301c80c8c089f1714347c5505f89ae19a282ec64720b7189c33450598c8619a282bc8bb1172187282ac5150742))) (q (q (ReplayFast.packedGroup 6 0x1aa40d986790932125434a85eb1e7e0d5c28486ed0396095c3b282650fde020c39f8be3183a2d0c21b8fac84af04cc04884af09ae132420084cf015a134c3548509036619e424c84950d2a1bb42f5862304ae22e43b988b484af02b425784c909a6135c33c8499092a1a542f585090c46178c2f381cb08fa1bc411f829309a6135c264847d0932125434a84930bea3df430783030602095c5f88be305b62e6a12bc1690e7e38fc12b8e468e071f6c3b8447388ba05a47e28f4908e5188e28b8a49148629045259017086e1d6c31185288de318447b488b91f7a2092354cc1718023094527830981060cf439f41b383660cf43518a52836706cc3518782812304cc184809088fb209c45d8773116d0c26321905a85a30e4481081b083731754689409181223444099409182661004056809105a206e4184847d183630b452980830df635dc05580dd209635c223ec401026602b41af847d0df6144c20080ad02660b44292852f1aee10bc82e86a905ca40b41c887570f9a1b5c83746a992b626bc4d484c10106143c0c3873f036226cc3738b990fc2057c3788fc488fb0b4460b8a4f01061cfc6128b9902be06ac37387e10de2143c7e24309880204cc04880ad05a206e46028a4517f63004041851f0a2614bc37d8d77085e02ac4d580dd05ca033c6b781210bee1b5c6bc87cd0d221d5c1c841b9837206ca168c331067a417452141b98a121a8c60d8a530f06020c5cc815f0d5102460998401015a11f43818091066206e428f85130a5e40ac22b80dd20ba0e1c5fb89a920922adc1af82e50bfe37c20dcd05d17e502460568401026611f43818091185a147c289852f205610bc22b8b4906ba06e2048c0ad080204cc23e870306be0244056838920ba0b4428f85130a5e115c80f8ff485a32d145f28bf30c7e06248124091880202b4099847d0e0640ac1af8673012241740568be505b60e147fa409183fa22fc45e8789183e30b40c780ad17ca0b6c2ef82d10c8e3cdc33686691ef202442d18309201d0b465f28c2d0a3614941c28bf303f218fc11780e305a21a4a381cc0518021e4428d851f0a263e3429781c506d6080c22589ab20d62ff223ec47d06621a8c381447d8366072c28b847d0d462d2482e8be917ee3cb46d890168e0741745fb46e99f4a0e4223ec47d06be0d6c5f4447d8e06142428b84b90d46231c4628be905b60e443ac87b30f62225c29489b9086e1e2461141b38d463012099c401015a04cc24a849908fa19e434b83570366133426a84c720ee1ba483b85090d4a29446018c2717ce05a416d8fc5051341cc1c841b3815a1004099847d0cf2126424a86950bd61a5c1ab84af0ede1fa483b8289098a1bb40e581b304ca1fbc041873f0f8a309a3f7cc1518262cfc28681690a3236823e2c73f16862f8c60e80f51e7509965208a4b143e0b6c28c8264836702b483b8d7703651bb62f58a4517f62ffc5fe808302d20ee40d5843107421bb41ec875d0ee90a2683b87c51856072c6b082890eca2d123f4c6790932125434a85eb0bae12bc26884cb182e30ac6128c1f0b2e14641dc843107e60e8420b908307ad11f623e84cd0e351be63ae86f88f8b300c3528c0088fb11f47ea87ef0f8a131483b87830d42294460c8773184d1e0e5298c1b18521dce041873f8a1a05a4354c1ab1f823f1223ec4d10e3504ce20080ad026641dc35487410ee619e423e86e9980230ac0e587830eca358223ec7730cf241dc28b85090d4a294460184bd039611f484a8b4706ba1fa223ec1cb0cf21d945fa873f030e1d4c3aa87e10fb61bc43748ff9184e118c318847c8d5302b4200813320ee1aa45ca876f0df6305c6008b45149e1304041818503623ce47cd4b959faa1f1437dc51320f51aa60568401026641dc37d86790eca1aa45ca81b31aee35846154d778a263fba0d9c0ad0156407c176902f0366367a6b0ca4f17ca2fcc1ad8637204d2e560568a4517f630045ed80830a263fbc16d80ab05da367a37dc0ad080204cc7ea852520ee1f14289852f1fde02ac06e86fb136e294403e80cf1ae11bee06e86a114a6306c4dc904b0106165c1728d770bfe35ba0dcc9b905ca26e41c887570f9a1b5c83a4133880202b4099877303721bec3a08c0103961e0c19f8c2a8f071d046008b4506ba19e4291828921151bee33c85170a121a946018b47212a072c1ae8c210fd20cc45fa8193172a309c25887830df61f9437787a91f8a14a40af843b037a02744db4d138ba615523f4c78317ce1bec16d8ee88373100409987730cf202b481587650fd230046158bf317ca072c19f90170ea61f843788b95184a14347e281db02be06e406789b48fd3100409987730cf21d9405685090d4a300c5fa8be703960cc480b87530fc21bc47e281db02be06e406789b68373063c0fe809d03711dce38d87418a263fa238dc71b1f6e30aa38dc6a51fc504ce20080ad0ee635842918133182e30645fd85131b6614bc815833f0396080c2258b3f135e304c28e835d20d104ce6b08523080202b409985131b6614bc8158203089640dc28e81c50e36300c4db8c2106ba41aa38dc1c50a3a10bc19f8597097e1c6c319864f0fd21d046898f2d1dd71bec774c7e50ea20e42689cbef1a2626a23a0c2e5135626c44d483b91f96062437d86ff0fca1f6c3b6874107b6093419147e986c6) (ReplayFast.packedGroup 6 0x3c84309ca47030a071428e84c308ba14340b480f9172e0cec5f58613180e1f8412b86fd0e0a168484084750796195c3b447e186ae414c7f88c108c27144c1dbc4cd0a5d03e60e286e51ec61f8203dcacf148e051c6078401115e22cc60682070a1235843098c0b0a2a03e419d8beb0c6201ec0be819b833611e203dca47034e100417580710216091c1db8e4b0902301c174807b0e62172c10f8f7f1c8103e620082eb0c26302c5238acf181a081c0388147181e130c45788b31e4a06845fc81cb0f4e03240a68e4d01fa03e2792c4010c26302c28a8a47159e30346b087ad1fae1ea48188509040e01c40a38c0f098606bc0af83b70c623f3424c8c070d3e304433c90850d2a30242eb8f13877235e23dbc56d0761066e0cc83810c9e066c3db80f981f205da768c4c71f99184e5238acf181a35843d68fd70f5616843d485090a2e01c40a38c0f0986042c200845d02d2420423a839f006a184c1758ed1034a195c7ff83cb180e16cc1f44ed1948e05a42008247172e061c0c18e4d1e260ba439885cb0d7e087c17b8ed1060e3c92795cf8f03593c8677a8c0a833708ec0cd4ef58a22131429743b785d61eac3bc87a92062131c2d987d707da0fa460483b7073e0fcc20c840b01c6413a774c50717ed391e32f84749c7f13f43464db38bd6368633c86949b33187c34a4d7987e6105a6b8c6790f9135862848bf68fcb027c2da87e507d9344e2648293180b3f247e685ad0fb5051e0a387df899210043128897052616b43c585150fbd2ffe7e48fcd02fa0ec244bc5b505251f7e7e487db80a60ec20a3cacf148e302c25b850d02d2225c3ef8143028e1f6c2948c0d0402114c59e8c07030a2f761d081ad1f1e42023efc897159e291c60581690a1a12dc20087df013e301c1d090810f2a1e5c7ac86c11fba0f6245dc8bb07b5225e5678a471816143425b80710fbe051c3ed852908ae30323edca47181605a428684b708021eac2d0908108ea1f6c1d08611180e1fa626985b507d61f96253866a8fbf2b3c52381690a1a12dc20087df21021e3c2d08f630f5614a46068201167a07140c287e183ca2f741b98bf88fbf0e7c1d08c070fbb16d41f447db8802089c14185b50fb315b41d642278452089c13047d18c8e19aa3e6c3c307c910062008ace8f8b0cdc3e247cb8a321fa23e4d08521291f0e28e8da08f7314347de47b78a4a3cca3d9c45d1e951e9e28b8f4486f718fc1bd4521888e3f4a215c52108551e9628b8896844715ac11142af8ab20aba357c2190d5d1e8e1098f8284a7094c7ae475d83fe2aa20f3c51d03cd08ce107823285ef084c17b42f984260be217ac21305e908de1078236846b083c11a428b84220a2a1d4c3950751088610682208833146420c447588ba11d2238c45d08e107ae28e81ea83c714740f141e98a3a07a2349c51b0d25107e28c841e883b146420e44178a32105a20dc519083508961068224843f083410f47298eba1ca236cc7b30db11bde3d986f68d631f64358479b8fbe1f423b0c7df0ec11c263ef87088efb1f343be47278f9a1c9a36bc7cd0dad1b763ed86dc8ed71f843b547798fc21de2392c7e10e491d3e3f2879a82b31f940ac47498fca1d22395c7e50e551aee3a786ba8f431d3c3e147678e9e1d9a1e0c7a707811b3e3d386ce8d8f1e9c36347458f961d12370c7cb0dc1150e3ee85428c071f74301479f8fba1f22366c7dd0d99150e3db85428f3b1ee42a144ed8f4a13b23cdc7a109d91dae3d184ec89231e7424847698f3e124236ec79b09210f063b483c08d771dac1e041598dba0562006c6bb00191ac6358800c97fb160411cc20f04712fee0c481e58a3a07925fbc4bd0a53145c2944ba38a3a3cb21d5c51507552e6e26b8ba29733148c6d94685842e1a125cac2171ee90eb61cc83ac87670e641d9460f88ce183a522c2191e6908ae10a822a8487085c1214245842e0912146c219051914d628f85348a67147c29945318a3e14c2297c51f0a5d090610b8240847f085c11f423d842e08f2240c463090111ee231847a88ff118c23f43fb873a0fea1d7c399075d0ec61cc83b0884f148421345378a3e14da1e3c39b078d0a3e10c828e8523086414844298a4210a2212c521084910b6290842c8d3b148c34e46958a461a5234cc5230d31002e0058d9885ff086c17f48c783263cda0fcc52503f107ce29281f283eb14940fa41f78a4a07da34bc5230d2d1a6e291869a918b19247e846ab842e1aaa062c219018922ee2c98292917319a41498f6d0c823f7a3f7c4bd07022cf47d68bdc83f714940fd47e983c613a420c47d7878611241f647c5830e1ec625e851703623f643eb479189a61e262d786648f07010c05144ef870213ba3bfc18706450eae231862d0755187e316861f1f651dce33c87648ee3174c7fd476f8e961bf2337c5251f4d0ed626988b30b5e1144337866d094e0f941f6857700920ed23adc6430cd91cfe3d9877e8de3184414946ed87723d041ec8f950ef11aa60c981bc8c473e5c1eb447d81f203f401542659f8606aa12bc51d030a07920d9c50d02d23f12099c67d0cf61552048c401015a04cc04884950932135c26484cf09a61aa40d986790d2a17ac12b833d104e29245268a411496189c16d84370526169c2fa85f307420eb47904257815a100404884af0266135c26484d3099e)) (q (ReplayFast.packedGroup 6 0x14ce2198d7880af16bc1f683e9094e015c3c84401873e1fa21e5c36f039a2fea03dc4e903c501d65238075135a0f2c567807b112e144c3a08c070a6614d403f84c5085e112c6058c090a1a033c1d086ec855f144c296407b981a226403d8a47159e01d44d68c0d1ac21eb438186b3181e100460585150a1212f40af82af098e18c4603848100fe0e7c1ec83dd091a198c3d846b388021f7c60544799fb23582200cc0d159e0f2c03a88b30802303c5678a471ac21eb47eb88b117d6291c567850908f219e432786970fde2fe2200cacf148e05a42848075079610042d886b30f5a3584459c42f0f3122c60c3833b172d22be1c081f4913301d422089ac912f0f2c52384bd098630347cf8c0e8fcb0e842858f9921011f861bb82568fbb013c1d840db816e036a3ebc7ad0e060f720d0c44703411d1e2d882928caf3cac23a452d899a14ca1e5c075135a291c1e5842f0e8e301c03f84c1159e082c295852d08963024067850f0cae1bb23e5c39f02be11ea3cec48d03611d1e1e5807508a2082a398c64f07021a72378c40f0b6b1df437a45ad852616d42d683b08d67291c25b8f930de211d232dc0650149192e34b869506ae175c0f4841b0c473ed438045cb81c6046a1e5c075135a291c1e587411dea302c56780dd02d2033c2e5461389d2102a307cf8f03550bf632582fd0c1d182e2488f5907b5172e6058075135a291c603807f087e0e846ba8dc11c0a01141d745c38aaa108e1fb85e5084910267cb8470879b1bfc3c387ca879701d410543479ff61a52174c48d07b106962e1842307f506861e184268337061c19d81b082cf0ee420c412f80920eba03ac075085e04bc0b388b0829f0bac04f85b302a2053c1f4804f016e037a0b3c12f00ea10bc5238201167a2b3c0c2850f0a261d040a58c07181e14bc26084c5181605a43098bdc8297133c297412f80ea10bc2008c0d05d610f42198c071812027c2d987d707d2131c0978151009e09842b98608825f01d4606843d180e10bc200809f0b660fa42198c0905d6081c7e780ff07f2053402780de81671df43ca40978a16025a03ac07508ae02ca04bc3a10c464202049c4c51fed01d603a807b8812291a03ac0930166291c03a8071181a3ba43d687030f3a2b3a03ac07b148e01d40d181a11b1901d66068093148e02cc5678ee90f5a1c0c3ce81a700e9024e5238c0d097a02cc03d8401115e22cc0a58ee90f5a3f5c0b380710126025c09781ad0302061459e866f113207ca0b3cc0d0296059c60587df181d05de0bb86250a2a344a0bbc625112d059e6078acf0a12291c25e8ee90f5616842008475210218441cf87e90742301a0a5cc0f148e057c5c88ace828f01c41ec40b38166144c03d85350167059c0598c0b148e303425e814700f6100471a8177181e0cec5f58acf1ac21ea43d68f631fae066c59e8185029601c40d6419b82fa22bc459819a82ef059c03d8e350166302c5238c0d097a100445788b3159e35843d68fd7034a36440d680930302061459e866f02ed06965238c0d00f6051c0598c0b159e35843d687030f5212f428b8401034a1454264862b0fca301c6a08fc9073e0ba47ff83d70c660c6e2c9866a85d3301c31584c9079a301475c4167948e303425e8517028e01ec20081a70346364404f8c0706360cec5678d6102ce1ea41a387310216091c17582e91d210d1e6a082470b961acc10f8e5b04ee09a475c8e710cb62ff41de8ffe8637057c0598c0b0f16303a059cc0d148e12f43f080b3028e141429487ab0b42391a059cc0d181e02cc3f08505148e12f403d84011b2214a404f87ab0f5a301c2d087031fae11d40d68611091a22ea059cc0f0fc23034282845d148e12f428b814700f6100403881a50a5238d43d487ab0b4211d4840839f0ace1f7460383cb1ffe182c059831b06063a72059c401048e18541a380b30e8d052e0e287a703c60324071814a9163144c29a48ad899e14da3f0ca4702d22b3a3e3c3f3083105862748418828f3a9c03dc07b08ae291c0a38c0f02c201ec5678c0d0a1235843d587ad17f236d438181cb03b21e76261815f02d2302c28a8631055e1204263839f180e0f641dc844f1811058603d845702c1195e1cf83a1181618c47e44161948e05840d38409959e30342848d610f562fe46da8fc482c301ec22b816085f719e434c42af82be3eaa0b0c07b159e291c0a38c0f181a14246b087ab1b6a01d40d0865681970e8484040759ac21eb47eb87030f561de43d490310a12130c45888ad172e06bc605815f02ce058428a863108aa113c2408c0718120e7c03a83b91e820fcc06583d70812105c35b87c7055d03e635b879c80f72b3c5238147181e130c03d82fb0402144c59e81c5030a03e419d8beb0fc2095c37f8fd7035a057c0b48c0b098a3eaa07cc2fb159e01ec0a38c0f04022cf45238185098603e40d842fb959e291c60685091ac21eac6da82fb0caf3f145fc42fb948e051c6078c0d0cae0cec5f58acf1ac21eb4381820700f6130c20088af1166057c0b48c0b0a2a18c47e68481092e131c1cf8c0707b20f741dc866118123dfc6db80ff084e0c4c049809707f20bec0154657948e2b3c6b087ad1fae1c0c284807b028e303c26184010f6206ac246815f02d2302c31885150902369c1cf809f07b2301a03dcacf028e303c03d8201167a) (ReplayFast.packedGroup 6 0x34f286cc6210aa9435e6b282551a8943565868b0f0d3e2c42869c209026a06f2868cb7107422db285ac5230a4a42d486890af215742ac5bb50d1a16a148c2928b5b1906433e1bb8c6ca14f429c69f50cd98a2315434f8c528b1b163411f50c980d208f2852d0a52191432e62680ef137543262918525219231241b58b4ca193148c292835d06be2d5a863c045014d43160338240a187162c12050c180b2022285fc10d00b2021285ed0b31a7d42ee25c8ccaa17315a43068614a16b149485a90b786d60d941af8b58a16b148c29290b518ee0d745b050b58a4614941ac836316d542ce28f8525041142c609581bca15f0df41b88b62a15b148c2928388a1570dbc65650a98b1a0902853c51f0a4a050410450a58a4614941b4836706b62daa851c05d047140de1ea859a8443157c2bf9037044142860de8206a13f1ea43f0c4b10fc142762cd87198f421c625cac58d1729426e1f08f7ea1330ee421b8418a12b132428a86251f9142462f483c508490f8e1f1856d00920eca08dc43502351a76034869c9f5f120c24685291f5e0792847c7af082d423619c822f1de1422e28a8260a10f005401180dea0fb005401180d6a02f10f480b50779f7241d632486791f661a6200dc00f003605fa838c9ab019e2b32836c1d30a0541268248acaa0d71b6c3da4f8389623e0a834c0d301a225e2832d0910df9418658180cd13b5416e1538f0aa0ab19e47b0cd410d3118b628a862d1ec23f22829c6e7209f36d40ea45c7818a171c522ca450a05413614f8e38a0970db41178e6c9a83171c147447d817a11f406b41dd8a1e034c0ee41df8b1a35020eac1d509be077a823c5150baa18b434650458836136c29444e389c61b72821c7c10b35366602884808d3b0914326858d0d390c8630f8d990c09084e107821306413f467e887aaa083138c20c503f87721b727aac4c3035d11f6025804f08f506560ca847c9b3319e43b88d9888fb11f40cbc19503f207dc0cb8f54a07b02dc081447988f22e5a303c4470bd6181a81bc59b0f421c4280bc3a10772141480b4fe3854a3b1a0fac09f1fc506560e7819503e940ce36387c0a05f0fcc20d4fab830e3eaa816c07f0355409e0678dbe97f705a425b81c517f5409625a84bf1511407e2eb8694a003146480050179e8202cc3bd900f8e0619741eb460b8a320ee43054ffd9eb212427c8c50d030e3e427fcc1c504ad3fd6261807f03353efe280869697f706247df8bfa9fc716cc22a83e89fb312ec7ec4fdf830a3efc12b4fdd8312061c5144fd9896a130c54c4fd5896212dc2598a8a9fa72a6c25e8d029fa31de42074fbd8c6a18dc4e84fb7830e06ba7d6c01105213eae0c28b5e9f4f0e840594f9b889614d27ccc3c3088e0fb27a7c0a11e9d302631384cf1171196632c86dc8c530a4c253862907da30241f24f979f8606b27cac5a305253e3637b874c9f073ebc3f04f7583961e9e22080cf0f4d3dae26985af07c93d76267905c8f771d3c37740738f7601cc0064f5b8a161daa7a9c7710c090a062d982809e974014372478380ce1e0a607c5fb0525302e7d98694981301241304c07873a140a59ec7a100192b3e040811e935b17ac60947e18a0a14a23e5c5eb08491e6628287a48ecf417456543cd839a0ed61b981e680f703bc03d841a823703bc08d41d7839a1f820a7c7670e2101d60a7807509a23fdc03a814f09a2080c0ff89ad167a2b3c0e2850f019e0ed4603843f079a144477a844b18120fcc1dc80ef08321e146da877903ae1f2c7a043cd829e01d410189ad076a301c21f8acf019e143c0ff8b3d038a1344605809108ba12cc1d087b302be144c725852f181e112c60483b90dda01c41e643b5829e01d410189ad159e033c0ff8b3d038a13447f4809108a202842d9851107d20fb460583b5073e1e64607815f096a1eca7a3c6950d2e175c1ab8f3308393d160e290469e7f07140f243c7878e12b279cc0ef02cd02ce2858f41016611c279ac74f0eed3cce3c6870503cd30163778f6320621ace35981e2879b01d40a781ff167a080c4d680ef0a3a134428f81bd180a06041e64f2d9ec6079a795c5770759053e0a7908900e93c963d485289e4306440534ee98baa0ec2606c3c308491ab60e281d8829f30340a786ad02be301c6058eab8a0a12c421e83a10f611dc62ea87709c9b0fcc3a74db7809e0eba608c4ab03751ab60a78c07181a302c28284b100ea10f41d085290f521eac3d690310b421c0c2388acf0122392c607865d0d3e0f7460880710cf236dc34a84990d59392e2d88ab69c8f15dc1d94e4181de079a6dbc5d70bd63c4c6044da78b6219b26a0c0690489344e3308eaa980b01d43cc81bd0302128482086dc97f31ef42cc4beb9f5e14a25eec09b036d22ee33c88998c861a5244bc09b037d1e6624b84a90379053e6068c0b0a0a12c456780910b66226445d815f112e303c0a7842f08aa14a44d680dd0f56033c6e985a108ea19846e6414f959e053c3cc48bb80ea02840db4899959e02442d980750142303460585050962226445d815f172226b406784410a521eac6da81de972316cc22a82eb07d20a0c0298a478af6098245dc075116702847a8489989aa12a40c783ed08aa082244bc5b3156d1fbe22085288fd312ac0df47af9f6a1eba3efc18f037d1ec684085a10f5614a2359c48d0831)))) (q (q (q (ReplayFast.packedGroup 6 0x402a8acc6310b71455e5cc84991f7145561dc843107b1454e025817e83c71e3438281e2a2a3117c23083a5874a03e2887c4a7093216cc8874227887a332a04fc09f0b6607d4175822680cb0194015514f85de08b4196514da0e6076a8a5c0cf07421eca26dc033044905e626d81da813302640bc81b6a293150c3e751478a1e034c0ed514587120caa8a1c367186139060e68e40a28303340ed510d8742443478944f38cce17ac22584f109e6109489fc4a70d293c4e2188f12a2730fcc2da840aa23b0d047ef508f877210dc8474f2d9e5a1d42867c39f2239182622a8608980b03bc1f98c0503b50df61be90cea21b443489c513d874244e289dc6db0f2d44e625a850b08e131762f58c5c9e4f0e847935137a1123412311c0ef07e6188a89ac33f066a2ec22b9c573075944ce33c913187061a5a897c193116544b62e6840ea1b318bc86c512b88963bd2799c1cd06ba03bc7998f388c4707a43119124a25310d47a0512785ba0472892c43508313ce621f83f31e7116e626285b8888b13341e1844507cd448e2258c22a24310fc090511f887e102a88ec15f082d446e7c984708ccf17ac2258f9b0cce14ba244c51d0911446666881a119b11dae327869489130fcc077843521ea078c244876b0df9445e1f98854a22b2e9c16b80aca2270dac1b38c68a2230d9c1b18c3aa21f027c1f6510d9f6a1e526bcc3f320621d3c2448d78a21717ac214510986ce0d7462246518a9a154432890eaa20b02dc882510784e62e42882c0650201440e51c808112d144061d783ad1efe01242b68282a08717bc34a411fa06a047a208c3111efe43c2035c23d047e01ac2c8440d881a136c20847b78f6e0ddc1b78c9e8f6f33141be8c7287bf0f7c3db449b848a09f211dc49b09320cb482d823a9abb2a741d08a8e972315e46ae46078c9e1a6a2b8c5710ae61202290c09f172110a62278428868f17ac1a3423b847600aa1e0c3c120850d1e290860709fa0fdc2d48346a1ff0dcc80b50fd887a33c22e5c0710b9503ee1e180faa1f703b40f350f9850a0d5285bc36306ba31da12cd0b704b22daa87bc00f0022040280fc633203d43d61f980ef03c643ce3118418a1d70e6c23284aca0e341c42198b12844f089c1415071886210f458e4c118932304282dc21b042e0cb27adc29920b5219604e90f321d509661ae825890c70fb41f3856d04c1215622e8f5a90a7218c432802a88132154429802a811f10241eb408d811a000404748978326225a298c35f06b22bea27fc44d0a62125c24d842709fe07ca065c50b019509661ac835f16c1088612c8220a0d341a483850af8a1e41fa3f2c4b30fc9025e25980969fa70d9485746bb9fb23f4a0cdc4c303351ab628486ac82b311840ac4397872e1aea1e0c397078115de29190f486a315dc1a844a584da1292812c4c3204902fe05f828c915f133c82c47b1833222ba290c5230a41088e106822288ef12c428287b0882f131423b414b8a26052a1d5c4c70755069621b83b9082d030628180c1034906fe0fe818f037e19bc04a509987e6426287ac4650736135c32184ac91930d6c1ac88c8a1e715342a490e30b6d43c626285111f9143be25984bf128143b6139822aa1c7115487150eb87320e6c26a83eaa1d33c5c78282a51ded3c5e14b829f1e2d3cbe26a8399073616cc79750e78a4611941cd90ad8c9e42b2720c3771c8143962178f6b086610f44924fd18a0e10cc1f98fd10fc1438e1cc839b013a13541f350e1889e1f2a86fd0df0d4a1a8c4aa50df923e1a7c49147cb873a0e6c3e54f6b87320e6c7b550d78a0a424c3f048f591ea434e26b905ca17b09d46af50b383961ee2858c4d708ca0e6c32390ad832612b27c1cf8303c942960cc832ea1430a240d94f55874224526b4c931074225121fcc3411ea903ee07d83f9084d1f3622387cc88ef144423d435188ee0eca1a7c35109d60d3a3dcc4b70f7135962688b989a8b35145f080ed1361351607a80ef134d34fe027857304c134f649189190d3e247a696ccdf19b61a7c66e4d15995a32a434f8caa8f07162c133856f0456003c12044a3851a0a3c00884a284a7083c12944a5826e1e0a251c5470455125625190a51a7a067c24a830b061e05ec8568d651a8a42f42528d69021634fc09a81251a2a34b401990a09ad3155c2b585691ad2013c1304d3da14a147c29282071a7902ee05d828c894b435c25250a795461a8c54f4d5f8ade3576026822a894b35146af825b214e345224ac51f094a149424a90d3037534ae8588208894734ac2518d3da15a34fa251c51f0a4a34f425181310411128e69584a3215a34b269ecd2b1a7a42b46af4d3da15a42ca695c4a31a7a357428f8525041204c41c58d2aa1bb04c408250db8b1608fa85ac60d05f11cce39982248cd30c3c33444a38946436a850d0a10449128e85684a2a02f073412b4d2381a612fc80b4d218ade09dc023822a8947128c691838b1a41128e2518d5d1abe42ce1c78d649abb0e341c58d5ca14301646b3d0e10e1d128e859851f094a149424a810b0282437401c8d672142128c25283032169359e86e851f0a4a359468a825b00b2437c6b38569044a081c387819f21c31b1c04250df8a3e12942928495061e428286ec4a30a3e12942928495040e06f418583031a8a42d619590b4a1b742b469f8d3d8716) (ReplayFast.packedGroup 6 0xd748a149a7934e394a520c2a11d85269e73c829d1b91136e2b484da915b31045a7836f18650c6e0c9818f07050abe5f2831b1482134415786578a2614ba157c657055e01d456481ff166e080c217838f0716112c4d38be11a8a16a4368901a8caf195c5f482af159207fc59b81c50406269c26885130cf214bc217845108962f7c5f08d4507723d1c87a864f03122f6232bc2af00ea2b240ff8b370406269c3508be70296112c06e81051a8a033c6dd431b97ca2b244568be7099e195c03a82af0636080459b88ad17ce133c0e2833306c62e8c5fd86ff17c63f5c77a85110c56114c7e68bdf02be13047db431b915a2f9c267831b030e195e82e8bd8863722b45f3814b134e22b45f384cf085e2e845ef84c100fe112c5f0850f019e0c6c3768be3073e425218dc3b90a32130422e81690a1a195c0d686110dca1bac7ff8f590c660c6c8334ba1855e14ae2958fe8965f18ac2dc48ad97b62b2403a874117be1a845f485130cce2f841dc85190986072c4568bd90c6e061c4ff8be31dea115c4d390af1f823fd24ffc45d03661be43b448ad80ea1a845f486790a26130c0cf864f0eca3ee459b907b06ae131488e816917c50abe4fe8a4101260abc5f18bdf096e142c1d089ff17ce073c45689a7089601fc5978be093ff27f48c38a4093fb144c5d049fb8b92350434a49f397c22f7c5f287af9e2612e428387ae93d704ec09381f28cff17d433f45e58bca30324f1c1ff0a6d275e2f9867e939707c486e49bd86923e0439149b38062156c1e9846f075245cc2ce498f976e2ee43528bb48c170ee4261860b0ed2198c3608b92930320344f1480f839643e22f8c7710be23682406c98112d227ec407880d0d461a944ff89fd0c8636846d9861d0bae27cc3c8843313d612e478987af8f5e14a24c0c96913f614244c04969936627fc4b4898f0a26199c4de49b38a2625a44c786a113fa46c47ab496993ae30244fe902b12d226040e589cb13653026815896918123e7a036c06d048146d60a585130cf2190c821861d0d191d6e267875a8cff3df433f8898835f061c19d81ae9ff73fec6d04c09981226ca8d9c0f5059d46c628981e1040a1344297844b137b27cc4c081c513ae0d744d991470dde3d8c0f380f5137930264f1819f130208144eb81cb139630244fe51039b6a451a4e5c74113d6130428983410d4227fc3b98667137a272c4f9835b05ae0a140c386370a320ee41c887510e923ffc27283549813144c407880d1811267e31388b88ae315c42408fcd098e1f722dec5670b79186e30d899f010601f44f5461ba2062a221d9c56d076514de26885368b7b11bc15a85bd0c3546be23782b50b7a185a8d6c13f01b946ae6df86191b9546a600c8011014d1c8e30682f68d9f03dc3678722a34f157c1125199863246628d2c2490449468e28081faa3430dac3e14fb786663eda1dbc453076d45b61018ba0972713045c951398a0e11045fb460f8c1e032a879d0311ec607148b644a98a1e16e4878815f073e44e40ea444d889a12a27d7c0f506ce079c7d790f29e4306440fe80fd03e51cbe0dd8f21036d18660aa846f0c1a05bc3978618818319e4060869480bf017c045519f87ee10b28cec215042e09ea835d06b0239466e141827d00ce091288ad11505b60b7c5f251998e261f4c851853f05ed465e0e6818906de07aa8cac059005e043404450378ab2160481b519384020aba8c8c5eb1175463e03082b9046d0f1e2c883c6a31b18fc19145c98b920a3a8c5cf4317ed1ace8188f630d65462628c85071c99418e1f9843501e2106c7f2d063203513fe28a86790d1912a607f84ff040213c427a8427095207ca275c1e903ce123424784e909d6107c7f28692a30f130c80589a70a263fdc3a084c517be3e6c5f183a117c2142c03f8b2f8dda033c56441cf88ae22b20dfcb2f039e06fa8c2c1691fbd42de0b487c2a08b07341ae81e691bf237c567c1930c8e416a396c72d06ee0d7466c472d994a0dac65d469ba0623d8c396448385ca2b3a20ec701208a3ed4241841c80f703bc7b190310b520d5c34d85d700f5096685b825889ff080427f510f88aa443a065c4b30195460e01d834c88fb118c23e405789a6015a7f9c4b71fe5195e25b86568ddb10c43765181899218947f04bc381de03b462f41e381de078c20d44df81ea137a4cfc99f00fe2f0a8a4d1490c290dee19b837aa24f01f489347c581061f12893c337036116a68188f6301de05860f481e7091a0582224c0ed224d03ee22480fa8b4b16a42d2517f86e631b22d2c5a50aa9301e2328c06a2fb0b8c08e517ba112278a1fcc18507f145e61a08a62a2ef0b8c17280aca2eb01c40de43e58b660f928b9c7610f7d45c611282aa8e5b03bc03dc07b091a10721dac1cd07690b3e0f382cf0e5a1c0226fc6950d2e175c1ab904503ce137c27485290f5e106a8b7c43b0a0e14a43d48f63206245b23f7c5070fdd45b61f986b381de1aca8b5d0310f522fda822c7011ec63ed43d49044876b03b41da43c5878a10aa0e0c1c103d545a633c90470c3e23164628fb28fd312643f4447582d211d283ac679208e41d28b3cfcd0902131c7bf5075a0ea1a5a8b2c5d70ed5458e21e8c4aa2c30cd41a08a6a86a3014c1a8515f85523a528a1c363228545762bd83b2a2b706241b181e8a16f0dac85b500b8a26)) (q (ReplayFast.packedGroup 6 0x158c2cd46b58b020f4c2b1909d04a516f601f85bc8d671efc3cd861487df19842b182630c2a3dbc2cf434d87de3a042b1834d079200ec3598e50856b00fc15a46b38d6a0c2c01f8e2a87df0d341e4803b1ca21c2c1238e7d0d66361c69082691d0a39942ac85810b361ef418683010e261f4c7448e7b0c1a0fba359ce7d00763944359830d1d111ace01d8e5100aa1c2c123834d079217346898e6504ce09ac74a8e850d6619842cf830b0f8238ac3638031034e303a689c03b1ca21c2c123834d079201746898e2b0062069c04586c31c1e38e60aa91989a2700ec1858e508d6b0c2c1868e2b1d120ad41868e8908de1ad21a6c03b1ca20c2c01d8e51069a361c7158d131efe3a0235ace7d0d6a383e1808e7a9a2700c401d8e51061a3a242b08e7d0602069c30c8e7a869b00ec72885cd008e34847428559069a3a5473c86b3061a3a24689824704d2399473e85810cc216643de8713231e383c6cac12301b5344e1868e891d2a1acc6908e850e163a04180830b1cf638ac73e860d007e19848d783cf1d0627ae09c8f36869b00ec7288047204209cc2bd8e8102ba101c6e3415d826e46a406b403b854a0a7c73c82a91b8e00ec6c38153826e037201dc29f0552371c1528e790b9a087401d834d01ba04fc2018e828077173414f8d951a26054c01d81a71cf9056e0aa90b482a70a9414f82a91b8e3654689804f006639e42b2821d044a1c1c38682e70aae054c1878e8882a71f4c0cf83031cf638e4235817f0042054c0ae815b01ae1c8c4f58315062e0e0c73f4e398c1a3dca689c29f0552371c1528e790aca013c0198d130449365612d8e7c9a271c3c3638d130aea0212689c0591c1e1c7605b871c981f022c04680590216036c7074575821603721a6c34d1cb1155e72b829f1cf90d3675a829f1d0100ee8268e2a806f00dc75e829d05523a1c34380371d7a0a7434582a91d0e17ec01b8ebd053a45ca01bcc0f0d1600dc1a68d2104e64084186870b06160c042ab803b0542450a01dceb51d8238e47508d13007643b21a6cd950542361a01bcc0f0d1615d4810803704ea1a1c6c68d930cc642e201bc30b1afe00dc3858d8f061a0c046cb834d1b1543b6237860d02aa185c3ea80d30d7205c2810c04721d93af63458e510542397c75e85fb1cb93af62c982a12042397a607c68b181e3af4150829d22ce397a8c3c9ed13be1a8c4f851678bf63974810c68722ce398a75ec071204238ac75e8e7ca043303c72882a91d0e1a1c81051739d123a148b3c65d217140867448c0f1ca239f412d865f09b61c341739020a1730a4c87d5021a1720c0c73d4ebd836e461a607d16722e63af4345830b20421a1c6075021861a4082819c59d2066022a810c2a11c723ddc75a90211d81459e1858ebd1eee3a0471591670d0e408474451679eee459a8b9c68b22e617ec75e8f7700e21a1c8d88eb71d660c2c71981b71d4a069c33091b6a3633af418591b08e331c642ce51b1a36238ec718865f21f546de068896aa36301c481081b71d5a461e0d3918381a2034c4ab51739d7a3ddc186830b22ce0a847608eb5204238e28b3ce872287101c7404ebd8c623af287dc0d121f53b4618591669d7b0c2c28a91669a273b046898ebc9b33366475686631d7d366632f865d1d511a2e79b80dd04c243d4768830b00aa011c6cc82991c563a046c381130d0e3a24237868b130143ee06989849b33037479b8d990d0e375a6ccc0dd04c243d476880551e6e184487d468b8d16366287ad0f51b8e0a5c6e150f585460a647284ed19e6e098406e830d061643d476890fb9bae0c046e5830b1b7e37346e7803f08de159c34586190902069c32f838f1ada33746908292a1eb0c04185830d04c20a647448e7b1c56460c7408ed19efe2e74523426181ba3cdc73c868b1b920a7472986870aea0c2c71690f521f609847688f7ea1f73a5c7168e8f0902408287ace971b320154747902188de03444c04f379d2a03743594e959d2a0a9c1508e789d2b3a1c14c8e948d6737246ea829b1b8d088e04d8f3682f303bc0e280cd05c6047436886d30d6636d40bc4161a0420e420a7c7850dfa058203bc56b0752053c111407380ee01ca7e6cfcd0195366602a8d98a1e71ec428087648e631ec4280873097f70d8c1998bfaa1bb14340b4835d0f853bae1ae83351dd60f2a863c67b05f942b616b8390a0cf05a484048af8c4e22ba7e8c0d31fa1407e28b8533203e1b727f2c375101d3f363c790311e2511d628684749867133c2888ef50c563f347e4817d18653e0631890f08237033c87986d102353d960af91589eaf10e40b34ec38a1e033c89447bb8a36143422e81cb036619cc3dd4c3387be0a4a606c2031f3d302626b81be8a6f080c29b4c0581da0dfc0f3444997b23d942244be5838a033c21a8c0497c743cc3774bdf876a11045f54bdb813606f25ecc36721f517161c88db11e990fee2e283fa8db31b643ac46658ada19921f6c3750bbe19cc349400989a60fb2002c009000a0c6417b853f047108de11b87190b312ee61f98fe50831138e21e87e0883f1c047da86ff0a3a0ee407a84e3083d06360c681751f61291619e81690106183a2e0c0c50b8229125d0ce4b012102e605c80d896b30d8c1ae8c749697019c8634ac995922e845ac835b16952e861ac836116992cde29190ac9593) (ReplayFast.packedGroup 6 0x2f8421989f28017126483d400380760d34150800b1b8600d472c804f0aae0a6c72991ad1cb601340858137024e360c7058003050a011c02d805f00aa037a02fce5d016a016434485131cc6366414980db0f7a1b3407b843318cd015669b8d33017a0154341829305d62ea202dc04f073234dc699856d2116037c3ee8023017a19f433d85a4808f013c1cc8d371a66098c1278e5d1c9e15b42c58217211604cc29e400380b216ec0238e63010e017c730805b000600c47138303216a395206dc66107aa098c2cf405f816a0b1420a86cf0515016e02f805b0bea022472e86c90cc21e842cf4087816a16ec39e87390f421c8414582c51cc2017c02d85f51f12397202dc3d500b5017e131805b8bea3972023c0b500b20844182830f1caa389c0aa81a70062016c38f828b058a0b047308e4f008e1cec36386b9010a021c0b78263079211ac1d98e5c808f016417a82f9062a15042c68047048e1b0c042405b8d7e1ac42a082f880ab1a0c32f8e62809b00ec1a6800b05421c72005c035069a0a8414d800b1d1e373c02691ad1d610136185829b1d1e0a846e790bd1d6601341868eb71d4a19842b08e3300aa08ac18085451d3618340aa805b1b1e0bcc737858104a204fa02dc26301b501561508dcf061a0a6c74790bd1d66091c13982671b1e39bc180805a80170d3414d803b00aa1c2c185830d048e0c040058e8d1d2e38b474585610c1a055402f8e91028a3a4c13b826b1b12399c0d380311c72017436186df011605bc1e4846b22b905160aa860d0ac2091c33080db1b1209a47338581027f0c642cc82f71ee21efa06dc66101b5017e02a870b048e0f7c7bf8a472136098474983c908d6362408586610c2e069c04686c70fa9002e2bd83010e16091c186830b0542408413a826700be002c8d68d6d1b9a374c6eb8dbf1b9604fc6e2400b9d723a9c74e8ebb001638d4738813f863219840d381551379017e385826704ea15ec8108301048e0c2c02f8e371d3e364c7548e73034e00c471c805d0d86021421f808a80bf1c2c133857b20420c04123830d0616156402f82c307fe39dc73480db87aa167c30686b280bf1564123858100b636346bf8d971b1619840a28bf880b716041ea805d206e1ef43e087130fa61b1c1298239050a016c18c8e3102b63ab202dce991c5e069c018808a806b00ec01a834d0536036c7294047842202d402c8602806b016c023805f06160c3475f8ea9006a38dc0d3813f06023a7a09fc5630c31017e02d80350ac60d34150829b0616017c6e68dbf034e0c3418091ab1bad017e18580350ac6357c186827506023a347168e971d16069c30c405b808e0d34150829b00b6017c6c48d6d217a364a02fcd211d26054c6e9405b8076360c01d834d0536394c15081531b85011e1a682a1053600ec02d83d3079e011c185813e808f016c1e983c9069a0a8414d803b00be389c6bf8e311b7e38b41398047220e04dc05580a70e5e0c0471d8c1100ce064426b8e2f0cc238a4196825106322eca0a2c7d30e26091c1618581063208d414287a280bf00ec1a682a100be016c1e983cf053604fe729813f1b85017e02d83d307920d34150829b061a017c74b8d971bae09cc023815c80bf0c0401f805b079e0f4c1e48563069a0a8402f813f1ada374413981450156067c8d5413f81ba04dc09f8d9080bf016c1e783d3069a0a8414d85cd1b9236244f58e9080b70d3414d803b00b6394c186830b1d2e38b402f8e8c80b7016c1a6828702b10bce09b8067094a090c053819320110a1e150828706160c346df8dd700be3732143c593073e2e44185830101ba04dc09f81b707d20a1c2018ea6850f0a1c71d8d97034e098c51a42878cc216f46bf8e2f0c1a0fba02fc6610b79016e1a682a10076016c01a805f050e370c0a98d82850f017c1618581048e158c150829b04e60c346c683c11b2e3d9c330871880bf091c2b182a10536394c6c4830d04d20a1c74b8e671d1a19842c087191ecd016e1a6829b0076016c29f858105e6394c7338269061a3a3402f8d8885e7016c2c0853f00760b0c0ac82671cd60c341f78e7682b300ec1a680db8542370c20191ad1cb5017e1f78e9680b7091c1a682a1053600ec0ac805b1ca60a1c1e0830d1d1a3a5c33089b3061638b202dc15901b60d34150805b04ce37141798e0c80b700ec0ac80db0586091c1a682a10b760a6c1088dc31c16393c09380690aae40f42098dc31c1602dc6988d350ac60e5420187351cb6166c71384210f7a1efc3e081a71cc21e7c2a187610d8e023402f85e10752022c08e863908da016c7ff86d082b3091c0ac834d054200ec7b384e10f821b1c31d82c300b2022408586b504ce1c7606e8dc28d6b03746e2463b848e0d3414d803b1ca6399c1308269021643046c444e1848e1e6a1ffc2671cd619841868e7685870b0c6c282671b050b0e13682731c9d05662b1909c81b7091c0ac86b5069a0a8414d803b0782036c143ce531b9238440238d9482b3091c1a682a10b760a6c108803b050e0b0416181590782100c06d82611b9204e474840db84e6370c7058043026e036a1e0cd831b1235b46bd82f3809a1c720acc563072a01743cd87bd0f7e1f0438985430c061d8436390a308be100c1d4808b0112061c179863b07fe12dc0b1811d0da21b5c8188159083613841e084908f37))) (q (q (ReplayFast.packedGroup 6 0x41bc81a8ff4828b00d428986670e821ffc3fe89af136226a44ad84bf0a320ee431b8187135627fc4b4863104a5047e01a868f00b6149c08f814506ce0aba08fc68f00b610ac1c68541094a114c01a85130cce149c4c48b41168610e418d84d1023d0c6e4c4837b143d05160e2845308560e342a084a5006a144c33386790a3e1414268852f085e074c18d864f006a149c0a2431b8a26134429786791b423ee482191330bc6179c18d868d20b64362282c1c5006a144c3338679040a41ec282853509320ee42178d451e8d114e229803484fb085c10a827c828b0abc6a28145066a08422a0c4a5006a1d044d78453006a1d0459f85130cce304c60a84e18a1a2f92252c0350e82144c8b6815320f612647dc8357094a2cfc5248c1506820a2a252c0350a4e144c8b6907b09320abc7dc83571b42175c0a986670a0a150c270438d806a144c293838d094a45b41db866702a641ec27085050a8212646d085d7055e150e07a8b43143e05a47e64453898a114a270c0350a260edc8b6866702a641ec24c8da10bae14142a084e1038a072c59d4541967e29240b78c148a0b292c5a0816f1839138678987850f1a36d438281e71686405450f44a5871e0e3401a8513094a26243a08667038a26bc4d883b909c2079c3808fb50a0a1314268880d0516256a282c0350a5e10bc3e344e1806a144c3338d451311129601a852705ba0aba236c50f019e07148328ba2885700d42898ad90cce30842368b47085614bc22b815d136d11b601a85130cce30843a08c190a4e35dc8158773136e29445fa82af0872061c19980da88a7144c2978b990c6209a4844915902fa3f2410284531dd110ae01a8499098a13447dc8c2714a20d5c0b7405b806a22bc02d4421894e19042e143c78e2e0f1a20ac22f06623b92047c4b3074210c41dc808e87830ccc7c8437b82d201fc065913b20dd0bce0e287b88587063c5a441e5838a1ab46ce81e4837f19142d1866c83233f040d6405f830e0dea01ac03500ea1c6c02f8ba115ad017e03a80350d461c6c02dcba115b5013628a84c90c4a22e201ac07500b61a94026805f0bae17ac01a8c2117ce06444db843b01e21f843d49031205d00d63138fbb06ae190c7d0805f00b60134149905f058616c41798035015a0b6c19e813e832317ac3528c210bae11ac56c8091013e10cc1f98c19211e1f8202fc05b0d4a19e402688bb1b421dac34c88c111861dc402f81bf085e18141758190837f1a94258845d0a2e1f843d48bf50932230c46086790f920e0c61083c1030e06fc52843c18c663ffc1dc8c19221e06420f5c18908663e0a02fc05b009a1a9445d89b711863684460877100be10bc22186050c0230642d982ec80bf22ec35289b70a0a1f843d58db518062b640e5907e809b016c02681eb0c62017a0f5c04d00b607ac03a86a51182230c56c82538cf213fc3b88695208e3ecc2f88091218e10520f5c04d00b6017e61386a500e9013602d86431176175c02f8d1720be416452684d3182a36cc161804d1839016e02d8c2b0c860f0402d8c2b0cf207ac3b28bf300ea30044cb8a4f15ae037e199841280b719e40f5876517e601d460088bf117a18dc15782530122037c16982dd136a35c460f8519082a309425a805b0932443c0df8c17149e0ee40c389fe80b722f445f867903d61d9403a82530122037c1698415184a12d415782dd136a35c460f86950bae027c60b805b1e2644341d083b9201e1e1a20ac67904d21dc434a85e722d217b4180919a81bf07ac03a86790eca2fcc19a88bf117a037c612863104d217c43b88f190d2a19742f68f1481bf07ac03a82530cf21d945f983351802143406f8a4f0827061c1ffc1b31f822e5a06fc1eb00ea094c04888bf117a063c1ff89b503fa2f7433782eb013602640ba80df005603f40a443ff83d6300403a8253039619e43b28bf3066a0d641f7c391212e1d4a1f4c78d0e0a41120f5cb45180207ac3218fbb132e189c1ab8a4f15ae345c82c9017184a134c37e8169182e0f562d080ca83d72d1433c88bf117a07ac34a8db30bc6179c56b8c1f21b2143c8988091218e2f947d989b50baa411c11485ab05d6027c880857c83d730045a2864f17e60dbc61588bf117a1dc456b8269184a07ac527833b051509a631884fe83d72b5c8448c250a1a2d143278bf3031230041b784ab09320734157826903d61bf46da8075066a3f141c1815f1d4634ac71043c19a3230920cec01f0052067487543a982c22e4a1a6c3911b623cc217cc3a10dd90bce0488a08809b141c02642c380b610f44d6428b838a12dc8c24287830e449a13bc00f209509a607180ed01ea26d460f823d8bd6442c21584fd227d065e11f858d0c9a3682007c23f219208f42a6800f032d074e012802903a6301a130c08302d21f92129c6a515ad084679683908323024456c416f8a1a42da08fc11f055d05762878be482b73f047db4159838a3f7a0a9c09320f23bd20a2cacb167226a40e290490891047e289852f085e26243a0866705ba2cfc08f8b40827f0e447d287e0824f0b7408fc0f101ef0ee45dc40db80fe2e4c16e80f1023d02f616e80b581e22ee2043c4331ac1017e312905680b710c42198c1680ab141c294404da2d63c4a023c2dd0bbe418a01dc4cf0df500d645588a9055e1a8c5f488bb0c8618742eb85eb0f22) (ReplayFast.packedGroup 6 0x20fc1cc81ef126a1a942848939212a43944998bf702d21eac6da8fc511f907be4898607107e0e74232851f0b1a144c3a089250c1e24e41a086a1127619e428181c303de115c405807f0b2a40420f7c51f073a144c23286790a06181c41f86570a6a3bd424c89331f72094c0f788828c1f1d0449285130c0e20fc1cc8017004a007c2678f9f212a41ec100893301b2202c05280cf074201fc6b9460792260e6400b80250c0e24d428f860f1276185c441836b0c32080c430880b0d4224e43a090b1212a249406c8933019e0e841c38e008c33181c4fe89348c2f183c49d8607126a147c268818f21d6185c472864712721a8448946178c1e181c49a81ff09a2063c28f83151f3e1942307c607126a134430781ff1731183e30389350a3e178628985e08c0f244c30389390d46265c49d46078d4a244a2f0c67903a5170e1cc8f808b7b06148728f828b77191c2cfc525033243aa2c6c39902be05a420b89328af7145423d45618ac20a8c14e8ef88ac337c414b8dea8ab337746f4829f1bf5155e83585288a8733141ad8c688a8314546c08fc907321552282c509097610cc29484cba2061eaa25fc13d01b911f623e865d0cbe3c5476982a31bf111f623e84bf0cc63b5c1518dfe897f3b6c1518e0888fb3c8c3318f18824b049406e4453a07241ba226c3b907420fcc8aa908308310fe63be840a86370ee47fe91548377072c26083a1019e05a43d9417b899605ec0dd4223831e088a158c621218d0abe0e28448851711d483385672291046e323811a828b191c6d3411b899e369a04bc4350235016e02d82b1006a025c0a287411835025e02d814500ea1a8456d803500b6051403a80970d42308c8958c2906360d0429383f9137211345a4828b055d0fe60b4807f0c1d0c6e04b805b028a00d4289854100b6051401a84d10a5e01d43509122812f0ee402d84bf006a149c18d809707f210e403f83d90eda40c415780f10f8d0fe60a2847d13722b6c04b831b00b612fc01a84571dea30a4286816920ce1e5c360807507f235dc5a4409780b6051404b854100b60ac40a2803513720b0e289916c812f0c6c02d84bf028a00d404b815f08a6134423e8adb0a1e033c76186ed0eee01c481881bd1e720b0a229c05b028a150204bc05b028a114c04b85050a830ac45294505806a024c02d814503fe01d43508b48812f10e418d83b900b612fc0a2847d15b630a404b80cf0cba02ca229c439028a11f42298ada88fb0ac402d431b806a0e7c7c0805b028a0e8461482b18d4201d202dc05b063600d415881ff14a208044db85131fd2306403f84c115b2033c287843f01ba11f43768c21089644ac252cd75025e381223ec03500b60c6c2898fe918320e7c1d08f81184d0ac602d80352056016c18d80350126309c52884b70a263fbc7cd852d136e308460c807f0a160e8415841cf8402073a18dc0351aee40ac23e831b186600d40a5844b085e133c25280910ecd129601a84cf023e1d1c2d886110cda191c5f68bef20922fc42608fa688fb00d40a5844b085e144c267811f094a2924413882514962824067804d1172293430883a1096602ca18dc03500ea35dc08f8333030e0c6c3ff87fd12e626bc7f9804d13010c6e01a8075066635dc815814b0c4e00d408f82930e8e17fc05680ab22ee01f46cf405b8636016c01a84cf023e2cfc43b88750296144c45c804d085e115c2258611168626245a0850b074212cc1f983b908e202cc3c7879520623d64892810d22a9016e02d8035099e11f43ff87fd0a26267a23ec47d006912964ad847d88ae052a02dc035023e016a229c1c517c6404208fc4cf1fd211442d78fa10a2218a202dc03500b62b44287811f08962f94609411f829600d202dc0350a4e10fc02d8453038a033c08f807488a700d4569842b8896052a02dcf390f1a1c1403a80ef00b600d4293836b09d6177c157431b828a00d46178b470636309c2888ef51fd2115c2258c19136e308479c80ef0f1a1c1456c8075038a0dac0f3441f89823f6a18dc145185e00d418d89b700ea0dac289874118322b6428682bd14a21344297842f0896033c1d08c21225216a43bb431b828a30bc01a84570a6e2b645288075057b14340b491a085170d9c14542b38702181a158c6ed019e2b62129c1851fe507a60f482b3057a3c220f4ce250562386a0a2c0b500e9036e7788e2305823c0a05ac0350a261a3c02d842b016a1d043338ad115a605144b980db20562a9c0778f390f1a1c148228acc81b7144c3338ad30e822b444b984390a4e28241a0807f03d21dcc56582af030e036a0f4ca0912e60814553915701de0d5c79d41458d1e016c21580b5006a1d0456884bf0a26199c56985271aee45b40a9907b154e282456a8499030a36847dc85d706ae0abc07a81e9083e1954886411f88920aba05ac68f00b610ac01a85130a4e1d04333811f1aee40ac3b982af028a0b741298a4b14920ee421c80b484a71a3c02d842b006a047c6bb902b0ee6051429382af0a26199c3a0834104a60c6c03f8453183a05a43074453806a149c157838d8872049a18dc2dd18262fb460a80f111621bac36b901a84a71a3c02d842b068200d408f8d7720561dcc0a28527055e144c33387410cf2147c0498ef5098a11f42178253116e22d4609907501e2033c0f88dba84a70b7403f812717de)) (q (ReplayFast.packedGroup 6 0x78e43e8185039a0ee4261819f0a320e6431b833b06de0f2c7ef81e30dfe057c0bd86dd1232117420b891483c70cec31b81850772130c28c83cb0dfe34ec36e417b8a4e081a05cc5230a2619e481581d280f700d40f7807b124634f442d81cb0ce602e448883b910b6042c3f8851907320e4c00b802501b20fcc21a80cf0a1e05ec20b815f20221bbc8188d790e9e10642ed85d908be118469280e701d60e8c1d2417b8a1e0fcc28c89151eaa117479a8ec281730e641cd817a80f701ec05c891882f7133422883e481731d044888523073a19e423285130a06042c0f78017004a007c42d81d30172033c8158837014a233c081807f01e235aa03dc035123e07bc21d84bb011e01ec79789110a521ea481888cf01e2426203dc08f03de10ec1cc839b106e2fdc03d87a900e201fc81889110b660fac24c83f30cf21a5446785d701e2106a047c50910b501ee41b81ef087600d448f8bf70f521eb47eb819b11c2193c08581ef004a007c03d887d02060e043b28199234500d604780351232094c0f1817b006a07bc21d88bb0bae20dc89c87a9206240bc07888ce88b3072c2848d61019a424a129c1ef03c6116421d8035011e05ec12986730a320e641f98507106e2fdc3d59095122a21540e5885a88b300d4047891884a721344a8843b10e6072c6b087ab1b6a40441cc815f02d2094c4a241e382f6023c01a8399123220dc403885b21ca18ac84a81e3122110263d4805483c724540b48f5508ed06b62b08ecd1d8e0a646ef417b806a023c0bd8ab710b607bc48c88070876005c012801f01b2033c2d885af113e24440538459010235d20cecbeb1e7d05ee04781ef006a067448c8399212a245422e885b039606b4818918902f63c4a0d6c919086e427c48a419da1c62442047c03503de023c0ce8c0d100d06760ce861710f9067628f90b111c214641cc81e1039a03bc8cb8705212a144c42d81d3122a19c422e850d07e613b2047c03503de023c43e858d122a20dc42d81690052005c0bf8025039e201c06c8435019e06ec6e08dbf0a562442047c03503de052c2178837011e115c403408f8732425448a850b030a0fcc0e6808f03c605ee33886730bae2264491408f830a122201ac035011e133c0ce817b20ba20b20bdc19d011e147c0bd857703de0e6400b8029004a007c8589095181a102447484e1100106760f7803502f615dc047819d0a3e07345d181ad0ce2144c0e941ad981a0af41f981cd0a321bf438088550c723ed430c8f390a1e06b44c0419d862a133c28f81cd0a320e640ce90950c86210c42683cb0ce6445c37e41ad8732105c288815f22da368c3fc408f82f615dc0d6803503de211c047866d12a1023e310867307e6073428c850b10aa1bf45d18e4111da204c3238b9b21c6417c2c989290c22023a0bdc1ad006a07bc33380870c2e2544339817b03fa21a440981cb0a320fcc28790af0dde1d3c22e862082f7021c30b89510ce6063c28c886903960fcc287817b1f6224fc0af845d0e9e1bbc0ee805a8cf7042c28c83f30a1e42bc06780d90dde346c3a74667908e073c15e858d10361fd441d8843039642bc1d086f50efa3b0a111c1fd0445185e0ff8f9e8aef06b401a81ef1112207c1cc82bd181a22043fd88510a1e033c0e581db0dea1df476183a1212a22120d6c1ad0c2e15dc26b846507361a8c33388948aef06b430b835d039a1a8c87285770cda18a22bbcf83030206242bb88f48cdb0e6c23284d70ccf2cdc32ac6432265185e01a81ad103e07bc1cc90e5212a1a8c421884d0962190c33c84df105506b635181ad0c5221cc87281cb0fc21eac243cdb508ff451c02d41ad806a07bc1cc80871036425487287731176072c421882d0bae20ac3f087a90f561ed48188db51fce42bc39b8f130fea208c0fa883a810f063c2bb403583de021c32a8525006a060424381870c2e06b447685bb08fe134c49f87931251132e1d08472835b021c0f78655006a061c30b81810d4606b40d98db50f5643943f041ad8a4a18a432190eb09921dcc4744035835a18640d681ef010e195431081cb03de021c32a90e51ac2132c01a41ad83de021c32a84b70cce0c542dd84d30c2e072c3dc81b302d214341ff86110de636d4239833d1fae1eac14981ad0b62228c45083d10fc1185e43486a30c2e21ca333c1ef010e195433388690d4621cc32188bb21ca175c3f087a92062189c3c88f1310b9199e0e587b907fe1844199833d0e8e226a32ac58d099e16ec0e782bd0b7a18ec328c92701be238a31dc651030e0ccc31d465191d206ec400463b83960ffc4c090af1f822e4a2dec0170052009400f840910a61fe442e8187066612dc5c9807f07421bac7ac9154857b11447b54087857a021c2de851f0a26074c33c862921ba21ca2dec5bd0c42437443445bd9e9a3d8c3d485bd0c3243946b045bd839a0d742de405588660152043c1ef057a0e6444a8679212a148c442885103a606cc2898db511121eac04342bd833e1a8c15e803b11110af60cf803b0d4621a415e86208c7314641cc909507e62154493462b88aa3daa314c399212a2512310c399212a24fa30cc399002e00a4012801f212a214a30bc0170052009400f84090c1f0e047dd4607810636a22cac33307fd16361cc862b21e111fe264864721d5094e264862b08fd07be43089130c0e) (ReplayFast.packedGroup 6 0xd401488dc810f07140f34029806a232c00f854d048a009400b810906c607bc2a8802901ea0bfc1c18e1f1c2e0c64710401781b601ec0f78181012602944098017108e021c4a88869008e234a00bc0db0302029403d819f041621a40cf8813002e00a4012862108d605a40bf80d9204d0296049818100f600d400b8029099e16ec12181ff0b1a05fc132882f099e16ec01a81ef002e009400f82bd01b216f448080a50206232c0b480f11b7109962c68801101a1fd43fc8333030e0af47f9880884873e7c03d40a5819e215a049c18100f6078c1cc8017004a007c15e80d9100e244442d80cf012607fc41b858d014a01fc7aa8d728127201c067839901263d546e741e381b600d4483418181b601ec01a81cf120d036e03d80db030200d40f7890f03c618ac47d41e388661ebc2eb88ba830307bc03d80db006a18ac47d81590bbe232a0bdc09d1ea1056625c8f132062102206dc07b01b600d40f78159117623e446585d710ae0b748314159806a243c35188f881b700d440140b582be45d2053c1691f6d023e22b8ef480f700d44854073845e0b5476e4035806a01cc03d86a5016a029c0478741039623b4423833506b23cbc87188a310260b9405ec3910ea636d4857408f817a036c0478741127d036e1a083ff030e1d0447640bd89aa133426386a5016a23b48b08847082624fa053c0a70d4a02d43a080bd0c9e148c42380db098e24fc86e87731111036e261834103960e64875859f030222241ff835d223a24fc0af857a817b1d043508950816b1d0443440a788ca0e6c26a8b370d421a943a08950814707f40c7900c806b01cc03d803503de029c4a6886f0396028c4a080b5102e10ec05cc0cf21ad02d61cc90e303ea212c45290dd067a22441ff818703c623c2053c74100e5028e263808f8aa2154c2a68549014d01ce03d803503de023c0518073017a21bc05a851f0a2619e405c81d30eca206c2e185bc817b02f443780b58d4221ca039c073017a115c29b8ef521de02d406d86a11099036e3508793128902f628f8d770bc102d628790ef1096132c4a0407380e610c41dc851f0a2619e405c81d30ee6170c31d87f5017a20aa039c0db00e602d428781cb073242bc5f286f50efa1a8476188951ad2105c262815f02b23ea44264159868201fc1324073802e009406c81cb077214641cc8393003e1fcc40b895507e610c428780cf215e2f9433986ef112219ec818874f1af207fc20c845f08c2349c69285db0bb2029442580e70ac601cc68640db8b9a072c02d83f30862143c8a380d30de102d635088188147023c03d803503de24bc05186a11261028e42e80a31012072c1f984350a1e42bc0678be50dea22043be840f0b9a40ac41d885d0ee609a432840a388ae14dc77a883b124e43746bb8880812f0d6c87c408f80f600d40f7854f004a153400f808f012e028c35286a1125225443b988690522234c12283b90d4a02d44098439017902d60e586a50d42254417580db0f0a36d48a380b481b710c41f983b91e260e9420c40a38a9e00942a6801f129a24bc0f184b9086e21bc46b8291048a072c28485290f521eac8188db503b6033c84c8f13102e0b1416482bf05d63b7204bc07b006a07bc05181ef00f61a94494888907720fcc218809701ea234a053c6310a81025e44481ef07d21062047c08f00f600d40f7809701472534448892f039a10dc1f985071f5e235a04bc08f006a15242a685b700f61a9449488a30b2e0cfc2a780250a9a007c14888d30482042406d408f806a15242a685b700f607bc2a78025003e023c35286a11252228c4a887730b2e0a44469824111da08bc77182850169023e4a688a5125e078c25c843711e2235c46483310a0e0b6c374852880f700d40f78399002e15342a4801f123e01ec44f8159100e025c0518911014e16dc2cb8081203236bc3ba87030d821eb40bd8919011e1e920bdc3991eaa024c20b81ff02be20dc1a181aa8147025c0ac807b006a201c44f891f03de00942a6801f014624640f188e10486233c081833901e208bc70a40a38732005c1cd801f099a11444f180a307cd025e43e81cd02b2201c01a891f03de025c48c84bb22dd025e03d889f02b2201c0f7885b012e02043a0891082b301ec44f8035123e005c2a68549003e056448c82c3106e0d0c3a089110b6e02a42cb860682b300d486f803500f607bc48f815910fa05ec48883b9097619e402a87a91ec640c41e5853322ca23820bdc159113e247c4328455106e05ec1a184331d4d056644f891f0a9a007c0ac891110ca115441b83430ee6238412188cf08663bba0acc5490a9a0f242db889f123e165c00f877311c2090c84688ce80f700d448f81ef073201ec4038159106e0b0c48c84bb03ea244421b90df0a0e3c9433c839903ea24441dc82eb206214cc84c85d70ed6153c012854d003e233c1488245074b0b2415f82c51db9094e07a83cc82b301ec403839903ea244401a81ef02b2094c1d288ce87cb115c1008d9a874b23841b6891f0676061c31b83b910b60fcc2188d77123235843d4900520620c8c29982c90831094e6bb891903c71dcc86f415980f6201c01a81ef10fa0e640fa89110772247c261851903c623840ac891921be10dc327867909be233a0acc1850986115c77a885b122a11740b488cf21fe0dcc37f865902b1))))) (q (q (q (ReplayFast.packedGroup 6 0xcc12a821f0e1e1b1c0008d47044201046ac8b951a5100b60198463054a355c69f84bf1aa2354c2b583d1044a1c3c3638041024a34a2002cd0f006609540008d47042e1194234821f0e1e1b1c01680411a5201a405b802b009634bc25f81a70009010602c8111011100b66878463079200b4697804b07660102016cd0f0066095410f870f0d8e069c01680419aa20f4425f8d52800f352412a80011a8e118c68f80390546087c383870f0fa61b1c02080491a1e001c1e480770fb2354203bc3d11aa6101c2fc8d56800f044c8ca808d011234a40d380071a5e0c3c1818d5b1a961c8c18a86848093352468f82a304e202b2020cd1f0072352412a82a3043e1c343a28d55008235546a48255043a118c234849d093e124c0cf80491a1e0a0c0d38d2f061e05fc6ad866b00a619846a883eb00cb0f4c5e34049833e347c0008d47042e13ec27b846508c611a4033806500ee3544024802b018e04ac32d898107c2045c6a940779a3e0954151846300ee0f3c6a981431302033c56a4065808a34bc0cf803904aa0a8c10f870f0d9600046a38169052a34a40958065009235442378d5b060a022c6ac83a10441022e24f84a103be0cac0f890f680cb00e412a82a3043e1c3c36582951a5200046a38067042e1194234802b0cb602bc1e480d50442045c6ac8d5307c217bc021cd51080e355a020c663071e0d2a01ec25d21863552016c463009e0ecc1ef83c9000b354c08c808c800300041248463005a1c3c36380050ad615942b4855f1aa2355c6ad8d551a7e0f8c68f8d0f007201740458089010a0f240d383511a5d001600283191a96119c18a82f4800b001468f802d007a3544020870f0d8e1c1c3e9871300020924116821d022a010c687805d214608cc2c28d590252019469441299a1e3544094847505a609ec0978137173d04be6878d51093a124c6a983e707a204644ce4129821604a404483d11aa5010e0978d4902e208d4119853f000e018417b8d291a96086c0214171857234a41a1813783e234e2097c13704f20bb208acd550b022ff485180611a1e34a4021812320f9019615c8474800b01941068249000200b438787070e261f4c38686e1007a35440208d3900e20e5415d8d0b08ce116c23480451a5e001418282ff1ab60c54237810d019e10140b98171034606a4003823917fa16242c384911eb20f6c15a4005845a127c250832d1a9600140aa86b700c21744694410d88c611bc20289810286354a022c46308d201140da4065805a1c3417380011a1e0174045824b1a5e0c3c1818d5b1a961834371403d8e1e1b1c01e8d1f022a118c032810d1a1e0f84097410d80720004124846308d20174045824b010a34bc0cf817e8117043404541158002092402480531a1e34bc02e81a704960e94045c1131a5234e421d8d4880cb00f468f80390492354c032804900a6343c697805d022a092a032cd531a3e1c443d0870f0d8e118c0328d550b02166c1e483ae80cb118c1f183b31a1e0f2402e840e807b1c443d0870f0d8e0924231804f007a35541f183b31a1e0f24019805d0116079c0cf827f1a5d00f6231804f0b02166c2cc83c90cc2391c6ad402d807a00b2000c001007b15942b48d570d0e356a000c0010e2a1c24016d1a5005a00cc01e8d0f1a5e104469c40019a9e0c74124846300ca1f4c383800117fa08e46aa8539234a01040198d5107c6343a000c24908c6000402e91a5234e343c2b58d5507c63542032c0651a9e0b1c6ac831d049214fc2c08d55065e352c17b800704660adc23ac5f51a910cbe24f84a1045a0cbc23382f588d20bfa032cd4f063a127c250822d065e09242338469046a08e4003806505fe352a032cd4f063a127c250822d065e13e417a837506b61a5c64140438086119423480b700c910462318469036b06d40bf42998e221e8435e427f88c611a48a9424b849600cc0d38d672349040608082a3054e0a6476441018202378414b8dec82030a6c1528dd8804b104413f401f803e0094080443b83e204c44e5843b08960822230c4b3200d117e26a80a11f3910ee0f88131082d106e3508cf0882f00d4104441387061dac1c4440f822a02220f1c26d03c5102687a89a687ef0eb4795866487d30fdc46b83e911a61a9446743f7919e005c8c888db07d21a8c46943e987d210ac00b43e9802e13cc46d88d70d42233a1e6cac911590e9601790be835f130c0d74077808201da1c9c4b720cd0df632789fa8687048c8824339896e11d2188c3f70bc90ad62b382b4858b1f2c00b42bfa1c2005a15ec5191af10996293907084870dac1be41f79b3a42ba0f7c54b04890676284819c83cf069c04541e380ce42a20e1c2a5054e370a0c0c5471f59040e05f81f703a20a3206dc8e711d21a8c3528c9b1932187445d86430bae17ac3c88c8f08661ebc64340d9894e002203dc0f506ce079a01ac5130a6a195c2688204805312646d040178052078400b803511f201ec483851f0d4217844874029806a23e406c803500f6241c00b802901b6215c4178525073a119428985c30cf21d94480850311ba14340b481c31f8622c206dc6a1121d0366014807b006a241c26881ff173200d448780170d4223e2052c637030e3ffa049cfc9062211ea03dc017006a1a9447c4029806a21ea00bc017006a21ec014803511f100a603d81e31eba) (q (ReplayFast.packedGroup 6 0x337454084f319a61dcc3a08d7718fa332c4c0827381e2029628c84c31fea10e41dc86e52062410405242719a5a313c5408ca70e8235dc665898100fe01d416c823a84df451c6ce8f3084db060402d426b830e0ccc1b282d084c710fc8379039215d08ee0c0843f08a505861a08ff506b20582005c513001644ca037c1fd112e125c5ee809b032619bc04c8175032a08ec015832501fa01ba12fc1cb03b5097683981d4806300c4296425b8d422a7212ac6a11a09036e06d8c9684a31d8c3ba424f995e056465b424b80b6037406182851b8d09260e281cb16c909061438f4b00bd02de0e6867306ee02da11cc1d52072048211bc5c9113100be01790f8846b149456790b11811062e272867701f2062c1df8ffe846736741da422b80b6030c09cc285027108960e5914084431a84632421d843a0c4a10fc333215908361b6880e81b7036c63e41f38d462e220f3c1f30d46079a0f9ccdd0d3e337a0f7c18506ce3cfa0f3ccdf0d4a341a0f1c0cd03a9077e0ff84ef2005070e1938329078d024e7bf8092838317a41e241bd80ca016a0dacf69117106a60d486a50d4631aa0d4cc690d42319a0d3c6a30d4a254a032c0651e0a156414e8ed4834723147fd40398ab6197401c4111873a04420c0c1cb228d05ce3a38aa482e3142c23041118736044400b41558dfa050e28c9116826f189c7ca413389fa42440994111889e109a010c0210221044e14281368223044476540d78226035a09cc0031d0d04de0018e7d1d0e197c3438e88826b04d40e18e5f0546375209ace5322be3722097c0ff08510236080808c81870a3405f80c303e504ae663828518d504a628a8480822f0ddc0b7408d811a045c1548a40822f376c14f8de681af045c7664021a1d23b1414d8ed48027008400980d6824b451c08ccf4300a9045e78e829f1df104561538ed48227044c76c82971e15044e14d8fe282233c5c77b410d9c8a390c1528e3c805300a47fb40e1830a12f40ce40d58e622e540fc40c783ee3d1205bc425084e175c07181c10d2502c60b49013172d02be30e8058815b16cc22f408d82023b3c77e829d1be5022e06786f70e7e184c8574089a29a0e42042c289228101de5ac8b5f06b22da2034cac9079a01a41b6837916c501a68bf8b5a80cf019c0348ec70542377a034c2a9053e37aa033ce031db20a74785405d95760cfc57c404180823d7c02e40658ab20a841548ec480c33c1c32e8f0280bb0cf41988a6c80b3134c321878880a343c43ed85b880973d24065404989821c0c7eb879d07b1011618e83191e1d010e51e814b147501060208a331ebe28f2020c041175a0cec5df404186663d7c5d9403f8d763f6425884b7153d00f61758208803f0e6c00b82bf003e17ac216403980c2160415c82368067340c0ff8b8680630edc102402f8e921d42016c4d71fc1001e1d781810759001600c81ee800300046a180051a4200046a18005061a356c01780071aa200b468f830b1a5e043469c402f800a00b468f8d39008a34bc0038d511aaa00046a18463093e124c1868d5b1a9a19ac237866101a2309a016c5750002350c002830d1ab635540038d510aba118c18583011a9a34bc6a5866108de00fc3068981235e04e41e78d52800f118c0008f771a8500166a680051aaa343c0008d43061634bc0d38493094206f4231849f061a356c3358661005e2a6a002cd0f0002350c1858d2f034e124c25081bd000a352412f8463000e347c016826b14720c346ad802f88de3ddc6a8402d9a8e017401780051a92044c12f81a7010a1b0c0028d4904be00046a183011c72352a003c0011a86343c0028d4904be127c25084931abe0c2c13583011a5e06f46a3832d1a9600c40d38e3900ba0c643618743148602141718344800b00046a1830d000a00046a184631ab6001c016824704ce09d46a38d4d1aaa156c3308f771aaa1604687805d0002350c6a883d30b3a1ef4389823906320c1c6a5402d8002350c0288d5b1a1e127424f84930e1608ac6a88d4d0ade355433583eb0cc2098c03240079a9a00146878d2f006200046a184630942124c0d381bd000e091c13382751a8e355402e85810ab619844d98d511ef60f248194007800a343c0d380011a86118c3858d5108de28e412782631a8e1e0c6aa40058002350c1858d2f1a9a00046a1827308c6127c24990211a421c2c2a285791aaa35446ad866b08de19845e78251218a351a000cd4d1a72001407080050002351c24f84a10926347c01c80071a1e096c0168d55234e1c3438787450d8e00cc69781bd034e0e946948d390876353c01e83051ab619ac330834b06920d8452f403d9a9e13e424f84a11a960cac18b869d14de29541b48a6480673554687849f09260c3c1818d5b0cd619840198d291a72352c24f84a10876353c195831718ea30f41ad8c808067118c2349195074a0f4c0cf8d5100a605fa016c0071a1e096c68f8039000a00046a384630b1609bc3558d2900b202c401683a5033e069c697801b048100b610686c30d8a1c2411284db0a76356c3018305061e352c0aa8d2e800f00140008d4700ce09b401e80051a3e118c0038d5507c617ec02140078002351c00281e31ab200e42af91a70afe0a62002cd39000e001409a80dc800b001c6a48255043a118c687802d000a3554141803307920f4c6db8d508067) (ReplayFast.packedGroup 6 0x4660e2826e81cb440c37e40b9839602b622080b880f3006c0c780210a1a016c03c84b1023203940208295039643ec86b8089088210bc139843d024a27bc05689f6852b008408c84b10036143463a89db20c21104294813f21ae1eac19884e91b6a1de44c781d51e52057c1d088b319650396258805b0036063c01081fd0186000c07281cb057e35c407482d7052a049449b40e9824a317a072cd711fa232e203cc05b0d1e252c4a4894d128e3274633836105ae330c0e58285052a280411280850dde1cac3a4834f05e20c6416582cd01c6039407880e90bae33fc3538a2d0fda33cc358807904750a5602d8285031e07f4061822b0be239e2139c9cf0662268a0cec13118cd05be0fe8bdc82630b5c02d411984f631d41b08c468083010416e82e317cd01064e082d7136d006e01081191092212c020864f003619e428982b11fda302a08cc4b70082006c010850d0232144c7f8803106ae05bc5b484cb16f504663b98041803601040058021003613cc54a8a5f1aee1d044b5838d15190106020801b0042046463a8d770e82273c0dd8c8a823305a425b818706663edc1ff8fd7188e1d541b0839105ba276c8c9807782d212dc0c383331f6e0ffc37383d51965006e010801b00ee2a7c51481c50232193c6d98da114be2a542eb807b01ea07d420e4119804201dc00d8a2914da3cc437e8db5038a11fa03bc01b004211ac01f8119008300847d5807702de2d7c2ca8b688037006c16980210262067454f8a7914da072c1ac81f521ae04fc067804105d625aa0fac43308822a546b8896a8263193c1c081990d2e14043d8813103f506760b4801b004211ac01f8297033a010419982eb18ea3dd44e7419d8042006c14b82d308d600fc286829f06ae067463a81cb08e604fc2028088833b05a4235803f030e3edc1ff8fd7188e1d5410f805a80370084286801b03ea2a7c51481c5033a193c52f8db3152a09cc1f98fae833b00840fa801b14522a7c235803f14da3f741b1819d04e721244258433087a2a541a38a8c83eb006c010846b007e07d408cc64f04e63ee41ab816f16d236cc0d98119170109ce66190dd171507d600d802103ea01dc0b78b5f06660a620fac2951939006e010846b007e143400d8a9f1096212453c81f51b421dc4302842f0a52043c3d541f5804229e40e58a9f08d600fc2f5829b1529006e010846b007e14340b4801b06ae0e0414b827300820ccc63a81cb08e60e7c75587a7191607d44e7427380420a5c14c8c75187a06cc6da875304e50a66010818705320ffc23c8db30bd62424485842f1ea5006e3b98169004211ac14f804106660e3c1c588ef11e2392483b801b061615142d5849a853f008414b846b007e0bec2f58299053b31d464981cb0537049402d42998042061c1ff8479086632e214bccc301be327214acbfb17150a0e3278fbf03f509fe2868b971f1e0e4a098c131041509ee1ad83591879086e32783812149086688d86f28043265c0104215843208540489087011900864578020821b086c535402188d6008432a801f0c4e05fc021401f873a007a021c2930b46169c7be868105f90086307862700b23f5445d8d410bae464400b846b05261d1c0bf85a70cfe275c2f68091118a0c041818021021a010c13d8a6902b2299a13dc27b0662072c0928a368087010c1988a6a821b05a4199833d021a2eac1428ba484f70ccc1988a3084370cc451d417f84360054013821502fe0c4a13ac331072109c6345805a84c72ccc5a98b6706b60e0c5ae8331045e358c0358eec84b7057c354425580b635041428e7884430fcc07a8f47091a192a0aac15500f502961388221153602945c38c6303de1bf46da81c5228e309a110c0a504e208845128a5b038a1a8454e86a5153213cc33c85130e822a4483d8a8901ea126413d4221814a09c41a082210d4a31845c281ef06ce3d8c13a422184e20294110825509e60d0412d86790e82002c3b585d704c609d63a88273a15a016a131cf63206207bc5bf8f1316f1096e1ad836716c909562798b5118b6144c3a0907b18ae12647dc8da106ae175c7fc87011f6a3c4a110c2210d4233045c490ff02c31bf4087cdb504d9029613880a5153632fc63181cb06b6043c01f8d030a12079c3b980db066605844c082dd07dd058665f81cb1ae233ec0928c26821f072c6318d770e82260467782dd00fe098a052c27104aa029452d810f0d4a2a62087c4f3152235dc3a08981071a2a22052c27104aa0294087877302c21a9465e416181b609c435281610ea636d40c08c2482c31a941b08341215a3092087c25509e61dcc6bb87411302043c65b8c7104e632ba087cd7713020b741a081cb06b602f2052c27104aa310c05286a518c102962798c5b0a321dcc6bb87411872260462b81870c6e01fc0b08ff5014a10e430586e7021e13646da825e84ab096c11082750d4a095213acd770e82260416e841b00fe143c067843f20de1b4c6da825f0d423302138ccdd04e22a045b881c50986313c65390ff1ec61ea413a8cdf04fe336c89c8055130235c4669427f8cf22dc427987410016334c665864f01ea09ee1dc84311e8d09d65408b7121fe1bf43a583730ce6203c03a427184e209d466d8a8119ba329c13d89810882116403a427b994e130c6b88cd300aa1eac6da8279830201d213ac271189e))) (q (q (ReplayFast.packedGroup 6 0x392c55b80910b5e169c1d6811904c60b7c3518c731912060406983a10dea3abc7008f1b0dae04ec17889cc84c71a8c5d8413f801a03e409b8e4b092a135c3518262826f006c00680f909ae189c55b8e4b026e41742d78259027e06d60a58513089617e42ff8d81002e08540da413f9c96024482e813f038a451c3778db51ec61eac7988c9f09c6323209fce4b012241745c68b7d16c22cd419882df087a04fa13fcf3103b336c413a40f9801a006c01d820701f2076413f86a31c96191c7d08a8b108a211c2358627026e0ac414980910372169c06983a1075a373c75a80bb000509fe14481d906d603e401d8207070e1a8c7518e4b0219076607c8289038a00ec15a86270e8e0a4c2d78a8f087a435c069809081f300ec07c828921ba05a401d82b503b2191c7d0827e851300ec14482b7007603e635180f8851300ec51582b9056a189c7c3828885732dac51580df16c10ade3518a26802705a415d400d8036004c006423f819e012a091c30718ee0d6c61f404581ba37ba009c4d7037e048c085902b0fd62adc82e8e4b22ee024432085af019a0e1411f82ed002601141b4836506be30c2022c0dd1be1004e08582ed070a45dc28682b705a20c1c15c8ee71be2011400982fe860f0d841ac8c4886030d941af8c7285a331dc64681cb0886435a15cc50d011204fc0e5844319690ade5ea8c9f198a0d6419882f48247143416884d720ba392c0488ab72056048c15b86a3139a0ae44d081cb0662084a168ce4b0122135c82e8ab721b6048c17689a513a2270c03184148247063c0fe87df1a420e1406181f9024604b420442cd839608947c690f885730ae44ec42c785ca0bc2045c2e505ba2e9a031c06305ba0b8c5f4406393720b5c4e1400d8036018c0e7800d1eba0b1c0a5844b002e10bc26785130e8214343138e4b00b645dc166808b14e6299c51a81cb06be0cc4042408b8a1a0e84045875905a2298c51782e7810208ea168c36504ea208445c42cd85ce29ba163c14b089625b44af896112ce0adc0e586730286392c3a9805b04ea2562006c063039e3d7400d800d058d077e16680df03be2752166c4b70a1a271c26589c4801b05a40a5842f0e82392c02d800d01a60b448bb837b047201f45d742c79eba05a43a082c7059a1bcc0f142cd82d20b3217ac1cb01110bc621f808120dd012e02581d485cf28fc4b6850d08d62a3c6ae843f01161d6439b8a6085a3271c5228998859b3f5c7c980a701963232163c9d103be27c2031c01b058e1a8c163806314ee19cc1af8a770396293c8a386ef0e9243e452e42c780c629ec55081cb0c4e0b1c3238791151e10f486b80d314a50b1e0e5850d14de0d6414bc74714a628fc163821381a6084a031c0630d46018c0ec81990513191c25b81690a1a11ac313905d0e8e0ac43c88497012204dc82d82930b4e09fc0e581b308e636d46b487ab0aaa14a421784231d560494675427f9d5632d20ecc05b096e143413f81cb01be11cc1cf83a1024a32340ec8c9484ff05a41688c7680c7018c07cc0f90c8e05a428686270e8e1e4404882cd0de63e4c06980cb19622f140e5835f067a084e16f808883b316bc26987cc81f3189c3a3809101f231cc5d8835f03660cf416f828881f3029c06f83651fae0b9c5db4063998a072c06f87b9193e18443238296801b12dc0b4851b0a1a11741e08187014e0ccc31f836503be09fc37286e70d821da41ca8567074e40143f18db5063e463410981d92046183403185890392071c349800d01f217641cb42e78eaa09d2168c187014e0ccc13f84790dce101482742cd81a60752165c36906be311214bc7910e8e0a5a163c333066228fa122c019048901b6036832c856b0ad455042bb838a14340ec86f31fae12dc3e1838b20a10ae6481890718110ade1b2835f13890ad65c690dd198901b6256859100d9078e0f1805a85532744798899485430e140ca4297998a2a8467a830917a909b67c280ca820f062408340a7896e029a0efc18706663fca03cc3b9086240c43e340218b66182200dc01b00f2064c327905b0042134487381df056235941018417046719e434a8513181617bc7f5402180f2193c010850d04da19e43b28297038a0a8405681c518ce08cc857426d80f2193c010850d0cf209b450089db03961d946d9899313820a7c4fb426d80f219e400d81930c9e008428680d51b421a5c2eb83570542072c14b8db300b60aa425880e9050a0b5c13686ef0e561d24166914f069d0aa66338cff050a0a9e16b91b2852f00845c5829700b50a866618b69188e07146d98cb9053f0fcc2198fae81ab064c327905b0702086c0fe81f901aa03fc00b806e853717ac51640798036008403c8d6503fe080c14d8b5f139e05742798c928537008403c801b1aca07fc2688657085e0a6c236850d16d213cc3a081cb019e42bc5c08b7b0dea0fcc1d083f88537006c6b2820303fe008422e89930a3a3cc40c484f30e8244cc37f89f713de18cc259903e853307147988d9d22810a56259914a80f3008403c805b052a0a5c0e28299096204940568c931ae2273a14cc02100f2016c14a8119052d09d616f8274852f2da40e584b1024a02b45c08d7113250a5603c802100b6006c2868c9d171607147988da30dfa3d8c0af8db50ea24504500867918ce0e0c39b869717a609ce24c84ab17b5) (ReplayFast.packedGroup 6 0xb400d8c47008200ee0e58a5f097a35c4074805a805b006c54f80c91716071463381ef0dfa36d4016801b01922e2c54f820701be319c0f78f630ea20d9c327803b07220cf45e98cc305d609546d040df80362a7c64e80c917163cc47b1875106c6037c10f8c2a81bf006c63340c98ee6006c6618c9d18ce0d8454f833300760e4408787528077006c0ce402da15e280200dc00d003600b4619803b181a133c4c080c9028a047c06f81c5215e057437a86d70296112c5e482c719cd037e01d80c9023e133c0a28c0d1302033c2878b3116f20b9417886d31b6a097c5b240c98076032406f80c9007630344c08b51008e10ac5bf40df981a26040e280c702ba10ac64740c9807630344c080c90caa2e22064c46d02ba326c2798c8e809b0d9c3e1402d80360324264905d009a00b4284909507321e2c0af86551b461a8c0d9404d805a35f402686a31125013684a8399009900b684480df040e05dc32a802d0f6e0e1c75140dfa12a0e64443804c8193003400d86271c960244064864720ba434c3c8817f095e092428791470dde36d47b187ab01be043429486a321f904365c28a991e9a32f206fc6272322005c02140c99c960244064865503e607148a386ef1ec63cc406d40c9970a325c5e6836304fd02f61b1834c80af10c40b3402d805a043200dc00d0036015c619902b1302033c2898fe90296189c725917701ba186c0558d6f0bfe0a4a02bc01b001a02f435180c900ae422465e9089156e16c42d78bcd19da30948bb82e680af1884105805701be4604475804c81bf189c3108cbd127a036c0cc82b118c20a4c2d181b90455015e064836501be1e2c02b815f066605dc02d9177019a09741c840df86ca32f454c81cb0666392c61291770a1e0212064c6211302204402640bd8036003405e9089019235f484a8399032903266be8137198902f64c080bd1a0a330428780cf04be36d43d587a51a2233c205ec997130202f428480cf0192097c6da87ab0f4a44e45448843108202ba064c90101bd02f67dd838101b60d5c65e80c91532072c19980bc81930b74630405381e2407200dc1cf0036003409d80530d46015e8449095073221140264053801a006c351813b0f164254029815f0c4a14543479181060205dc01683851b02016c88a870b051e0e443a987551b6a3f5c0ea81ab019201c40d680670bfa015c774413b8d4632f41af8673036a318205cc0d304ba42b200dc1cf001a02e4314813b02aa118c26486250f164254029801b032b1e2c0af86250992142482e819503963f143798fd703660d6414b8213897a3eda0d9c6250a2a132447988b8832b189428a84c9121a22e20aac629128633040aa8c09153905560aa8c9b0c8e1424313879100b633c40c0843d231505560e5850906b20ccc725805b04262f4209dcd05198a422409bc50f0f16057c7e28db50ea61bcc7eb86ef200a4254029862509922a8482e8c9f1f6e0d641998485072206ac12685ad17a9048e21e87c4817300346be80b881bf464445d85d711fe02bc12740b9a3223eec1c080db1176175c1ab8679132e189c725805900b602e412781cb030236d406f875314b61cdc51c40df81a6143c19984bd0112049416b8c5a817333b4630893d057e226484285d70bce178c67c8f691e261d1c3c68bcd1fce1cda016c333067a2ec200dc22303fa00b400d4077998a31a41428c2c803714941c2812300d6065473688f311b208bc453400d80ee02e400680df058600d4217844b026e006c09d80cf02aa11240ae8c5e82ab003403b80b901be0b0c01a844b003604dc09d81b316a904ee4c989c113b627dc3398154803702e406f801b001a0b0c50280cf027506ce0238b80827702e403b801b001a037c1618035085e2e3c50282af18d5037e0068077036604ec06f8a5f14f219cc0dac05b01f303e440741838a1a09b206fc0770026037a03bc0b904c609dc815800d036a02e4286874100ee25ac53c8a5f0ce60b3402d4077801a01dc144828b001a32cc496892b03050a2e0b4823e851312dc006850d13de132c4ed4277817240ac0d9c00d003602e455184b70e8206ca131cd77017106ce006801b0a1a331c55184cb19ed037e131800d111e222c5148b6901be060e3dd835f0ce6072c0d986ef0e920d542df87b906a618343798f930fc6143425b84730ace146c30a828b0f9e18f43e986930e46160c0c189fe84c7003400d8cc7154643745c74259896610c422641bf86ca0d7c63a41b586d20d7c623413f81361f7a08cc5191c9902e605c86a3023104ee1b4836b16a904de0e281cb16d1046605c800d0036330c1af8673039606a461590f901f31d3437b81808173006c0068d09198e072c07c801b001a331c0e580b91a1212c408c819318d630bc09582d70302034c37a90d70e4e10f41568cf7080605ec0af87b28233006c0068d09198e12c4286846b154606cc2398db50ea630bc635835b215a0cf45eb809f074233da07cc0ad140902e6006801b01f2281468480b9198d03e600d800d1942331c07c8b8f02c23cc207cc00d0036328466380df1546254c0fe80f902be2f745eb8c6b070a09da07cc00d0036328466380df154607f41ac895312aa14347e28db50ea630bc13a8bd701320a82006c0f9001a135c0df8627156e392c0da400d81f2434c09b800d003611ac1c38259027e)) (q (ReplayFast.packedGroup 6 0x40ac899864d09a219e4289851f03a6195c1c186990bc617bc031c5f30bee1a3486c827d0429013603d804d0396009400d80630149013603d804d004a006c052850d001a12d43a081df09e61d0433c851312ba25944b3805b074210c48c182d7050a3d0405987810c221ca434685cd055901ee02680250036029433c8961131605a43b289c5014e1b9c6da906903a9014e1718084809b009400d80a500a6072c026806389e6005c33c85130ee61dac01a85e70bc617bc34686110f72207486c404d839613cc3a0802500360294286800d00b60b8c06682250de61bd47c986d7009a021419a83410cbe05c4533404d86b20d6c61a8c37009a2952029c05309e6005c3278773006a21e4158823280a713cc3a08679001a016c17180cd00a6018c1c883571f721a6424c86570bee0112031c33522f1014e02d80250036029428687510ea640c46da81e3228205a42748a5714e629d40788f56808f014c012801b014a018c03d8741008d01ee00689dd138601ec4b6404780c6016c012801b014a003408081690682078c3798db51fae1d4c0d58047072201fc1ad8c5882030334286800d096a298453d835b03960b3412f8285010a19d437786f30dea0cfc19a80938cbe1d247c987271f160d3c23882ab055a05b40b282f70ac61cca029c4d10cae10bc81589950e82112c029407b86b60d04850405781e2406a023c04714f500c603d80f500621c02029cb8300ae2df2012d089098a14440068fe902a60f947fb912b0a5e10bc029812f068218c404991591f9236045ff828f0baa15b431684bf00b60404046850123060bb401284a912cd00960af81d50dea1b5c0cc84c508c6147c11c811d00e2038c01281c303f504be26285110a5e3fdc7f48631012636045ff828f0baa12fc0de4053898a1444297842f2256054c1f2800d025e0cd41a08a6900a6257a028d0470c620142097c4c51fee14442978fe9001a18c47e48bff0ada12fc02d80d31bfe19746fc412b8a0e2f7a093c1fd027d00861758020821f14341c94109888e0c4207bc6a50019006e329801a81d3179c2f185eb002e1552070c5eb025e13f43e440df8c8a1082064c2cb0a85003e10b800e80af049c5ab4047a05a32d2019ca7b06ba28aa018cfb5007500b6350800c803b00c45be400d801a006c00e8047014a13447fb8047001a006c00e802d193202942938033040611b44c04047803a00b400d8ef5085e1d048958057211218c48ac90f102be05f4774805b03c609a417180cd1b6a1d4c064804707220ccc2548a94819312a46494057803a3bd422b8741005a006c4e789ef13b6143c844915912d6057c260815b1f89013603f84390241011e1ac81bf198d00b600e852700360034289802d014a318c3a084d10a5e3fdc8b68cef085e112c019898119f62f0c16e80f6805b00b40239089003a006c8ac815f00ae2e3c2878aa3009a31aa02bc63121e245640be851304d200c4774402d8036011c00e877318d6422455184c522b2057c00e851300361d046bb852f19ee281421782dd0059011e00e908902a6422400e8d771eca007489587410036011c4fb89c113de143c2ef8f130f0a36d47e289da808f007426285130a5e10bc89587410036011c62f8053819e18c4254404780360b740238a9519d200b603f903a803b006c016801b001a142400e8057197e26040e580cf088242bc0f386f51b6a1b5c3d587a519de318c16e8053023a33ec071829a803b142400e801b001a015c6318cbf039603245c381fd031e19bc06f8d7119f610cc613828d050a0b5c73c81390bfa3a0a06fc00d0036079a064c6a3053e341c6b88cfa8183193c82d804080af422400e403b87e6015a016c01d001a4224681401d80360074853803b0d46006c0168b8b198605847a6403b805a0074006801b014a34245c78cc7030a0d7407081e502be2e7421e8cf6805b007400d802d214d00be0e5802f215900b6006801b014a007428a86311b02016c0168509097a1a8c86f81a7198e06a4147812b06b60b5c0608333067a32845eb8199056200ec1058a05019a092a01dc2eb0075030616b835b0396034c044403b839614546c08ef91cf207c409280f91a0219c40e090470aa900b600d801d00b63424661835f0ce603e40d4401d801a006c052801d0076007c0168849008100b6006801b014a00ec00e801f0c9e00b428486790d2e0d5c020888d0f86057c06f40418c9e368433c90470c3e0bf47d9403b8ee60076016800d003602940608207003e007433c9047070641dc0748848803b00ec060801f040e006c00680a5008219e482383831ae241dc49b801d0046223407a81091c25030600d800d014a00b4060820b01d2212442580c881d3003400d80a504d21abc02d868b01d204362f885fd058903a6484881508821162064c2690be21abc13840c180360034052803b005a010415f80c901822124074800d003602944248a790cf209a43b886af00b6410c14281f51df503066b8800d0036029425e829d097a0afc2848333030e0e443aa87591fae3f1c10981b10a52057c038842f01be0304074c5f104d1037e00a82690c622e7477481288183145415f852308c60c8427f85710ee205340a881ed01810326098803a80830d5c1b088f111de41d201dc02d0082006c623803b04f630f44e08a5f0396142419983ee8083) (ReplayFast.packedGroup 6 0x36cc3b585d7222a002c88481c5001a00c419f8ba7176e2f2c07a82cf050a0242018c1c507221d4c6da91470121007600280130016082400e8f4f13da002c4df864f038a36cc01889f4803b002c32781c5001a268419f89bf003a0d9c10880f51b6627d2030c00b18d20194005805300de341400684b5008e280c009804d00c20bac88981c50326001403b865f1f16057c1398389228a0c1478f407787123c42037d089002501860058bd5001a0cfc00581c518d2444c16d8391090e1d4a029c04d008e00140058b8d1322014c33c800b000a222444382eb00821dac2f385e30562027c86c80e9037244040444053801600145a9800d16660cfc16d8b6716a619e444488870ed6179c2f190d9168a0df41428ef70bea0182026c04700a601dc0099089000a002c888806f010e0e0c02688ed11d60e0c175913320ee443c3b891010c5e022611485ab0af90136009809b0cf2001402682d30d2e1a648ce805b0c9a19241398d41003e06e418580d6810f002c0e2800d010e44540264087a26a444461d8bb105b6084407180f5047a3242037c00b00de273203bc0530016006c64f804d0352019616b8c2c80a700140058b8d001a00140058b5d066a19e45a9836107062d9c5a282851ec23bfa023c0530016019403b91090c9e07140058da1008e07dc043407780a6004c00581c518d244dc6628bd90a1a1bf402d8db504490196005810b00264224032806f809a022c02d4065838a002c6398c3b01b62fcc5ec850d1b3a0892029c00500162e34005800516ce2224443810b041200345a982dd00a619e43b582550bce178c2fa90d91b31014e5b38b5306b62d741c18daa808f03b40778c5c800b00343508004808b005c07f8110800b03dc002402f83a207ea015c35906c23112002c05b002601bc00281fd21e607f4015818f03fa002c0069135222a3a34005800d226a44540618003032e143c069802f187631141ac82f4805f002c0069135005e072c1ad8088805f240c6398bb7021a08bc73a400580de016c00980990ee6002c045800d01a600144df89cd13b2024c19a81cb005e1374044400581a6063c02380050089011e005800d066a31cc0e59089192e143c25a825f0de6197c7c98f8b227a057c023400581a6002c045908901ba014c12380771bca085c133810d00ca0a34002828e80a7002c61d8c4518c20d640e5850d00a501de05381cb06b601da053c20f1b9a002c482890318e632f40868361046214346fd90ad1bea014c2e780b90ea607c40e381c902da1c946dd860305821c1c8b840998026063c04c838104360acc5ca82828133002c006913505da0116005808b01a60112049c9bf06c22732045c2d705c626fa03bc02f09ba014a037c05b001631a416b8951129e004c0068cc5019201dc0e5808b067e0cd45ea8c9f00de44dc50184b50a1a033416682250cea1bbc37980930de9022e00580c9198a00cc634402b97ba05d40938493013602640c7866f0a4a0afc175919d00563c8407e84f50a0214f40a440479166322200ec08b137e0b7416d89a08027003435080f700162a84005801d144e19e40e28a4f00262974327876b05ae0d9c6d98a770bae2a4c14291b2803b0034350800b003a03dc02d800b14d600348b0800b14ee29741ac8033a15a1d4c012cdb50301007607b87731541004e0058a4f14d6297451382d70099002e00686a1004a006c00e8513008e45b4052801300b6144c02383b7004a006c006801d22da029428681c503c241ec24c800b056202f405380330cbe034c0808088816b13f4042400b801a0074289804722da078400580b514f63bac080c2d714c102f63a085130cf20afc2798da10bce178c0428829107a00c441c40b5801629ba053c0a7004a006c006801d0a26011c8b680a50a1a12d40e28d5d0432451a053c02500360074289804722da004c0524047801a1a84023407b8286053a031c44b0069011e00e81e10a26147c023807b0cf2074c053864f0ed600740f080630069029e00e81e1006a10bc01289810e8213cc02d81c5014e09bc4e440a78a1a07148a380d307e61bbc37a8f630efa3cc420583a1138d01ee01280471302143400684b508ba00740e281e113ba1d0486e803513e225b422584d113f20ee40c183a102be01ec35480710dda034c02d407b8a3a07840068fbd0552041c4e84047808e01ec00e81e1006a144c28f867903a61dac32780638cf2144c82185e70bc6018a03dc047003a07140f08025001a1d0401a842f089642bc0ae86ef0de633f465d8ceb0e5a3d8c38184b521ba0e8414a8f3f152e057c24684d1028e1aa2023c01d038a07840128047006a10bc02d82e302f201343a0800b2266112c26884ab18de323c642823b016a0a52026c00d066a02f2023c01d03c200d4217805b02f2011c2258c94808f0b8c00e8025001a0a64775850d1981007601680470a26009400d84571aee402c3a0865704061264052804d0396007433c82bf1b4244cc2f385e30562021440e807b10fd021686c81b90d19007602681cb004a006c023900b040602946bb85131456007403dc16903050136012801b008e402c10180a508ae195c24c8d77001a013433c869706ae016c5108b4d02d20d0405c404d808e35dc5b54047808e19e4289851f009a40ac0e984d10cae01ec32781930562416c119407b809a)))) (q (q (q (ReplayFast.packedGroup 6 0xd045828ab506ba3d347b1875107220b5c57540418016026a018c00b1aee026a005c10b001600c40208b0f20562dd40ae806319ad0106018800b000a2cb40208b2520562acc1b5874122562c6458f8f3901de1e34382810109d50106002902b15660dac2688657085e2acc268810b0e82018c58c8b1f077203bc2d4862304b21e3c0c480710196096c57c40318016042c0188041162240ac5bb806f82ba018c66c40418062002c268902b008201ec037815d038a42bc3778f63180a44ac626406f8cae1d04217810b16da44ac5b783f3077203ac818806f083103ae06786ef0eee07548678ec280f713447fb875d024244ac5848f390f1a1c147208afc8083002c2688657085e3fdc8158031021601d4020850f00f605740e290af0dde3d8c602810b00c6313203dcb63029e19cc0e5818108ba018c377811916dd010657e8b0b0eba19cc1bb81cd00c62c24020807a81cf07140634031800a002c08587410d422c6c8158ab5160a018c7998b20801704740058ce5195619cc5428b0f039642bc37786f30dea1be47c986d70062333c0dd813f020d00c6587851b150a00c408384511de900c6067850f08ba043c2768119073e0ff466b8f3d0b961112005c11d00162a1c5088a710ce6072c3a08a7d087e2844067850f106220d408590af0dde1bcc37a90311f261df40188107225629fc7a082bd007603ac07381190bb2176c1d1915080631d0453e85131422143c419883708ba0e840b88119081a184432e8a7f0b9a1a3422580dd026638142b68e068017144c08e810b00ea037406881631dea45643188031085e057c0be90f1073e0f7c23e82d300160484254874122563322090c741160d002e00586d50241058e03a80d102160374083845d0a16058c0b4823f03aa1bbc3798fd71f260ce4087865f172e122c3a08ca319a219cc0e5874f02320ff4664844b1bed058e03a80d1021603742618741160e01fc21f83a1022a2c2422584a4827f3bd4217807501a64564318815f21e207541cf813e824301fc890411d823a00145818a1b165a0d7c3a08b19000a10fc03f886d10d6042c56c82e321f6048436986d50dae1de42d087030eae0e4419e8163164a4564318815f21e20e7c00541638982142c06583a102e2058c0b5840b07b20f741fa83bb077a2cf43af411d823a00140b3411d8682001402d82e301a21a843a0811d015210fc09086d51fae01240d5804d02be4564593417f82ce284204bc09715d104c609882f282f31a6c34885a882ef03c457041318cbe04c20bac333030e0d641d4411d800a04720b3c6a1143905560c38154805700ac1528ddc82cb19cc1aa416181a204520adc4b704d5055625b8169032207520a8c15f02d22cbc66f414f96e20014557414d93a600144bc4149931a00144b7414796da0014555414593be00144be413f80161bca09dc12f2156320a097c243025d04de5388377144504c60c281c50a1a05a47e18b96825f3f4c5ad412982d2414c5cb411196ea044454241278c6e1dfa08ec6a1163504460ff8110822b142c17c411189a21f7a083c0a5161504065748b2d0bbe2c7a076c0ed087a10cc66440fd99a21a7c66740f7a2c6314207ac867000a245a064c0c9000a029a076cccd08623352072c09901ca0432074c7711b41039646888cd0d4a235205ec0bd0171036e1d089de81af26ec00289748193279c4f4869f13c90306628800515cd02f62c78245051902e62e486948153287403f8b1a814f435400cc0190d4a1a8c596401996521a84595401180320044054409b930e1a844bd409983524332049ca870676320a048c50b00fe0be2045c971140e01fc560408999b60e84666406595c2019457e4087810e14c4582836515d9021e57e8b1106e22bba03bc08700ee2b7c1ac8adc810f2bf4570836d15dd011e023808706b60da4582408795be0d7c575407786b60d84576406f80de432c07680f513c101be4c68b6f01e22d3a032c28500e90186030897f01ea25d2030c0ed01de2b92029caab07422aba026c3a1163500ce0198afd06ee2c42023cae115fa0dd4588404192f603bc584403386d60d745824031861a3b42016c37f1881002e03f84c10e063f5c005402b8546045200ec22f1bc5006e0ae8cd2802b057466b40138026266c04189de802701fc03e8bba801b27a403e8bc080170ba420f400581ee001400a8185038a004c00586790c9e016c34b835701ca3cfa005c015038a0014006800b0d42016c66280e51e99005607b802b002a00140068341033e002c00d8b451112221c5a986a1171a01045b380a506b60072015c015001a002c352802d16a500760b480b8802b001400683410016006c35286a100b6004c3b9801d0351004e02d800d0d4a002c0168c45002630ec0e5802b228e1bbc37990051fae0052016c05b001a1a94005802d006200ac1ad8c72806300140068341001642b43a887530eaa40146da8fd7002a060463940158cf2001400684c30682067c00d8637030e22c47db831f014a057c1778515208e18c45ce81291b020e641d88015034500b602d800d0d421a9400283410016007606480331989004e005802d18d1001607b800d0d42011c026805300c2007401880130326193c82d8005003e0bac0608065220219e43b585e30bce0ac486c80e903720222032c521225d00c632786790016) (ReplayFast.packedGroup 6 0xbc146405d8186000a029c66f008a0252028cb1901462612025c35d03b23f2a021c4b1217500d632780431f0e416a013cd41046d008e53f80e112c5006e55490ff15c1005e7e181ae802b141c06885568027350406184ab0171003673c86af0176128c09a400ba0aa39fa003c0070026001403a40078026034c00384f3000a002c33c8741115e01446678cab19ba335c2598115039601c40208111001a0b0c002801513cd003600980051066005c542400b800e13cc00980050ca619e43a080510016041c81582c30036053a005c013000e19e43a08051004e034c28784f3000a002c0f081c500461344161865701ba10bc00681db0dde1bd47b1877d0062057406d8f40806332941e58c7a80171d04069850f09e60014005902b05862dbc5b190d1029244a42da822480171d042798a2314fe29f46bb83a112c6296489480f10015006e002801a804f194c0098005000e067c33c8741004601443b98d77020e009c4e980b713bd009e002828b194631e40e58187067602c200bc00709e6005c8da4013800e004c0f080271aca008a013c01303c2001c01a82030047147c289867903a613cc83d80310926126401180271b420fec836403581ba004c0f0803500b6001c279800d070601a4082806105f636f46a085f70bde3d6c70e402b80560e42014c05d06620cd4562400d800e19e4327837d001a1daa009c0130a2614d422b80131fee124c00386790a3e144c01485c7093214d406e800d80b6001c33c8513208617dc006868c8027001c00982010406214442780318cf2144c83d84991b4244cc2f385e305620212009c0070a2619e4009875b1176189c2f6868c8027016c003801312de0814559803501a242240a784b5085e213c42886790a2613cc3a08aad00a602cc308868d0bde03a2009c513000e07fc3b98031161e25ec5088aef0676061c0094031800e07fc02d87730cf213cc3a0807700a200c44ab8985130225dc4bf814512ea40941a0863708ba061c28c83b905ae0e447f38768806301f401882e31436283450a8a0b066a03c41c886d900fd00c603e82e301a200c40c3833307520e445718b130eae03c436b807e80632be457a8af315e240940484013942213cc7f48b09160e2e4c372903102ee00ea006c30d0119002e03c8776800f002c0a5845700620014003800d16ee01bc4f4400d80620014003800b039e27a4067902b150e143c7ae8627186605446568c8319be08fc0e58187096e1ecc668800d1f2d001e005814b1f3e012c09e851322da1d040098031000a3d746198387025e01d400380d31c0243440e291470dde3d8c7a2825714c9012e005803100261d040028f5d18662adc1c3812f0116037403a87d901a6380486883a1038a05140638c788027002c0188741039e40ac0028c3300ea004c4b18981029a02dc0a2401381a640ac0e78f5d0a1e001472580810026012c6658c7d00f62ef2025c1690096019a006c0710802003200dc01b1301022e002814f1302039c63e408194fa258c21f8a8109660e840558a3301021bb453f844b1aea36dc6d6407b898200141208c4e80cf00140a28c79019e0552018c00b099e00c40e78c0d0df5001e2b9800680c7020c03d40079eee001c03340318016052c2258031130e2c445908063143a40ac0458ab480c7002c0188b11130e30cc03140318016052c22580170a26133c01887f7133d00c6005814b0896005c28984cf006221644cf40318062002c0a5844b002e10bc28984cf013602a48158c330196217c4cf40cb80b603440658aaf06d603bc2d486d100fd032e28583a10966045489480b301021ddc308817902e502a604d814b089628546198e4b00b6285c50391830966020408a409b8296112c3a0842f14262c4c8158aab06d603bc2d486d100b601fe068917c8063002c3a08031028a13040a5844b12fe146c7ae8c331c9625dc4c089710c7e061c22e83a101060c6a018c00b0296112c3a08031160e2c24260807f1866016c0b08b0a8063002c018807f0982052c2258f5d1866392c02d917701a209ac57a811515e500c600587411eba30cc7258af1162a00c48bb815a811710d4077811f0115023e79587d90525022e58d8f390f1a1c1436d915b09062bec08d8ac680fb10fc21a8b1280f71304128915480c7067c5828b27023e2c6c054806315f6061c199817517260b943738ac70b421d1c308817080c72c9c026819f099e191c08d83f7158e02ac19e8da48063067c03e808a8017144c018800b22da018c04780a480c7144c00583b722da00c4002806319a22a1c0b480051aee2ddc0e2818280c735dc28983b722da001402d80d300f629c409b867301f22962005c031000a002c4f48063130244ac4f08ef5085e18c402d80d30951018e3a08145000a143c22e83a1019640ac0a48063038a27840a6809b00b5032e0028741028a258c0a6805b016f072c020409b8ce6034c04bc43102321ddc7a0407b82d200146bb804b028e045c6514041874205a40878f4903b900c6018804115662cb40058985161e144c8b68b0315b2286c0e686731e9a1bf43a58096808300c40058d77130900c60209089008200c40a9404180160104289916d0135010601880410a26016c22b907b092e05fc03d8afd16222c2c55481d7039a19cc28d8635030a1bf40a1885516120fc405b407b8d42)) (q (ReplayFast.packedGroup 6 0x29c29280010a0e284403a86271c962afc0018aef010e048c58384550f2216bc2698ae100ca0e14030849f094e002416a822f00d6050477340038002392c55f8627097a3e8c8c08b0705262c2c21e80830b26138c1d087d6800301d4284800300022d8c0e2800f029a03340ed8db50f5644e45389089015a329a007c00300022d8c0e28075001e422465384b1002e00040079089194e000c5b181c500ea001c65680d3228e435c377843d1ec6328c7a284d518da417468a400f800600045b181c500ea29c425e800f002f35c40928ca4801f0004538800316c6071403a8cad228e1bbc7b1802d1ff1000628480750396000400790890045003e0018007000208240e5850900ea003c291867901a603740ed8d1d1b6a1eac00b801d004a145413485c10d16371c08682851199009601f80a50fde258c09889e6803b000c32191331f4646040124017931a44e45114001839601d400e9089002e265c0008125097612c466e400180ea06043778f6301a6000c0e5801d2112005c6b880350a46001c0188cd30326193c86b837d189a03b414284d5013e05ec000806c806b053c5b784b10249005e00e90890396000c03a8007006a00e40f380d30962435c092842f087a005c07e80fb0786108c26a809d10c60a44866838907ce013c14283731bd500e60e5801d006a422403a862721a634440218181024a1bbc7b183cb0062237c470844f00f500d6844800300ea2ddc0a780d30d3e435c5ba843d1a22051a00ec1cb000601d400782bf1ae2007401382790dde3d8c01a84bd21fe04946264035950a141453f40278c4e190c01a9132803b288c00e8b6e801f001c03a8027001e02cc0c08a870dde3d8c87f8098801f009c001850900ea06043778db51ec61eac0078fa32302010c29482270072138c668403983ae02a2013c00300ea2ddc0458b4e801f0f2c09d800e803b12f4092400fa02e2992001c075000e000c844818f001e329c2588027029a033406e87ef015a1eac2748db50ef23ca40ea83a102be328c4598d11176a34541708773032e3104176801d18d9009e00780032112329c03a8007014601e46518cab1a2a0384048400f8006422428480750396003c011c023132e034c0ed8db50f56009c3f780ad00d1009e844850900ea034c0ed8db50f5600948bd8805100e12c486b8125085e27846d985eb021219243b885a50c01009628480430a521fbc21e89de804742242848075000e034c0ed8db50f56008c68880c9015a079a011c509008614a411387ef09c6461a00bccd90d3e335a007c003031e422403a80a303fa003c4cb80d5002601bc0898052801f000c05181cb211201d400781e701a6435c21e80fc801f063c0fe866f031a019c022800f119a0252001c075000e005c47b8023041605340668025002603743458003021a3752012c017004605340038a71097a32b468a8e4b01362ed463682411881008e00b8a71097a142403a8007004632ac68a877301c231b46528187067610cc02a83f301a611e43d58ca70ef244b41344023802e29c447b850900ea189c725809b176a31b419b818701a6048c0948ca3194e134c3c883ab1eda19042a040178a1201d400381cb004602c401380170416034c06e81db1b6a1eac5fb80b50026000c6e3868b1baa0a140724017804e008c2848075007203843b9801717ee00943d54017897a072c2848075000e060409280ed0de6335c63d8fd7002e22c40af8b9d19a500e601180b1004e12f40e5850900ea001c491892119ca034c0c081250dde1bd46da8cd9200a1c9c3d580ff03822fdc21e8cd12232042451684f109fa031486c90cd010a1a3414282b10b9a17b4641838501260ab41b68f0d024e0b540f480391c31009e0588023097a142403a80071c96060437a8db50e4e1eac5fb80ab041602d401382ed0d1502d622089e88157189c00380ab2322016407640ab9c96189c0e58075178202ac16a828501a6049421e82ad19b233442e68fcf09e238fa058c0b1016719cc34f807503021bbc3a48fe518a502c601184bd0396142403a808b030236d43d58bf7015644e406b40ab80ea0494313800707d2233407b8c4d0f2203fc0d081090382190427880b48047072c03a80ab150e19e43b28a6514b20a141b681810dde36d43a487ab069e0bbc05887ef024a008a058c833106e12bc25d9029150902ae03a80a98ce6060437787491fca296204dce4b176a189c8c08fa30526329c6518593087a098204bc67908260bea048cd231949023677085ff1dc501be029804300ea145c5878cab1236247466e8c81199e142414281cb08ba0db403786791ae2335c21b83b907e6034c1d0840b012e02cc3bb877b0cea1d2481887031f26407c1a781a508320f5c840848f02ae1774079855b02da062a037ccab19020db41c28ce503f218fc0b280ff0e96023466b405380ea2b846298c4f1896014c6b88d231899014e34f8c54801f063c4cb806f070a07e426b87df031a030c03a80790446014c0968285001e237c039889c811b1f9c1f6408b8ce60dd407c4081839a095c3b7816480db0c0c036406f9ef2231c187830300dd01fe4348005123101f663f800515ed01ee82f82930b4e037a03cc8f711f23022037c4d7031e08d432387d10f220cb42d88b4a80d312ec66e406789ae1fa433481b680c3040c73f402f817e) (ReplayFast.packedGroup 5 0x68a004c007000203040028ca900ea022c671400381da3d02000c001000a1a94006800f00062c0c5768627132e392c02c8a0f157a141c0918afe8007000400286a5001a00244cb9089164a12c4007807700b6001c5748003002e0b5c0148015012e0e0c6a08ef9007a002a00ac001000a00340048997001e1a948448b250962005c014805b15d20b5c00d8b1900a213542d980a1088200540788f99163d006e0008005001a00244cb800f0d4a422459284b1002e00a402d8ae905ae000c03b84e31d561ea43d5815f0e921c942d0816f069e05c487d82ef0c22087415540098002001400786a500122be450d84bd0666005e00080050d4a0034007807700b62ba416b83910eb23f1c3f78055130a35c458f400980020014006800f00ee016c3138e4b117601648c88d7d0a0e175c00480170036007419982d7000a0e443ac8fc704ca14a200eca1302b2285200dcaf102b22bca00bca0b15ba2b8c0918ab8801f003433c805b00021a9400287730c9e1dac00f8027156636cc2eb8b0315d2000c0e6835d054e2c7a006c05b00021a8c0028007003221c44398b050c4e392c563800d010e2bec13a833100961d543ac8ab51fae3f1c0078a1d211234446048b2716361e644c3400f897a061c14381b1130e01c40418b1b0f2216bc22a80d8801b00043518005000e00647258ac721a646047d18a1d164e2c6c026833d0106138c21e80490f59002625884bd142d000e56c828515d10006000800921122c2c258800312f6216442d807515c20b6400686790882005407180f1161236cc2f584a70c9a1924216919f09e20212006c0750002000c4bd8ae105b2002458880470d3e2c3c3f58e4b0c8e0bb406e838501a237c2004c0010006001c1058009001a2aa450884bd12f62bf40958ae0801b01d4032801301ba00dc6e340098002001c05380070006082c0008e4b12f601d455f82e100ca0bb4006400380022bf40019089161600246b88b09001e2aa40e6801715de0dbc0f5401795fa07346b88b090cf2193c57084330441003e00080091ae22c240018afd10b2216c03a818f014607f457080c3160e04e40ac85d701d10026000800321122c2c57e800700122aa40e68033014e434c6888aef160e062421e8f8280130004001885910b6001c60480a68007000457e8a11097a000c6b88b0900aa1ea47b1801b0002284425e80031ae22c2402a87ad1fae1ea481890050ee62b8403b8aef030e002458786370676066c1918071045a08bc55f82eb001e0a04583400f80760b240ac40098a0e00043138e4b00b22afc0918b06800700045088afd1622000c554803300ca0202001c001000e))) (q (q (ReplayFast.packedGroup 4 0xac7794009800a000c003800101ea01fc8c88d7d015e392c58e8b23162e2b0c1d08062800b000c0038001161a00640018007000200148448b2300122c045868b2b06be392c8698ac31a2201f41c38331162e023c79340098006001c0008ad70012260c06880dd16022c34595835f01820014142818f001a0e140178dea801b0014003800100062c3486980188013000c0038001161a03d403f800518120062002c0070002000c56b8b0101822c34595835f143200647258ac3000a01f402f90050ea209d2002c003000e000450c8b0d1c962b0c19e8ad71602030414291811f462c8c58b808f0742020c6d28f0100220a32001c001000e001403a80092112000c4f2800519b6143465482250dea1df439386d70dde1d247b180cd0396030414282d9076a00341568b7319c6063c3b9805d18fe0834273800f002a015c66a40158bd60a6c0f882fa801f3334044911e8007000400380c1000a01d400080071952060437a877d0dde1d247b180d30012422466d850d03960a140068ce31ae2335400180a304a62dca001ccd50112000a006c37502c900260038001000a2a0c65481cb00ea03d403f80c1050a00240c086ef0de63d8c3a48fd721fe2dcc3b98c7f06da0d3c177800b04d2336c859804111621844666805919c1002e34385d50ba6) (ReplayFast.packedGroup 3 0x3043b9807d00062b0c117819715ae2c041428009132e2ca46b881fd01462c740098b1700e610c42cb808c80130014001800700022c0456b8b0d00fe28640048ab106ba009c59483410b8a0b5c57340098006001c0008a19000a2c0456b8b0d0ee601f4060818706660a14004800d0016260c06e820b01a2004c6e3400b800e0004002877300fa000c0c38b0d06660024594863709862b5c06082d700ee03d403f83910ea2401418f82ef001609a4007845d1645003e6b88021163a400458b400d800e2ca456b8b0101820a1458682d714321dcc03e833300ee03d45618197045e049c7728edf200a043405d84a30ea2)) (q (ReplayFast.packedGroup 2 0xa142eb85eb23662c72004c005000600040038009132e2ca45808ad7161a1dcc03e80c1066a0b5c142800b001a260c06e80d11bd202fc6a080bd1b7637f41648de4801b07f417580131ded002e003800100062c3456b800501820b5c3b9807d1586065c117800b1306037417680d11bc5002e0038001000a) (ReplayFast.packedGroup 0 0x100060014004800716022c34558835d039a2b5c060809705ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27618 : (runProg 6 (evenMask 217) (s27618,get4 s27618 0) p27618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  intro h16 h38 h64 h78 h87 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u90 Z1552 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1558 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1563 90) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4004,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z812,Z4895,Z812,Z812⟩,⟨(R u38 Z1950 38),(R (R Z5459 u86 86) u93 93),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R (R u120 Z2887 120) u128 128),Z7009,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z160,Z4220,Z160,Z160⟩,⟨(R Z1040 u92 92),(R Z5015 u96 96),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2206,(R Z5669 u96 96),Z2206,Z2206⟩,⟨(R u109 Z3145 109),(R Z7325 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4532 u93 93),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (R Z5143 u78 78) u93 93),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u109 Z2327 109),Z5851,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3464,(R Z7590 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z512,(R Z4762 u78 78),Z512,Z512⟩,⟨Z1617,Z5295,Z1617,Z1617⟩,⟨(R u49 Z2579 49),Z6758,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4058,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z905 u26 26),(R Z4926 u93 93),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z2032,(R Z5491 u86 86),Z2032,Z2032⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7129 u92 92),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z187,Z4280,Z187,Z187⟩,⟨Z1105,Z5050,Z1105,Z1105⟩,⟨(R u107 Z2234 107),Z5706,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3271 64),(R Z7349 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4586 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1384,(R Z5177 u78 78),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6064 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3522,Z7667,Z3522,Z3522⟩⟩,⟨⟨Z567,Z4794,Z567,Z567⟩,⟨(R u38 Z1742 38),(R Z5324 u86 86),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R Z2654 u56 56),Z6823,(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4098,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z985 u87 87),(R (R Z4952 u86 86) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u38 Z2064 38),(R (R (R Z5532 u87 87) u93 93) u96 96),(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨(R u107 Z3028 107),Z7196,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4358 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,(R Z5079 u78 78),Z1160,Z1160⟩,⟨(R u43 Z2251 43),(R Z5742 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3339,(R Z7393 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z396,Z4684,Z396,Z396⟩,⟨Z1432,(R Z5215 u86 86),Z1432,Z1432⟩,⟨(R u49 Z2502 49),(R Z6269 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3575⟩,⟨⟨(R Z617 u92 92),(R Z4823 u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1807,(R Z5381 u96 96),Z1807,Z1807⟩,⟨(R u113 Z2714 113),Z6911,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4164 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1007,(R Z4978 u87 87),Z1007,Z1007⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5572 u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3067,(R Z7304 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R Z4476 u96 96),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1213,(R (R (R Z5105 u78 78) u87 87) u96 96),Z1213,Z1213⟩,⟨(R u45 Z2305 45),(R Z5780 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3417,Z7495,Z3417,Z3417⟩⟩,⟨⟨Z460,(R Z4740 u93 93),Z460,Z460⟩,⟨Z1577,Z5257,Z1577,Z1577⟩,⟨(R u49 Z2527 49),Z6470,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3633⟩,⟨⟨Z724,(R Z4861 u96 96),Z724,Z724⟩,⟨Z1876,(R (R Z5424 u86 86) u87 87),Z1876,Z1876⟩,⟨(R Z2808 u56 56),Z6942,(R Z2808 u56 56),(R Z2808 u56 56)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4016,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z4906 u78 78) u86 86),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u38 Z1964 38),(R (R Z5466 u86 86) u96 96),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R (R u120 Z2892 120) u128 128),Z7029,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z164,Z4236,Z164,Z164⟩,⟨Z1065,Z5023,Z1065,Z1065⟩,⟨(R u43 Z2216 43),Z5675,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 (R u94 Z3203 94) 126),(R Z7330 u16 16),(R u126 (R u94 Z3203 94) 126),(R u126 (R u94 Z3203 94) 126)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4542 u93 93),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1343 90),(R (R Z5150 u78 78) u96 96),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 Z2333 45),Z5867,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3489,Z7607,Z3489,Z3489⟩⟩,⟨⟨(R u43 Z531 43),(R Z4769 u86 86),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),Z5302,(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u49 Z2591 49),(R Z6767 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4066 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z924 90),Z4934,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z2046,(R Z5498 u86 86),Z2046,Z2046⟩,⟨(R u90 Z2987 90),(R Z7174 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z191,(R (R Z4314 u86 86) u87 87),Z191,Z191⟩,⟨Z1114,(R (R Z5063 u78 78) u96 96),Z1114,Z1114⟩,⟨(R u107 Z2239 107),(R (R Z5712 u93 93) u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R (R Z7357 u16 16) u92 92),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z383,Z4604,Z383,Z383⟩,⟨Z1404,(R Z5184 u78 78),Z1404,Z1404⟩,⟨(R Z2457 u16 16),Z6118,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3534⟩,⟨⟨Z581,(R Z4801 u86 86),Z581,Z581⟩,⟨Z1755,(R Z5337 u87 87),Z1755,Z1755⟩,⟨(R u120 Z2666 120),(R Z6843 u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4110,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,(R Z4957 u86 86),Z991,Z991⟩,⟨Z2082,(R (R Z5541 u87 87) u93 93),Z2082,Z2082⟩,⟨(R u107 Z3037 107),Z7230,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z247,(R Z4376 u87 87),Z247,Z247⟩,⟨Z1167,(R (R (R Z5088 u78 78) u86 86) u87 87),Z1167,Z1167⟩,⟨(R u107 Z2271 107),(R Z5754 u96 96),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3359,Z7419,Z3359,Z3359⟩⟩,⟨⟨Z400,Z4698,Z400,Z400⟩,⟨(R Z1437 u26 26),(R Z5221 u86 86),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u113 Z2509 113),Z6402,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3589⟩,⟨⟨(R u45 Z627 45),Z4842,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1837,Z5397,Z1837,Z1837⟩,⟨(R u113 Z2725 113),(R Z6920 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4172 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,Z4995,Z1018,Z1018⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5580 u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7309 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z306,Z4492,Z306,Z306⟩,⟨(R Z1227 u56 56),(R (R Z5112 u78 78) u87 87),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u45 Z2310 45),Z5799,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3434,Z7506,Z3434,Z3434⟩⟩,⟨⟨Z472,Z4745,Z472,Z472⟩,⟨Z1581,(R Z5265 u93 93),Z1581,Z1581⟩,⟨(R u49 Z2531 49),Z6648,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3649⟩,⟨⟨(R Z749 u16 16),(R Z4867 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1886,(R (R Z5430 u86 86) u87 87),Z1886,Z1886⟩,⟨(R u120 Z2819 120),(R Z6961 u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4030,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4911 u78 78) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u38 Z1969 38),(R (R Z5472 u86 86) u96 96),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2946,(R Z7056 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z172,Z4244,Z172,Z172⟩,⟨(R (R Z1091 u86 86) u87 87),Z5036,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u43 Z2225 43),Z5688,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3220 64),(R Z7337 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z359,(R Z4556 u96 96),Z359,Z359⟩,⟨(R u90 Z1353 90),(R (R Z5156 u78 78) u96 96),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2356 109),(R Z5989 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3496,(R Z7644 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u107 Z547 107),Z4779,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5313 u86 86) u87 87),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2617 113),(R Z6773 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4081 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z953,(R Z4941 u93 93),Z953,Z953⟩,⟨(R u38 Z2050 38),(R (R Z5521 u87 87) u93 93),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R Z7178 u16 16) u92 92),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4331 u86 86) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1150,(R Z5068 u78 78),Z1150,Z1150⟩,⟨(R u43 Z2243 43),(R Z5720 u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3321,(R Z7377 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z387,Z4620,Z387,Z387⟩,⟨Z1418,Z5202,Z1418,Z1418⟩,⟨Z2483,(R Z6233 u16 16),Z2483,Z2483⟩,Z3547⟩,⟨⟨(R Z590 u16 16),(R Z4806 u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1780 u102 102),Z5358,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 Z2672 120),Z6869,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4124 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z998,(R Z4963 u86 86),Z998,Z998⟩,⟨(R u120 Z2092 120),(R (R Z5546 u87 87) u96 96),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3047,(R Z7294 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u38 Z263 38),(R Z4402 u87 87),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1173,(R (R Z5093 u78 78) u86 86),Z1173,Z1173⟩,⟨(R u107 Z2275 107),(R Z5760 u96 96),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3392,(R Z7447 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z405,Z4708,Z405,Z405⟩,⟨(R Z1488 u30 30),(R Z5229 u87 87),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2518 113),Z6422,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3614⟩,⟨⟨(R u109 Z659 109),Z4848,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1850,Z5407,Z1850,Z1850⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6926 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z3843⟩⟩,⟨⟨⟨Z141,(R Z4186 u78 78),Z141,Z141⟩,⟨Z1025,(R (R Z5002 u93 93) u96 96),Z1025,Z1025⟩,⟨Z2176,(R Z5657 u93 93),Z2176,Z2176⟩,⟨Z3105,(R Z7314 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z310,Z4504,Z310,Z310⟩,⟨Z1266,(R Z5129 u78 78),Z1266,Z1266⟩,⟨(R u109 Z2315 109),Z5806,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3452,(R Z7526 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R Z484 u26 26),(R Z4752 u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1585,(R Z5271 u96 96),Z1585,Z1585⟩,⟨(R u113 Z2553 113),(R Z6721 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3654⟩,⟨⟨Z758,Z4875,Z758,Z758⟩,⟨Z1890,(R Z5448 u86 86),Z1890,Z1890⟩,⟨(R u120 Z2870 120),Z6974,(R u120 Z2870 120),(R u120 Z2870 120)⟩,(R Z3934 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4048,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4916 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2018,(R Z5478 u86 86),Z2018,Z2018⟩,⟨(R (R Z2971 u26 26) u62 62),Z7099,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z181,(R Z4256 u86 86),Z181,Z181⟩,⟨Z1098,Z5042,Z1098,Z1098⟩,⟨(R u107 Z2229 107),Z5695,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3261 u128 128),(R (R Z7343 u16 16) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z372,(R Z4572 u96 96),Z372,Z372⟩,⟨Z1362,(R Z5162 u78 78),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6008,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3506,(R Z7650 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u107 Z557 107),Z4787,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5318 u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2650 u56 56),Z6787,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4086,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,Z4946,Z960,Z960⟩,⟨Z2056,(R Z5526 u87 87),Z2056,Z2056⟩,⟨(R u43 Z3011 43),(R Z7184 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4346 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1154,(R (R Z5074 u78 78) u87 87),Z1154,Z1154⟩,⟨(R u43 Z2247 43),(R Z5735 u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3326,(R Z7383 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z392,Z4664,Z392,Z392⟩,⟨Z1422,(R Z5210 u86 86),Z1422,Z1422⟩,⟨(R u49 Z2490 49),(R Z6242 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3559⟩,⟨⟨Z613,(R Z4812 u86 86),Z613,Z613⟩,⟨(R u43 Z1789 43),(R Z5370 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2682 49),Z6884,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4150 u78 78) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1002,(R (R Z4969 u87 87) u96 96),Z1002,Z1002⟩,⟨(R Z2097 u102 102),(R Z5558 u87 87),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u64 Z3059 64),(R Z7300 u16 16),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4418 u87 87),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1204,(R (R Z5099 u78 78) u86 86),Z1204,Z1204⟩,⟨(R u45 Z2298 45),(R Z5773 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3397,Z7464,Z3397,Z3397⟩⟩,⟨⟨Z429,Z4735,Z429,Z429⟩,⟨Z1573,(R Z5247 u93 93),Z1573,Z1573⟩,⟨(R u49 Z2523 49),Z6438,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3618⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4854 u93 93),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1859,(R (R Z5419 u86 86) u87 87),Z1859,Z1859⟩,⟨Z2801,Z6933,Z2801,Z2801⟩,Z3854⟩⟩,⟨⟨⟨Z154,(R Z4210 u93 93),Z154,Z154⟩,⟨Z1034,(R Z5009 u93 93),Z1034,Z1034⟩,⟨Z2202,(R Z5663 u96 96),Z2202,Z2202⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7320 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z328,(R (R Z4516 u93 93) u96 96),Z328,Z328⟩,⟨(R Z1279 u26 26),(R Z5135 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 Z2323 109),Z5838,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3458,Z7570,Z3458,Z3458⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4757 u78 78) u93 93),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1589,Z5279,Z1589,Z1589⟩,⟨(R u113 Z2557 113),Z6728,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3672⟩,⟨⟨Z775,Z4888,Z775,Z775⟩,⟨(R u109 Z1931 109),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2878 120),(R Z6996 u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4008 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z821,Z4897,Z821,Z821⟩,⟨(R u38 Z1955 38),(R (R Z5461 u86 86) u93 93),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u120 Z2889 120),Z7012,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z161,Z4228,Z161,Z161⟩,⟨(R Z1041 u92 92),(R Z5016 u96 96),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u43 Z2212 43),(R Z5671 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R u94 Z3191 94) 126),(R Z7326 u16 16),(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4534 u93 93),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (R Z5145 u78 78) u93 93),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u109 Z2328 109),Z5854,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,(R Z7592 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u43 Z516 43),(R Z4763 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z5297,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u49 Z2587 49),(R Z6764 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4060,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z906,(R Z4927 u96 96),Z906,Z906⟩,⟨Z2038,(R Z5493 u86 86),Z2038,Z2038⟩,⟨(R u126 Z2983 126),(R Z7132 u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z188,Z4296,Z188,Z188⟩,⟨Z1107,Z5055,Z1107,Z1107⟩,⟨(R u107 Z2236 107),(R (R Z5708 u93 93) u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3274 64),(R (R Z7354 u16 16) u92 92),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z380,(R Z4588 u96 96),Z380,Z380⟩,⟨Z1385,(R Z5178 u78 78),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6072,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3524,Z7680,Z3524,Z3524⟩⟩,⟨⟨Z568,Z4796,Z568,Z568⟩,⟨(R u38 Z1743 38),(R Z5326 u86 86),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u120 Z2659 120),Z6833,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4100,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,(R Z4954 u86 86),Z986,Z986⟩,⟨Z2067,(R (R Z5536 u87 87) u93 93),Z2067,Z2067⟩,⟨(R u107 Z3031 107),Z7215,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4360 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1161,(R Z5083 u78 78),Z1161,Z1161⟩,⟨(R u43 Z2252 43),(R Z5744 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3351,Z7411,Z3351,Z3351⟩⟩,⟨⟨Z397,Z4690,Z397,Z397⟩,⟨Z1433,(R Z5216 u86 86),Z1433,Z1433⟩,⟨(R u49 Z2505 49),Z6298,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3581⟩,⟨⟨Z618,(R Z4825 u87 87),Z618,Z618⟩,⟨(R u107 Z1815 107),Z5384,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2718 113),(R Z6917 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4166 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1009,(R Z4991 u93 93),Z1009,Z1009⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5574 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z3070 64),(R Z7305 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z300,Z4480,Z300,Z300⟩,⟨Z1215,(R (R Z5106 u78 78) u87 87),Z1215,Z1215⟩,⟨(R u45 Z2306 45),(R Z5782 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3418,Z7496,Z3418,Z3418⟩⟩,⟨⟨Z463,(R Z4741 u96 96),Z463,Z463⟩,⟨Z1578,(R (R Z5258 u93 93) u96 96),Z1578,Z1578⟩,⟨(R u49 Z2528 49),(R Z6538 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3637⟩,⟨⟨(R Z746 u16 16),(R Z4862 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1879,(R (R Z5425 u86 86) u87 87),Z1879,Z1879⟩,⟨(R u120 Z2815 120),Z6947,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4024,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z4907 u78 78) u87 87),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u38 Z1965 38),(R (R Z5467 u86 86) u96 96),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u49 Z2895 49),(R Z7053 u16 16),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z165,Z4241,Z165,Z165⟩,⟨Z1068,Z5024,Z1068,Z1068⟩,⟨(R u43 Z2221 43),Z5677,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 (R u94 Z3204 94) 126),(R Z7332 u16 16),(R u126 (R u94 Z3204 94) 126),(R u126 (R u94 Z3204 94) 126)⟩⟩,⟨⟨Z353,(R Z4544 u93 93),Z353,Z353⟩,⟨(R u94 (R u90 Z1350 90) 94),(R (R Z5151 u78 78) u96 96),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z5903,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3491,Z7608,Z3491,Z3491⟩⟩,⟨⟨(R u43 Z532 43),(R Z4773 u93 93),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u64 Z1632 64),Z5304,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2605 113),(R Z6768 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4068 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z932 u86 86),Z4936,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2047,(R Z5500 u86 86),Z2047,Z2047⟩,⟨(R u90 Z2988 90),(R Z7175 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z192,(R (R Z4316 u86 86) u87 87),Z192,Z192⟩,⟨(R Z1116 u30 30),(R Z5064 u78 78),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u107 Z2240 107),(R (R Z5714 u93 93) u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3317,(R (R Z7358 u16 16) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z384,Z4609,Z384,Z384⟩,⟨(R Z1409 u92 92),(R Z5186 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2476,(R Z6132 u92 92),Z2476,Z2476⟩,Z3536⟩,⟨⟨(R Z586 u16 16),(R (R Z4802 u86 86) u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1771,(R Z5352 u93 93),Z1771,Z1771⟩,⟨(R u120 Z2667 120),Z6857,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4112,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,(R Z4959 u86 86),Z992,Z992⟩,⟨(R u120 Z2083 120),(R (R Z5542 u87 87) u96 96),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u107 Z3041 107),Z7232,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4380 u87 87) u93 93),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1169,(R (R Z5090 u78 78) u86 86),Z1169,Z1169⟩,⟨(R u107 Z2272 107),(R Z5755 u96 96),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3378,(R Z7424 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z401,Z4699,Z401,Z401⟩,⟨(R Z1439 u26 26),(R Z5223 u87 87),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u113 Z2511 113),Z6406,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3591⟩,⟨⟨(R u45 Z628 45),Z4843,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1841,Z5398,Z1841,Z1841⟩,⟨(R u113 Z2726 113),(R Z6921 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4177 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1019,Z4997,Z1019,Z1019⟩,⟨Z2155,(R Z5585 u87 87),Z2155,Z2155⟩,⟨(R Z3102 u92 92),(R (R Z7310 u16 16) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z307,Z4494,Z307,Z307⟩,⟨(R u120 Z1246 120),(R (R Z5114 u78 78) u87 87),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u45 Z2311 45),Z5801,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3436,Z7507,Z3436,Z3436⟩⟩,⟨⟨Z474,Z4748,Z474,Z474⟩,⟨Z1582,(R Z5267 u93 93),Z1582,Z1582⟩,⟨(R u49 Z2532 49),Z6713,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3651⟩,⟨⟨Z750,Z4870,Z750,Z750⟩,⟨Z1887,(R (R Z5444 u86 86) u96 96),Z1887,Z1887⟩,⟨(R u120 Z2821 120),Z6963,(R u120 Z2821 120),(R u120 Z2821 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4032,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4912 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1996,(R Z5474 u86 86),Z1996,Z1996⟩,⟨Z2949,(R Z7060 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z173,Z4250,Z173,Z173⟩,⟨(R (R Z1093 u86 86) u93 93),Z5037,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u107 Z2226 107),Z5690,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3237,(R Z7338 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z365,(R Z4564 u96 96),Z365,Z365⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5158 u78 78),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z5991 u92 92),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3498,(R Z7646 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u107 Z548 107),Z4781,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1678,(R Z5315 u86 86),Z1678,Z1678⟩,⟨Z2628,(R Z6774 u16 16),Z2628,Z2628⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4082 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z957,(R Z4942 u96 96),Z957,Z957⟩,⟨(R u38 Z2051 38),(R (R Z5522 u87 87) u96 96),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2999,(R Z7181 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4332 u86 86) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1151,(R Z5070 u78 78),Z1151,Z1151⟩,⟨(R u43 Z2244 43),(R Z5722 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3322,(R Z7378 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z389,Z4652,Z389,Z389⟩,⟨Z1419,Z5203,Z1419,Z1419⟩,⟨(R Z2484 u128 128),(R Z6234 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3553⟩,⟨⟨(R Z591 u16 16),(R Z4807 u86 86),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1781,Z5360,Z1781,Z1781⟩,⟨(R u120 Z2673 120),Z6870,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4142 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,(R Z4965 u86 86),Z999,Z999⟩,⟨Z2093,(R (R Z5548 u87 87) u96 96),Z2093,Z2093⟩,⟨Z3052,(R Z7295 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u38 Z267 38),(R Z4404 u87 87),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1201,(R (R Z5095 u78 78) u86 86),Z1201,Z1201⟩,⟨(R u107 Z2276 107),(R Z5768 u96 96),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3393,(R Z7448 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z406,Z4726,Z406,Z406⟩,⟨(R Z1489 u30 30),(R Z5230 u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2520 113),Z6426,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3615⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4849 u93 93) u96 96),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1853,Z5409,Z1853,Z1853⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z6927 u16 16),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,Z3847⟩⟩,⟨⟨⟨Z146,(R Z4188 u78 78),Z146,Z146⟩,⟨Z1027,(R Z5003 u93 93),Z1027,Z1027⟩,⟨Z2177,(R Z5658 u93 93),Z2177,Z2177⟩,⟨(R u45 Z3121 45),(R Z7315 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z316,Z4510,Z316,Z316⟩,⟨Z1270,(R Z5131 u78 78),Z1270,Z1270⟩,⟨(R u109 Z2316 109),Z5808,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3454,(R Z7527 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4753 u78 78) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1586,(R Z5272 u96 96),Z1586,Z1586⟩,⟨(R u113 Z2554 113),Z6724,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3656⟩,⟨⟨Z772,Z4883,Z772,Z772⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z5449 u86 86),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u120 Z2872 120),Z6978,(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4052 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4918 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2020,(R Z5480 u86 86),Z2020,Z2020⟩,⟨(R (R Z2972 u26 26) u62 62),Z7102,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z184,Z4268,Z184,Z184⟩,⟨Z1099,Z5044,Z1099,Z1099⟩,⟨(R u107 Z2230 107),Z5697,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3262 u128 128),(R Z7346 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4577 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1364,(R Z5164 u78 78),Z1364,Z1364⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6037 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3510,Z7660,Z3510,Z3510⟩⟩,⟨⟨(R u107 Z558 107),(R Z4789 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5320 u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2651 u56 56),Z6800,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,Z4947,Z970,Z970⟩,⟨Z2058,(R Z5527 u87 87),Z2058,Z2058⟩,⟨(R u43 Z3015 43),(R Z7186 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4348 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,(R Z5076 u78 78),Z1155,Z1155⟩,⟨(R u43 Z2248 43),(R Z5737 u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3327,(R Z7386 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z393,Z4672,Z393,Z393⟩,⟨Z1423,(R (R Z5211 u86 86) u93 93),Z1423,Z1423⟩,⟨(R u49 Z2493 49),(R (R Z6253 u16 16) u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3560⟩,⟨⟨(R Z614 u92 92),(R (R Z4816 u87 87) u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u43 Z1792 43),(R Z5373 u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2688 49),(R Z6891 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4152 u78 78) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1003,(R Z4973 u87 87),Z1003,Z1003⟩,⟨Z2102,(R Z5566 u87 87),Z2102,Z2102⟩,⟨Z3061,(R Z7301 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4420 u87 87),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1206,(R (R Z5101 u78 78) u86 86),Z1206,Z1206⟩,⟨(R u45 Z2299 45),(R Z5774 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3399,Z7481,Z3399,Z3399⟩⟩,⟨⟨(R u65 Z434 65),(R Z4736 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1574,(R Z5248 u96 96),Z1574,Z1574⟩,⟨(R u49 Z2524 49),Z6442,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3619⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4856 u93 93),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1862,(R (R (R Z5420 u86 86) u87 87) u93 93),Z1862,Z1862⟩,⟨Z2804,Z6934,Z2804,Z2804⟩,Z3861⟩⟩,⟨⟨⟨Z156,(R Z4212 u93 93),Z156,Z156⟩,⟨(R Z1036 u92 92),(R Z5011 u93 93),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2203,(R Z5665 u96 96),Z2203,Z2203⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7321 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z330,(R Z4520 u93 93),Z330,Z330⟩,⟨(R u90 Z1283 90),(R Z5137 u78 78),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 Z2324 109),Z5840,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,Z7572,Z3460,Z3460⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4758 u78 78) u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1590,Z5282,Z1590,Z1590⟩,⟨(R u113 Z2558 113),(R Z6732 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3674⟩,⟨⟨Z776,Z4889,Z776,Z776⟩,⟨(R Z1939 u102 102),(R (R Z5455 u86 86) u93 93),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2879 120),(R Z6997 u92 92),(R u120 Z2879 120),(R u120 Z2879 120)⟩,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4010 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z824 u78 78) u96 96),Z4902,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u38 Z1956 38),(R (R Z5463 u86 86) u93 93),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R (R u120 Z2890 120) u128 128),Z7016,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z162,Z4232,Z162,Z162⟩,⟨Z1044,(R Z5018 u96 96),Z1044,Z1044⟩,⟨(R u43 Z2213 43),Z5673,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R u94 Z3193 94) 126),(R Z7327 u16 16),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4535 u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R (R Z5147 u78 78) u93 93),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u45 Z2330 45),Z5856,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3467,(R Z7593 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u43 Z519 43),(R Z4765 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),Z5298,(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u49 Z2588 49),(R Z6765 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4062 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z907 u26 26),Z4931,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2043,(R Z5494 u86 86),Z2043,Z2043⟩,⟨(R u126 Z2984 126),Z7147,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z189,Z4304,Z189,Z189⟩,⟨Z1108,(R Z5057 u78 78),Z1108,Z1108⟩,⟨(R u107 Z2237 107),(R (R Z5710 u93 93) u96 96),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3283 64),(R (R Z7355 u16 16) u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z381,Z4596,Z381,Z381⟩,⟨Z1397,(R Z5180 u78 78),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6073,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3528,(R Z7691 u92 92),Z3528,Z3528⟩⟩,⟨⟨Z573,Z4798,Z573,Z573⟩,⟨(R u38 Z1744 38),(R Z5328 u87 87),(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R u120 Z2660 120),(R Z6841 u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4102,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z988 u87 87),(R (R Z4955 u86 86) u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2080,(R (R Z5537 u87 87) u93 93),Z2080,Z2080⟩,⟨(R u107 Z3033 107),Z7223,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4366 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1164,(R Z5085 u78 78),Z1164,Z1164⟩,⟨(R u107 Z2269 107),(R Z5746 u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3352,(R Z7413 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z398,Z4692,Z398,Z398⟩,⟨(R Z1434 u26 26),(R Z5217 u86 86),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u113 Z2506 113),Z6320,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3585⟩,⟨⟨(R u45 Z622 45),(R Z4838 u93 93),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1827 107),Z5385,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2719 113),(R Z6918 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4168 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1014,(R Z4992 u96 96),Z1014,Z1014⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5576 u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3099 u128 128),(R Z7307 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z303,Z4488,Z303,Z303⟩,⟨Z1218,(R (R Z5108 u78 78) u87 87),Z1218,Z1218⟩,⟨(R u45 Z2307 45),(R Z5787 u96 96),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3432,(R Z7502 u92 92),Z3432,Z3432⟩⟩,⟨⟨Z466,Z4742,Z466,Z466⟩,⟨Z1579,(R Z5262 u93 93),Z1579,Z1579⟩,⟨(R u49 Z2529 49),(R Z6540 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3639⟩,⟨⟨(R Z747 u16 16),(R Z4863 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1884,(R (R Z5426 u86 86) u87 87),Z1884,Z1884⟩,⟨(R u120 Z2816 120),(R Z6949 u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4026,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4909 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u38 Z1966 38),(R (R Z5468 u86 86) u96 96),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u49 Z2902 49),(R Z7054 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z166,Z4242,Z166,Z166⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z5026,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u43 Z2223 43),Z5679,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u126 Z3205 126) u128 128),(R (R Z7333 u16 16) u92 92),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z354,(R Z4550 u93 93),Z354,Z354⟩,⟨(R u94 (R u90 Z1351 90) 94),(R (R Z5152 u78 78) u96 96),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u45 Z2336 45),Z5953,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3493,Z7610,Z3493,Z3493⟩⟩,⟨⟨(R u107 Z542 107),(R Z4774 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u64 Z1634 64),Z5306,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2614 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3688⟩⟩,⟨⟨⟨Z35,Z4076,Z35,Z35⟩,⟨Z936,(R Z4937 u86 86),Z936,Z936⟩,⟨Z2048,(R Z5502 u86 86),Z2048,Z2048⟩,⟨(R u126 Z2989 126),(R Z7176 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z193,(R (R Z4329 u86 86) u96 96),Z193,Z193⟩,⟨(R Z1119 u30 30),(R Z5066 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u107 Z2241 107),(R (R Z5716 u93 93) u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3318,(R (R Z7360 u16 16) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z385,Z4611,Z385,Z385⟩,⟨(R Z1410 u92 92),(R Z5191 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2479,Z6140,Z2479,Z2479⟩,Z3540⟩,⟨⟨(R Z587 u16 16),(R (R Z4803 u86 86) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1778 u102 102),(R Z5353 u96 96),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2669,Z6863,Z2669,Z2669⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,(R Z4960 u86 86),Z995,Z995⟩,⟨Z2084,(R (R Z5544 u87 87) u96 96),Z2084,Z2084⟩,⟨(R u107 Z3042 107),(R Z7251 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z261,(R (R Z4382 u87 87) u96 96),Z261,Z261⟩,⟨Z1170,(R (R (R Z5091 u78 78) u86 86) u93 93),Z1170,Z1170⟩,⟨(R u107 Z2273 107),(R Z5756 u96 96),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3382,Z7426,Z3382,Z3382⟩⟩,⟨⟨Z402,Z4700,Z402,Z402⟩,⟨Z1477,(R (R Z5224 u87 87) u93 93),Z1477,Z1477⟩,⟨(R u113 Z2513 113),(R Z6410 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3595⟩,⟨⟨(R u45 Z634 45),Z4844,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1847,Z5403,Z1847,Z1847⟩,⟨Z2734,(R (R Z6922 u16 16) u92 92),Z2734,Z2734⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4179 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1021,Z4999,Z1021,Z1021⟩,⟨Z2170,(R (R Z5653 u93 93) u96 96),Z2170,Z2170⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7312 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z308,Z4496,Z308,Z308⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R Z5127 u78 78) u93 93),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨(R u45 Z2312 45),Z5802,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3439,(R Z7523 u92 92),Z3439,Z3439⟩⟩,⟨⟨Z477,Z4750,Z477,Z477⟩,⟨Z1583,(R Z5268 u96 96),Z1583,Z1583⟩,⟨(R u113 Z2551 113),(R Z6715 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3652⟩,⟨⟨Z752,Z4871,Z752,Z752⟩,⟨Z1888,(R Z5445 u86 86),Z1888,Z1888⟩,⟨(R u120 Z2867 120),Z6967,(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4038,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4914 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2006,(R Z5475 u86 86),Z2006,Z2006⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7085 u92 92),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z178,Z4252,Z178,Z178⟩,⟨(R (R Z1094 u87 87) u93 93),Z5039,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u107 Z2227 107),Z5692,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3258 u128 128),(R Z7339 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z366,(R Z4568 u96 96),Z366,Z366⟩,⟨Z1360,(R Z5159 u78 78),Z1360,Z1360⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6000,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3500,(R Z7647 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u107 Z551 107),Z4783,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5316 u86 86) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2644,(R Z6775 u16 16),Z2644,Z2644⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4083 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z4943,Z958,Z958⟩,⟨(R u38 Z2053 38),(R Z5523 u87 87),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R u43 Z3005 43),(R Z7182 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4334 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1152,(R Z5072 u78 78),Z1152,Z1152⟩,⟨(R u43 Z2245 43),(R Z5724 u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3324,(R Z7379 u16 16),Z3324,Z3324⟩⟩,⟨⟨Z390,Z4656,Z390,Z390⟩,⟨Z1420,Z5207,Z1420,Z1420⟩,⟨(R Z2485 u128 128),(R Z6235 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3555⟩,⟨⟨Z602,(R Z4808 u86 86),Z602,Z602⟩,⟨(R Z1782 u102 102),(R (R Z5363 u93 93) u96 96),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2674,Z6871,Z2674,Z2674⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4144 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1000,(R Z4967 u87 87),Z1000,Z1000⟩,⟨(R u120 Z2094 120),(R (R Z5550 u87 87) u96 96),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u64 Z3053 64),(R Z7296 u16 16),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z268,(R Z4410 u87 87),Z268,Z268⟩,⟨Z1202,(R (R Z5096 u78 78) u86 86),Z1202,Z1202⟩,⟨(R u107 Z2277 107),(R Z5769 u96 96),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3394,(R Z7449 u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u1 Z414 1),Z4728,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1490 u30 30),(R Z5232 u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2521 113),Z6430,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3616⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4850 u93 93),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1856,Z5411,Z1856,Z1856⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6928 u16 16),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,Z3848⟩⟩,⟨⟨⟨Z150,(R Z4194 u86 86),Z150,Z150⟩,⟨Z1028,(R Z5005 u93 93),Z1028,Z1028⟩,⟨Z2178,(R Z5660 u93 93),Z2178,Z2178⟩,⟨(R u45 Z3124 45),(R Z7316 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z320,Z4512,Z320,Z320⟩,⟨(R Z1275 u26 26),(R Z5132 u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 Z2317 109),Z5810,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3455,Z7552,Z3455,Z3455⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4754 u78 78) u87 87),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1587,(R Z5274 u96 96),Z1587,Z1587⟩,⟨(R u113 Z2555 113),Z6725,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3660⟩,⟨⟨Z773,Z4884,Z773,Z773⟩,⟨(R u45 (R u38 Z1899 38) 45),(R Z5451 u86 86),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨(R u120 Z2873 120),(R Z6993 u92 92),(R u120 Z2873 120),(R u120 Z2873 120)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R Z4920 u78 78),Z883,Z883⟩,⟨Z2021,(R Z5488 u86 86),Z2021,Z2021⟩,⟨(R u126 Z2973 126),Z7110,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z185,(R Z4274 u96 96),Z185,Z185⟩,⟨Z1101,Z5046,Z1101,Z1101⟩,⟨(R u107 Z2232 107),Z5699,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3263,(R Z7347 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R Z377 u16 16),(R Z4579 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1365,(R Z5173 u78 78),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6038 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3517,Z7663,Z3517,Z3517⟩⟩,⟨⟨Z559,Z4790,Z559,Z559⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5321 u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2652,Z6812,Z2652,Z2652⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4094,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z983 u87 87),Z4949,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u38 Z2060 38),(R Z5529 u87 87),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R u43 Z3016 43),Z7189,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4350 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1156,(R (R Z5077 u78 78) u93 93),Z1156,Z1156⟩,⟨(R u43 Z2249 43),(R Z5738 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3328,(R Z7388 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z394,Z4674,Z394,Z394⟩,⟨Z1430,(R (R Z5212 u86 86) u96 96),Z1430,Z1430⟩,⟨(R u49 Z2495 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3561⟩,⟨⟨(R Z615 u92 92),(R Z4820 u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u43 Z1793 43),(R Z5376 u96 96),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2694 49),Z6893,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4156 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,(R Z4974 u87 87),Z1004,Z1004⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5567 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z3063 64),(R Z7302 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z4472 u93 93),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1209,(R (R Z5103 u78 78) u87 87),Z1209,Z1209⟩,⟨(R u45 Z2300 45),(R Z5776 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3401,Z7489,Z3401,Z3401⟩⟩,⟨⟨(R u65 Z437 65),(R Z4737 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1575,Z5253,Z1575,Z1575⟩,⟨(R u49 Z2525 49),(R Z6456 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩,⟨⟨(R Z696 u30 30),(R Z4858 u93 93),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1863,(R (R (R Z5421 u86 86) u87 87) u96 96),Z1863,Z1863⟩,⟨Z2806,(R Z6936 u92 92),Z2806,Z2806⟩,Z3866⟩⟩,⟨⟨⟨Z158,(R Z4216 u96 96),Z158,Z158⟩,⟨(R Z1037 u92 92),(R Z5012 u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2204,(R Z5666 u96 96),Z2204,Z2204⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7322 u16 16) u92 92),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z331,(R Z4528 u93 93),Z331,Z331⟩,⟨(R u90 Z1284 90),(R (R (R Z5138 u78 78) u93 93) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 Z2325 109),Z5842,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3462,Z7574,Z3462,Z3462⟩⟩,⟨⟨(R u90 Z505 90),(R Z4759 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1591,Z5284,Z1591,Z1591⟩,⟨Z2574,Z6742,Z2574,Z2574⟩,Z3675⟩,⟨⟨Z808,Z4891,Z808,Z808⟩,⟨(R u38 Z1944 38),(R (R Z5457 u86 86) u93 93),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u120 Z2882 120),(R Z6998 u92 92),(R u120 Z2882 120),(R u120 Z2882 120)⟩,(R Z3990 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4012 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z4905 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u38 Z1962 38),(R (R Z5464 u86 86) u96 96),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R (R u120 Z2891 120) u128 128),Z7022,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z163,Z4234,Z163,Z163⟩,⟨Z1045,(R Z5020 u96 96),Z1045,Z1045⟩,⟨(R u43 Z2214 43),Z5674,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u94 Z3202 94) 126),(R Z7328 u16 16),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4536 u93 93),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u90 Z1341 90),(R (R Z5148 u78 78) u96 96),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z5861,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3488,(R Z7595 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u43 Z522 43),(R Z4767 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1621 u93 93) u96 96),Z5300,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u49 Z2590 49),(R Z6766 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4064 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z923 90),Z4932,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z2044,(R Z5496 u86 86),Z2044,Z2044⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7173 u16 16),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z190,Z4310,Z190,Z190⟩,⟨Z1111,(R (R Z5058 u78 78) u86 86),Z1111,Z1111⟩,⟨(R u107 Z2238 107),(R (R Z5711 u93 93) u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 (R (R Z3285 u56 56) u62 62) 64),(R (R Z7356 u16 16) u92 92),(R u64 (R (R Z3285 u56 56) u62 62) 64),(R u64 (R (R Z3285 u56 56) u62 62) 64)⟩⟩,⟨⟨Z382,Z4600,Z382,Z382⟩,⟨Z1403,(R Z5182 u78 78),Z1403,Z1403⟩,⟨Z2435,Z6085,Z2435,Z2435⟩,⟨Z3531,(R Z7741 u92 92),Z3531,Z3531⟩⟩,⟨⟨Z579,(R (R Z4799 u86 86) u87 87),Z579,Z579⟩,⟨(R u38 Z1749 38),(R Z5335 u87 87),(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u120 Z2665 120),(R Z6842 u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R (R Z4956 u86 86) u96 96),Z989,Z989⟩,⟨(R u120 Z2081 120),(R (R Z5539 u87 87) u93 93),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u107 Z3035 107),(R Z7228 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z244,(R Z4368 u86 86),Z244,Z244⟩,⟨Z1166,(R Z5087 u78 78),Z1166,Z1166⟩,⟨(R u107 Z2270 107),(R Z5751 u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3357,Z7415,Z3357,Z3357⟩⟩,⟨⟨Z399,Z4697,Z399,Z399⟩,⟨(R Z1435 u26 26),(R Z5219 u86 86),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u113 Z2507 113),Z6350,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3587⟩,⟨⟨(R u45 Z625 45),Z4840,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1833,Z5387,Z1833,Z1833⟩,⟨(R u113 Z2720 113),(R Z6919 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4170 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,Z4993,Z1016,Z1016⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5578 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7308 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z304,Z4490,Z304,Z304⟩,⟨Z1222,(R (R Z5110 u78 78) u87 87),Z1222,Z1222⟩,⟨(R u45 Z2309 45),Z5796,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3433,Z7504,Z3433,Z3433⟩⟩,⟨⟨Z470,Z4744,Z470,Z470⟩,⟨Z1580,(R Z5263 u93 93),Z1580,Z1580⟩,⟨(R u49 Z2530 49),Z6624,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3641⟩,⟨⟨(R Z748 u16 16),(R Z4865 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1885,(R (R Z5428 u86 86) u87 87),Z1885,Z1885⟩,⟨(R u120 Z2818 120),Z6959,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4028,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4910 u78 78) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u38 Z1967 38),(R (R Z5470 u86 86) u96 96),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨Z2942,(R Z7055 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z167,Z4243,Z167,Z167⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z5028,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u43 Z2224 43),Z5687,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3211,(R Z7336 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z356,(R Z4552 u93 93),Z356,Z356⟩,⟨(R u94 (R u90 Z1352 90) 94),(R (R Z5154 u78 78) u96 96),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z5978,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3495,Z7635,Z3495,Z3495⟩⟩,⟨⟨(R u107 Z545 107),Z4778,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u64 Z1643 64),Z5311,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2616 113),(R Z6772 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4080 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z4940,Z941,Z941⟩,⟨Z2049,(R Z5507 u86 86),Z2049,Z2049⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z7177 u16 16),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z194,(R (R Z4330 u86 86) u96 96),Z194,Z194⟩,⟨Z1149,(R Z5067 u78 78),Z1149,Z1149⟩,⟨Z2242,(R Z5719 u93 93),Z2242,Z2242⟩,⟨Z3320,(R Z7370 u16 16),Z3320,Z3320⟩⟩,⟨⟨Z386,Z4612,Z386,Z386⟩,⟨(R Z1411 u92 92),(R Z5193 u86 86),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2482 u128 128),Z6182,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3545⟩,⟨⟨(R Z588 u16 16),(R Z4804 u86 86),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1779 u102 102),Z5354,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 Z2671 120),Z6864,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4122 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z997,(R Z4961 u86 86),Z997,Z997⟩,⟨(R u120 Z2085 120),(R (R Z5545 u87 87) u96 96),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u107 Z3044 107),(R Z7293 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4384 u87 87) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1172,(R (R (R Z5092 u78 78) u86 86) u96 96),Z1172,Z1172⟩,⟨(R u107 Z2274 107),(R Z5758 u96 96),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3388,Z7430,Z3388,Z3388⟩⟩,⟨⟨Z404,Z4706,Z404,Z404⟩,⟨(R Z1487 u30 30),(R (R Z5225 u87 87) u96 96),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2516 113),Z6418,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3613⟩,⟨⟨(R u109 Z657 109),Z4846,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1849,Z5405,Z1849,Z1849⟩,⟨(R u38 Z2753 38),(R Z6925 u16 16),(R u38 Z2753 38),(R u38 Z2753 38)⟩,Z3842⟩⟩,⟨⟨⟨Z139,(R Z4180 u78 78),Z139,Z139⟩,⟨Z1022,Z5001,Z1022,Z1022⟩,⟨Z2175,(R Z5656 u93 93),Z2175,Z2175⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7313 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z309,Z4502,Z309,Z309⟩,⟨Z1254,(R (R Z5128 u78 78) u96 96),Z1254,Z1254⟩,⟨(R u109 Z2313 109),Z5804,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3451,(R Z7525 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z483 u26 26),(R Z4751 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1584,(R Z5270 u96 96),Z1584,Z1584⟩,⟨(R u113 Z2552 113),Z6719,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3653⟩,⟨⟨Z753,Z4873,Z753,Z753⟩,⟨Z1889,(R Z5447 u86 86),Z1889,Z1889⟩,⟨(R u120 Z2869 120),(R Z6972 u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z3890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4040,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4915 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2017,(R Z5476 u86 86),Z2017,Z2017⟩,⟨(R Z2970 u26 26),Z7087,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z179,(R Z4254 u86 86),Z179,Z179⟩,⟨Z1096,Z5041,Z1096,Z1096⟩,⟨(R u107 Z2228 107),Z5693,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3260 u128 128),(R Z7341 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z369,(R Z4570 u96 96),Z369,Z369⟩,⟨Z1361,(R Z5160 u78 78),Z1361,Z1361⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6006,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3501,(R Z7648 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u107 Z556 107),(R Z4784 u86 86),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5317 u86 86) u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2648,(R Z6777 u16 16),Z2648,Z2648⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4084 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z959,Z4945,Z959,Z959⟩,⟨Z2054,(R Z5525 u87 87),Z2054,Z2054⟩,⟨(R u43 Z3009 43),(R Z7183 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4336 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1153,(R (R Z5073 u78 78) u86 86),Z1153,Z1153⟩,⟨(R u43 Z2246 43),(R Z5732 u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3325,(R Z7381 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z391,Z4662,Z391,Z391⟩,⟨Z1421,(R (R Z5208 u86 86) u87 87),Z1421,Z1421⟩,⟨(R Z2486 u128 128),(R Z6236 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3557⟩,⟨⟨(R Z612 u92 92),(R Z4810 u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1784,(R Z5368 u93 93),Z1784,Z1784⟩,⟨Z2678,Z6872,Z2678,Z2678⟩,Z3765⟩⟩,⟨⟨⟨Z88,(R (R Z4148 u78 78) u93 93),Z88,Z88⟩,⟨Z1001,(R (R Z4968 u87 87) u93 93),Z1001,Z1001⟩,⟨(R u120 Z2095 120),(R Z5553 u87 87),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3056,(R (R Z7297 u16 16) u92 92),Z3056,Z3056⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4412 u87 87),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1203,(R (R Z5097 u78 78) u86 86),Z1203,Z1203⟩,⟨(R u107 Z2278 107),(R Z5771 u96 96),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3395,(R Z7451 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u1 Z420 1),(R Z4733 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1572,(R Z5234 u87 87),Z1572,Z1572⟩,⟨Z2522,Z6434,Z2522,Z2522⟩,Z3617⟩,⟨⟨(R Z693 u16 16),(R Z4853 u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1858,Z5416,Z1858,Z1858⟩,⟨Z2787,(R Z6930 u16 16),Z2787,Z2787⟩,Z3849⟩⟩,⟨⟨⟨Z152,(R Z4196 u86 86),Z152,Z152⟩,⟨Z1031,(R Z5007 u93 93),Z1031,Z1031⟩,⟨Z2201,(R Z5662 u93 93),Z2201,Z2201⟩,⟨(R u45 Z3125 45),(R Z7318 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z323,(R (R Z4514 u93 93) u96 96),Z323,Z323⟩,⟨(R Z1278 u26 26),(R Z5133 u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 Z2322 109),Z5815,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,(R Z7568 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u90 Z495 90),(R Z4756 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1588,(R Z5276 u96 96),Z1588,Z1588⟩,⟨(R u113 Z2556 113),Z6726,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3671⟩,⟨⟨Z774,Z4886,Z774,Z774⟩,⟨(R u109 Z1930 109),(R Z5453 u86 86),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2876 120),(R Z6995 u92 92),(R u120 Z2876 120),(R u120 Z2876 120)⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4056,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z904 u26 26),(R Z4922 u86 86),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z2022,(R Z5489 u86 86),Z2022,Z2022⟩,⟨(R u126 Z2978 126),Z7120,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z186,(R Z4276 u96 96),Z186,Z186⟩,⟨Z1102,Z5048,Z1102,Z1102⟩,⟨(R u107 Z2233 107),Z5701,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3270 64),(R Z7348 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4580 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1383,(R Z5175 u78 78),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6050,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3521,Z7665,Z3521,Z3521⟩⟩,⟨⟨Z565,Z4793,Z565,Z565⟩,⟨Z1731,(R Z5322 u86 86),Z1731,Z1731⟩,⟨(R Z2653 u56 56),(R Z6819 u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4096,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z984 u87 87),Z4951,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u38 Z2062 38),(R Z5531 u87 87),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨(R u43 Z3018 43),(R Z7192 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4352 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1158,(R (R Z5078 u78 78) u96 96),Z1158,Z1158⟩,⟨(R u43 Z2250 43),(R Z5740 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3337,(R Z7390 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z395,Z4676,Z395,Z395⟩,⟨Z1431,(R Z5213 u86 86),Z1431,Z1431⟩,⟨(R u49 Z2496 49),(R Z6264 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3572⟩,⟨⟨(R Z616 u92 92),(R Z4821 u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u43 Z1802 43),(R Z5379 u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2700 49),(R Z6901 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4162 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1006,(R Z4976 u87 87),Z1006,Z1006⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5569 u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u64 Z3065 64),(R Z7303 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z4474 u96 96),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1212,(R (R (R Z5104 u78 78) u87 87) u93 93),Z1212,Z1212⟩,⟨(R u45 Z2301 45),(R Z5778 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3412,(R Z7491 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z459,Z4739,Z459,Z459⟩,⟨Z1576,Z5255,Z1576,Z1576⟩,⟨(R u49 Z2526 49),Z6464,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3632⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4859 u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1875,(R (R Z5422 u86 86) u87 87),Z1875,Z1875⟩,⟨Z2807,Z6938,Z2807,Z2807⟩,Z3868⟩⟩,⟨⟨⟨Z159,Z4218,Z159,Z159⟩,⟨(R Z1039 u92 92),(R Z5014 u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2205,(R Z5667 u96 96),Z2205,Z2205⟩,⟨(R u109 Z3143 109),(R Z7324 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z335,(R Z4530 u93 93),Z335,Z335⟩,⟨(R Z1306 u93 93),(R (R Z5139 u78 78) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 Z2326 109),Z5844,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3463,(R Z7589 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R Z507 u78 78),(R Z4761 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1592,Z5292,Z1592,Z1592⟩,⟨(R u49 Z2576 49),(R Z6748 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3677⟩,⟨⟨Z810,Z4893,Z810,Z810⟩,⟨(R u38 Z1949 38),(R (R Z5458 u86 86) u93 93),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u120 Z2885 120),(R Z6999 u92 92),(R u120 Z2885 120),(R u120 Z2885 120)⟩,(R Z3992 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27618 ok27618)
