import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s33377 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 90117) (lf 90117)) (node (lf 128105521160359) (lf 7822347334334842257472) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877828) (lf 9445561709443177447444) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906726059)) (node (node (lf 110510650499205) (lf 12885450816) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971407) (lf 1153044111562899498) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297862) (lf 104464745218086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856946257)) (node (node (lf 5435957257) (lf 7822176175558769311768) (lf 5435957257) (lf 5435957257)) (node (lf 3825655849) (lf 114358336749576) (lf 3825655849) (lf 3825655849)) (node (lf 1728663) (lf 140750240088126) (lf 1728663) (lf 1728663)) (lf 17248886969)) (node (node (lf 14765490324) (lf 7379562412976084877352) (lf 14765490324) (lf 14765490324)) (node (lf 12819226783) (lf 1153024867290284044) (lf 12819226783) (lf 12819226783)) (node (lf 1597603) (lf 9002947960054632546364) (lf 1597603) (lf 1597603)) (lf 3244301))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 10994736873683535806474) (lf 116561655005256) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262138234951729288) (lf 7010528450110397169700) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 110016824881924623630434348)) (node (node (lf 13624270987) (lf 1335420) (lf 13624270987) (lf 13624270987)) (node (lf 4094107699) (lf 17181597824) (lf 4094107699) (lf 4094107699)) (node (lf 114912858317001) (lf 9002893904764476096550) (lf 114912858317001) (lf 114912858317001)) (lf 132507192074449)) (node (node (lf 10268876947) (lf 9371810764144247308312) (lf 10268876947) (lf 10268876947)) (node (lf 12416524441) (lf 7231979435594699227144) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 134156257230956) (lf 14564270233) (lf 14564270233)) (lf 70926889607229)) (node (node (lf 417827) (lf 95669054717996) (lf 417827) (lf 417827)) (node (lf 106115691421881) (lf 103363622961166) (lf 106115691421881) (lf 106115691421881)) (node (lf 16443547845) (lf 8707908152260916215888) (lf 16443547845) (lf 16443547845)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723173) (lf 139652204838996) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162573) (lf 7231925407792333471780) (lf 59928820162573) (lf 59928820162573)) (lf 69826572574767)) (node (node (lf 81605370723237347941498886) (lf 7527028265980833103888) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4093943829) (lf 1153037515432656952) (lf 4093943829) (lf 4093943829)) (node (lf 942163) (lf 9445795908718429044778) (lf 942163) (lf 942163)) (lf 16846315699)) (node (node (lf 10671546515) (lf 92369580261406) (lf 10671546515) (lf 10671546515)) (node (lf 4362575917) (lf 855774093314916364) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 8707800049377184710706) (lf 2056395) (lf 2056395)) (lf 115457138711701987074490430)) (node (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (node (lf 42336097181701) (lf 7674728318260832927758) (lf 42336097181701) (lf 42336097181701)) (lf 15503777959) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 10940039198) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 1004400584444756004) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472298815684) (lf 9445579732637779984420) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 132507191861423)) (node (node (lf 113811198828687) (lf 9371846788543219826704) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802102669491) (lf 78074452492296) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 130854232637496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783975)) (node (node (lf 119309428007061) (lf 8855355976573503766558) (lf 119309428007061) (lf 119309428007061)) (node (lf 69823216672815) (lf 13153894412) (lf 69823216672815) (lf 69823216672815)) (node (lf 876645) (lf 9002893914660080746552) (lf 876645) (lf 876645)) (lf 17249067249)) (node (node (lf 8486322024707295297670) (lf 864791192335286326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 97866467393556) (lf 1630279) (lf 1630279)) (lf 16175145189) (lf 3375433)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 9371873836529263165504) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 8707718968091217477652) (lf 114912455614601) (lf 114912455614601)) (lf 16846250155)) (node (node (lf 110512261177481) (lf 13690830915) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458745999) (lf 14161510460) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092016033906830) (lf 129753513033766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129722695761)) (node (node (lf 114358941237384) (lf 94568200896536) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339772715033) (lf 134149546344456) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023623) (lf 130855037943876) (lf 2023623) (lf 2023623)) (lf 1153056760913526968)) (node (node (lf 105014031999119) (lf 864783495753891880) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551833775) (lf 1153035862406725644) (lf 140200551833775) (lf 140200551833775)) (node (lf 7047258181) (lf 9445795918614033694780) (lf 7047258181) (lf 7047258181)) (lf 3408153))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 113263388508236) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 97867541135396) (lf 5302231115) (lf 5302231115)) (lf 132507057823949)) (node (node (lf 42334217707533) (lf 131954482577520) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094058533) (lf 1004417078058942514) (lf 4094058533) (lf 4094058533)) (node (lf 114912858284177) (lf 103365502009386) (lf 114912858284177) (lf 114912858284177)) (lf 141303419347153)) (node (node (lf 117108257235077) (lf 112160387203096) (lf 117108257235077) (lf 117108257235077)) (node (lf 16845889725) (lf 8560226073697495678984) (lf 16845889725) (lf 16845889725)) (node (lf 1007691) (lf 140753863966836) (lf 1007691) (lf 1007691)) (lf 70926889361469)) (node (node (lf 1466531) (lf 112161729380396) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 134149948997646) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 9445804936808404729936) (lf 1892455) (lf 1892455)) (lf 3457325))) (node (node (node (lf 1006706695) (lf 3506557) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 17046683772) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 6936804524210208047140) (lf 114912724082885) (lf 114912724082885)) (lf 69826438291535)) (node (node (lf 87420906365063) (lf 756683910557270032) (lf 87420906365063) (lf 87420906365063)) (node (lf 11363716799950966112276) (lf 1153037515701092412) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1728659) (lf 114361155321906) (lf 1728659) (lf 1728659)) (lf 8389566565)) (node (node (lf 12282159239) (lf 6715398556030482104350) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 11140382732) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 9445831941913494585394) (lf 8389369941) (lf 8389369941)) (lf 141304358887615)) (node (node (lf 88859811084653856798556166) (lf 109962840309806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 6567779561946705330196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13282160193960349040712) (lf 3506487))) (node (node (node (lf 40134926016521) (lf 13087604776) (lf 40134926016521) (lf 40134926016521)) (node (lf 61027123585063) (lf 1004407181514620964) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465358) (lf 9445615761434799013924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773452495)) (node (node (lf 7600842271574581174410) (lf 131951059927056) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 101717107859607) (lf 6936642379230459625480) (lf 101717107859607) (lf 101717107859607)) (node (lf 974937) (lf 107764756545596) (lf 974937) (lf 974937)) (lf 16577896681)) (node (node (lf 972878684850667668) (lf 131951999451166) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575599) (lf 15972810764) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 9003074058645175894072) (lf 1990885) (lf 1990885)) (lf 3162371)) (node (node (lf 57727112241189) (lf 113261912113206) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 114359142055956) (lf 15503794375) (lf 15503794375)) (lf 15638241449) (lf 3391821)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 1044928033423917192) (lf 131954281152576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455598217) (lf 9445831925420820168724) (lf 114912455598217) (lf 114912455598217)) (lf 68727060930667)) (node (node (lf 7379454313395251101828) (lf 13825761358) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176664260750) (lf 14161576004) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523155985) (lf 9002839861568947552294) (lf 44535523155985) (lf 44535523155985)) (lf 13577380161132323242088)) (node (node (lf 1204243) (lf 95667712540696) (lf 1204243) (lf 1204243)) (node (lf 106115288719529) (lf 7231952413996934955016) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777753) (lf 129756331606096) (lf 1777753) (lf 1777753)) (lf 1153055660596461752)) (node (node (lf 999903581552427150) (lf 900812292772921384) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 6125057700878335901710) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 9003074061943710777406) (lf 6778560549) (lf 6778560549)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3506545) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 13691224140) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 107763145932836) (lf 15772278987) (lf 15772278987)) (lf 1080994218402152652)) (node (node (lf 9887797121270329483274) (lf 83572547584016) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7852154917) (lf 1153037515030003762) (lf 7852154917) (lf 7852154917)) (node (lf 132505178579089) (lf 127554758180906) (lf 132505178579089) (lf 132505178579089)) (lf 1153054011731837136)) (node (node (lf 2080579607) (lf 954846692208443416) (lf 2080579607) (lf 2080579607)) (node (lf 12819259563) (lf 9445795890026731372552) (lf 12819259563) (lf 12819259563)) (node (lf 1827037) (lf 9002839868166017318962) (lf 1827037) (lf 1827037)) (lf 114852675792889672658288700)) (node (node (lf 95119098552453) (lf 131952938975276) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441922744) (lf 8707691943194918322190) (lf 140750441922744) (lf 140750441922744)) (lf 16040927463) (lf 3457327))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674276) (lf 1826828) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 8707691955289546227748) (lf 130306155323589) (lf 130306155323589)) (lf 140203907735787)) (node (node (lf 113810124972175) (lf 95667175669776) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638307680295) (lf 1153055659991761012) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 134152364916786) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134706416615636)) (node (node (lf 31337759285257) (lf 100066161770526) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 882798990016725004) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 8707709980683172020280) (lf 1810637) (lf 1810637)) (lf 9445881521099197104318)) (node (node (lf 100616656707719) (lf 131953073193006) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111478853765) (lf 7674584206371291693076) (lf 117111478853765) (lf 117111478853765)) (lf 13282160193960348811304) (lf 3408193))) (node (node (node (lf 84122371432583) (lf 1080971124496269356) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328850567594852390) (lf 1062972118612672548) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912858300559) (lf 9445777891021384646692) (lf 114912858300559) (lf 114912858300559)) (lf 9372026984762366017710)) (node (node (lf 9346855575561) (lf 9372026932528314974224) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 91268592222216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038938879508502) (lf 130854501072956) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577798329)) (node (node (lf 2080595987) (lf 94569274638376) (lf 2080595987) (lf 2080595987)) (node (lf 106115691372703) (lf 1098976173398310924) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990887) (lf 9445588753031174275132) (lf 1990887) (lf 1990887)) (lf 3293443)) (node (node (lf 31338833158153) (lf 139650191573046) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503777927) (lf 134150351650836) (lf 15503777927) (lf 15503777927)) (lf 15638012073) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 9372026958916594040896) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 7231871364596804927524) (lf 128107132035209) (lf 128107132035209)) (lf 62129722466349)) (node (node (lf 1138699) (lf 16107044899) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 15839420524) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 9445579733737291612198) (lf 62127843418185) (lf 62127843418185)) (lf 13577380161132188991568)) (node (node (lf 12013723795) (lf 7379562404179991855128) (lf 12013723795) (lf 12013723795)) (node (lf 12416639145) (lf 8560136001704948105224) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 129757942218856) (lf 14564368585) (lf 14564368585)) (lf 17114816747)) (node (node (lf 4362280977) (lf 116559507521576) (lf 4362280977) (lf 4362280977)) (node (lf 4362575929) (lf 91268994875406) (lf 4362575929) (lf 4362575929)) (node (lf 15638241445) (lf 9002947964452679057476) (lf 15638241445) (lf 15638241445)) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898317) (lf 13825441870) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 134151425392676) (lf 1679437) (lf 1679437)) (lf 1067481769849749676)) (node (node (lf 25840603766799) (lf 9371657637358869921808) (lf 25840603766799) (lf 25840603766799)) (node (lf 7852236857) (lf 1004407182856798264) (lf 7852236857) (lf 7852236857)) (node (lf 1080978823360118928) (lf 7010591503803715354666) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 111830139851395719213236274)) (node (node (lf 10268893331) (lf 6420223629252828135454) (lf 10268893331) (lf 10268893331)) (node (lf 137451705696426) (lf 9932275724) (lf 137451705696426) (lf 137451705696426)) (node (lf 1827019) (lf 8781496953679609561138) (lf 1827019) (lf 1827019)) (lf 2089087)) (node (node (lf 1026915284316102818) (lf 100067235512366) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630403) (lf 8781496933888400261134) (lf 1630403) (lf 1630403)) (lf 16577847527) (lf 3424565))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961380) (lf 1153044110086504468) (lf 129754989961380) (lf 129754989961380)) (node (lf 990906280989769924) (lf 7231970443788607258660) (lf 990906280989769924) (lf 990906280989769924)) (lf 132507192058063)) (node (node (lf 113811198697611) (lf 8855301925681393827856) (lf 113811198697611) (lf 113811198697611)) (node (lf 93696104730989123407757334) (lf 846751500762972168) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 107764488110136) (lf 134705007206597) (lf 134705007206597)) (lf 2023655)) (node (node (lf 101715094462613) (lf 8855301933377975222302) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356146207) (lf 11945787404) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827023) (lf 8707718987882426777656) (lf 1827023) (lf 1827023)) (lf 70927023841393)) (node (node (lf 6715398561535624495238) (lf 9372026949020989390894) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7822338331541218279556) (lf 91269397528596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132506789404841) (lf 3178821))) (node (node (node (lf 110511187370119) (lf 12215148598) (lf 110511187370119) (lf 110511187370119)) (node (lf 96218744414351) (lf 1153044111160246308) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717255) (lf 93469628776486) (lf 131405532717255) (lf 131405532717255)) (lf 9372022478413690945710)) (node (node (lf 44531361898505) (lf 711652312329994264) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651826838) (lf 101164197019656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023641) (lf 114361960628286) (lf 2023641) (lf 2023641)) (lf 16443580633)) (node (node (lf 1802388) (lf 9371729708147047514152) (lf 1802388) (lf 1802388)) (node (lf 140200686117023) (lf 882808885621522444) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925315) (lf 9002893916859104002108) (lf 1925315) (lf 1925315)) (lf 3211529)) (node (node (lf 101716168335525) (lf 112163071557696) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874309) (lf 9002812830075578630164) (lf 57729796874309) (lf 57729796874309)) (lf 7449960491) (lf 3391829))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 128104447402121) (lf 113262583201856) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 7231970434992514236436) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16846282987)) (node (node (lf 110512261111941) (lf 13087801408) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015105872015) (lf 14966734898) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 107763280150566) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 70926084202601)) (node (node (lf 114908697059465) (lf 92369177608216) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655833) (lf 127552476479496) (lf 3825655833) (lf 3825655833)) (node (lf 1827015) (lf 114362363281476) (lf 1827015) (lf 1827015)) (lf 17248755897)) (node (node (lf 1302559) (lf 7527136365566029725736) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 1062953972912341004) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 9445669817824467091516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293453))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 131954818023496) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443769480) (lf 7674611236765148987428) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 110016824881924623227781164)) (node (node (lf 13624500363) (lf 1597564) (lf 13624500363) (lf 13624500363)) (node (lf 3825623077) (lf 17181696128) (lf 3825623077) (lf 3825623077)) (node (lf 132505178595533) (lf 9002947947960004640806) (lf 132505178595533) (lf 132505178595533)) (lf 141303419363537)) (node (node (lf 14295408787) (lf 7822320290746845429784) (lf 14295408787) (lf 14295408787)) (node (lf 864792845495894168) (lf 7674728314962298044424) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777817) (lf 140753327095916) (lf 1777817) (lf 1777817)) (lf 70926889558125)) (node (node (lf 1351843) (lf 100067101294636) (lf 1351843) (lf 1351843)) (node (lf 141300197744829) (lf 104463134605326) (lf 141300197744829) (lf 141300197744829)) (node (lf 16443547813) (lf 9003056057440805912656) (lf 16443547813) (lf 16443547813)) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 1080980467123880020) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 8781451909986754379812) (lf 59928551661581) (lf 59928551661581)) (lf 62129856700463)) (node (node (lf 87420906365067) (lf 7600815242275805528080) (lf 87420906365067) (lf 87420906365067)) (node (lf 7852236837) (lf 1153044112502423608) (lf 7852236837) (lf 7852236837)) (node (lf 1745107) (lf 101167015591986) (lf 1745107) (lf 1745107)) (lf 9224480056519836713138)) (node (node (lf 12282159251) (lf 756691607138664478) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 936838887815544844) (lf 8389140541) (lf 8389140541)) (node (lf 1126021967398977738) (lf 9445669812326908952626) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 115457101795695841518534718)) (node (node (lf 30239724216359) (lf 8855301942174068244526) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412128261) (lf 9003074035555431710734) (lf 46734412128261) (lf 46734412128261)) (lf 9076870068535266164902) (lf 3408183))) (node (node (node (lf 1122313) (lf 13087522846) (lf 1122313) (lf 1122313)) (node (lf 61027123585067) (lf 950360687451242532) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028331806735) (lf 7231979450987862016036) (lf 61028331806735) (lf 61028331806735)) (lf 140203773485263)) (node (node (lf 6420178585566483398790) (lf 112159850332176) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015777091751) (lf 6936615357632695353352) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 134152767569976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783927)) (node (node (lf 119309428007049) (lf 918821193724297246) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216672799) (lf 13959299084) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 8781587028970692018232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249067201)) (node (node (lf 1384489) (lf 9371810780636921724982) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 101165002326036) (lf 5302198343) (lf 5302198343)) (lf 132506789388489) (lf 3408201)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 116561118134336) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 9445588731040941719572) (lf 128106595147913) (lf 128106595147913)) (lf 15772246187)) (node (node (lf 110512261243017) (lf 13691805772) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780147877691534) (lf 14966816828) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712209) (lf 134151559610406) (lf 1712209) (lf 1712209)) (lf 70926084186193)) (node (node (lf 13959831694) (lf 7084333434206809341976) (lf 13959831694) (lf 13959831694)) (node (lf 4362543145) (lf 140746616209416) (lf 4362543145) (lf 4362543145)) (node (lf 1630359) (lf 134153572876356) (lf 1630359) (lf 1630359)) (lf 1153056760913395896)) (node (node (lf 122056462221454) (lf 9371810772940340330536) (lf 122056462221454) (lf 122056462221454)) (node (lf 140200551833759) (lf 1153051255569743884) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258149) (lf 9445831947411052724284) (lf 7047258149) (lf 7047258149)) (lf 3490073))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 11745452171) (lf 9371873843126332932172) (lf 11745452171) (lf 11745452171)) (node (lf 13893214411) (lf 101166076067876) (lf 13893214411) (lf 13893214411)) (lf 132507057823917)) (node (node (lf 9887652990688889487364) (lf 6420151563962208682000) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4094058517) (lf 1062972119552196658) (lf 4094058517) (lf 4094058517)) (node (lf 132505178595473) (lf 104465013653546) (lf 132505178595473) (lf 132505178595473)) (lf 141303419314385)) (node (node (lf 14295408773) (lf 918817895189413912) (lf 14295408773) (lf 14295408773)) (node (lf 12685041835) (lf 8707800026287440527368) (lf 12685041835) (lf 12685041835)) (node (lf 614427) (lf 6936804531906789441586) (lf 614427) (lf 614427)) (lf 68727329366077)) (node (node (lf 1351717) (lf 113261241024556) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 140747018862606) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 9445831958406169002064) (lf 7449944167) (lf 7449944167)) (lf 3359023))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884139) (lf 14966390792) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306155323595) (lf 7010591500505180471332) (lf 130306155323595) (lf 130306155323595)) (lf 61029808201775)) (node (node (lf 96216999387271) (lf 9371702673355143708688) (lf 96216999387271) (lf 96216999387271)) (node (lf 11363716799950965997588) (lf 1099008065611399276) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1744981) (lf 127555295051826) (lf 1744981) (lf 1744981)) (lf 8389566549)) (node (node (lf 6715326495144419672198) (lf 7822203200455068467230) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1581245) (lf 11408850956) (lf 1581245) (lf 1581245)) (node (lf 8389369933) (lf 7010609525898806263864) (lf 8389369933) (lf 8389369933)) (lf 140204578824383)) (node (node (lf 88859811120682653817520134) (lf 112161863598126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 6789140490831622602772) (lf 117111747322053) (lf 117111747322053)) (lf 13282160193960349040680) (lf 3522871))) (node (node (node (lf 40134926082057) (lf 918841537910636588) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 1004410480049553444) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 8560226089090658467876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773452463)) (node (node (lf 7600842271574581174406) (lf 9664692240) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 135802102669479) (lf 90169080578056) (lf 135802102669479) (lf 135802102669479)) (node (lf 729111) (lf 114361826410556) (lf 729111) (lf 729111)) (lf 16577896633)) (node (node (lf 7969822186296669536392) (lf 10604216350) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575583) (lf 16375513100) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 9445831945212029468728) (lf 1876163) (lf 1876163)) (lf 3187075)) (node (node (lf 31338833174537) (lf 116560447045686) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 127553281785876) (lf 13490512007) (lf 13490512007)) (lf 16175145161) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 12885917760) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502109321) (lf 91270471270436) (lf 119310502109321) (lf 119310502109321)) (lf 68727060930661)) (node (node (lf 7379454317793297612932) (lf 13826023502) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176664227982) (lf 14966882372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434569) (lf 7231970444888118886438) (lf 62127843434569) (lf 62127843434569)) (lf 13577312605488510992464)) (node (node (lf 3422724115) (lf 783709906368053272) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719513) (lf 8560117987306438590472) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385289) (lf 130855843250256) (lf 5973385289) (lf 5973385289)) (lf 2056315)) (node (node (lf 2080579601) (lf 9371846801737359360040) (lf 2080579601) (lf 2080579601)) (node (lf 4362592317) (lf 90169483231246) (lf 4362592317) (lf 4362592317)) (node (lf 15906709733) (lf 9445804926912800079934) (lf 15906709733) (lf 15906709733)) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898341) (lf 139651667968076) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197963) (lf 114360215797796) (lf 13893197963) (lf 13893197963)) (lf 1080994218402152620)) (node (node (lf 9887797121270128132100) (lf 684626316519211024) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852154901) (lf 1153044112099770418) (lf 7852154901) (lf 7852154901)) (node (lf 132505178546321) (lf 129753781469226) (lf 132505178546321) (lf 132505178546321)) (lf 1153054011731804368)) (node (node (lf 3691192343) (lf 131951596797976) (lf 3691192343) (lf 3691192343)) (node (lf 16845889707) (lf 9445831918823750402056) (lf 16845889707) (lf 16845889707)) (node (lf 1810643) (lf 9445561725935851864114) (lf 1810643) (lf 1810643)) (lf 114852675792889672121417788)) (node (node (lf 125905692598437) (lf 11543740460) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441906360) (lf 8781478919489890746382) (lf 140750441906360) (lf 140750441906360)) (lf 16577798375) (lf 3506479))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 129753983303844) (lf 140752454680588) (lf 129753983303844) (lf 129753983303844)) (node (lf 130306960662733) (lf 8781478931584518651940) (lf 130306960662733) (lf 130306960662733)) (lf 132507192090831)) (node (node (lf 113811198713999) (lf 100065222246416) (lf 113811198713999) (lf 113811198713999)) (node (lf 93694038668630720082395158) (lf 738665108095467528) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632852) (lf 140749434781746) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523800631)) (node (node (lf 3825410057) (lf 9371765731446508404766) (lf 3825410057) (lf 3825410057)) (node (lf 35738356211759) (lf 936842186350477324) (lf 35738356211759) (lf 35738356211759)) (node (lf 778319) (lf 8781496956978144444472) (lf 778319) (lf 778319)) (lf 9445881518900173848766)) (node (node (lf 127005875314855) (lf 11677958190) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377247941) (lf 8560027921910960783380) (lf 125908377247941) (lf 125908377247941)) (lf 13282160193960214593576) (lf 3473729))) (node (node (node (lf 92918464454791) (lf 107213927448620) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142328850567594852366) (lf 1098994318561935396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405666967751) (lf 9003074047650059616292) (lf 131405666967751) (lf 131405666967751)) (lf 8855513644349823500462)) (node (node (lf 1140973581) (lf 1143993478646038544) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651925158) (lf 6936723444023752441864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777875) (lf 134153036005436) (lf 1777875) (lf 1777875)) (lf 17248985321)) (node (node (lf 2080595979) (lf 6715398561528040243240) (lf 2080595979) (lf 2080595979)) (node (lf 140200686117047) (lf 846777889042399244) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892547) (lf 7674728343549600366652) (lf 1892547) (lf 1892547)) (lf 3514795)) (node (node (lf 57728185999397) (lf 109964048269376) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 140747421515796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8855486620552901755048) (lf 3490127)))) (node (node (node (node (lf 1335435) (lf 3228009) (lf 1335435) (lf 1335435)) (node (lf 25841543503883) (lf 1144019866925105216) (lf 25841543503883) (lf 25841543503883)) (node (lf 8560262142083443769540) (lf 9445480653445977653284) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68726792429645)) (node (node (lf 1006739467) (lf 16107462768) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 15973736558) (lf 16308953267) (lf 16308953267)) (node (lf 44535388905489) (lf 7231979452087373643814) (lf 44535388905489) (lf 44535388905489)) (lf 132507192107241)) (node (node (lf 945853788350218387) (lf 7822284261949826400280) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12416639129) (lf 8707709954294892953608) (lf 12416639129) (lf 12416639129)) (node (lf 1777877) (lf 130857453863016) (lf 1777877) (lf 1777877)) (lf 2089211)) (node (node (lf 303139) (lf 131952670539816) (lf 303139) (lf 303139)) (node (lf 8657575997) (lf 8781397854696597929998) (lf 8657575997) (lf 8657575997)) (node (lf 16443613413) (lf 9445669822222513602628) (lf 16443613413) (lf 16443613413)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723179) (lf 139651802185806) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551710789) (lf 140748495257636) (lf 59928551710789) (lf 59928551710789)) (lf 1080994217999302828)) (node (node (lf 43432789811215) (lf 6420223621556246741008) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825508373) (lf 1004417078461595704) (lf 3825508373) (lf 3825508373)) (node (lf 1080978823360086160) (lf 8707709972986590625834) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16846332147)) (node (node (lf 10671562903) (lf 6715371534432717832222) (lf 10671562903) (lf 10671562903)) (node (lf 137451571396778) (lf 765702099425329164) (lf 137451571396778) (lf 137451571396778)) (node (lf 2056415) (lf 9002857882564526833714) (lf 2056415) (lf 2056415)) (lf 115457138711704186634747998)) (node (node (lf 8412490009117514285188) (lf 7527136368864564609070) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 9002857862773317533710) (lf 1663171) (lf 1663171)) (lf 16040911047) (lf 3473717))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 14161313828) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 8707709969688055742500) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132507192058031)) (node (node (lf 96217938911367) (lf 9371810759746200797200) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015777091763) (lf 936823494652559368) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704470204565) (lf 114361557975096) (lf 134704470204565) (lf 134704470204565)) (lf 2023607)) (node (node (lf 101715094462601) (lf 864777998195752990) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956079) (lf 12348489740) (lf 69823350956079) (lf 69823350956079)) (node (lf 2089183) (lf 8781505964177399201848) (lf 2089183) (lf 2089183)) (lf 70927023841345)) (node (node (lf 8486322024707362447522) (lf 7527136373262611120182) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412634141899923931268) (lf 6936723450620822208532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257865) (lf 3195205))) (node (node (node (lf 110512261111943) (lf 13087719478) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384971431) (lf 14966636582) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813078204559) (lf 97867675353126) (lf 113813078204559) (lf 113813078204559)) (lf 1974385)) (node (node (lf 1140957193) (lf 6420223625954293252120) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 103363220307976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 127556100358206) (lf 1777815) (lf 1777815)) (lf 16443580601)) (node (node (lf 14765490324) (lf 7084369471799921393704) (lf 14765490324) (lf 14765490324)) (node (lf 12819292335) (lf 1044938474622779404) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 9445615774628938547260) (lf 1925283) (lf 1925283)) (lf 3293449)) (node (node (lf 92919941079177) (lf 8855355995265201438784) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 9445534687845413175316) (lf 44535120437257) (lf 44535120437257)) (lf 16040960235) (lf 3424597))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168319113) (lf 8855365002464456196160) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485861384) (lf 8560136008302017871892) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040943819)) (node (node (lf 92919001391241) (lf 13423370312) (lf 92919001391241) (lf 92919001391241)) (node (lf 131404458746023) (lf 14161477688) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297806) (lf 114360350015526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856913489)) (node (node (lf 9731948680) (lf 756688308603781144) (lf 9731948680) (lf 9731948680)) (node (lf 35737953558569) (lf 129751499767816) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023647) (lf 127556503011396) (lf 2023647) (lf 2023647)) (lf 15638143161)) (node (node (lf 4228112399) (lf 7822284270745919422504) (lf 4228112399) (lf 4228112399)) (node (lf 17114325151) (lf 1153029265336860684) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 9445777904215524180028) (lf 7315726437) (lf 7315726437)) (lf 3211535))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 96218878664843) (lf 13422788680) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560262142083443753096) (lf 8707628904894762926116) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057873101)) (node (node (lf 111062084075659) (lf 17046986878) (lf 111062084075659) (lf 111062084075659)) (node (lf 3825623061) (lf 950360688390766642) (lf 3825623061) (lf 3825623061)) (node (lf 114912858316945) (lf 97867943788586) (lf 114912858316945) (lf 114912858316945)) (lf 141303419347177)) (node (node (lf 10268876933) (lf 109961363914776) (lf 10268876933) (lf 10268876933)) (node (lf 12819341491) (lf 9002893888271801679880) (lf 12819341491) (lf 12819341491)) (node (lf 1007709) (lf 134156391448686) (lf 1007709) (lf 1007709)) (lf 70926889558077)) (node (node (lf 1368227) (lf 105564659515436) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 107761669537806) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 9003074071839315427408) (lf 15369543845) (lf 15369543845)) (lf 3195179))) (node (node (node (lf 882795696851320965) (lf 3441021) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 59927477723149) (lf 16107143280) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947140) (lf 9002812838871671652388) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826438324303)) (node (node (lf 96216999387275) (lf 7822176171160722800656) (lf 96216999387275) (lf 96216999387275)) (node (lf 7852236821) (lf 950363987596787772) (lf 7852236821) (lf 7852236821)) (node (lf 1728707) (lf 103366038880306) (lf 1728707) (lf 1728707)) (lf 2007157)) (node (node (lf 10671546503) (lf 9371702681051725103134) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311917) (lf 1062939679260966924) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810525) (lf 9003074055346641010738) (lf 1810525) (lf 1810525)) (lf 141304358985975)) (node (node (lf 30239724199943) (lf 864786794288775214) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681079912863791333380) (lf 9445804900524521013262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1908841) (lf 3424567))) (node (node (node (lf 22541666230281) (lf 89620801880094) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049810447) (lf 1004403882979688484) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 8707718976887310499876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203773485231)) (node (node (lf 7600770206283894702214) (lf 113259361976336) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015777091735) (lf 7674485120582419595272) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 140749837434936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577781943)) (node (node (lf 828746454143238280) (lf 113260301500446) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823216607263) (lf 15570108428) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892581) (lf 9002947957855609290808) (lf 1892581) (lf 1892581)) (lf 17248952513)) (node (node (lf 31338833174565) (lf 109963377180726) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302181895) (lf 103364025614356) (lf 5302181895) (lf 5302181895)) (lf 132506789388457) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 8855392024062220468288) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119311039013061) (lf 9445669795834234535956) (lf 119311039013061) (lf 119311039013061)) (lf 9224444023324234301610)) (node (node (lf 6198790635083801870468) (lf 1080976073842098252) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071961176664260774) (lf 14161526846) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523156041) (lf 140748629475366) (lf 44535523156041) (lf 44535523156041)) (lf 70926084153425)) (node (node (lf 114358941237384) (lf 7379481339386699038744) (lf 114358941237384) (lf 114358941237384)) (node (lf 4362543129) (lf 6789203534629336137736) (lf 4362543129) (lf 4362543129)) (node (lf 2023575) (lf 140750642741316) (lf 2023575) (lf 2023575)) (lf 1108019664322756792)) (node (node (lf 122058542669974) (lf 7822320299542938452008) (lf 122058542669974) (lf 122058542669974)) (node (lf 140200551768223) (lf 6051198666989325418510) (lf 140200551768223) (lf 140200551768223)) (node (lf 7315693637) (lf 7674728344649111994430) (lf 7315693637) (lf 7315693637)) (lf 3522841))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 116561923440716) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 103365099356196) (lf 15772262603) (lf 15772262603)) (lf 132507057627309)) (node (node (lf 9887797105876965343236) (lf 7084234350616960499728) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7852236851) (lf 1098994319501459506) (lf 7852236851) (lf 7852236851)) (node (lf 132505178579145) (lf 107763548586026) (lf 132505178579145) (lf 132505178579145)) (lf 1153054011731837160)) (node (node (lf 954846693886673028) (lf 113259898847256) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16845873331) (lf 9445669789237164769288) (lf 16845873331) (lf 16845873331)) (node (lf 1007643) (lf 7674674294856513683506) (lf 1007643) (lf 1007643)) (lf 114852675792889672658419804)) (node (node (lf 3020234789) (lf 116559775957036) (lf 3020234789) (lf 3020234789)) (node (lf 1153027620231151800) (lf 8781451897892126474254) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 9445804952201567518828) (lf 7047274535) (lf 7047274535)) (lf 3408175))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 1004400582565707784) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 7231952429390097743908) (lf 130305886871749) (lf 130305886871749)) (lf 69826438094895)) (node (node (lf 113809185431687) (lf 94567664025616) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 1099008066416705644) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 129754318340146) (lf 64327135043605) (lf 64327135043605)) (lf 16443662549)) (node (node (lf 1253401) (lf 95668115193886) (lf 1253401) (lf 1253401)) (node (lf 1548461) (lf 846770192460890124) (lf 1548461) (lf 1548461)) (node (lf 14832804045) (lf 7231970454783723536440) (lf 14832804045) (lf 14832804045)) (lf 9445881521099734106334)) (node (node (lf 100617059377319) (lf 113261375242286) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 6936714443421567451156) (lf 125907840344261) (lf 125907840344261)) (lf 108807456308923179341512744) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 11544059948) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61027123585039) (lf 950373881590972452) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644899552838074382) (lf 8707800041680603316260) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140203773255855)) (node (node (lf 7600842271574514024582) (lf 139647641436176) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 135802505322675) (lf 6789140484234552836104) (lf 135802505322675) (lf 135802505322675)) (node (lf 974919) (lf 127555966140476) (lf 974919) (lf 974919)) (lf 17249001705)) (node (node (lf 972878684850667656) (lf 139648580960286) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114341567) (lf 17180917772) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 7231979464182001549372) (lf 1876131) (lf 1876131)) (lf 3195139)) (node (node (lf 57728185999399) (lf 131953610063926) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503843527) (lf 129752305074196) (lf 15503843527) (lf 15503843527)) (lf 16175145129) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468488) (lf 139650862661696) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595131529) (lf 6789149506826970382372) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930637)) (node (node (lf 7379454317793767399558) (lf 14228414548) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1466419) (lf 14966980688) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 8560136018197622521894) (lf 44535523123217) (lf 44535523123217)) (lf 13577380161132323242064)) (node (node (lf 10134659219) (lf 7084369463003828371480) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 7231970428395444469768) (lf 12953526455) (lf 12953526455)) (node (lf 5973385241) (lf 134154378182736) (lf 5973385241) (lf 5973385241)) (lf 8523849851)) (node (node (lf 4362330137) (lf 112161460944936) (lf 4362330137) (lf 4362330137)) (node (lf 4362592313) (lf 7231862345302922264590) (lf 4362592313) (lf 4362592313)) (node (lf 16443580645) (lf 9445831948510564352062) (lf 16443580645) (lf 16443580645)) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3424627) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 116562057658446) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 127554355527716) (lf 15772246155) (lf 15772246155)) (lf 8855504637150434525356)) (node (node (lf 9887797121270329483268) (lf 6198817656675055681552) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4094107685) (lf 950362887816708152) (lf 4094107685) (lf 4094107685)) (node (lf 1080978823360118984) (lf 134151828045866) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1153054011597586640)) (node (node (lf 3691241495) (lf 10201563160) (lf 3691241495) (lf 3691241495)) (node (lf 104466222563498) (lf 9529573388) (lf 104466222563498) (lf 104466222563498)) (node (lf 1810635) (lf 7231970451485188653106) (lf 1810635) (lf 1810635)) (lf 114852565098911132447113276)) (node (node (lf 125905424130181) (lf 139649520484396) (lf 125905424130181) (lf 125905424130181)) (node (lf 565315) (lf 9002839848374808018958) (lf 565315) (lf 565315)) (lf 15638257863) (lf 3522863))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 129754989961386) (lf 14966439950) (lf 129754989961386) (lf 129754989961386)) (node (lf 130306960629957) (lf 9002839860469435924516) (lf 130306960629957) (lf 130306960629957)) (lf 132507192090799)) (node (node (lf 96217938911371) (lf 7379562399781945344016) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 9126903816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 103366441533496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023667)) (node (node (lf 84628054252196339615170568) (lf 7527136360068471586846) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356211743) (lf 1062942977795899404) (lf 35738356211743) (lf 35738356211743)) (node (lf 1040479) (lf 9002857885863061717048) (lf 1040479) (lf 1040479)) (lf 9408965512754617893054)) (node (node (lf 100617059360903) (lf 139649654702126) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840311429) (lf 9002749779680795328532) (lf 125907840311429) (lf 125907840311429)) (lf 16175145191) (lf 3522881))) (node (node (node (lf 110510650499207) (lf 11678277678) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567594819598) (lf 1099000915631702052) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912858267791) (lf 9445795905419894161444) (lf 114912858267791) (lf 114912858267791)) (lf 9372026984762365821102)) (node (node (lf 44531361898509) (lf 7084261376612771282968) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 93467615510536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827033) (lf 140750105870396) (lf 1827033) (lf 1827033)) (lf 17248985305)) (node (node (lf 14832607381) (lf 7379481348182792060968) (lf 14832607381) (lf 14832607381)) (node (lf 106115691307167) (lf 855785088431357964) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892515) (lf 8560172059089269456956) (lf 1892515) (lf 1892515)) (lf 3547567)) (node (node (lf 57727112224777) (lf 8855337980866691924032) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 6789203541226405904404) (lf 1646665) (lf 1646665)) (lf 7449976939) (lf 3539279)))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 58827026571307) (lf 112163608428616) (lf 58827026571307) (lf 58827026571307)) (node (lf 7969930299079227113608) (lf 93469494558756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68726792233005)) (node (node (lf 2885787659) (lf 16107044931) (lf 2885787659) (lf 2885787659)) (node (lf 16308920467) (lf 16376291444) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418129) (lf 8781505954281794551846) (lf 62127843418129) (lf 62127843418129)) (lf 141303419363565)) (node (node (lf 1220629) (lf 105563317338136) (lf 1220629) (lf 1220629)) (node (lf 12953526441) (lf 9002857859474782650376) (lf 12953526441) (lf 12953526441)) (node (lf 14564368537) (lf 140753058660456) (lf 14564368537) (lf 14564368537)) (lf 2056435)) (node (node (lf 319523) (lf 11275305000) (lf 319523) (lf 319523)) (node (lf 8657575993) (lf 9002758783581515202574) (lf 8657575993) (lf 8657575993)) (node (lf 15906676933) (lf 9003074065242245660740) (lf 15906676933) (lf 15906676933)) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 131955623329876) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 6789203550022498926628) (lf 59928820162629) (lf 59928820162629)) (lf 1957999)) (node (node (lf 43433863553039) (lf 7084306408210998558736) (lf 43433863553039) (lf 43433863553039)) (node (lf 7852204069) (lf 1098994319904112696) (lf 7852204069) (lf 7852204069)) (node (lf 1080978823225868432) (lf 8707718980185845383210) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16443662515)) (node (node (lf 10268893319) (lf 7084306415907579953182) (lf 10268893319) (lf 10268893319)) (node (lf 137451705614506) (lf 11006148620) (lf 137451705614506) (lf 137451705614506)) (node (lf 1728715) (lf 9445588747533616136242) (lf 1728715) (lf 1728715)) (lf 115457138711704186634616894)) (node (node (lf 1026913085091496068) (lf 7600923345159537033262) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1613893) (lf 9445579720543152078862) (lf 1613893) (lf 1613893)) (lf 16040911015) (lf 3506485))) (node (node (node (lf 11208417415) (lf 10939990040) (lf 11208417415) (lf 11208417415)) (node (lf 34637770743847) (lf 14966620196) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062970472298815690) (lf 8781496945983028166692) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 140203907735759)) (node (node (lf 113810124955783) (lf 7822320286348798918672) (lf 113810124955783) (lf 113810124955783)) (node (lf 101717107957927) (lf 1098953083653816328) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 127555697705016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114783987)) (node (node (lf 101715094446217) (lf 109961766567966) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956063) (lf 12616957964) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 9002866893062316474424) (lf 1826975) (lf 1826975)) (lf 70927023743041)) (node (node (lf 8486285992611741450374) (lf 7822284278442500816950) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 93468420816916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257833) (lf 3227973))) (node (node (node (lf 84122371432581) (lf 12885426211) (lf 84122371432581) (lf 84122371432581)) (node (lf 105015105904783) (lf 14161362986) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532717199) (lf 101166210285606) (lf 131405532717199) (lf 131405532717199)) (lf 62129856946281)) (node (node (lf 44531361882121) (lf 6715371531134182948888) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 104462731952136) (lf 1515577) (lf 1515577)) (node (lf 1728711) (lf 129755123646526) (lf 1728711) (lf 1728711)) (lf 16443449529)) (node (node (lf 1802428) (lf 100066832859176) (lf 1802428) (lf 1802428)) (node (lf 12819292319) (lf 1062952873400696844) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 8560226102284798001212) (lf 1990851) (lf 1990851)) (lf 3178765)) (node (node (lf 128104447402149) (lf 918839885421969472) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 6936804515414115024916) (lf 57729259970569) (lf 57729259970569)) (lf 16846266603) (lf 3473749))))) (node (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 927847084676726848) (lf 128105521160357) (lf 128105521160357)) (node (lf 110514274869385) (lf 9002857866071852417044) (lf 110514274869385) (lf 110514274869385)) (lf 16040943787)) (node (node (lf 110511187435657) (lf 13691543628) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384938639) (lf 14966784056) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 127554489745446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 70926084186217)) (node (node (lf 114358941237384) (lf 9371702677753190219800) (lf 114358941237384) (lf 114358941237384)) (node (lf 35737953558553) (lf 130851011411976) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826967) (lf 129755526299716) (lf 1826967) (lf 1826967)) (lf 1153056760913527000)) (node (node (lf 86441664369572064459407374) (lf 105564391079976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015642808479) (lf 1062963868517138444) (lf 105015642808479) (lf 105015642808479)) (node (lf 7852597349) (lf 9003074060844199149628) (lf 7852597349) (lf 7852597349)) (lf 3375385))) (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 139651399532616) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 9445498667844487168036) (lf 1663051) (lf 1663051)) (lf 132507057873069)) (node (node (lf 42332338626571) (lf 17047249022) (lf 42332338626571) (lf 42332338626571)) (node (lf 7852204083) (lf 1004403883919212594) (lf 7852204083) (lf 7852204083)) (node (lf 132505178595529) (lf 101166478721066) (lf 132505178595529) (lf 132505178595529)) (lf 132507057856721)) (node (node (lf 14295441557) (lf 9371846792941266337816) (lf 14295441557) (lf 14295441557)) (node (lf 12819341483) (lf 9445615746041636225032) (lf 12819341483) (lf 12819341483)) (node (lf 761883) (lf 140753461313646) (lf 761883) (lf 761883)) (lf 70926889492541)) (node (node (lf 1400995) (lf 109962706092076) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 129751902421006) (lf 141300197728441) (lf 141300197728441)) (node (lf 9003074085041038983332) (lf 9445795929609149972560) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244331))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 11068532865973856059428) (lf 139654083887216) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827939109294114897932) (lf 9445534696641506197540) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 61030076637231)) (node (node (lf 113809185431691) (lf 92368640737296) (lf 113809185431691) (lf 113809185431691)) (node (lf 7852040213) (lf 1098994320172548156) (lf 7852040213) (lf 7852040213)) (node (lf 1990867) (lf 107764085456946) (lf 1990867) (lf 1990867)) (lf 8389566579)) (node (node (lf 12282224791) (lf 94568603549726) (lf 12282224791) (lf 12282224791)) (node (lf 8389107757) (lf 1153011673150554124) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 9445795913116475555890) (lf 6241820749) (lf 6241820749)) (lf 141304358985967)) (node (node (lf 56628540203047) (lf 9371810776238875213870) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 90169885884436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129453998121) (lf 3473719))) (node (node (node (lf 40133852274697) (lf 11275624488) (lf 40133852274697) (lf 40133852274697)) (node (lf 34637770711055) (lf 950363985986175012) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 9445588739837034741796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 131407411798191)) (node (node (lf 7600842263877932630150) (lf 116557896908816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802505339063) (lf 81372987424776) (lf 135802505339063) (lf 135802505339063)) (node (lf 729159) (lf 104466221613116) (lf 729159) (lf 729159)) (lf 17249001717)) (node (node (lf 972861642219094152) (lf 116558836432926) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575607) (lf 15838576652) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 9445669815625443835960) (lf 1925349) (lf 1925349)) (lf 141304291786944)) (node (node (lf 22542605918217) (lf 112162400469046) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 107762072190996) (lf 13893181639) (lf 13893181639)) (lf 15638241481) (lf 3375437)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468516) (lf 954868682440998976) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035269) (lf 9445795896623801139220) (lf 128107132035269) (lf 128107132035269)) (lf 1941613)) (node (node (lf 7379382255801213173892) (lf 112163273277516) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071952929991475342) (lf 14966833214) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843434573) (lf 8707691956389057855526) (lf 62127843434573) (lf 62127843434573)) (lf 111225898279995991999184976)) (node (node (lf 13959831688) (lf 7527055291976643887128) (lf 13959831688) (lf 13959831688)) (node (lf 3825541145) (lf 8707664918298619166728) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002143725928598) (lf 127557308317776) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1153056760108089528)) (node (node (lf 122058542669966) (lf 109962437656616) (lf 122058542669966) (lf 122058542669966)) (node (lf 9371810785588483047582) (lf 81373390077966) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564549) (lf 8781713133058793504830) (lf 7852564549) (lf 7852564549)) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 131955086458956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 104464611000356) (lf 13758980235) (lf 13758980235)) (lf 130307497500845)) (node (node (lf 81000834017446539126980612) (lf 7822104113566684741648) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3422855189) (lf 1099000916571226162) (lf 3422855189) (lf 3422855189)) (node (lf 114912724066449) (lf 114360618450986) (lf 114912724066449) (lf 114912724066449)) (lf 1085498367919587536)) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (node (lf 16845873323) (lf 9003074032256896827400) (lf 16845873323) (lf 16845873323)) (node (lf 104576584825608356753915930) (lf 8781478939281100046386) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 114852675792889672658419772)) (node (node (lf 88255274378863047984037892) (lf 8855392013067104190508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922748) (lf 6936804512115580141582) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 9445831973799331790956) (lf 7449927719) (lf 7449927719)) (lf 3440943))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 103365704237220) (lf 1728524) (lf 103365704237220) (lf 103365704237220)) (node (lf 121510062301381) (lf 7674674287159932289060) (lf 121510062301381) (lf 121510062301381)) (lf 110621361578709332567834670)) (node (node (lf 96217938927759) (lf 7379481334988652527632) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772796967) (lf 1153055659186454644) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 130853829984306) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443547861)) (node (node (lf 1677893641) (lf 9371729702649489375262) (lf 1677893641) (lf 1677893641)) (node (lf 12953559213) (lf 855777391849848844) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 8560136028093227171896) (lf 1810645) (lf 1810645)) (lf 9445881521099733975230)) (node (node (lf 127005338443943) (lf 116559910174766) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 7231862348601457147924) (lf 112713432342661) (lf 112713432342661)) (lf 13282128667113555558440) (lf 3375425))) (node (node (node (lf 79791760605869319544422404) (lf 13087637548) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11142112669538808283150) (lf 1004417077119418404) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131405666967755) (lf 9445669804630327558180) (lf 131405666967755) (lf 131405666967755)) (lf 9372026984762366017742)) (node (node (lf 1187857) (lf 1080943083728535568) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 9445471630853560107016) (lf 105015642742935) (lf 105015642742935)) (node (lf 974871) (lf 129754989428796) (lf 974871) (lf 974871)) (lf 17249001657)) (node (node (lf 972878684850651272) (lf 1080950780309930014) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115691372719) (lf 936846584397053964) (lf 106115691372719) (lf 106115691372719)) (node (lf 1925351) (lf 9002866895261339729980) (lf 1925351) (lf 1925351)) (lf 3252619)) (node (node (lf 57727112241161) (lf 12214829110) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 130851816718356) (lf 13893165191) (lf 13893165191)) (lf 132506789159081) (lf 3408207)))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 1044936279962452104) (lf 1080969472007602240) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668971721) (lf 7010510435711887654948) (lf 128107668971721) (lf 128107668971721)) (lf 68727060930605)) (node (node (lf 7379454317793767399556) (lf 14228676692) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7717969971) (lf 15571083368) (lf 7717969971) (lf 7717969971)) (node (lf 62127843434513) (lf 9002857875967457067046) (lf 62127843434513) (lf 62127843434513)) (lf 13577380161132323209296)) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (node (lf 101717107875993) (lf 7674692286165279014920) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973286937) (lf 140751448047696) (lf 5973286937) (lf 5973286937)) (lf 17114816755)) (node (node (lf 4362330129) (lf 113260972589096) (lf 4362330129) (lf 4362330129)) (node (lf 8657575999) (lf 8707601871202370748430) (lf 8657575999) (lf 8657575999)) (node (lf 15638241477) (lf 8707800059272789360708) (lf 15638241477) (lf 15638241477)) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 131955220676686) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 129753378816036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1080994218401956012)) (node (node (lf 1171471) (lf 86871082516496) (lf 1171471) (lf 1171471)) (node (lf 4094107669) (lf 950363987328352312) (lf 4094107669) (lf 4094107669)) (node (lf 941365585509941392) (lf 140748897910826) (lf 941365585509941392) (lf 941365585509941392)) (lf 1990771)) (node (node (lf 3691175943) (lf 139648178307096) (lf 3691175943) (lf 3691175943)) (node (lf 137451705696434) (lf 846754799297871884) (lf 137451705696434) (lf 137451705696434)) (node (lf 2056413) (lf 7674692309255023198258) (lf 2056413) (lf 2056413)) (lf 114852675792886373586534460)) (node (node (lf 774711505958748292) (lf 7084369475098456277038) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1614019) (lf 8560136005003482988558) (lf 1614019) (lf 1614019)) (lf 15638257831) (lf 3391797))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674276) (lf 1062972117136277518) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132676) (lf 9445561718239270469668) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203907735783)) (node (node (lf 113810124955787) (lf 105562780467216) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407855638) (lf 801715503818178568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 104465953177656) (lf 134704738771141) (lf 134704738771141)) (lf 2089207)) (node (node (lf 84122774184073) (lf 105563719991326) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956087) (lf 1153014971685486604) (lf 69823350956087) (lf 69823350956087)) (node (lf 778271) (lf 9445579743632896262200) (lf 778271) (lf 778271)) (lf 2105473)) (node (node (lf 127005875364007) (lf 1080959576402952238) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 9445471637450629873684) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132506789404873) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 13087653934) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015105904807) (lf 1153037514090479652) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967695) (lf 9445831934216913190948) (lf 131405666967695) (lf 131405666967695)) (lf 9372026984762097385646)) (node (node (lf 1140973577) (lf 86871619387416) (lf 1140973577) (lf 1140973577)) (node (lf 9076626847213796245654) (lf 97865662087176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777863) (lf 107764890763326) (lf 1777863) (lf 1777863)) (lf 17248985273)) (node (node (lf 1540244) (lf 95668786282536) (lf 1540244) (lf 1540244)) (node (lf 140200686117039) (lf 1098979471933243404) (lf 140200686117039) (lf 140200686117039)) (node (lf 1990891) (lf 8781532987974186729532) (lf 1990891) (lf 1990891)) (lf 3178761)) (node (node (lf 57728185999369) (lf 900825486912454720) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 6936777493816350752788) (lf 44535120453641) (lf 44535120453641)) (lf 7315742763) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 113263120072776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560226109437932765320) (lf 6936741473815424745508) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 110016824881924623630630988)) (node (node (lf 11476787339) (lf 16107724912) (lf 11476787339) (lf 11476787339)) (node (lf 1089971177395601554) (lf 16376389748) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843385361) (lf 9002866883166711824422) (lf 62127843385361) (lf 62127843385361)) (lf 132507192107217)) (node (node (lf 5704458261) (lf 864774699660869656) (lf 5704458261) (lf 5704458261)) (node (lf 12953526425) (lf 9445579717244617195528) (lf 12953526425) (lf 12953526425)) (node (lf 1777865) (lf 130857722298476) (lf 1777865) (lf 1777865)) (lf 2056427)) (node (node (lf 352291) (lf 139649252048936) (lf 352291) (lf 352291)) (node (lf 11806492703664705601592) (lf 101164599672846) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676901) (lf 9445795923012080205892) (lf 15906676901) (lf 15906676901)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (node (lf 33538124849165) (lf 14228095060) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 6936777502612443775012) (lf 44535388872717) (lf 44535388872717)) (lf 69826572574799)) (node (node (lf 43433863667727) (lf 7379454313390888255504) (lf 43433863667727) (lf 43433863667727)) (node (lf 7852204053) (lf 1099000916973879352) (lf 7852204053) (lf 7852204053)) (node (lf 696403) (lf 8707800044979138199594) (lf 696403) (lf 696403)) (lf 16577880243)) (node (node (lf 12282175639) (lf 7822176178857304195102) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 846766893925957644) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 9002893911361545863218) (lf 2056403) (lf 2056403)) (lf 115457138711704186097745982)) (node (node (lf 1026915284114751620) (lf 7822284274044454305838) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 8707718964792682594318) (lf 46734412161093) (lf 46734412161093)) (lf 16577781927) (lf 3522869))) (node (node (node (lf 13356032135) (lf 13087473688) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 950357388916310052) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 9002857874867945439268) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 140203907735727)) (node (node (lf 113811198697607) (lf 109960827043856) (lf 113811198697607) (lf 113811198697607)) (node (lf 101717107957911) (lf 1152996279987568648) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 129754720993336) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880247)) (node (node (lf 119307280490633) (lf 112160789856286) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638307647519) (lf 12751192076) (lf 34638307647519) (lf 34638307647519)) (node (lf 843877) (lf 9445588750832151019576) (lf 843877) (lf 843877)) (lf 70926889525313)) (node (node (lf 8486322021408760414342) (lf 105565330604086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172895966150788) (lf 8707628896098669903892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108608430249) (lf 3342661))) (node (node (node (lf 92918464454789) (lf 12886237248) (lf 92918464454789) (lf 92918464454789)) (node (lf 131404458746027) (lf 14966669354) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532684431) (lf 103365233573926) (lf 131405532684431) (lf 131405532684431)) (lf 70926084202605)) (node (node (lf 5435957261) (lf 7084306412609045069848) (lf 5435957261) (lf 5435957261)) (node (lf 4362543159) (lf 107761266884616) (lf 4362543159) (lf 4362543159)) (node (lf 2023635) (lf 134153170223166) (lf 2023635) (lf 2023635)) (lf 17248887001)) (node (node (lf 14765490324) (lf 9371765736944066543656) (lf 14765490324) (lf 14765490324)) (node (lf 17114325175) (lf 1098981670956531724) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 8781587031169715273788) (lf 1990819) (lf 1990819)) (lf 3195149)) (node (node (lf 101716168335497) (lf 9371864829330008408128) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 9002839851673342902292) (lf 57729796874249) (lf 57729796874249)) (lf 15906726091) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p33377 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e2787c3e70952108a786c03901263c2e009812c9e1310ac22e4f078bd61c1a782c0cf1e070e040c7c55d031d06362ad814707160632780c54f025605e277fc50d02d13bf62ac83e70a1d3bee15f82c718913a362ae8e8c8817102c287482186fa051c17a47dd90421f7277cc7ff109110063fc84008193030c06480229def12cc04381670a16108a77ac7d5073d3bce426839e9de304ec04381669ddf12344d44eed8db60c6c3874eeb8fda1f82268c4bf09a11dc636b870a800b001440687709dd3164c2c14e4b8ab6392a773c50b02cd1ffe40787fe8fdb213c3f64e89834e3a22772c3611dad3b8e74388289dc31c1c7528e6089d713ac27482d889bb130c26e479b89861e6a1e6c3cd08b520b6417882c9dbf13ec286870a9dbb1b642ea87069cab0e142ad8e549db7157472a4ed98aba063233bcc8703ee19da3dac7d70f693b5e0e182d89dab21543d8c82f0f613b4e42087d09da315740a381909d9f10ac2a142f38812143a178c2f10a1a0bca766c127027e14740b44ecb8a6e0cda737c55d1cdd392e1bf8e4a9d9311dc0744e6d8a6239b2763c07d00e2008a6f1c4c31bc53b1625f83bf099d3b0e38a8e7c8f83213c3e04e7f8a9e39fa760c6651d7d200e427880309e13afe36e86e10b0537862618de08fab1f5c3ea4ebd90aa1fc641787f09d7714242104e9b8aba3a6a747c55506ca3a3a75cc3671d6f0d2c1d44eb5898e150a759c0d500453ac609d8eac9d5f12ac2434ead8aba0dac0c64eab85ae1f1641c87c49d531b6436a85829cb7048c011478789e21e1c4278802909b396c42643798ab60de40c64ea78e321c5c2c14ea5898e1c5c3614deb898637aa132c26519e13a8e2ad871b070a1d52270c4c309c113761e584dc9d431544252842b08b13a7e2c986329d3b130c26e4e9b870a063204bc55b071a197c3a94095812a001c04b4e618bc2398270bc5b10b26385a74cc6650cd6160a74bc4bf023e134a74ac31f07653a4e32886570b053a4629181689d1f190439f43718aba0dc47364e5f8a46397a6ebc1451bad3a36061818a8f971f5c3e54e5986863962745c51f0bd61c3a744c601045d3a1e427884c9d0b155436983570e793a0e2ae818d066e05040a3829e9d0304740bb4e7f824e05ea73ec5550da60d8c39e4e7b8bd61aca73cc6d306ae39aa73bc1250242008a73ac3e70845210642188408ff71fec3988839108939ce20287f98ff2210c3f14e7190721fea737c37d1cdb051c0c64e6b8aaa1c543ad8e590e7a39a6420884310a1399e3fc88430f11399638d86d70ab61d8c1b6874e9cc704ec0b44e618dae156c2ea85830e3219443a64e5f827e05a272ec4c30d9e180c2c14791901e1e4272dc84f0f9d39663ad8e578e2a1cc272ac13b0319394e21a85429ca3146c38541af806e06ba727c5190a9e137a3cdc54d0796137a3bbc06d0f3620ec3bb4e4d8c0e19c2725c71b0dc61d3a70ac1a50b82385271bc1a51c960bac28785c11c6d392e0d281db1b9b1b646e64e498af615bc02981dc8f17203c3c54e47846218ca720c5b71c8139162cd86389bcb16f43038de503c1390e2bb86329c8301640f04dc3827e370a71fc5230dae1c3271ec0e300ae143a71dc5b10ce138e628f85f10e1938de02f81dc9c6b04b4719c54f02f938c61da8443079138be0d486bd053d38b60d486c1053d38ae2c986309c5337f43c94e278a6a05f2712c1a90ad20a7a711c5690aee18e2710c5b30b05387e1f58022878f0ed426683c69c3b06a4009829e9c3719ec3184e198a32143a70bc69b0be5385602f81de9b9b1704287483780823732388c34d04a91c2638484f90e21206e41b881a9c2717ec319477f907a1dfa708c3730ce11da63b480049c1f09e402c822f0ade07823b6c76d000938362cf86329c1706240714821906e20826dac1a31b691e3622a844d0a851dd63ba878c9c13150422e41bd834616640de4e078b3e38160d181bc87bf0edc1ef4e0380be143a700c05903b937fe2d181b9834606e26fec83b0f3537ee0d180430b4a06f23b5c76b0f3537e61dc805b08fe16ec1f94df78c6237d62fe85ff0a8537ce0ba85428ed71dac40b85ca8f4b1e7441e87a4837f068c0df4df1876e010c2d283da9bdf0edc02185a507b937b60d18599037137ae2a784e48f4720ec3d14de98c0218d26f3c51d02d93796008822e88c313ec17c445b88c214d422d4823885e11723c1c823101a1e0a6f1c5191bc3153c27048138f021e5641b87dc836f068c0db478f8346010c2d281ba8edf20dc3ca463b8ede204c2b146378c6e159c31d40eb909e1e3a074c0e9002203aa6efc04b0b5a0722131caf515fa098c5834ddd89ea13cc6edc0a30a85376605085428fcb20bc3f24dd78192062a6e4c5591b91375613d8dd38c0e19ca304c609045d374619d8dcf8e3e1c742c1442587d20fac0f0441f884a13dc20f4dcd876e136c2d083de9b97068c2d281be8c07181430185428ba714840b645d190861fe22afc5d30abe17423f9c43309111dce3b987f2894315641f3842b0942120a6e4c3e7090d371e38d87509b8b10ac22b467795e22be40f68b028ceb19dc2b786749b870c6c6e0c52302d936fe117860902df182c2a1416582de13ec0b24dbd828206426ddc28703c136e6099811f02a936de2bd85671b6b00fc0df4db3822e0a7a6d8c19b035d) (ReplayFast.packedGroup 6 0x410e5b582351969350e6d58d43056231ba3b7c76f0f01410630e8732a07f40fc8208ca9047e2d2a820c233046a2d7281fcc2d167a08e460e503d822a052a785c0071e1540ee01f90398b4606fa81bc93712da064c476503580120064096503384fe1ab2818c04107bd16d62a384d28b6716d42d9850ea05f14542898924a05324cc8148968a05b08cc65b502b922e25440c988d28f971f2c4005029832623a2813c117025940961df84d0a0473be472b50218d7e36ca80fc6bd1b65407619b86090669406e004822ea033088c19c50178aa205f280ac2290b05404e3e588588f7b1ffc3de4eab8da63aac429501187ce129c2114e4f81160c5c09f85d287a30f440958e4ea01f197c3a9500d8a3e17ac20d500b89620422804c29b0da1401e004808ea00b0dbc1d54f4f8a263d3a801c6410e81400604f8022904b027c4124fff8906374a7fec60704f608ba706c6011c193fee32f8dc69ff31d947454ff78cba12027fac5b11d4d3fce28681909fe33a9c3a64fef839a083a7f6c59b1fd717ec2c14fe9839a08527f3c7630ee13f5e37186691fad3f9638d83369fc715440bf4fe1850e19ca7efc81307893f762f8870e9fb708b419c4fd98aa2150a7ebc3731d4e1d3a3efc7df0f313f562f687089fa719a433185829fa316741ed4fcf81ae062a7a6c3f30a1d111e2678f4d088d3f362d083d69f9710bc22f4fc9827a02427e3c1271e753f1638d87549f870f9c2404fc1827e05b27dfc2811ba53ef604381649f7712c422e4fb98daa1b0a7dbc4f90a1a059a7dac52306423bfc7d64fb38b420f727d8c71b0e993ebe1f18f309f5b148c2f683210e1d3eae06680229f5317b419087089f4f1544750842b1f4b0f742ce845c9f47035406d80228faf01643eb4dc5894637127d0c7610dae1c3a7cfc3f907fa2c027cec321010a05927cdc13b1d1a375c73b4f998dae1d327cbc29b0d853e56369873c9f2717a42c14f918b4a0f7a7c7c13b03153e36286816c9f1704ec0b64f899b9e150a78ec13d1e393e1e1f384b89f0b14242444e73877e151c73984d09f0704cc18181549f033be43964f7f81ba062a7bec50d1db13dee02081789e6f152408f8f369ef3150422f4f7783a61b942e14f758db61c3a7b9c03d011d3dc6027808e9edf0e147b6c71b0e9d3d2e38d8f4a9ed7190439f4f6988423d9e284870e9ecb14a439d4f638862194c24047f98072023a202c4050ff2133a3c9c7690f253d86301847d086d3d7e1f384829ebb10bc22c4f5b87c6119a403c5cb100e20627acc03d07b13d5e2cd86329eab10b42a14dbb829236ea72dc10f00e601fc72d4f538112043a72dc42b0aa23a8422e810b02f218a40638e5b07b93d46044851f0be23c3a232cebd08c93d3e1df84d1088a3d363f587fc9e971d3423785429e9311ac75e873e8803151c1df840109a120c63b988309e8f0504011473d8e2a1cf27a2c6150d293cbe79784209e8716841ed4f418856120279fc64308d53cf62c58db09e77153c0bc4f398282046a79bc6cb09a53cd630186729e6700142b14dcb8086372a798c42908c93cbe284870c9e5b14a43994f2b80820f6a794c64106c21d02793c44b0a853c9638a8e8e9e47165c1eb4efb8db61c3277bc3e708353b960498039007a138a757c039007a137a730c1491cbb01542874e3187a63a72707c6ef0a1d37962cd859d0e0e377e284841a9b7f00fc2714dbb8286008a6dcc44508ca1fb43f3484f8d9a3972421c1a71b7d20f62908ef690771b4c77248398ec2398241ac193123920ce28a8db8905f0b1477d48278ab23aba0d7c591035d20960d38e0e903f16347184815834e3792407c1ef1bbd1f5e0d28dba839306740e4421f833e087a110c19f04410f161da83c487930ed41e444678aa6119a269c4bf09a5133e25f84ce89ab12fc26a473d8aaa1cf20c3c557030d1cfe2aa873e8e77155439d47438aaa1d0a236c55308d911ae2a9846a88cb154c23244698aa611a23dfc7d70f7d14be407852e9013203c4044807907a201a3b6c83d0ed91f6e41e87da8fd720bc3f547a9905e1ea235cc8390d71201641c88048f7320e43dc480b9086202a3f4c8430fd11ede42187b68f57213c3d547cd8f9a209a406c7cd103d1f7e3e687de8ef720343bd476990761da2408c83b10491ae641a86b8901720cc35c4563902a158a403c8110ac514be405852e89e3201c2784805900a13c2404c80909e13c862d681cb833a072a26ec5190a9a13723a0c5550e813bb62918eec9de314847784e5f8636397a727c4c31c9d39060d28e409c0306947004dd78aba375a212c1a5084937562de8dd48c13069c3044dc78ab6371a3f9c5590fe50f5e1db83d687bb0edc1ee46c3898e1b0a08dc4c9023506ee0d181ba83bf06940ef41e1834a07820eec1a503b9076e0d281da83b306940ec44e58986139226fc4c309bd138e26184e2886f0eec21b43d9876e0f621edc3b707b5120e2ac848287e70ee41f9422f834e08ba242c559090912062ac8480890f156424344898ab212223aac55b0ea91d362ad874c8ea3156c3a8429f83520a7a6d9c1a91b65062e2ae818a8e9f156c3a747538ab61d4a78fc37d1da13a9636e8ea49b7b15746de4f1d804639dc09c81669e37021c0874f198a3e17ac3864f17823a05e278ac4af021d06462ae81909e270fa42874f118aa2)) (q (ReplayFast.packedGroup 6 0x2dcc4388d4c90e70edc69b857d0ad61b44439888f0572330a439c2ad054221ca454c3b71af22dfc4388d86911f0edc69f8b7110e23512439c3b71a6e15f42b586d11ad235845bb887190e2110c447486b90d621cc447861911512aae6b48c73056a361a538caab14e20ac45665177810a17ca8bac3b70776154425884588ff71b2c3fd84d2911b146c84b4871a2e6222c30a889e90d721ac30a861d10e121ae446861710d545ce2a8916aa2e30db41d44d378a9e34da8b7c5790ad618c42a8863322db0d3c0be516b876e0eec22f5169895e11628b3cbf917fe0a8c5ea51658ce212228b1c0b700c604128b0c5ed0429457e0d58b3f048208ca223c49b088d457618e83b29a6f147469b515b8956456241ec521107945661dd83b91fed455e007801701264556259808c997732ec5818c3503ce321a806c3b7077240328a9c51b22a3153c26f514d8a36137a69cc523098a0ee436d813f0a1d34be2c1914d11061d7c4514c5d832a218a629c6db0ea5310e6218c5d18a60aa46a94c5d85460a8462e4c43988634bc15a8d38a29b45342c1514f86d20eba8a6c8a30eb23994453514b818e10cc24151498ec23e628a3d0c30c6217f43a64f818a923e042694f45893a3d1277bc4a71ded451631e85c50d59450e0e6837b05f1450626d83dc9f271d6c742473787063db2397c5dd1f25149639785250e6d44fe30b8694a19f027c30390cea27b1d5c1d9493d931624f41b1897aa277235c4fc849b13e544e632d86550b0544de003800901d944d60d481a7067544ce3618582901f0674407513180a60232897c50709ea059a896c56f045d44ae3cc85ca950306544a34a53950208d45295129832a2422893c6a50e19449617191238b6e076a890ca5114ba08fc545511f90d2219c763511d8bda1d9a88dc599041200ec0dd511584064452408c811102d44663bd8796952f16f40ef4a4b94ba292c0fa8a96a22f16dc0ef4a8780a6013c1474a7b950e29740f28a7aa22b16dc889c05303bd44464e28a1b0c9a281a887c5bd03b5443602c81d893b327643ac89d0936f0d741b189b6a2171d6c4ea51098072024287ec5b721f9440e52e8a8703ca07c40f182d514f6440c525510780a60772882c05303b1440e0298a958b6e07724bfca5d152e07a453d4945952a1aa4551493b927625141af897e92770d941b0893a95370fd425a4a559536295454751018ede02aa87fc55b0ecd43f60ee80170b05439613c90e4a1e3012c8784a5584b609b41348a5521ca29ea87dc5bd03b943e63ae875f149143de2ac855d21eb013c07650f38b6215642ad85fb0d3619ba878c5af039143be33d90c2a1db173440687a0a1d7013c07250e99282240c0c988c6a1cf16f470050e58ab2157404f90e380b203b216ac2d5150d4386291870e89df0adc15d8c5e85ab2a5c0f98a5c85a70b5427782d2a1bf07d457c50dd8a3e148c04950db82ae40f286cc09f04f208ba86bc033078a204c0564fe18bf616f434f84771fc143560188db0a1a737c41ed803d042d43462088df0a19f0a041174bf5a19e2fd41608c3ca19f0aac1548bcaa19b0dd482450cb8c9a1cfa864c50d0e9a1d3c2de828505de0782863c2bb054a30a2862c48f09262872861c5fb0c61430602881571699115e32c83ed09010f4e2a6842b094618a41e98456a17f10542cb803d07b93cbe28f8f2e907b021c41e81670bc6142c1ef841c888f144c22350bd8b26166c38350bb96ba30b41218ceea17300f42cb841507b542b6300859f049218d26a0c249215134de09384de997732ec0fa81e915e132ee8568aea984b30ec11f8b6c983f30e411f8b6a96fb33b45b2823f18692d5632e84b70d692d3601c8092967f2d545be8b4d046e2cfa5bec23d183d2d565be8c5b046a32ea119c233047208fc612423396aa08cc5a24b6f9a6e2dbc1228d40a16f07a461650b584f6076a60fc243183d42ce6698ce5054e0a941518d2917e640ec61d50b190021efc16550af856230426afcd5f0546319a168cc8705a233ea856c1ef18252fe68568bf9188a0afc5e44bf9857a0aec5fc50ad9a622fd41638c3ca1572d6411a8c28a153167c0dc47d78b7a1f5a853c41b04161072808c5ef2021037606e80d70045429635a84770d59428e0d281a30421428601f804309bd427e2b985790ce542762b38672a137078437085bd0ea9426603f810ea12f153c74e50958cba424e25586b2a123153c822508f80720842759d0651e763b640c7812b028a3aca846c5370671422e0e785c2a11312cc6f8508787ce11dc21150859b9a0782841cdbd0322142c0a28483210310cc011507f8a1606423cdc5190f3541f62ff8436a0f708bc30386010d6106062a7812b0301119632683e3085211943a140c9a0ca032283ccaf5029e2f7283bc59304210326064818ea0eb3afc3a95073818a032c011507180fe01cc011506f9d4e3b063a78ec10ea141b61a583aea0d702240864799901a1e62834c1e10421419e27d850b084138a62c58db11c520722832c1411db1418e15682d6a0c31f7c1e2505f8966043a82ec1411d59416e1118254a0b3090c5f650578b9a01b482ac77b1039414e2148468a0a306cc75f504f84460cd2826c5410ea13d1e0a28f46a0970dac1a483aea093033c0c75047886e150a822c34b02f5111e2a383bf088d1ef626987bd0591) (ReplayFast.packedGroup 6 0x189475a52a581720d943208272a54718f434a52a18fb6206294fc55908ae3ad26a2c54108ba12b42a08d4502fd3ad62c18dcf1d690dce37183730ea53fde21584a31fed046e14c811aa53b41cc082529b818a39da94cc1ad18ad4a5e0938164a52b3a947494f8d89f23e323a8c7510e9d4a4e2ce83de89cb06dc6fd812b09c9487e0e6921ea5230efc4974d4588be1f360208d4489c31f343d044df89be3d0c270528f807e06da7d3c4a51f4d4a3625480eca5171b8c26481171dfa49fa0a4c105021e02dc245846680c301d40a48060a51306a40d38334a50f00fc8de5285832a2492941c0d30cc2209a940c62d04b13e262ac842b07a70f4c22b8f88a4ff1b8c1bf8fc505f6375419e527d87c61234201527b80b2077a76bc13506be3b5a93cc59d0b363a72418c0bf0c8620c293bc59d0c6549d62b78632a4e70d2c80b52718a921fea937c373076149b65ad823d194d3cfe1f18f3ea4bb0d1c92e52298a9248a2935c07f020949a6085810f018a013c01152678a4212bc21152658962043a7d2cfa508b1498e258845aa4c312c4085525f8856129422e525d8c2e149292dc05901c54966284874c9f5f12347d75257832a24d292acf0b0ff1494e27e8542a4a30f2c28c8e1f00ea1072927c6171a414936316845ca45f197c91748318d2e20c4235524b88e6143a924c66d245d491e2a587330a521112922c4b30d69490e5b68b0b01e22eaa0b5ceaf02d549061a6817ea47f1b8c1bf8fc4a47b16741eb523b869a05da820c37b22fd319e2a583452081302e69e8c0b055e319a242c661090948d66f8923507b548e63058436a46f0b7c2874ffb87063fea70fc3b91c3d48d62ce8250a32f0d148cb5233893a463a918c59d0b26106a3bcc77f0ef148be37183890ea948b63718389201d48ae371874ca453047c3fd4ddb9bb6210a913c35d06aa27c23bbc80f00961dda912c53702fd488e1ae835913a948861ac83551371487e1bd8292a43b123c05f918ca4371fc43fe5219832a245a8cac65d2329485e08784770209485689489a4a42706544995211832a24da907cd55058231525facbf5189234ac1578bfca41b37340ef51e58aca4792905c3bb086639da720c20d1c82085a8b2c573077215e41dd9164a41327c41af89d4a40f04fc17c5205809e038a901c377201d417e043905e920329e452c82af156522be4808069115d4806208840f042e3e460218f90a3ff0f640208176a3fb0f641eb8df1007a165c10b51fb8d3e1d328fcc03f1c0947de0448214a3eb00fc8e651f383b2076c02e8dcca3e318640548b6687d70fac5bf51ef8346069c12751ed99aa0aac66151eb8e360ce28f4c59d0bfe18c28f3c6010c6147962b78630a3c700fc09651e189f213ec17a51df87d601ec21051dd8176119a8edc04f0119476627a8542a3af15a42bb8630a3ab193405e9052a3a70fac21151d1809e03148c351cf9c5e0cea8e6c59f037d472e18e82149f57031c7d551c981a6042a8e3c2270671471630e83470a49470e0c988d0a38337ec20f51bf807e159470251bd8b4638128ddc6a90215465625584849bc7378c8ca51b987de12228dbc54f0a8546d60c988eaa36719840698484a36315641f38b7ea35f088c14651ad86da0eba8d5c83f1d0e3b0a8d4c34f02ed469e313858296ab2d5435651a586da3db2778cf9b1de1468e068818a9f0f10847c3841ea343075c2e1519f8b3a40c28a5c3e7229546760698292a337121424483e7097946662ad871b1bb60ce28cbc61d0a4946566f884e49f7714747dd431186223ae28c9c4f909f6450a8c8c34d02f93b4e1cf8ed30a49463e321918d10621a528c6c64320a5462e003800901c546267438e7ca30f048c0958022a30b110c68151838bb21794753518187061c6c8bfc34d2031411e00c84c9208d45f630c86949e3b34dc28e8f431f75075627d8f1c80c3032c0ea8060a2f72dac2668b38995b341c11e8caca2f304e408d4eff89f23bfa8b7c53702f1458621980a4a28306a40d282f6a1fb33a467984cd17c93b9e27b8ee6a1bf33941cc8cf4a1b7436c1cc839519cd436e66b839319a901861f58060a193108c20e859707bd42d6473819712cd420624e848f11c941ae3a08ebd20a5409618b816c9f77049c6f04f9387023b627afc0d309523d7a36ec6e30dba0a7a1c3c147070e3b627b0c4b320d53d762a390249e6f23dc0cb88b09e53032c03981049e4b069487e4b718a6a2dc2739c5131ce5100628984009bcb164c6f24e19863a45824dbc365136d36e60f990de9b0f1b4c7944d618282062a277c2bf09dd35463ac8f248d7315447dd44c189821ae2405c4c1101520d60cb883490670c0c4194aab8ab62aaa6a2c5a1228134fe38a8f9298e716f485a4c5b80ba4322628c05121b5207e2a88f5c835f145479b419b833606ba40ac033103d1b0613d88148d7f1afc2bb85710ce61b043aa4487890e12141f790808ea31b8436e8ea71d261d425bfc4c31c312dde2a18b7181423d82566c4291b712aae26283b90a461b5c28748a99aa22dcc2218d4c90e30d2c438888f8eca0eca438c34b202e21c41db8d37001e15ac702857d0da215e4318825910d621ce555887305720b0c62848739aa2361c15e8c5a90e30d2c1db8d370afa15ac3688021010a370c1d9829f0eca05f42a8916f10e622a466282a71aa2))) (q (q (ReplayFast.packedGroup 6 0x1256042810488d70f8c24a846aa78713ac2694f498c9a3d22555c13b15554f06190816c9dc31b5c77047f58a461b5c3b088390e0d1ed63da87f4a637153c093851d26354efe031852302cd4ef63fb87ed1f5d4eee36b8f6ca7731c1c385872f0645413636b8f6e9f0b41347c253b78be24e929dac64d0e853f9e1bb831f0a463f9a9d9c6cd0d9e3a629d8c3bf1a051fee2a485130ff518163028436a75f147c38753ad8aca16c43688706a757147c77e53a98aa245b2748c1391d2107560ea816ca74f15447cd8178a74b147c21153a388ee19d29d0c55123210bc60d481a505e14e7e3ac899ca5ff162497f533f8e360e1419c4bc18b5e17e4130933e8ed71dac0e44ae595ca0ff45e0507f871a03843aa854120fe122288ece51223a1c329cec6db0636148c776870b0b2a4baa2e9c08b0ba54e6e3218274a7333e8c13e90649eff04f47bf53978a96144c1df84cf0ffa39c40bb87eb108a0cfc923510980a644229cac12502f14e4e1c68edaa7230284073538f96d603ec58440b3902602ca9c6c0f701e62b529c5c3fd21ad4e2609e8e5ca70f077c0ad8dcca70b110c86b5383847a307293ac56524e94e06287937f881201541f9537d95c203ec59a537b8a360f729bcc5131f01483e2d885fb1a5d2ff63ac89d2905f2ff4417920e987b0b0c61e4d2b855a3112624cc49054e0af461f4c4998920ac4695537786ce36ca202c49b077e1012858c343061a047c85881aea38312cc2f591c119754dd6038808702b63d329b9c52306423f72798c32f1bb538de8f982e91c6d1cee3f68e871e6213b439d49af8c3a18544d75371827e0bd29b7c3131d714db62b285b726d71b44386536986023b5a9b3c375075d4d961ba83a89fcf1d8c3a98fe70e9e1c3c33585951d4d3dae38a8f6aa58707347f792c304294d8e09d8f92a6c313b4236535f9eaa160a9aec05f03b920e641c8717229138e61908e38a6b73e549acc8590faa4d5e1a182ff073d4d561be8edaa6a704f403c85d295432a343a48aa09fe73fcc3aa53518c52160a9a7ceaf09bd4d362c987089247051c76c48dd86d208ba462ca11142a1d6450948af915e2314035806511b922be4578922a697165c1ee53498ade17ca110c5f704414d1e316845aa68b38540ef805d0a1d4d0e4f9849514054d060ae817696770044004808c84672cfc119824504762cea88cc02d223201b299fc1c90006087a928c4af07a21e6c1e5881f024649448c3533d8eb23d1299dc615231d3f260b48fc902c9424609390909803300415d82af1a65300660082a317f54ce60f38c8ca66f26940cc88cca66b3cdc48e5333963e0ff46bd533187d21082997c51f09794cb6009801901cd4cae004932aa60b0da4982532b813e4b6288cd11903354ca610b820f00a60782993c3851eda371c28690cf03214c967038255036d0de609d8378a64700ec0de530f9a3a1a1468b524d8aa210ac251924c9a77012401380f100d934c62c4880f078a1f6c3ce424184824c3a62fcb771fe5311662f8c451a760ad46984c5fa646317c1518d54a6470a841548c54a64305b428085070a854c7e9628ab0a63b04940bb4ebd8fda3a1c75e531b9db605ec1d08e62a633070c13a53178022077298ac5230e154c4e8a686d0805f00bc0555311813602ba85dcbcb05663152120c24116ce08fc85d42418482090c5ae530f986e2cf412290baa61b37347a6530b802e0054009800701be41cc25b53098da60b62983d1390d594c161a483a8a607130c98151b19dfa46c4981c4c70da1400e1ad9002a5f70d2c0be4f658dc61d5275ec46b08d213b47b24c9d8e823af42364c7b86c2070c64e4bd985820b0c1548bd91916407c63d476d85c64bea053c3b50f3a1e7c3ed876d0ef60f14053806ca603009c2c2844325ff0ff41e252fd8492473297dc28303f207625ffc05700b6143c0b0851b1e152ff65fe8bff05862f2a97cc31f21c14bde36b87611f594bd62a492f38d964bc63fd84e91cd54bbe305822ea5db04fc36d831b228149de02b903c9c631b3c28d8e30a31b123c8c64de58a3e37927cbc6df1f2d47a622691e89ebb144c7ae4e5b894a396a7a5c5591e95447e042911e88cb123423244058a261012741d2891d051186230870e88b349dc22c52038dae1d8c9014f859f0a1d4a975c6bd0da13d9e27b8f66a00b0c5480252e9866e0cec13e838ea5cf42fc01e83dd0b421c327f1c34d1fc51c4631682230e214b960d68a5ca5c70c3418189e0a5c30e0c7e252df8cbe452296ec5a30da14b6e18c870ca5b30954703824ea5af1b6438752d58d964972969c021001e04b24c6c11723c52316462806713194b462cc8db4a59f073c10a52cd864a0be2965c59b0da14b2639682b90e654b1e38a8732a58b1324263829ea58700ec81c43cd895e0f32960c7610dae1dc438392bf8bda0c8a95ec7611c953fa62f68fe8a5771bc428752b98e2a1cfa95bc22b01490c26184883aa56b129408452b38bd6107a548ca910a85494e1b290caa2971c7c32985590856128c9298f408bc712a48a545d78bc6175a917c71b245d4ac627d82fa8baf175c2c152af847232da956c45f08b610ac25d52ab984e31d411e8b46a3f71aa48fd5143862e450a954c5a108bd4a9e21584a308b90f4e26185590856128c1e94ecf8ab23b3a6e2c5590856128c22b8dc50c52) (ReplayFast.packedGroup 6 0x2ecca1e88829b5b1d941d74c7b9766220c1a588930c7e193444f88770eca453a5d6c57d004215cc00b887b053e2eb25d9c46510c6224c5d988a306ba0edc63d88971a6e508a63dc7150eb6152436591671cb2217c41f8c7b1d0e432c43b4bb390c60edc43d8195032e217c42d8d3722e6225c4458bb31146356e1a1941a98f71b6c1bd8d3922860c6ca0e8ab888cb119463d942910bd31ee232885b0332220c73288a706d61194449801d002e063c0738d5b18f618fc6d64d5b86d639942bc8573287a19ba63dc36b031e02dc7378e65114e216c63d886f1ab636b644f834b26cd356e2bc857d0b0215cc2b584971a5e3af4414913f114531ee2b98017260a50cc8d74465912615e42b9801708ca220c758836b1cca0dc4866885f114e21ec43b867903c219341b08c7b10d20c741818d5a88cb224c84f943f0e7215e42b98e6f1e0a21ec43b86790da60d5c32684390e720e442bc856b11461d6c38a8465110a403444f86310ece36b2a1fd1731115427e4538f05213d50f63b2906ca8770da475b54398dae1d847d854378a3e106aa1ac51f084150ce18e81dea6cf1d949b354318dae1d8439b542f8a9a4532a16c6d70e6d427e36b942b213e3a8aa15c6d70ec23dba8b9c5790ad645d48b993a10c653f6638d855b077613147ec5429803a005c7c7936301cd509e14f833ca84b070c63c5423832a217a9a3c86b1a45330663a8b8b046a33028b4c4b1268d42ee1a88eda9da30e2c7684c5586e227b25d6c1e117592fe662a8bf9054e0ac485d515f876e0eec2a891689767152c4514bad975a2ecc1678b9a8467457c1194cab995630ba61ecc45284630f46245423988a0ae462454218eca3eb2a0fc19710b550761858868a8371b2c73c5419860a0e7aa0bc0e703154036259900c9fd30c647f451678a2a0d0c9144c5597f2459c15282af18a950561049322a827047472f453f8a7e14ec28745b38a6214cc2d954118102043a655cb5f046a32aaa07c60121b150361a583349413282432189c6a81706b461554098ad615e431851a78c56469aa03cdf51d3d3bae2d192ea92eb08148de490d8c6e17ec31985650b3a3a8433948fb8a26399c7ae47e1a37a1c1a233c3e3077e10a493e8eeb08cd154e2a988fb00ce25d22a9c06500d22432278c7651d2905262a983e3097e0efc40184f10fc21fc40a4501da03a08bc2bb829ea80b1afc14f473b8c7e1ceaa01c5ed0d69500642a87f11f5d4ffe211841f079e387a9fec1e519b94fee36d85ed06321c3a9fcc4af02154fde36f829b05e94fce1898fc0a023020c28f9010a7e3146c6f053d981164f029ebc38d20914d860708f029b5b18546d64149a4fa018c0a4530da14240e262dcc5b1c07380c98652ff873a335290ac6db0a1d05be0b7833ca40712ac2404f7d8a923df28d2c13d02d9465636c85d50e1d0dbe1b79106a1631b6436a8772a0ab336c61981e519091dce35a8fed0d650c260998308812f025c9eb89a50ee61d5c7fac34b0765025e04b89b28a5700b497f40978ee61d5c2958709012e17b49f94fe78a361c3a540c193128d14ae36b87730eae14ac2b285710da2146c38785b11f6114ae7f38097a7e225c45408909061e025c4d0875727b21b5c38d8f990e9e392c1c2863d0cba0d442954fe79502242404b87730eae39944d293d90bda3e8428d89ad1fce392c9944fe78d8a06ac8584f7d8a26134a540d3f30a46025c97b897113421dcc3ab8e4b1346209c0e1830118f91176257845c86ef1b5c6e38ff50e9d025e04b87730eae21b443783770cbe0ec636b883921c10dde437886d27b2269436b8fe6812f1dcc3ab809727b226941bb83b0812f025c5408946812f1d5c1c68f7d012d2a0690192148ee71d5c8ca86d70e6e1dca12fcc7f1742097c65447738ee60c6c18a89a5121246540c68a808ee71dcc4d048278ab6443c8f987b38a7e3e623b9d1950dae41544b882fd0eae4fdc1a891a51f620e144d2863d27b21974295c9a3128e26ac0e18135104e09d43d987af0f221dcc3e2818705b214ac9b053f7a32a4fd63ab93baa7e74f649f8ce6513494fbe29b817ca7db0a1488753eb807204b29f4c04107b146568ca93d713494f9e0ae883708414f961b5906c87a715341e95195936626d482a8757232a49661a5914ea32b0c544d1831f121204cc4b889a106121f0c2e881af135a153c97d4827816e02e405f88cd135619748ca88270a8249629f1c16102b2143a9f0c4a71f8510162a384049ccf399c0aa53df81d22e82272cdff09c94f760ca89a4a7b326cc3af89b0a0ab1d5c82a93d9277541569eb9054a7b719349de53d9863a269419093d712120c744d2838515014f5e4d9875b136943b608f93bc9ddf3bbc4d35055863a26922e4c5930d3618ca0a8c04907fa01b482a855e80df4a842e4402982a200a403743c783de16b41fe802d0b1a34c4407861921d900d601a83c68397012c2d681ef03951f76028815b0119187e3ee861e8ed716b43b553d5807a3f429e9c5770b361b442a78df48a13142438353d18daa0a7a9e7d2a10abd135e6da90390da24c4c26b90a0a79b0fd404753cb810a4f029e4c6171da5084e0458212a28704fc8a14f1d9e3a0f627b4c51f1ed13f7628f86db06323f723efc7df03354f1e3fc8178a77b4ef47ae53c59e8e143a9e0c523278105261f184290291)) (q (ReplayFast.packedGroup 6 0x2f8a8f6d1ed296b52d415b82a5198952d65f282a117c152ce0db803b020952c6255848286df0dbc17b54af80764732a56cfa3031d52ae01d911b20721c22a54cbe117e20a9c5f15473967208f45f6530da39a49b274ed30d1d394e0e61d8cb7046a2db271dc5fb0d3638ea610cc2128e6090c9c15473967a08dc5a54c01980251cc5eb54a7811617c410b50c7a18e529c5f182af1985529e15d82a317c1431e61590c7178d297e1538a5e9797047c1878bcaa94b07f46f654a3807606daa50c4291e9d1b8633586e125c14ebe36b93aea93f3734883549d826623eaa4dd287282a1c22716c3351c5a0ce24b9c6d70e9d24ee3208d871dc63d1249cc93b127225caa4cc07d02c9525e66e81f11869525605e8f48a90f3c0406453358a363bea65ec13b02cd319638d833c984330dc659823516cd2e0e15182a718ed2d3e99a9487169e064c4ab4b4fa66a0664a434b4197062d3c610823d16812d3e1218237169d2e0e5c18c65046a32f262fc4ff18bd523ea479493a92633441518c38a9270af41538c28a9232d641538b6aa91f338c61582b119853c1e28f86d70ec23c1aa46c30b073d522e27f86031d51522618e872f0e11521e99a88d7032a22daa42c3851fc9520e2c680330789520604f80e6a7fb0c8c74547798b1607d46d840af815e1de49fe547f83de09843bb547d94460efc51e547b94661d6c51854798ab6156433a4777804e1ddaa3bd3030e0d44ce4e089d10ebe274a83ac1a7066244ca3a5c51b0a1d165e2d885fb0ce21d2c87985970f1a430a705c0571c152e265c480fb165941be28f841c997f32fc5c3823518d92cfe232867320de19ba126c59f049a36d2128c251167e025a58ec27902091c6638b87191d3241d258dcb1d163e1c8c58d4e938e2e1c647499074a8eb4bb443c547398ae0a94623545da50e5172a38c615142151be27d94691dbd51b60058090902316142fa85cb1022193aa35c24f207e025aa34c5950e1d519e2d18ea6a8cb3b1c0b35463a7661bdc62954618b760fcaa2fc5150f7951766fd85a32625516e01f81bca0ef167c83b54598616335222cc4590c6d515e57d81ef19d951561a182ff1da5514e1a1839e92f33bcc7ca493992f20d8c49c4ee988223d62262c1a7098e13143008ee8a8a30b8c141910ca89f16f414281e09fdb131c2628feca89b07ec883544b898e130c96e5449a5421732a23c207037951162d1870ca88700f494954418b1607a42d685cca87f0fd404a543d8b261a9c2f94feb8b623faaa19c4c3099250a60ae93ea9a630ff46984feb898e13142c98feaa83b17ec33951d98a6605f211dc4f323b108e611c941d169608ec5ae541d848a08f4654423996ce32cc11c8ceea4db49b466f51b79be24a1c74e4ec58a2a3e026d5c59b2605367e2b285670ce134ae26191b69893144c7624c458aa23e925c5ca1d093a237a5c2cb8b170a366c2208d9e88f7156427e847b0a85301e6b38d83057236aa5c5cc071b4e10fc5c54c07887a110c5c4482f813e038a277c82f283a13bc5e682bd180d30f661e8c49188930f66958c3ca8474ab425e541d905e13bc15a82b917a943c61fa8fd08f4b1b6c36b838e843f17e4130809d21e21e9410f541b8666150a9fec02701fa01b2710c6df1c4145ee8bd8b60994f2d6c6158235194d4bbe9778d1b0d0e347a977c67f0d063462945c1ad133534c60168d309fe700dc7f94bb582022ed2928c76522b9400e3ae9002a2bf457c92843c98b220f22706c2491c1917262fd85c8806b163c01a5125840244928b2d16508c92dc629e8b7092eb00ec4ba5239814648e293fc0a325dd38c62a68e30a2b34564232515ba2b611928bac115251520f6259883c9cb745d472d518f8e3649fa7ebc48f231d0dce7eb8372a4671d7c89f5201817a48ca8d7d20123f93d3e2a38f4e879300dc1e4436f8b6e080c1b79114a2fb1b642db90e0a2cf15942b886d90bba439e7f386d0a13f075c17c4f978e3a3e5a83fcbdd046a2ce2830c5510a9e0f7a7f9c59120c2066a7ecc28721cd19de15782b318ed07b60f6867718fa07b60f68af903de33720f6c1ed03d62c0a7c2cfd91f0a30ac0f68c349fb3304c63e81f3190d3e160f493fc9ed715742a185011db13af63008e449b1f15dc2b386d09ab7027c0c74c7b98ea303c1578d468c3f163430f83c8978b2ce41578b58976b03ec5b1426b9912347c1358ba6976703440c74bad8ebe0d6c7b54745871a19b40708f8520fe1d147f94b9d8c9a0d6c3a04b9b9d46143474d489391ce21a62a48d5a88cb1194449801d0ae6005c5cd88a7175a0e0c1bf887701da0784431887b017e3994441871b0ab60eec26285430a9e225c451857d0ad6065442f86d105fe1b2c5ce8bb503860c844344bad9736229c73288830dae224c2bc857327763f143ab87610c7a19cc44f88a30e36156c1dd84c51fb245fc2a1888b10de153c247889722fa20ac42086cb232d2e6e23288630af215cc2b587391766220c451834b18f62e6c44f866f175a49cc1d4888b0c620c5430a887b06c6363a5d6c57d0b0215ac2bc85731736227c69787390cde31ec5d9888308ca218c449801d002e0da41b3887701da02fc5e283a517592e6e63d8bb311060d2c39c846510c6224c2bc801d0ae6005c3b28ebd06d20d9c43b80ed0cf221ec0f080bf1736070c8ae88689d7b) (q (ReplayFast.packedGroup 6 0x390aac0c6170c3a28baabfd2792a8955f638a9228939b18fc4e6557ba94606dc01f8164aaf3440c9ae5577a88a36d26f4c2311bd1427e7348f948dcb1b9484f557586c23e52ab9d5730c2e18644fe5573942e18744fd49f593ea0efc4fd4de9848240fc93c8de8a7e71b4c6c3901326d10dbe18f813f0db64fcca8d939d06de3bb2502c5291e9d270e3658c4891ab270c45e806b11a9270e0338065130126f64e186410c7e26f24e1ca050c9a270aa41cdcf2905208642987c510751b7e36f829b104141ae3268491017a41aa64ec64d193955c63b283aaaadf090c691556d87fe33aaa9dd2232a7625b2327d107021117960d985e48bf32bec67583fb19d116be66982af1875138623280d1296245920e4c5f9009616bc13081c909c2193aab5cfd104b155a61ee845eaa1b0024a8647c78f621f1aab3c4431b1155960e781f0aac7167c861550d885e3e92801d00306b63bcaa41d0150671241e0338069120d4cee247933a9a8b18b46a24487a982121a462d0f9118951be38d950c8ef300ac3bc4ebd8886520a5b8c50d28dd092e1258ebc8edb01643b645398a722dc2ab0c6570ca219742328582814f009c053536d8ae24db28e0c1e323814cee3af933aa7cf05849f343b18ec20ec26a2c5371a893b863b08ee09e630d34798520f8b26483a8bac71b22e9135e2d184d6a733069c9cc52298a2a48a2aafc42f1d6951961c6871888d7193423546539e725192218c653045210c2a91c4750a1d3b962148ee4a8cb04ec74694649d833a9c3aa495387720eec99347198e323b020b7cdcf02de160a4a7d52312a6253aaaec6a7021d556e23284ab29813d6e28d86cf0bc21c1a772c48d1eb539862618e611dc9550e2f5954294873b1c94e49af948626bc4d9555994821d6c51f555784f619e26ded32d1b7955563f68f5aaaa70c844ce550b8c9a542a752cea51d31554632e9148a6bf373c9af4f558db23aa46e78f54a23b1b6c28d83192239553e7a88a38a8031934a0090caaa9b28bc3af8a30aa9728f43af8a3eaa9327b44e881c31335551e24184649b7f372c6df55459bea18ca233c513091a119a839c46520e5550e04384b3274955063ad896aaa7f469c98342f5864e0cac17a553d8db21b548d3553b86b60d744a6552386b6548aa9cc35706ba2542a9bc2ff061625f2a9ac6fb197554ce4f8899f03862752a98c5eb1ded54be27d850d0e0d54b62f5851f1ded54ae18c8fd4aa5327c43ad89ee909b0e7c4268b9caa4f070c542ca8523e631f2a92c35b0eba361c17f8ef292a70d641a98952aa470e441ab89b712914dc636d9370aa4304f4038816caa3f0414052807f2a3b3d1c0c551438db6450a9aec50f1b9a4d7280cc38120314f0e3e787d10f8217449e15519a046134a0e9c1d3041d43e687c9518aa371b6c09f831b273a0bd2a8cca450eb6291aa8bc5ef248917962b285e5265154561f1848d0801544e5af8b6904d22d2279fc4931e7d544611780090375543e0279480a95b36f414f4745871a1d148328465295909965d08265195154361c2833ca9af25c404b94d6aa1702f498c550985fe245a345c68b19d5540e2b895029d3319b42328e98aa0f3a9c7cc4b9983862e62a82c51f0e0d540e2bb8672aa03171c34b54ff8b7616f4287870305f153f64b5875f12d153ee4f6875f13dd53e630a86909e5b19b497046958c56179435a446b817a11aa306c385031d11a634a882910561fb44208f2d08d110c6218860c993f070c64f54f78c2a418a8d9c4ab236553d61f48678a9e718644d94a43935e186452154f18076093aa77c6d729db42f48a3519ba33612e2a75c7090daa1b42a74d1ab1cad3a4e3428cec8ea33a4c3a8526f862a1d8c93754e786361b6c98a5169896218b48b490bf0d6945de0439176a9cb018c6e141e583ca3e1279fc0bf1e7d4ade21780c5256d4d463129350a88b1664a2254e38c0e16ec33c54e1a2d237ec9405327891211921e7c3cf20cd31be18e83a8981b4c9c99f4c07980e360c6b382b5056e31bc9438c0c98bf1c6c62f54df9a1a0ff45854c5f8aba0e147b78c5f1b8d4e460cc88e6a5930a0c70051b784b2093c93c91e6a14348e4a0d50638e2a1b4c09a83631cfa214442988410f8a1cb439992c920c53d261b280bf1e91378e19792390a851f7e85091b7237a378a23dc05b09fa150c23d939087931f7c1e4497b92f6042401d932492f7068c4bd54dd9f0a07b4a6dc03b1c0d536601d92d8a9af2c7c63081f51b0925ee838810c91fb25ec18682ff11f925ee4bd830311fd53561598cc2a9a717b410754d181a212ac0854c1f983e33ca9bacbc7058a30e20b1c16326e92e0e5c18d33188e0af46a44d6b858e33425c1cb8318ae0ac46b550aba1563292a67d10d220a0412a66c23d199a0acc69054cba8e62f7282bc04b0b5a415a0a8c02d02a152c61dd94b0a99314d405254c78cb6196407654c583fa16dc93d41f1a2720a320f2cc3b03e2445467281e51919530e61d81f1961607c4672502d99ea40b461d54c187720eec2408464a97f33545ad824519bd52f689c86b2a9730ee41dd8465095652e2a5dc205076552e6a5c84808a1313dc28454b9a19e198493f8482a96f1ab4360820e9893151c6244eef9dde26aaa58c3b929621192612cc2519e944e63308465227152d656a8b4903de2d928f6d1ed296a) (ReplayFast.packedGroup 6 0x41845d08c5f19d51036add8b5d19de2a2c12885b10b32374c206861f089355344fc440d8aa245acafd40f181e212f434540f19be212f4674960b19d500a60148e6500523a548ef86b519da33d42fa95af19de03c45ae95bb0c0e4cc4af18ba101663b242538678816737ec04a8ce901662bea078d251005102ce04d80f1271500a680b840d19ea17d48ef95bb16ba00a436b86570cba1ad467695af151233bc54580b301de12ccae28dfb0fbe2e84674809b076a110c019938b015a2bec3be9107007631fc0bb819d009a4a1c3b487090222058c09640b38bea197436b8cef19da16145aa95d907ea3c1caf68ba11bfe010c04d823119d2110c059440d99ea17d48ef95bb005256bcafb81e319ea17d48ef95bb16ba00a432b865d19de33b42c286b50cf656bc20680ef2a2e568c6f88ba119d2026c221803302a202b457d8781289a206c63f85ad0b95103667a85f523be56ec5ae80290dae197432895af20a22d545d08f071d16026c4ba9609270900a6add8b5d0d6a56bc677802907d6128cafa43eb816a011e2218dfb19d100a6add860716ba33bc67685850d6a19ecad78a8b03c600a425184ad0cf215c42d485b90b9620643ed8047089237bc28d8dcb1dba3514695404796ba33b46778ce92602573c57d402983c633bc67685850d6a19ec05a844319d237c4868840d07ea4914253802915f60fac63f8027174203c482b40298cf6078c67683f50abe20743bd8fdd0b7a07ec0fc81e115f633547ea8f69008e20dc0148be4ac1b405c05a560b942210f4aa641e783ce2beab04c0f115f5577666a8c7f059e33129c2ccef19da161467a82510bea2d541fa938519d216947c8854f2bb9581e13d828118fe2e843b5c04d0ed503e607c8ba084a3068c0d38250ac0b1be428756038cda11940d3827f06ed39463668e50ab57068cad554fd8ab6154493f822f08be117438d80090b4a34ac1ee4959a9fa25629d6c5710b724eb2b00c5a51ef157ee2a8842b0cd23f4c75384c72bf54c8e01d9323237a1c22affc5712759573e10295ceabfb0c845a755fba8361d3aafcd15d118957de32f8551274249fc6e5845eabeb181c33c85652a2247e47f155f3a2ce1c22af6d1bd1e0d571632e86d70cbe156c04f8177209a05f494380ed0a662ffc38455a38c0e040cad14ec98a3e57b40218ec8a663181c1d784ab2b8a56f28efccf52b5e17b42f095bc9d93147c998803b2bd90fae303828129023b2433c814523be15742dc83eb1f213b261408ec8abe34bdc5a755ef92ea1c1a9e2c55d278957b68de8edcabd7229c451875b110557a67a38190abcf063c5a755e58b7219e2af1d3e51d9157860098e34abbf027c0c480ec98bf317c76455a388ca156c0d190cf013e568c0bb817d209a06cc10a853301da3afc5ff55dd8cba11942ad95610ea2131c85055db9c961b0262dc65d08ca195c328855b2ac23afc75384c718b5414623281a3219e4144aeccf6f01d1571613f95b8aaaf555cadd55b98aca19e2ad0c289075d555e13f83aea883083c2de93289eeb181c2de95568beb405c2fa467f86323dd22faccf5288217d46778cf10cfe56846fd8ce9145e110c5ae5131807644c2ad0d15d2b8951ee6dd82f68c3f110c2208ce92b4233aa2fad0170d5a17b4a2086b119de33c42fa8cf50cfe5684674947b0b321bec8fc8cf317ca2d74391861ea8f70ecc35886ad2b4233a45448cef03462d74add8443016a20e47cc8dc707764c9c29b95b908c902d6a3d89f88163081c1d940018162000405a48f188ba1f32477c6db0645236646c88f10eb623ba4ecc2072b79275e4ec89d6abaf3c2c86e55d59e160232ae9cf990dae1c5cae755d1804e01b2ae7c70f0e12146c96e55cd8712314aae5c4f709f23fc62e18ff0ab932314ae3c71b1f31496e04f925aab8b2314ae1d3ef1f3148968fc92248fbf146c2a787deab83516c0bb55bfaa0e2312705c09f04fa382aaded1f902ed187e2218033099a187aaddc2550472025aadcc55908e2506a873c7091f321b5c38b90e6ab6f024404a852327112f0627b87069323019c4c847a38f462f02ac9c5b70e0a564aa20d5af19e94a8613b83ae8b2307fc1d943c58b2200dc1e292a1288156d616e8e2ea64f0ee499343db87ea0f6a92dc27924b556ce21e8ce8ab6303bc07155af8482096404b55ad84621722ad5c5a3227156a611881b6ab4f05745a653cfa79e14aaad2c285167d568e2de860708ee1f5c7258678805700ac8808778ab43103c6f842eb85d6143aacfc2311b9556762cf8601049218e2acdc09b2b353f7e7ef80b4ab3703d486b40b3806602cc1e25599807e05daacbc2312399435e1fc843f0b12435a9c5c58508864e2aacac2310c6d060691e81811fa1564e3789344ab23277c4e081c3130d542618695088293144c0a4558fa51e05daac6c5d11891562e23b8fbeab1327e4ab3ca0b077e27ca999d227142a0d8c4ef4f5389663d4a862d3331b0927366bd9567170124668628a1f093228a247fc49911c5233e46786411399233e51d864313a922b6456891900d223fa45dc8cf00d622ea948c92925222492ac3c06b11bd56064588069124953b608f85150b694cbe36b932f29d94b1e2a592c692ab255430a895aa9e7560452294f3146156160ca892ea8e351c44fc55838b0a1daaac0d581136218544d44e438ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x17b435380fd021e231a0e4c3af0c02237404f80f681e351ac0e480f1297657420e4c1eb0e72087c0e441eb83d603c410f94572396435210fc0f122ba5704a3541eb805251ac07884e3046207aca2b8c7f195233c457d821f16b907ae014955d01e238640f594571d2a09844bb44e39c3242a20f5c02928d603c470c859f0d4e03f446381eb23f21bec3828dfb09c643f447340f1805251ac2cf80f10ef2231454394150dae188c10290e68c4700ec3114779a8d603c401d80290b3e068c3ef86d70f66556c41c95cb0ef208143f047b39f32150436b87b30076442c104820525ee1de49d78f71264d1f7ea3580f1005257d43ef8103282a1aca3efc04f2bd600ec0d18091253a08143ef953d1d163eb47b847df8076013c04882050fbd4a7601d859f034606ec86e953d0fc102462f685eb012103c6014946b01e2167c46286d7244b405c8a340f1ab8605dcafa95eb28d600a4af69457244a56bc0d882150632068c07882610bea4a74067811727de4ba2078c0f104c217d2078d5f5005256bca3581a32bd654f4af69457244a06c431686b30b3e096c07884b7261611d406c80230b86045c6e840f1805256bca3581a32bd654f4af69457244a19ec07855f584be0a3c2fa55af805256bca3552258b3e2fdc9128f98abdb00a4a35859f034617b435385eb0baa5304a8386a1215218b46f885f8a8af515c63f55e399d210fc67555d599e21a0c67641c998fe32a46788afb19da515c34181c8aba351ac01495bd8b3e56f20f5c1eb18fd03f657d8b5d01fa33aaae7d0a90051571631395bb9d7e4fbc3a655b382061acaad7c59f1b6a05daad1c9f3091a280a7f8cebf1fe1460e75f918297fb0c7410749d793ae2ff44ea42138642084aaacc00d003e04b25e0cbc10b85555e3ad88ea9d2b0a341b58e9521d14d362cd934caa9b05dca8bc0392ba953f647688e90eb223aa543c04f150e097c899426198fe32a41308cf0a9f731fc85bd0b719d9079e0f38c7ea9eb1d7c47541f799da33540fb8afaa8f330b457d81f519d9519e1b386c0840308041d953cf86ce07820a8cafb174233a40a88ceca73f33a41fe8cec81f303e457d538b9c961f5a726ce4b118931ce6398e4ca62f16f498b8ffc8c4743743f046219dda45f40f045618c42158431143c9985a0f24674538591ba0eba8c1d1830e9945ae8b58afa81f303e4675533187ea12f2980c09323bf014472e51bf807646f28b5c0fb16b93b1e37486f9081656da59bd1791d8d07ae57d81eb19a9079e0f38c2c9037012cae840f790362cdc07b8ad8a03706e40db8567203544b628d851f1bdd382629b8e089ef314dc7bc512b9376070c4ed510b8ab600ecaf695b6a1ab43544cd4d3b9a76226a7f1cfe3133539d628f93a51cea53d286ad39f133d4146a7d89de9fc7261c3af899c9fa7154492f4f87a50e1c22639ce4b18e53da6387851f01293c1e765817c9d7b1b5ca3c8607034e16c42f495fb0ce53a6649a8759126d38f62be83bb1d324c9a6ead1530da135169e28e3c9a7721fc3af88a09717127c5c54c5f80b25202350c6a113e522ee1fe93ce8ef3068c3bc48ab8aba2d3a2a9c553117622aa58ccb191aea0ffc58a4b1987f20fec58c4c538936263a345c5cb0b5a1a2c56c4c3f82ba43825fbc99d130e1d6c4cf4bcd97ca30fc1528bcc97cb0a8c15d8bf695c704540ac812c903703cc07d8ae2902f076c0ec8565000e06ea3efc709207605da3ccd55914151de636b8f990e123d9c2e194668ed3148c19147538b561a2a2e5c5ad0b16172c3cc90d48e9707640ed801122591c668ca81e08d4328943ad8a268d17162c0fa912b0ef11996a8e8b4e8c3f1b6c171870e8beb270488589d28abf130c3a543eb8f66156c629875309f247ca128d567077e5562059c3ed096d01be13f8718808f096c13d8c7f216e1daa014c047005233d4aab85f4808f01bc0148cf50bea56bc6778251016633b434388c50dae19ac336866507d62d74add804704fe15443a79601167d0fae6768cef0b0a1a1c30f40f183c633b41fa851f0abe1c3c40b81f9040a37f463f880f15f502ce037802919ea17d4ad78599118a580cadd406f805233d42fa95af19de19ec32f80f11d2a477c67686b50d1616145ae95bb266209ec1408c7f174216b46fd80b319d20fd40378ebc81e300a42fa8cf50cbe56bc67780f10d162d7480b83ea8d1733bc67685850cf6187e12d81e32c0e56ea206c15115f503c6ad78cef0d4217b4b068ceb1bf656ca014c0f11cca00a467a85f52b5e367cade915d01e300a467a85f52b5e33bc46286d701e21034676868716ba56ec30380470aa2187c28f868b24be53f46e991bf1fc5187e38392871fc637fa023c0470c3d103667a85f52b5e00a446286d7081916a63318fd31a5e227a078ccf50bea56bc01488c50dae33bc12881e316ba56ec303840d19da1a1c2c2889f01e210e42a8876901de497ca7e8dd3046216a400085cb10361e023b4cced0c0e2d740f186d715161a2c1fa851f0abe1c3c383881d12ea168c3bd8afb2bf634ec8288ba08d1715449568def0a36372c38384db1fc503c667685850d0e078c07880ef0c3e110c2208ce919d637c486883f51ea22bec6ea802720ae31fa30fd54d13f503c667686870dae03c447483f50a3e157c3878707103a25d42d1877b15f63e1c69d80fd0086) (ReplayFast.packedGroup 6 0x33ac6f7809d004e012c2fc80ae97b7156ca0d4b3fab4e05da58bc59f0c6125ee732821e8edf1b5ca8245cb8bf6068c2cf8b3e87bf083c38790e10076147c7b8421f843e45741ef44a1a666255a10fc0290b96167c27180290162087c25083df0ede515c86a45cb87be128410f80b100521dbc2e547b39afa2c5c1fe8d728edf568471d44a1843e128486a458799d61a3467643c5878a00a2250c0290ede167c25085868edf128410f85cba9f64352250c21f005202c42fd85930b62385c33784a10c61115e04a91db0a3e00f420d43df843e23121e2d5bd29f5087e1e29251043d0cce102810e816702cc5ae421f80520f7c31683c501621a7c34d84570b9613c4087876f2656043c1d7828921ee013c29c802920960ccc076847f021e34ac10f9443286d172e01480b107be115c31583c50d3e1a6c9958587118e03f42e5876fa9b251aa2e5c04f0502038e9f280e28b0f53eca2b84e38076381222bc02907be18ac058869f0d36455c22b82491c0a0024005803b12f6515c07b88c688af00a41ef823101621a6c3d943df80520f7ca5783c508ae138a023cb7d207e307c2c380471741138e01480b10d3e025c81f90cf021602c4014869b29f6025c81f81a707be0f142fd88c70b9618a427193848b9753ec04b8bdb1329115e01480b10d362ff21efc3c51c3200a405885fb07be167c31c869f0d3603f4a2b9265118d0f7e01480b10d36515c04b869f042240fc07e90cf0212231a1e2c02901621a7c34d83c507be1dbc315862d2bd602d4602804f08ae068c94e953d040a3a2c8698ae888af0f1401480b107be1dbc602804f0c5a02d429c95eb0c5608c434f869b0cf617eca7d8bf7049e47bc04f953d08ae01fc04490711bf24f5435084c90b96094428d9183278a531c2c145cb96f2324c62c85cb1ae9115e02780b52bd600a4a4084570b06460ca218ae8980b18b405a869f0d3617eca2b8e7517ee08446f88ae88edf0f1401480b1219e1dba5edc0a916b90f7e1e2802901621a6c14482810cc211945ed862b07be013c60281a3253a44e4a9e820523061c247758334980b0f14058828128d50f7e0148bdb0c5a02d431580b10cc2119434f869b28ae2fdc10881b1214644e4a9e918307be2ba25edc0b1078a0a04014876f8ede52bca35476f816200a434f869b0ede372c20f85f90d412ba6af18b5c8edf00a4058869b28ae08445fb43c5805202c434f869b0bf6455c1e281a30b3e1dbc124862d04be02d475485f52272460c7c892f90a3e3a2caf7841e8edf00a41e280b10bf61dbc2fa825f045e00248e6476f80520f14a5780b100521a6c1e281a30bf61a7c8ab859f1d5244e48c1879904b618e421c945717ee3eb46e58db501ee402c458811f17b630145748d3118050f1601480b10d3e455c34d90eb041e084419091cb0bea097c0d383c50c5618b4a9e90a702164c2c3b750a7816a00a4058869f0d3617ec33c858323061e64a218ce9077e1a8428f83e7214d4c2e298817c8edf00a42dd81a70d3e455ca9e876f0a9e157c9208051044e461a3b7d3ad0a3e49540bb43c5805202c434f810b005202c48e585f504be1dbc21c869b012e2df42fd822f21d6083c19082110cf61f7c63f8c2d07ea147c25083c50cf233a41e593aca5f31a2c35051cb816251ac13f80290d361a7c875810b041e0c84af3476f805202c434f85fb016a18e42ce859b1bca1dba8c1c51b0d9a1c1a8abc3b90776551a875c0b100521a6ca7d8bf6a00f03c474ac00925f902c6ae180b09a83164c8c14a878c02069c75f8fb091b31a9c08540f19ff63a22059cba101ea33aa058c02901e202c40598e0c816323640588bfd016253ec05990d491b302cc46241c991b2235c3ae88ec816702c435980f1005202cc124859f0c0218e422982490b3e36d40bf40b3816200a407880b30c5218b404b86b3096212b4251844b08a6448454481c90422083c2328601034e3aa419087df1d12506c14990eb1d6a3e4c28585c28fbf004480341c9805202cc31680b10d66128c23284ad096253ec31480f10c02069c5fb88c71d524be404a81c8816702cc11880b10f6719ec332cb5d29f631fc61685cb19d902ce05880b3041e1acc01480f10c0218e42ce859b0cca12cc18e80b50edf1a84446868b84a233a2332c02901e2180431c859b0ad615a405880b30422069ca9594891f52180431c859b0b3a15ac2b481a70cca027c744827d02ee05f46d98eca8ccb05dc4468039206a1992059c0b129f61acc33d8bf70ede02cc27884b30d160ecc8d4877980725784ad3468b816208c434540b380521dbc31580f1046202c4a7d8bf70d6619ec30081a70d160ecc18f9157012a54f428f80b30e0e160c366954c8d1753ec63f8c2d0d1633b23b7c0b129f62fdc01480f10c0218e42ce859b269a0c7c1d78177111a40d446e40b38b86102405944e3803a2cec75492f883cf11c491c40b181e200a40f384e3118a02c46a044e3805209862f68d4083cf405c01480f103ce164c8f341eb985a578c5d08ce90062066c3b7931083cf03c40d380290c021a9ca60859303ce17542c18ea907661bec1d7833306621b0a0f3c8c503ce00a407886a719d607ac31690b9016a33a421f8b5c843f042c0bb804f169907ae01486010b26405c31c41e7843e079c18e820c83cf07ac0f390d4843f23140f5c1e70052)) (q (ReplayFast.packedGroup 6 0x77c80585a98ade18e2078c5650b3e077ca35801101e1112e25783c9008e00a43158953034a571420ac44b095e0f240588047005210542d485c90d6612cc5fb90a90b9516a620a844b095e0f24058804700522fdc46c86b3096616a42e5d47900a62cfa2d4c029008e02c41e48953095e23640d2953d020a014c3114415895e0f2405880290b52172435984b12b9e51ac30084148b9312bc46c80288b53112c25783c912a602c402381a5005218b45fb80b52a7a3a2c35085a903ee1c3c9ea851b0d1516a601484af089618b405a86a7021242e457445978b6e1a9c3274587a54251aa257c3c92b8e112c462445580a6148c9c3444b88960ecc0588455008d11fe30082490b3e544222ac315299d112e02392a101625742206d5bd28d50f260588047005216f41e4869f0212441c13d94db28d50f2602380b1081a00a42fd946b0b3e0f242258455038b071446244558b7a19cc88392b488971034ab1946a881b16f413d8c728793011c05880290bf60ebc2de93ed050a38421e2ce3304a1087e2068ba0822335dc62c8d750ea62c52058c1110162011a088c3c9012e044410f804700520f140fd8203207e1acc30084b1082b4d3431c43c58052087c33d81e301de042480583c48793044410f94b1008e0694014862b0c4e18b41e4820301124f541d992ff19d256ec1efc62d016a54f47f395668793087c014862d0cf6078c0778109078b1a9c25982171be20542088c21f022200a210fc0470162087c4a995f9008e0694014934d071a16dc873438da69a541a10fd5f9008e00a4058821e851707e4a35425f84f651aa10fc5bd0bf64d3486181c50ce6129421581090906080c7b341c58b7a069433695a4833727d450640b183fe0412023c19b043e02c4023865d0cbe0a2c12f946b2a1e00a4058804704be1a6ca7d819b043e1a7c059838d038a30348d695f0838b02c401480470d36097c33d81c484bf0a2c0cd8047043e00a4058869f22b217ec0d1859f2ac23afc263910b005202c4023821f0336068c34f91590b3e097c14582050bf63afc34d83de84bf00a405880470d3e02cc12f821e8517011c01480b10d3e1a6c07e9457051608441c6c19b118d0a2e01480b1008e1a7c10f865f034617ec8ac859f1d7e066c32e95d905150cce71a81768517087c058804700521a7c07e825f8336197c14588d1200e097a145c24904be23420cdc28b043e02c4023865d0cbe066c0278333071a51aa199c28b0666536c0144333843e02c4023865d0cbe00a434d819b06660844a358073071b027c82680ec866725ec014828b011201fc10291cd016200a4023869b0b3e18b486992ff043e068cab0869f22b217ec75f8fa11faa460c27d8eeb05ee577457489da8517011c01480b103d71a7c087419b808e00a405881118d3e042a023c28b016200a40238e170bf616c42c9897b03d602bc69d821f0666044433984770b5215f40cd8376866702cc20c80f683d707ac145c97b008e0f147f141eb816200a40238e170bf638ac25785b1043e07ac3398f15082a3a820f5c5930222580c084941528d5067604d802a8337044436b85fb0b62385c7f586730a3e11fc77e859720de382c0c4946b23161f7499140af91d253d446b4047843e1b5c0588029008e066c08880af0b0e067447480fd07be0814a35809f195106760cd80af0b0e011c058819d28d6433c0e2c2310cc906760cd80af12f600a4058821f008e04442fd859f0c6618c40d8819d0ce60cccaf9419d8dae34ec33485a908563d448c18c44815f00a4058821f008e04444bd86d71a76156c2fd85930b623fac2f886731bf216a42be871706ee0674057946b1c16581483a40af833a02c401485c9046217ec715843912f617c40cd8d3b03c63834104820701fa02bc474419d843e00a42c9897b1a7602c42d885fb008e044433985a90afa38ac5fe8209242d044633681108337011c10f8029016217ec23b81110ce64794229817c822319ac14482810b9651aa023c21f0dae00a405885fb0222066c04b85c90c663d5c2c385650b3e42f4a35804709ee49fc7ff419b822202cc10f897b0dae34ec0f18029016217ec118819d11d2161c90785b11c56066c899867304be10ac12481eb08aa07120cdc029016217ec088897b0166067447485871c56087c8ab85931a7617c490786d70336580ca32946b040e06c4728934b169e4f040b2813d103e39da0cec1110215066e2c982092c0651aa088c21f005202c42fd8111033606743198f570b3e41dc9a6876f28d60c8425d87df0cda3a220cec1110052087c4bd932f08a2112c22984390dae078c05885fb046218bc0ce913304be09240e2828b097619cc28f93ad09960f22145cd3b0cd216a20e2c4c70e2e2f6c3a7419d8222087c4bd86d7016219b4037828b09760e349b98b4e833700a410f897b265e112c2298d3b0ab602c42c985b11fd617c425d866d0b5244cc2be825f28360dda088c21f005202c42fd81110c6e18cc2528565285a19ca088d3a1020a01fc0428089046225ec0f1821f005202c42fd8631096a4f542cf934d0cda0c64899905102ee38d40888c7f033a07145ae8ba119d230b404d83b5006e1e4c0cd406f8cda11940d3806e99533dbc9024c05944628bc2468a3697fb3af4a3541eb83d62d72057c21f0dae02c4014920f1ca231fc6548afb16ba) (q (ReplayFast.packedGroup 6 0x11c014946b281e069408186b325fe4e2c67495eb07bd011605885ed015a011c8ae80f703f20c640c080448223054405a4045808e009c3eb86b300b207842df85c10ae6159433d81a5005251aca1c8c5f281e439425184a7046202d40228f2b02ed0116350946b013e044412884c30a3635148c38044830300a40238027015a02c42f680f703f20c643eb86b300b207842b7856522ba19ec25884b30c7208c4a1c80b503021a841e2811082ff4fec38c40f781ee45748b592ff11ad03e658c87b281ef00a40238027016217b49a6915d015a01640d280f70d66556c25884b321a64bfc67480f902fe18e428d856f27f607820cec249281d05fe9a680f90c7215bc1c69567016903e69a685ed21ce0f7a07bc047004e03dc01440b1815a011c01480b103fe0ecc46280f92b8d02c60568047004e016401480b1063a0c640f085650b7e489446240b181620ecc8b580ae816302b4013817f1c82392c058417f808e07f405895f30052011c01381a501ee575444f838c81ef3f8408740b187662312056c027008e09e407b8047004e09e41458047004e0a0c05680b122d6436c46b40ad808e02b401340b1808e009c13c80b101ef07eca3540b1808e009c14182871b8e02b407b80b1042e231435984b1096602d46f890db19d238ccab340f7808e009c13c828a8163073413c94c528d502b614183ae804f05fc02380ad004e03dc88385bf0b8216f40298a95220a02c47768623012a147ca358e4b0c3e1c3c2fa8a55151203020bfc047015a009c07b80b1220e16fc0298a95220a0c543108f6881ef02b402381fb28d600a402380b1004e02b407b817f12a6067402981ff040618849a681a50c0207247548f730fbe1c3c744851b1f6218b43cc86a1016a0efc674419d83fe0eac02981ff040657cc9e7417f805203dc34f8047015a080c01381fb03fe51047b3946b1c963dd4713848281ef00a40238027015a03e407b95c881f307fc0fd82030bf616f4a208e4b0ce103de0568591008d03c62b285a8815b02b402380290162009c0bf80f712a6069446388d104ca180423f8a8b28f216dc2c98a9522463c942628e2100ba4d7437c8f96815b011c013817f221e02c401480ad0d361a7c77680f901e207147688b4e81e30c540fb88c6815b009c0bf80470b7a077400b910f005217ec0d286730ce202b4078837282ff05fcae3817f01ee078c01380b1005253f4468867b0bda09940ce8e8924fe2a2c5448ba119e233b410f800904da33a4673859d20c2506a0cec0f729fa17b4118824917422bec5ae8ced033a30b20bfc0f70162011c01485fb22ba02bc33d869b038a080404b95db207e167c6e58639087205fa100c0f70162457405781c50dae00a434f91570d36011c2de85fb034a18ac31691a70ea2460c100946b042e0cc418c9295289e1bf4003805f2192316a100c029016202bc3169157008e06940fc8f91039233b46748f9f11bd0716014869f0d3617ec0138e750d422becab68cec82ff2bec67681e3117633a2060c2e905d5009e0138047018205fc0e28a8b0402014c776852303be15948ca8edd26061152100c047016203040bf8053040107269a68ea91d15071602380b1004e03040bf81c9038a23120e4c1c900a6371c36b82770c4651aa100c08d007205da0e4c05304f62a5c776913128d50716023817f00a60304013900503be16fc311858682ff030401380b1005203dc46395bd28f103060148047034a02c4060817f038a254c0ff8591269a07eca35860104ee3aa47d695e6838b07ec12f417f808e03040ff8029039e06940bf81c512a60e3446241c5a69a07120bfc0470b2203020a8c2510d41030602380b1040245740e680f70182371c0e440c181ee00a402380270182080435989530cf6078c13b946b03f21c241e4903b02a205fc22884d9235d0f2602381f90cf6078c0d280290c5a54f40d88e8b246a0542100c0c122ba011c0e680b100521a7c32f828501f2072646b952919ce0d5c47640c1a2ba02b605880f7015d009e01482010d36254c0e48593008e16dc05881a50bd6009c0298095222a024418d94e7007651ac30082770b061af49b84027840200a435380f90d36254c02381a5079220e42f586a10392164c12d8415174233c457d85f919d62d7404d84630092009c3c780c128d61e14300877f0c7210e40564415805208043538047034a1a6c4a98839079217ac35081c90b6e18b48d3953d098e1054545844b0df61c1416e82e90d86380c2a084848897394491e85f8882b1a8488b80071fa217e20c8c191169d0f260e480470052401488b80070b260f240dd8a8928d62a2c13b959307550f260e48201008e0694014869b12a6401488b80070b6e469c26383c928d62a2c13b95932ae10f267038028840300a402385b70b26069410083c912a656fa100c047034a00a42c985b70392401488b80170402541c88a80b101ee53f2100d117002e16dc2c985f30a3e06942fd8feb21e63aa49a241c98bda080420a8953008e080c01485930b6e02c40d2950701ee072220ac201008e00a41e4c593038b17ec0e242018402011a078c315269902c625783c90162011c01480f10b2e1acc258841508961724a358e4b0e9517262cf88170c7217f491540f1895e0f244a980b1008e06940148415245a112c078875104ee51ac0dd80070076) (ReplayFast.packedGroup 6 0x12a489b47c98082316a0edc1db224647cc2b286d928ed1f0e3538cba875f2c2c99c8c3a8693314428742d79d7e3db2137d4f125b1080e71d83151c7a0c5410191910a9e151429a85330a6246a41a49017063a399418f826f06a20b5c481894112ee26744be8999133e04c42ab84bf0a2a06bc38a86d30fee3a1c4018d5119021d0c1f0899b132e18f490142d785ae1f2c47b42d79e1640f481a811d05fa155c16b8131075e274c4f78a31149228fc3698309097e14543e187c90ba21e2c4048f5d09a220cc1f08a25077a018c28f92bb08410ebea6783af13aa26e44e78e1d0fee200474387751f2a20cc4eb806300d647044e443af8262533c08e82fd075e27ac4f88515035e1fdc4008e870eea35440aa89ed00c601ac8e089e4875f047417e83af0e2a20843698309004e1c943ac87c30f8a17444298743190218f42da8a35147a12ac9f095a7021d16d628a84d2875f29040d788010eea20cc031806b021e04149468a2685af245c49a8929125e24dc488813510761b2c38a88210f861f1474c85d110a624cc2da84d51902144481783bd2a6224b2137c31f06923b2c1d781171b661d9471a8569007e3842101c31d06920bf48b6854f05ae0db41b3831f04de43a43e591b5205640dc8e18131040620ea137c26f043239240bb42d7a2da153c18e834905fa3b2c84682950432399418a831f04de43a416b87cb929a25b44b5895112ce0c243e581ae85af04c48da902b206e1b4c1b182d704071f0c2e88193040538760d789ce84df245c48188b1122223dc49b86d303860d7c76b80b90f8e09ba5eccbd9182507660ed81d90ae238724c8d1b512d523264c888c89ca34904724d2d9007e093a71ec3690692088c846940d22fe1c746d990449c774f941b583490eca38ec9f78e829c774ea418e83490ad205dc8fc8e10993f0d7c64f4e21826a0d8c7558ec29c330c241b090131f29208609a88211d850a6604080751b76008c14c82fa85d318541744e17853e30f2708c24f04b208a43184def88ca034c6f74e0b8bf619ba701c01328d9252639f8f950c8225226f7c56b1c7936f694391bf02c919c64bd81dc8c9315cc2bc8671298104de32481369aef4ef48a295149aeb12d4087496192c23b546404d738e0232ea205c6ed0815339e33e8d12900b44340c546458db23c4a1f2cdbd280904de3228f33026e0f944024ca98bd64912640c6d306c24ed2639d1f303b6130c4bd4c5fa03a38b262dcdf12ad531660e183611901073e0e7827b1d81097e5cd825f267d1cee247873a871b19ec1c64c458bba57ca4f1c75d2005204627f89e28b5716ac4084c27a2ae420a602c321294d16462468590923324646024b8b81de2e2a5f2c2b517c9303602b95de88631c7c2184c0384f64c5a5fec6d523052f6e18d937096af1b547284b1989fe3d52574c60720e92b7e11890b2950f006caaf4a558db253fa506c38928c5282637490b093eb07bc82b49e389e651da4edc5052915204633e8810932736ac9e9497b8db24db24b0c3612a1511ee281847a92a7078ca6e477783de1dda46cc72f0e191fe607084651f451fa638f8fda804f1d5c01347b389661c649344793832a257a3c2c4ab23911dfe1b0909e8ea73eec85a474b987655bc5b647358b7a1aca399cb570486309a38cc4b328211b0e0cb88e88d17148c731466b97da341c2668d208ccb146c383464f8aa23b3c79a438b87163b6a317c1991269188e49a819911d5188649a819512d5187e7dd8a0a8bf3145474b45cb823e2f9a2d4cb6d0b52348a2c8c3bf0a8e16422e4cfcd1e461c222e0cf1f2959161e2a585868b7f2c9c56f8443166116a62218d0c8b2f1cd477c81ae8b230f8c5664587877e144c3659023099d02c62a480b088ff11fc0c5456f8ade411a100c6cb0402103229cc6170c3a258226cc053012513161129160895f090c6174485949e08d452d4317827e0c5c0b4447f82f205049f54463a61a329a22ac455002e4f1a22ad3c70fbe001c00a804f2a39112e93682052945105601c9026881b152c7ae8f4f1ce214a4422873287d70c0c4f143df9e8e3b621e4c5490d96517a1e2d38d26f90eae13b8279031d0e364de8a0886e7027c13c90e285d71b2c61c42e98a96418a145c95b06c62782136c4c32afd099657c80fb16b5098e5cd838528de097e867818e84a31fa44209246843f1b2c7694203835e239a100c11d272d07de1c18c64838b13f47a0419d8e360e145cd8f6b0a72063a0c0cbb5160203fc56a417f827e409207bc54b1cf102c62a58a2c815b1524a8c40478e2a0d94a004045920e264a014ccf5004f011c0138059005201147ec80b101ee38048868a951c9215942b980ad29b605fc359810328d6317c77684a7012905fe7ec88c50c662a1c12740b1808e009c0228fd900b202c407b8a9502fe51e45fb94391fc505fe0238027008a3f6402c80f7152a44340bf83eb05c6574a0bfc17f0052011c013819d008a016407b8a951c0202c47ec85f517ee3b240fb86a10eda098c6fd939e82ff0114023802700b203dc54a80b11fb23f8c46281f70eda0faa07bc047004e01140148279081902c60238027008a02b61d99451075d01160148047004e02c402281ff00b202b40bf851b0a3e13e42f6862103f60ecca35940f0c5a510c07b87f924b63dbc0888d4d18b20aec60140f7804e)))) (q (q (ReplayFast.packedGroup 6 0x15447d38f11135639dc1f1950d091612c44d885c710624adc4d047e59502233404389a71f8e26b4289808500c62f944d184f113520efc1a589a5136621a436589b518921c6c3fe87e5105a49f45c58b7e97cb13c454088cd10da21bc09f8dc31cbe1b6c18d8fc700c6021c03e8071023a04844d689a71cee144c5f289a9077e3d743fe87e524fa26ac7d582f522c12f96436886f1502233409f8fc71b86021c72f80711cee148c18d86db25ce13c4217881f02060bd405244f182ee049c4d68121024a047454088cd10da21bc29184f1027e370c36d8063010e05f44d385310a661544289850f13520f841df8f5d0ffa1f94201848b1dde3eac08544f1928e05dc09389ad024a2a0446689a317ca0574043817d010a269c2a2855112e226cc4d48f1d06020efc6a6834309e226925f2c947134605dc09389ad024205f480b89b30a8a1b2c27889a506aa0d0c4348c73136a2f947f28e2f1add13c64d99017012e13c473294f320c626d2639c127135a1b2c04b82ff0686355c6c58321251e1beca6b4be586a226cc365809717ca26d47328761134a53cca2a4be59366025c4349063134a1d94a794b0d9ae60eba540ca8112122c345f289a3191e0da41b689a1136a26cc3698eb1128e42444d6834b012e1524761906310a61f149b4897124a231ca647ceb1128e42444d6834b012e26cc2a48e65063e26d41d690630eca31ce80b94f297cb2a04484936f161b26945868a81121239544da8edb06a24d544d189a5012e0bfc4d9834312f12a06077933706962a044da836d0326097c4a34a8195022f261a5809706e20dac82e92fb136638b42a785510e2a356c4d6822118be4d9ca794b8baaa226aa5bfc9710872025c4d894f30b8e126434c4b0d832e251a56dc90927ba0d9c18a8eb687a30f4470f8b7e8bc74d4c7de85e31ced104e20384130a1d294e0d3901493af4c3c69346819276343c68c86811a3524ee49d86890d0a347a49dcce71a21232e5298a788a3b091469141298a3a04a2438cc2f183a097460942bb857630e2308cdcb24c50d3e11e8cb68613156c136416b9b963a72022c045119504a6094816a84df077417c419f9e260d3c0cf420383ca4414a61419f84063c540cf91a9023a080c1d987630eae50ec8c892731d7209bc2a7861112d628c452289351492274c4f78a3f1b0e214442988550ba21f143f88f5d06124874512954f133918468c8854f0a8a09bc1018eb924e650ec1d4835107661d8c3ab861110e224ec42885d113ae06bc4f5896729ee28f24ebc1af145921c60cf91910a9e080c75c92731466291c4b689f11482185409881af04421fdc400852d01d61dd40c391631065184649488f7126e24cca7b891684df067c8c8854f0a6a49cc101943b23de0ecc3b191a9263a148c43881212a4209bc73b86112656031c77c84b48d1f123c39d863f10521a3a4e1c6cd1f2d25260058021022e51ea324c0d320e509be8f78649021e008c042822704dd18468b28611004524ee38a8f950e7e27b432089b891ff24b405f891088eb0414087847501d903ce0798ada8c27184c46f88ff11d1223e2ee92ce91132fd45f282b705422f223e3cb0d05522bb23dacc4913c91e461568cc28c272e2c511849b145d184611380a486c739a46a8419f833e080c75c42e986c241aa0e3ce811eb9067e309819f038e27ba110c6cb023e3b120e3ced7033e18444dc89f10e2a234c4a8834f0406223c4f68e3b1d1e190442a882d1e8a4e844f3419f8c26067c4b588eb1b0a080c982819f069e080c4478a451c223b5c524896b06c61b4c47589d30c8239fc9d08a3f146212740e3899d1df212f478e93b11449071e05c93690f8e4c620cfc613069e080c4478203260a3b5c9d0822118e6067c6488193038d08860cf814d1dae40da0cfc34f0406067c4478ed527523b5c1108eb1126622c4724892912762442110c19f1dae3ac449b419f869e080c4478203260a1ed476b8c91274231cc0cf81c78e2a25344b4895f0eb225243208e96833f067c4e589d113ae0ba20cfcc91069e080c89e82311f2a214442985d10f8a323c0cf8933133628bc8488ef9147a270c511419f817204d47ca88570f22061c0b9852710aa20b43d888510c824a9499e8275033e22240e38220991f1b4c9b44c73916e53f447482e911c51ed676b8203126e4c1476b88ed12da0d3c64889d501724e8473f8ed7148e28cc30a88ed093a148c1018a410d961ed44cf8ef9144e12f48fe93b08f6b28cc4ea8a4703c60c040e187b5147615646398c8e8c270d3c3094f1586d60ea2309c36b0c253c4e1a78203111d3be62f893d9180a022c7c890669daf080c1a7917098fb2be48828c7c9dab0d3c10193649da3083c4bd93289d9715c42ee86d926d53b262ee92d69d8353ac3874ebd87720edc20d4eab80f6474a750cdcf00460cdc14e9482901701dc8d247a78d963df231dcb570d9e54fa309c20307511846101930484431b4c38a90630c22184c11087a70c760a5c363880a9d331c240f691bf1f09191628f86449d2f3b8c99e4e499d3224ca648cc9106c20d8c4a64c91a41225b23dad18d0f6a4e6a647cc8f192238f68eb92ca9c7727b43ac89f09b7b148c6de87090e163876a0a8f8c9c230d3c98e4d85832624d2640c31f1323264449a4b2f804e361241dc727165d1f2e0408105021e) (ReplayFast.packedGroup 6 0x60c0d1801b034a00543ab8d3b2aa2224407680bf032a21747d68867038606b45c844e18e3644d2232c3f710fd11361a188a0875f0bfc2708878801b0fdc232887f114a11342b58f1111421c541fb887f0eb6221c006886901ee225436293f0801b0fdc43f88a1068615fc0d1800d034a15b40d488790afa0c6436d86d126061bdc37d86fd10ce153c8a68c0b075e25fc26f82e5082515ae1ae835710c239bc43c444d8ad600841fb887f114a22843ad84650af6069c0d1800d034a15b400a823118424e0c31986390dee1a9422688671976057404984dd2ab111360d381a3184215ac0ba83f710fe069418c8321042221e442e955928660d5c0ca888d1956218422683290aba150a2c0c677215e2f5a2bed47510ba48a49f888948ae722245e644e1861a4bb442e446587ee229443f81a311421d6c2b9809708ca13842bcc30b281515ce1fb887f114a22843ad857f034615b40d4857317063004368812710ba0c346724573834e068c0d284e10ece3e14352825281ef0d0c07b456b834e068c8f7903f012d13860d181a510ce534c3b343f786960fda232c1a703464e0a1fbc19f012e069c0d1903e85d31b4c17443b98aca42721dbd181012d08ce0078321010a148c7ce880b25360412071c00f034e4002048d0a9047100861a68096803b48ec04b4017921233d2007c01711060ee42b985810afa15ac2bc8d2f001e02448b984651116217c186802125a6225c00e811f110a2fcc5f1851f09521c0475e4021812245cc44585730b0215f42b585791a5e038c1db888d114618c430a85a90dee337a00ec85f076e4b4c44b83bf0b95003e071889f07ee15cc2c0857d0ad615e469784e10466008423285591a720a7c00e800f0e860d341178c648e871b5c119809122e6038c2b58749069a451c9a3400f846602448b980e3001e15e42b586310e860d3419387e5012d1d0e27086358dae3f12270c4650ab234e41fb887704660cfc071889f114e549443d43f78b0202446f78233002e45cc07185790ad60d3431883f6846708cc04880e322e65022119c091046645cc071889f1116185445142338466005c1dd8882846708cc0bb8259001e00842b591f9064238d2119c017012245cc07185790b020074119822f1bde0fde4358767118a348a119c097001e15ac11943bb99de0e6466f43b981c6227a00bc0e3012245cc2bc856b033e18d4232800f077600842c0801d002e23341178f5f0c9250ec1a58105063a2cfa071c0e3110602448b985790ad6067ca5c86391199038e048900d110a02448ad88a710b60e441dc846501224a0c43b835b0aaa0ee42328091250621dcaad863d22b613842558559076e008400e8573002e217c4318d391a6e45cc071887b104207841c78897111604d43a184bf077e144c42b8c9b1b1a20240e183f7223e2c8242dc3b908ca0244941915b09c23172071c71511450246071809110bd038e42d80e30332220a4a3c36b2119038e0cf800f0ad6038c1a581bf11b123360cf8097001e15ac3f2c1bf184108ce0df823281c7067c2328579077200742b580170c7218cc7fb88cd0eca038c3f24909a55e2db2048c56b1212067c00781bf076e34dc18f85230af2005c4d089471d8202444b84947833e15e42b587650c66251a4d0c56b0afa0edc69b86d1033e003c0df831f0a4615e40b68f8d1dbe1c343b289719d3e251e1a588d892132424431941f110524261db8d3708ca156469c8aab114e21ec44b888310d2228a46cc241012d08e611c825584aa025a466c46509461984a60486f985230e41598bc690db0e6c01342ad855a338a42cccc307323312410c87b0da6229a3f2c46522ca128c8ab425784ae08cc04b44f1863213c239bc54f109e3782278cf9723262362131c3431aad097e83287f9031d025e12f894709e244a44d280971cca26d204bc4f11212098c4d1830304be251c89489a5012e0d2c93989b31352152c83194f30eca453c92889a1104225c2131c4f104be2b6c4a3425f9cde13c448489a30e6e3c044d6825f136a26cc4348bc91349097e4d9826309e2242439b8f01135a047c28a89a30606152436587bd070a0cfc12f42639502233439b8f01135a268c2788909012e0a5478289b3134206bc3fb8e872aea098c4da473790de2a04466886d0192268c1c2835109e224241818097136a26cc7ca885917921f54a2989a489e32a04466886d10de13c49d38ef11f363e3c09d8fc71352269c05b80d1135a26ac9df846689e326c45f289a309e2251c1a58fc7134a26cc4d6835505fe21a436589b50dae1f94a188737070653cc31b8d910dee35623f2c4f113663f1c4d68be513460d2c4d28869136a1b2c17f894706aa26c419f809713421f944b892f729e63b4a3f2ca81119a3f1c4d684f113661b2c4d880b117ca268c1a589a505fe251c1aa89a90fca0cfc04b81c3291a3b4c3e893c329e6174408e8c491dce550c4d349b18fca2f944d184f1067e251c54088cd10da025c7e389ad24e63c444d289b3023a0d5417f88690a921b2c4da8b7f134226c497b897103864f0ca4649b193421b2c2a482ff06aa10e454088cd012e26c4769839f0c1e1f3c3e893c31fa61fb43db85d1038626ac79f82cb1fe613525bfcf11024215449ca88318c9204123f2c94715022334436886f012e021c03e8071010a269c7e389710fca)) (q (ReplayFast.packedGroup 6 0x2a2c54487670e363b3c6ed8a37267e02f49ef4dd19ba224ca6eac195142136fe36189688f7b28441a089ed05fe1ef44998a11030636fc4f6904d12f3291c5088a45118a25e23deca1105fe08c44e8855d068205343de8a3d0986153c28d816b18122914136839f0f9e3a1caba8a470e360e146ed8b4098131d5c82688c48f7b27441a98933023e1ef491d8f11148a18dca79886918120e1452347bd92660c3408f85150aba29141a186cb0a9221a43de8a47052a3a6ca3794850a0205d47984dd1833223a2651c96919462844523935513da21a45224ca3948e328c75889329947067c04b8515023e2914365834701592dbe2a486cb06ba1c54978424184820b3e1a58176848309041b482ce895f2d7c2578cfc859f0c7c75b4241863e3adc18f83b3033e025c1d18127024a148c6e889ed202e18dca5f82410472351c81c8db50662202c77c8565097a184c0f08b6f054e0b3c6514dd18a461b6c80b86372aee09026e7c9691d62372e4b48dc59caa1d9a6dfcdbf1caa25a26dfc3910ecd36ee0068aa49b1b1c541a192f49b0f124483584ed292936165f1870c9ae743f4335824522f52a5e59d8cc293532a5c4d447a39bfa1e8a199c019066535460138d889a8f406c0484d45855e33341218b5885f31b6c55e82f8801f003ca434737801e1cda278c00f09e1294e0078a528bc7003c2f14d41801e3a8231dc00f0c75194e007865281bb003c06e42d7801e0b5a14cc00f05311ece00787b2839f003c0e74d39801e3502697c00f1fe1072600781c89a3f003c6a24ce7801e4f12661c00f2a39330600795e89937003ca834c91801e4d7a0b7c00f02dd290e0078a42991f003ca9e4c73801e547a58cc00f16313176007929497cb003c9a84be3801e3aa24edc00f13b52ba60078ae88ea3003c3a84a0d801e2832504c00f14112f7e00791a6979b003c8384377801e0dda3b9c00f0ee50ec600783b083ab003c0ea4bc9801e3eaa5d5c00f27652e4600793a69717003c7a34b83801e4e623fac00f0fe92dfe0078ee09073003c41c4b51801e4c1a2ebc00f0bad2cfe0078dc4966f003c75a4b21801e4a7a1e9c00f07a52b6e00791d09587003c8c34abd801e36ea397c00f0e5d032600780c8955b003c7594aab801e3e6a552c00f1ced213e007884e950f003c75f4a81801e3a9a539c00f1b9d29be0078dd08b07003c2c14023801e008a2a6c00f096215342618f888e67330495582370e65071e2e881c6892b12cc25584b1144a28e40a48a3087670c7c1a5817706960ecc090931d24e6067c04b87650a4618dca908241047255ec071849494db067cac74a5f9a3233b41228b64936b1d246cf486190c230e20dbc1b7226e52ca086c10d2226445407886ae9367292c9a249b1a6ea30b24d4d1170d591f0e0f190a90f85269e007815d166d236646c850d0a0e140427d834d0c6e1544a03870c91b314342838501187a13bc6d985710e3a096476f89a7135223647518e4323ae406432748d984b2236476f89a90ecd26b666a8ce3058630aa4d4c50d09f6449a4d3c4ef134e001c092903c91b330f40cf8097207e0cc41d4425984b2236247ec8fd06020c2c1878914934f13bc61e81171c6a13bc61e8db3022e269c007800d027a008c2bb85710ad2141c4d585770ad226a431c49ab801e154454349a9844e093a4d3c00f001a13bc61e8117027a008c12b822711b126961fa85f292e3003c283850100ae376401146338a9e49e41a5897121fe0d344c98632934727cc5018493142125c62a79279069625c446289a1869a20224b8c54f069a225404b496f8b364baa4b1cc3b19ca0a8c66949099212298c55e82b1154924264848a5f14e5242615182bd155923365618a7905462aca465d1e11df5229e291870c91232244a5448a3a0ca39bc14f946e913f329c2be948f057e0af46d98bc687bf003c1ef48979dfe4c5244ad27904da18cc30088ca91230afca6a488b89ea1414385488981e20ca43c64885a0ca0c9479c43a7874e0c8a441c00f0aee0034965918710e921fe1d083a30bda31141b393289013003c93a86330af617eca8345cba4da329411e94908a7314e440444cd90fe32d42e584cd17b921fe11e917a90f721ec65282a517b921eea39823d054a2d6243cc14f20f208f456a4877995a33f46448b051a32097407d877787fa1dda435c86b24d921d62bb8dd490d733341538d2090cf51cc5ef44df8a3636fa203c51b22a6137c203855e90c7416459c486196d6090c690485f8a6205e242eca5d1be5216e5368a6f0a8520862a1823b09fe51a4981480992de18644b147e58fca090c69082b119991f965b582b116b11d0e3a18a370fca124451747e591d21d0e8408743092e238a3a1d081145119de4c98e448b9732b45a8457f9912341c6988d188afb410c61c456b9ef6116a226c00f001a4ee21fbc00f1bae3a348c3425384a6025a1d7cfbb11cd06969d0809680370d6c7798bac802b06b463a400d87ee069c0d4800d08ca0054a378860802b228422683af034e06a438d9135067a0e0c1a68351012e06941cf87d1108200543b0889b24ba4b543628895032a3eec42e4015812e22842bd81a30ada06a400a889b0c66497430b8d47056231d200ac8750306006c00a9551112203b405f8baa834b1c6c0d381a9067a1b5c1c18875226a0d3404b837f10f2) (q (ReplayFast.packedGroup 6 0x18dca79928b01522d121b6c9d1069a291405e819f012e0d1c013843306da25a41bc931b194628f21b6c34d017a067c04b8a45068e009c1af9091147a1524365844b06da53a4523444b848235c2219c11920520d3416680bd033e0dac756818f20ba051462f8e2d0012038a1a6c34b0179046605e834b017a067c04b8a45068e02f40cf811924e653ca08cc11912d202f40c69273145d06360138a45017a067c21c86371aa21d8c52391ab258d046605e8a45033e433480b89d1145e18dca79818d1aa204643b18a46831b02f4522819f068e025a08cc0270efe4b1a05ec0bd012e0c14523918114220c1452381191d3625a40c68523242506361828a47148a28441a1818d13da0bfc08c80bd012e0d3474d896913a2226444e852708e6112c2198a37017e2ebc5dc87010dee192c3238bb717761b2c36486c7147a201c7dd81e3064510ce2398305148e156c5228a11068611640c689ed05fe1b5c08c80bd012e0d3422e84fd0e36226c1f790850b62129451e8d2b1bc210cc561444b88e60c14523855b148a28441a18459031a27b417f86d7023202f404b834d08ba1c6c22587490b7647ac6a58dd30dee11e46b78d2b153911ce2938305148e156c5228a11068611640c689ed05fe1b5c08c80bd012e0d3422e84fd1d3625a44e8871b1f622e045de85bb017e193c51b8a2f29de11cc6c484411b05149e5228a11068602f404b834d0a4e00a42d8ca11031a27b417f8a45068602f404b834d0dee3352293c305148e156c5228a11068611640c689ed05fe1b5c08c80bd012e0d3422e84fd00b6421438d889b094a28f46958de101422b0a252ca11031a0c145238a450686046405e8097069a3a6c4b4819711d21b2c0ca8c9712664f2caa4445d8abe143c51e8ac9156a1b2c37b8ac6823328445228343017a025c1a68029017a025c1a68305148e1c6c508818d13da0bfc5228343113604641c289691baa24cc7e38139027a28f491d86cb02b22a946aa8227239d046605e8097069a0c14523871b0a16140427d86d7031a27b42258a1105fe29141a1855b11363f948e38fc51a96046438086f7053e35bc2b485710d7e1b2c3278a3d1a561cdc7dd888d08de2b0c1918f2b00f64e920c6ca4514220d0c1828a47017a025c38d837f069a460419b89d1031a25a41ac845d027e0b7c499830d1a95117605e8097069a0c14523837f148a28441a1918113a2392c0c6896906b22b1438d8337053647ac91f86e30ab629545298dd30c9e28bc22e8d2b08f2157a22ecac5147a1b2c6b785a10dea35b477e947c831b0c140c68a4688b302f404b8a4514220d0c1a6802688970c1452380bd012e28441a9918113a10c1639c876714220c14522834300510c1601080bd817a087c2258a112426117410f8231060a087c09f84591421117610f80bd14220c34185893313360e1c09f896908b34f2c361444b870e25a2182c31b251655ec61542518eae393210fca11043e25a405e83811db641246e8421f9422484c50886c313da28441aa80bd1136087c51785511f8e28f41a082510466266c94594190fa21edc50882ff02f2291408e86cb0595087e10f8fc71479087e4f68a11113602f4119899b060a10e41aa82310682094452294f3043d09465088341113602f4119899b060a0d543ab80bd285a25e205ec2311422291405e863729e6112c128845912d211743ab90f90e361b5c7cc9503032a24cc7e38523147a57fc36586730ace1b44690445d93a22844522845912d2112c1288a37017e08c405e94f3145e0d1422e89ed24263f1c6e18a3d00c6021c2338a2288bb28441ac82ff1da6065436286cb12663eec51e44599cde1ef2225c231017a53cc31b8a1111d2065c0cc8969126630246e78d2284a308c405e94f3145e2844522834513a2226c22584591f8e24cc186845d1da60e7c36287d11082146c44692c71bc20ef4523812304a20654245896900822f241c28c2688bb284444d835106b2003c4b44459889602f45178a45142228f4365919710921ffc62481af144624cc04384a9021d112e11880bd29e618dc5088a45068a1d5c0138c0921f24eec38d89691c963e642258175032a24cc7ce93ed2a923222225ca110eae43e472589ed05fe08c45228345004e1c6c7cc93bb064e1b5c2ac80bd29e618dc54c8f4b16ee04242258c20817b08c405e845d038b15447e984a5085607142fe845888bb274450880bd08ba39bc4b48359146e149c5238767118a19d43268d268a4f1b6c2a882310ab6392c38d837f247e1d5c48695031542376c3278c65168229542d884d709f60b7c386445d817a15445088a45068a08c44e889ed05fe0d4c4bc855b0e361ef44b486d7038a28dc29381950eae24cc7cc8fc7272a148c48695ff0c9e19cc29e856708ba55a20e2c5511fa61294767890d0389149e50882ff06a60e7c3e888410f9e03ac09a80bf032a061c49985270a5a3f1c3988a9d8d9628f23deca1113a227b41a987bc817b284452283450462274447480bd153a36fc52388c506b6065c6808969064a0df485989ed05fa25e26dfca1113a2392c4f68353032e25a460483851a012a7605e8551148a1d9c38d8dbf098614f451e86cb153a37669818dab255136fe36b855b0aa228447988ecf1b7e0e14751946f07ca193c0a38a54817b08c44748551142229141a289d10052) (ReplayFast.packedGroup 6 0x33f216cc19711d604d495b800d032a3c4449a8121024a290a0a4c13501d650c4524413581d6292438d81350292061e3b08972829304d407589d3067e065c4758a490e36156c17f835512e61b5c3ab8755073e18f43e787ab0292086413881c3133a06540c38934829303ac0cb88eb14921c6c2ad82ff032a24d47e38149147d04d609a8a3f1f8e495a09ac13501d60c9c0cb88eb14921c6c2ad82ff24ae05264e98149030f00349e58f9d0642140409e8139024a05d46f9920b154a25c451c842f017e56545088bb08293274c166899d299e06b40e1942518262d246fd87b7094a1c4411e866a826b03ac52486d7064a274c166800d0ec2065449a85231f5a2dfc4ce88270e2204360d681c3182503ae0c182cd05fe03ac1c88739071e06541aa89350a46274c1668cd7151a2a3c19091f318b22672075c19711d606543698135072200340758305021a198449a8a3902924adc9308f1101962a920a4ca3120be3504512410d872203ac18281950da604d41668187001a24d47e38233147e125408680cb018a2a947888a3120be0524512410da4c204341474187801a24d451c823325063854069828e81d71b4c17f833f026a0d543ae839f0f9e03ac3e08e8705b239f43a081c10a5a18f40c380b7051f0a3c19382929a833f1c0a48a3e996b12ac33091b30d661ac42ff85e10629104e2d092e72606104a651d5ad1841327614183c4992f15947654a8583c6070c5428a991c6e3222647cfc725951c8eacf84cc8a8f152472b44d19f5e16443f787232b19053e28a854708ce0efc772814f24361342637cb811735317e552817898b7197441c909498ab04ac2618ac31986016c673447f88fe04125c0c38520922e02613c6612339300e2c285ad03de17325efc59f1c8d2ef62d186f70de6085401d81be977733f4644825d19652ee6303822e976f226c3844b91996a348411e8b6a94033294666823d16b11336266866a93eb2f8c2af487f8c0e19e235cc58907fa27d2308c33f13f2282c5098a150b0e27ca2dccbf319a60acc6944479818653221fbc00d001e153c1d18dd729a215740bc83f709f611e41948d2a88f300345619239086a153c010842d02d63082216d27906290e8e6eb800d0aba3c441d18ac3018610bc052832f1a550e8e788800d172212c4a68855d206a498408780cf007203240968b8b09920e8c22d86b9217e10b435786b50e9219e42b285b908260f721d1cf11001a2e44258810f007204b426480c906a2409c0319261019e02dc81a855129a20d3431286292b2e25e41d1808910fe39bca37861108f21a843cc8513097e17b435986790ae21b442be86cb149228e449a89ef0aaa0f8c3c3c6d302661e1c41946119f4a109c1a689792b2e18a4006855d0eae1a9458c86110dee1c0c2be8ce707c22edc3658a49147227bc50089d2976f290451a89eb139e28063698c9c91bb284c3658a0a913f281c3658a008c23565c9948ed10ae21bd444f43a3869a3c44258810f007200345c8903524c2033c4bc80c90c220e8c737832311fa118a308cf11001a2e44258810f1bae2d3431485510aba0d2c7378b1927f911e625888dd08f24e0c3168610975f12ac006842b0aa23f4c3128b218c522c821e8cb8b07a12e060c785b101a2319435f88a2968b0d0c5b7423183ae160a0e2c23103892b261188d46911308c44444097a082025a3e1c2310f850436118810c958f08c47094ac58462388a404c231101106de11881b6812308c404844df8462137a33bc2310ced22561188894898b131404b44e584621392529ca53012d18461188610861308c4184416b846205aa3e4c7c9012d2ad66a080968bcb179404b463b8c76025a550d04f012d2a76728809694ab471c04b419f833e025a523cc5b012d03c611880f0948b08c462f426d846209b2231c23108c528f61188c02946f08c480d48178462205a517c23128cd288e118958e942308c4a7949ed8462390a218c431012d27466478096935f08c4aa2499ba032025a4bcc2311d1125a611889ae8d2b1a5404b49338462528a486d4e1012d23a611894b691bb45a404b489d846252ca44dc23125a1226611894a4908708c4a55482584623a7a403cbdf012d1ef6118890c8f6f08c4947478f846237b23bfc231281d135e11884d68e6308c47224711846237fa371c23111b91b2611892c28d8f493404b46c3a5b2025a360c23124fd193e94080968c9708c481c464784623d5a31cd05b012d18de38880968c5b08c48fa462ba322025a313c2312235182611890d88b6308c4867452784623ff2252c231215111e6118907a88e708c481d445d8462209222cc2311b69112e11886c0886708c43c743ad846218221bcc2311b6d06c60d88096837f08c40df42498492025a114c229012d08961128096837308c40dc41bb846206ea1bac627012d0d363168096862b08c431c422f846208ba0d9c1b3012d0c4e3158096849f093c04b43118462210a111c223012d089e1138096823337a48db8096817b0634499811913da02f40cf8c5512d20c549378a4706ce50ec939831113a218dca79899b06ca0c3c6ac418d817a0d2c05e811913da0d9c18982410759046652280bd033e025c1a6811912d20d1c80b8a2f29e606321b6c0271aad04661b6834d023223a405e819f012e226c1ba825f02ee31bc80b803f145e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe44006802113de01843ab952920a23fec9dd871b25ee55444dc9221064a25f44f480bf16fe06b438880c501d22e4a062d53701d63f1c09a89ea80c303ac00a89ef018a0cfc03089f1244e065c4698fc713d62dbc2a4811d1cb23e7442595371de9031636286cb1f7627aa030c0eb0042005438d86d700c23cb4aa89221020e06344f7800d067e3f1c0e289eb13ce1b2c96a82d910920bf43ff85e30f69018636b871b01d627bc0108015001a0cfc4f4806106a248840c38755031a18f430b819711a63f1c11989eb2a6e25f4365854925aa06b442281850f7211a4165848f023a3c444f3406181d627bc010801500c20314083c19711a50316075800d1f8e08cc4f595370269018607589e90e3627bc0108015001a0cfc4dc80bf00c250e40c686172676190c4f38551032e234c7e38f11272a27ac09086cb0a920b64234953709164f2c0428971020d018607589e9137202fc010871b13de00540cb88d31f8e27ac3658061030e0634a8187bd0c2e2efc6c885b125ba2d02030c0eb032e234c01089ef002a148c19f83270e92018442587d5291a0e7c4be82fd25ee3e743b887bd08e61cca030c0eb1f8e27ac365833f232e149496a89e70c1e02f478892f70f6e1cca00ac0150eae0c1472592110eb6495a00ac0152b0a008418280c504b6060c00681951e6e24d436d82752422046c91f8f2d017a18f4496861725aa211c41692330d22122c24784930b8a24a44928f11256e147c0309175004600e49ff42758a921b2c19f835d16de395c735811d109213a478887ff1252133c30e929104ea240c1858ed284eb073418c85f123ed03160759219032a031405e802104ea0dfc91f8183122224d41ac86171e6e1ef467e4275817a48440ca892f122224d4010836325a9031695e9211030654ec19f8195125e244449a81970d96152438a88b11cae39ac41f8849109613a474387ff0faa494c267948d125a240c5d78f512521005600a8305018a0d741ac8195023724dc9178910818b0c1400a8183001a0cfc0ca80210a9e24d428d92bd02d624dc38a8f3706120314428885510821ec4633892907a6118c49688ff12221934a46839f04ea240c17e81c129a5031600a8305126a4af449b81831e6e0c2438a80210722003419f873f0c7a03144889253291a24b4481855907a612ac88e85ed0cee1aba062cf01126a0084006833f06f6118c494861d18ce211c3d480c5243e0a444818219035a091a062c0cb018a19245618abd0235118e78892b724c2032c56143099e0224d438a8021001a1f3c3e88e871082319c49483d31e2224b409190cb12221924930430581d6486200ac0eb2432130c00680210a9e065428d816b002a156c91f837f06120c145d589111e620d645a043058986153c00a855b247e180c01081950a360dfc184816b0db602f449a8617030600346f0812b02463cdc67e8359030a24442788649120606b45cb40158042153c0ca851b02d602f449a8617072224dc3b3835d060a1b1488e8895002a240a182d25d107e3a1c5d6891106f634020a4cdf50b3a0c52075c021030603ac1c88149092a2d3c0cb830505fe0d5419f82d9017a50c4231449587222d3c36286cb0ea5118e46885230e36156c16681830ec2554497b88e501d2231c0ed80bf17310c160a4839101d6060c0cb8b4f11da21a40dbcfc72169052e7948ac28293052c0a480eb06aa065449b8d3f0eb64d620a5c391060a1c6c0c383272aa250c4a1c8149059a060c0a581b70a3605e411d8f0b206a03b49308604836f0c141c8871b030e0c94aa8943102920b340c1817508c644dc9358323036e431a231c3910aa205d40c182cd05fe0524182943928621c6c0c383270296147c28d832507b2146c00684630dfa317424a859f099a561224ad0ab0afa0acc1588bc68297195c328871b2aa21d8436b855b2582125478881790cee14cc0a5864b1841052e003800b226e052c28783f31ec24ff224ac00d02ea213c785903501da12540968039020912569309046860b052407582ff06aa0cfc05e875f05b24d5c0ca86cb0f9e24bc74384c30a9e146c0b58ec3126e156c1368305070612ba182c55b1e6230820a4c0eb05fe0d54006833f0a4605242ad871b0dae0c1497b8321279602147ce80bd2a42140409c812502ea37cc16c8aa512e2482c362842f020e38e425a43058dae156c7e3852305fe0b3419f8135133206b418280bd2a96185ca0c87d3105a125497089cf299e070c54284a51825125605e8617133218f489f86910916171c78d8a20860b00347e38999035a1c6c2ad8523059a1d8496f818703b6273c19281c316fe1c4460941358e360cfc36582d9017a1d840c39439026a0c94193800d0a462dfc38886570dae1c6c2ad8c21194e36ac8fd8163021d0b663af93c88293148c1c880eb05fe0d541668183029221a436582d9133e06b41828495064e1d043db84a50e221c8a3a0cc39001a1d042a88f11256e4e540908a428e83297451986770a5b187461b4495933e06b461787b7094a1c447888d910c3a28ca182c99f035a0b340c1838f13aa54cc1828711102e327a182ca6714d247cc60b42d9801a08cc1908f9d071e2ae455b8b7502ea35747988473197208d46254149872203ac7e383550f3229049ac8ec2826b1974ae340eb826a03ac1aa8a490706052416c95951422) (ReplayFast.packedGroup 6 0x4b747758025000a1c44acf8473054a046c0f18ccd198e220c562867b0bda10e445d8cca8237046c10dd59f08e6454a08dc11b0b464c0c012864b00763bac96e8b0f149a1aec43b854283432fac57388bb17cd046e29a811a804b0684012864b0012567c23985a3043621d4117421b88e6192c004832b0c1e001417e85270e2207f4559803b0b46068c44781cd045a160c1cf86cd05fa0d2c10d875702ca0cfc10e891705fe247210ec303061a4b8c1f5957d13b9086e30781cf8d5a02f20d0c60f000a11cc43d84730d7a567c14b40258696192c004832b0e2200ec00282fd042a567c23985a310ea08bc30782fd0de650b45ba8ade800b1c440f1864b00760094004959f08e6168c5688b41039e07e410382d710ea0a5c35e8005064e08bc0d0825b22a61bdca16831904360b4468e8b0b043a3432168c8c50f3219ec35685b1076a012cac18beb19960b4408f952912290ed65818ae10b0a1daa10dc1cf2b3e1c440fc80050dee192c0d0820715a2078c01d821b191a321c6418687088622ec578400588e6567c14b86bd039e1bdc00241a18c9600242d184732b3e21d4117825b03410a5e8a992dc843b203c3d0880d0f3e1dec2d6804b0b120ff469885cd23e201b20d0c711039e081c0fc8ad10c9600ecacf821b160a341c089cc891a3215fc0548776814f2a4c54840058e22073c10381f915a2078c325803b2b3e086c5008cad000a08f463c858d088632dc6588af50b5a14ac34383fd28910016568959f043632b41da81a10e22073c10381f903c6192c01d802508e6219c6598b0519123464089809d07fa012c2d685890bee00140538297101e08742b144d789f24ac216bc711063a073e1a5864b00122b449368b410e2200ecacf84730b460b5c43a822f039e1d9c2f682150c1249b41d584d6839f192c00485a308e6567c43a822f064e1c440d18a87039e2ef216bcad124da567c23985a303462e4c193887505ad2e4e5688ce50c960024936803b0e222dd646285ed042a149c3564b418c9600ec239816506421c4243bd59f0c96002400385a310ed2b46acf864b0012001c2d188770235220eaca89ed285e4b2a43bc55111060c5235bc877196517de38881e30c9600ecacf821b160a341c6448d1900963c842c483fd014d135e0828b4e8437192c01d8ad508e62ce401280090e22567c5b083b516ce163426b85770d6e1af45ac81a1054a044c5ad820703f22d945a48ad1009616b412d822f169617dc10d8f3289af135c2a792dc95af08144994ad192ea567c56a83c716c12b3e36d88a688df11bc3024aaf8b62042a53ac5d50b05298653082bd05462aba530ca75054e298255fcabf0562299255dc32f1be52ae6717901f1d21276e4ed86ac956f2314a16913295672acc66f8ccd054a2fb2559cab3156e0a945f7867d17d52ade66e867d19c12ace667867d19952aa636b8bab25c1074e18c81d2953f0c8445347698e121da43834a8f86160c3c48e4a8d81122d3a542c15902c23732541c14706fa0bea53cc1e31f0a32ec0ae832294d337e46734a67916a03a41e24a59953e0ac45414a4385622b5a4f4cb4d218239724f3cb3d183a02744dccc31186a2cf407f90d6917b084465d8bf6916b22f445a49a38a62143a437c69b0d4a34e2157c86f055e2f841588bf0855f0abc6b5498fa20236c224ac3250929076616e81d892b330ec5f982c71a51253e02c908491cb239498f4911987634a41588cd2917b005445e48ff89e636ac38348e594ee0ac45674899896a2f240824817893227ca3e9d49703ea30aa3e8c125154a4e240ea47cf903e2b0a2cbc33f0d9615242cb47b58ab2492a3d8cab314f20ac4568445388a63c9a3aec2dd05b60a322d7c5af17e51d4e0af8ec08e8300e48aa8b4c8e472a1c7d8469194e60cf2319caa905462aea301ccc9055e2fa22f1c15d169d174e0858b4e8b031bdc37e94ee85c70b8c1914539820a466a267c581188e133c6a444959cde1252278cd2d189e0ac46b244cf858e2fea24ad065053d124e3fc8cc281b73e3c06d80d518bd11a646b8463893a02f21e9d5cd11890e7e54392e086c7250400a8986861309d424b8232860b268c00a80bd04ea124c4ae42d9802a25643af896a84eb259400a8a0284a3257c00a89f8846722dc00a88d683a342d450541c5802a253a0c6d391141504d6ab980150a71046e2398178820f1d8462d40618d4a1d9a00ac061002a04fc18d86db05ea148c010810706fe370c0628ca7072a32aa083c01500c2008418d813f0db60bd4291811b020e04d4a2281b8826b0c6c653410782360054030810706360cfc185899f133a04d45b78ecd1331046e1c8811b0ece00840308015027e0c6c36d80eb05ea397c18d85230bda3bec0e8813f001a05d40938473154a174c61086a9259654345624135802a504c030411b802a0184a098061002a0c6c08380210236450c9118adf064a340208dc01500c2041c18d8021027e1b6c0758eed1132046c09a818d29ce148c19f899f133a185c5b78999024e18cc6074135a9ce3bb42ca9303063604fc36d80eb22fa003419f8fad1d16267c4ce898f0e2a1fec4cc81271a6e153c4e1812914b232447a1411b86164a62083c6db027e0c6c07583910eae392c776802104a222647d6857917ed03ae96682f6818b00eca2281be80c3005429180eb0306)) (q (ReplayFast.packedGroup 6 0xa4419e8a730aea075c542832285231d7480f41f7890a29f20a7c0210c5a006426481210246045c83e850300422b14965862d02ea0b3caca8763046a07dc855857d1be60ac41948c3319561aa434f84b327060a4405a8799072e1a8448e80b7029e227a3b1c0212b2a0cbc3b18de304761e443ab89448a07006483e84c902ea3c14167848b120e0cbc3b18de30476140c91888f0920f008456281232596002c949801920fa045c26480f1001a08d4855857d1be60ac4539859313cd23c6478801512ba257c246827491e3568c4fc47bf84960cac0108601062a167c29885350a662aec15747918a0a42f23b1c601062a00822d0c52306423b221f8c00d0d9a1b3c4fa83f10b05017e001911880bb017c02e921523e50ae62d082b9054e33122d0c79119a9069e0d181a704ad117e4c58989130a260438a86cb26f101de552813d00ee4f02217cb0f16c510968ca8582879b39fc5a74391824a397a10fc71b070a3a6c4b8818e830f4a1c00686d7043e1d543a787630de61bdc37a818724be156c5c084250ace16841e683b908be4adc29e87d113d20e441b14425a50e003410f87550ab64c0c2a1842f0fa2094c2d893f913d204121c8c2531f0a1824082421f8a8214dc4788f78831b282c0d7891c8037006c0c683851736063c83285b118ca1f3c717942b0722087c4f6924e831b0e4400d9509067e241c0c6821f118a185c92e8ed310920d5c3ff8a41035e24da0c6c9070722006c19f8425125e29040c68e79074602c2212c3912a120cfc4348937023e06bc0cc88011ce21e843df8775108a3c141d194d1059620cc5198a3b035606b403191c50c3a1e7c4cf86a10bda084421284b3276d241e19f89f113d654a4abe891680370d2c3658a0b125e27aca84818d0696282c78289cf06a6006c05e942b14821e649ad401b9e0a273c1a58a0b067e19ec00d8c6f1481231e62988c691c3419c26b8ebb05f50116022890711c201944934a7f870647aa40ec1ad1039241e022890700d622c2528c4f909ee46824c8c19911bd252629187b71266059a145c28b1435251e2778e16878f009c1e3439f834e08b41cf43c79b122cbc6bd8c99078e2c7a495c197128123be4ef8ecd2a35236e1c39363064522e6505957d142520766388c1b03de2bba40dc70711de1c2240cc36f11b520361b788b889cb153c27247db9f6e1da23d0c36f11d91e76611823d168514ae3d0880d0f3a1f6c1fe852b0c32300a2e7c5ad0b9e0ff440c881d0fb61dec29580a9103515ce2b98bf491d350544ba870e8b574bbc6938d230b5634722fdc6070bf6095a2a3c6cb0a8d0ebe36286cb075d22ce73788d286df23ac1b7834b11ae08cc73788d30e8f0d5c9ad436faaae0dbc46b43718c0e1ab21b7c34b06de067c3ab8027068e49641b8899086df1d5c39c852329fa1d1c1b787570e7253f43a3831f033e22cca108fa90bda494436a800525962346474825291671d5c18f873929fa235446388b30bd64d4c0ef8e9891671d5c46388d3063e067c4598f8d1dfe442426281ad060230540e1925911a122ce3ab88c7063e148c0cf870b0e2206b41808c2a8e8f0c7c29181271a6e4a5c77f8fb5007a3fe47e443a5898613248f142cf86960e941678601033e2b1418a859f0b361d1c1d443a5863a067c45982cf0c020c542cd8c1f2b2a05dc4a38011013e24ac1d2836b184a009c3928c81076604143a0810a928f0b3c4a3892b833e36b4aca48b3859e18044a4819e912322cc054892a859f0d2c0cf857f059d0a9644894a919a20a94671423594fe297411a8a50963315ec18a4b0f99d608fc61944ef89de045c61e474789de4ddc61e442b9db2142c2a8842b1e821d1c7b54af1954a148c4054ad1a0ca03740c74ab3a6a62a921d6c6c11ab60eb47b54a939db2356c5c54a9189161d0c6e48612950f18047234a4dab3206ea517d1df011928262cf803f0375277630089498b3e0c524a3c6010dc52456562829e91ab148c8ca48bbab5206e40058e24915b4d345f148a39d2a25e228ec0290a3a2db2447c62d02ed220e048876a90f71a9c12c4371a0ba0dc40cf92fb06d6251c6ad8a4490ef027c4bc48758aea29ca10dcf092296086a421c4b31cf5031656b80c485f31b645e042f185e20be209ac34b026920ee0068d848ad715442b5401b8eb6006a407c56710e91f3e1c288a28d7300644a4458da64a1daa2bac5750b19074e2ee81d2805b00b435c479f891a52823cdc08724cd19de33b8020898b2b5c421443186ea10c206cc0d909891de6517819e8eef09f460642539842094a323c64700411cc639880208dc71b8c0cf476ba07e093a39ac2e120410a6e1bd928914e60cdc3f4829b0b0506a60d486bd0b051a1e555813b1db2194c19281768cb305743bc464b83c655e22fbc505163107c63738a08804b196401241cd839a16340f888070366095a2f7ca731ca6160a2ecc5370675173638a834325e516de0068f8f206a330a2c6c5710aca55922c2c5ef1d560f2e1e587cf0f3515fe11c862d207d158e1a6845a87d716dc39a43b591aa22b216bcb1b05ae20ec59942d78e4a1cac59842d196d603fc68a40f596b62e7c07a8cda843b013c071421b88562c8208dc593062900961f685d91eed0016239864b0e22567c01d802504364b7400281e317da220c562867b0bda10e40d040058436) (q (ReplayFast.packedGroup 6 0x5406284cb01b606dc01081750ec200341c587b7095e094c195896d17b654e21c5c3211df22bc4256882281b7148c006855d1db604ec7c786871b8a172c0ba8121024a036c06e838b001a0084acb887703ee0ca42a1847b014241f428786290bed172e291813b1db62064345438b9db606de0108325064e094c23987b70642172a062c523001a06dc2ae8edb02763e3c7e38e6f00424d8c192832706520e2c3458f8b02ea013c55280a10a8613fc06281f68717018419086f7129244341578a79133106de0db8523002a00343438fc712cd05a64c08a1302d21d84030838b0c3e1bdc36b85230996363c3238983027e370c4c2c02105ea0314129498380c2284c1c581690ec2187c2658d8f0c8e1bdc05e80210c2e2ae466f8005199a0a8c61b461f817a1b5c30f8a9f06c6008430b81ad1a42129461c461f8d8a1b2c30f4169942628541c58957067e1d5c0b4813f13be3b0c42888410a8e26067e38a0a82d328541c589571426148c030833f0eae26044ef8ec310a221042a38a0b1f76049c37b81689303285438a833f047a0c6c36d8dc31cbe3b3408e8a0b24e21fec2a384e913e620fc9ec8e87237e1cf41a88bdb05ea20164b782528717284c19f87571db63f1c1a88a0b0d9615241c58a151cae20fc7438f951cde277a1c5c13b0eae284c4c093d9130e3f1c50586cb0aba148c1c5939313be56444e088050602322c37b9526930304ec74d8fc7141627cc28986cb067e184450a85511e2e02b24b9ce9b0ecd25c696a80209033059c37b8021064a2b5c1574783962636e4576456188862f9a295c7830ac108f618d8ace83df0b34acf8ad705b620644358971047a32b463c8cb115ea07bc2954971969252d45b28b6115aa14ae025852b1e4121aeacf86b68b97172c43546b78d6e2d9a4b4cb5916d60acc59c49458b621aba2e5c5cb24da0a9c5c849279722280415994ca920f150c051873291e3357c69e48bb822e0c9436e874e913f0494a4c47838f060002278d493255a13c2030c02100c2227c40e8005116b226c152489f8e020184379948e80c30d2c0304895923a005447b406180c20082433d2171ae90186030870106560c9431a95ad04a6226c2c7406180c20cac01087670bc217b40dc825290bb1cd47db439f9d4a0e7a2c7c0050b1e49b2427ca61157e2a9a278c4bd0c2613c240ac03f288e1994383816102591f6666c8cdd07fa2be2347d12b130516ae38a86150d1d098e3af82628b1f2e4415f94ca84bb34845f682b31999044eacf80051722097465681cb10ce32cca6682bf064a337c56b8819160a2eec40e81128397567c65680051722133411e881517ba1f6415982bf1bfa32949368ad710322bd463c858f0f1e22ec65882cd0395163e56b8af52b3e32b42c781e3040e16ac658425d800a2e44acf84cd16ce2d2c59c8b6112d20acc15f8b5924da0c9456b881916be2b545a4825d1a622d9440ec2070f1d206616e81f911750b1e163907e8f670cac3d987cd864e4eea3d9c767118a133a3ced595051e166c32389af0c0208d23cac9930c8d173e3b388c50e6508de65f823704861e722d5c3fd0b9d0f3e00680e11db2097c25d83cf097108de5a18b87046e2d4a2c0c09f04a5149e002823882871bdc29388c5028609f41408dc68a4f1bec37b86ad0502094c37b86fb0d5a168c32d8655035256ac35d86ad0502140a0a1c6f7118a149c29b86bb0b02050c190945d04a516060068bab25ba094a0a1c6f7118a1ce412d86fb2b9a0c8c0f181428a7f2ffc7a64485849612149f792de890b092c0be90170a6e160411c86f712e609fc7cc43d394b62172149cb831ac10a463ca8814851f14f46ec424b8696029a0ebc32f0b62114c35940a78df61bdc37586fd001a092c053832102ba04840928dc302b24a1c41881d7051e403c45e876317ee38541298a4b1b56143a147c8c51fc602bc6e38a79050e0f120ebc0a702ba0034092812110620c849438dc3024e092c37d86f70dd61bf40eb8fe3015e327453c41d783ae40cc12941d7804236ac96594310ae20c9c45e82352689029e0ba86fb0dee1214a198975014e094c010859b046a26bc6fa82910ced029e19380a6828716ac05e40a78656092c242803903ae50cc37b86eb0dfa003412f814306323144053855b1b8e477c287866d151a5182053c4850072003412f824b03ae0cac0a183190df61bdc37586fd169e231401c800d04be31440ba8f291ea6309c3e6828f206a0a4c32a828128c2498429f84370222029a149d5b305250a3e36686cf15b644e4147414380721bac006832305f6050c3ee90c1025a1ecc50688c483af25d437b800d03fe13640298323011a0b8c0eb82dd0d2209ec42183d28d23094c2cd8690890b092c0ba86fb0dee096c0108473285a2adc45e8763046a094c0fb8df50b360c54148c48505221acc19484528ec70eac13c875d820a0f142f1c819002a2032293cf99051225ca125c24b00410e1e1c380db0645092e0ba86fb0dee1bf4006847327061d2c551832f04560c9c1258dab0bc6114c35982810cb6149c0c79261109e57f43ae815d2a2d1d7640e92431169178e2cd89ed112a1b422bacabd05f5140e144833c890b0d2c126869d00424e0c11a869f0d36166c6d586550cbe0a441c08289050a042c2f188bc85230034148865b03521a42148c00d051a) (ReplayFast.packedGroup 6 0x32ec8ef801b1e2200e45a684dd27f240d455e8efd01d9006e06280610012017404186ef0e060e9c0fb823506c6040465d91df04a606b45a795950d5230cc085801b013205d46fa842d029240d477b80ec8133094c00682af1bc20c94a218299013226e200dc23503ee15f40d689e91cc20abc19288710282006c5e3408386c600840418ca70af206b40e5830f123e0bac48d405d80120d8c03086f7042601742bc802080bb031400483630dee018410991031f0a08dc48588f50dea1b9c01081ad043e296c47e805d0c9643ec177923f185e0d944904213a37e084c0f642378dee00241b1830f0042087e002940a842737ec94391bd052e001c2b881dc83974cd447e40838656213c0414141929600544df41018e0638da007c00f05e9020e197832b0d822fe44848df28037047c3658934801f14042838f30801300840048329064e0c9404181010036031437b87030dde003c0a081cb02ea0abc56b89270d5206020e5c55d00c2072c3548179049a0b440fb90ab02d20ac44f38c32839703bc006825315ae249c81a803f074a0f1423d8ce6801341940c78021020203140068009025a0f7c549916f02f20cf42a884950ad22b140df858080133b640a2850b20ca063c010808301de006c7378141001e002407381cb1ec608bc109869d09023d042a08ac5284d084e1298ad70301072e007801b018a39bc191818f1db2051404180ef0282002407390110a02008408086f70cf6157403086a90d4611c425181cb157600fc12941cb9db2051419181cb065612542b4857107ae078412994cb15ae21ac43c84cd0425072e0f182af15ae567c0fc825d0396087c08f826912d1087e0778969043e22420e5ca2d015225a2041c02102020314007801b028239bc3b087a101060c8c1d181e30dee19ec00680611ea6072c195832712f208bc5dc818f075a2a4c2b3845d02ea01fc1eb896904ba08dc134811f145a187451f42698ac2068211bc213126a087e365861d1916349467f8269121d084e516861d1261072e007801b018a39bc1918f530202020ca6883a30e061bbc2ae800d0426072c0ba821f025a03245c584c9065215bc29f421f80fe00fc08786a904a5072e0808083003603147378323001e0e8c37b8141001a01844428bcd021e1aa435194cb04a6567c0fc8927064a133435b8a2d039621e430e95131225084e006847f0a6a31ca041c00d0012030c064832701050406007876107ee1e842a7801b018a39bc381800f02821bdc9f8800d0dde3154010816b09861574798888d07ee0c8c08082530d5205a4619857d065a0ac466441018a9e00840b584c3020205a412941018916153c010816b001a1c7c19681010fbe094c2c2842c833b3c2c81a94168203067407f810114862b4a0a0c01b0282236a0dacf1f065608b43048a828283006c18c801b018a1bdc377800f0ec200841c090490aba00340308f9326c23c0c556825f0a02142c0a081b50d3a084c197832b08ba3ee42e18be50f7e378a109c38120920a340ff81810f4106d635782870502094c56b803f299621ac0c088791161050628586f70dde018435486a302820a340fc825282830034197832b045a11747dc85c30b0606d42d383d51dd2084200dce6f0282006c50a8757018a084c00d8061123a087c2a7851b13be284c099802102d608dc4e083612aea386442989870f8a4c240e0820e846f00341c08aac843f0cfc45c401b8426050400780c50eae087c49b8a490042006c1fb81990f41087e10f823703320dbc1fb801b004108de19f89ef06ae1b4c11b819906dd08dea688f05147221344e9421f926a0cfc38a89171d0a0d5c7794213818a39bca84891d0606277a0cec0ff02022b720b4c78d029105063b0800e8107062c0068b8b0b6e11e40bc400f8ece18344b98189028a051c27d87670dae031400680610106003c9eb80d101921c6c3aa821321360ee4a8181030da21c341918211170206c2041c30902d225cc0c48141028e13ec3b380c500c2008436b87550aba00342d8946f1c5e1c34191808315a211f423b8d2b0339020ea37800d07ca1d14556819d079e020c25d419d8f9e27b42b5819d02ea044c11b416992e606240a081470a1613ec3b386d7018a0034030848b05920c243aa81690e8600842a885b1043e1f3c4f6856a82d3122c006806108562b443098169210d0c2638d87668593122c068871b0427003406493d7001e1b5c3aa950307721b443869099064505a60418456818b03140b440db8c3a257a062c01500c21d5c06280db07161d9c6e5896b0d96084c00a89711092211c42587ff105a1f54164895d18923c4412842c9802a0b2472f895085931b5c00a833f059222dc7ce808706c645bc77394190f364e941a8895f09161d5430a92a285930054077935706a20d4c4a680211f8a3cb431e8309227d084e2658015023a172c36589711092211442587ff0f721e9c4ae87d5002a1b5c291833f0042084c4a8813f047a0c6c6e18d8f0c8e2612109c6d705fe4d5c16582c906a20d4c0d581ad052a3f144a6894118ca09ec10945cb802a25aa1c5c015018a036c3ab87610716172c08e896b0c3f1b2c19f895d0a2602b44b6438b8ec2031406d838b0b97005472f896b12da21a44a8438b824a1d8400a80db0042417c406838b2b2e1aa46028941035a2cf407f8c328717)))) (q (q (ReplayFast.packedGroup 6 0x1860308009042629b412c4061863a00241d4836901d208dc03081ab007600241d4819f037e159c19986e281d301840d5803b033e189c004808b202e06fc3b2800907660ea410984bd136a1a0412040618012084c12c819f0012018418e8a2280c3002403080e90752067c11b810506d6027c371856703fa09f40e987cb0be206ea0fec19f042a29320e9c1d301d2043c3b284b500120ea4082836706d60ecc37686ff02ee476493b809881d303a41e28009033e084c11888b102ca226c0fe4231a97e054c1188afa81d308dc13481fd00120ea410981a7013e0dac8c580e9105e15641f791d90dda1bfc68f426980120ea411b827d078a067c10994bf03fa1664136823104d222c2118c153046209d61228ad484db07f400483a9033e08dc13e83c5042652fc2cc82691162054c57d426988b205920fec06100120ea410a8369033e00245644061833e0024030859903fa2932030c009202e08dc00483a904d204140cf8213297e1de413686810d5e2a44580824100c109b611b8009075209a40cf82770d821de43b2853884d3067c1b3845c84a31d2433a42378012084c11c4231960a054c66f421fab020194ac341ab8356084e16781d38012405a0d5c00904b1052e00282a50656163a089caaf0d5d00261a58008818b031415f82bd178d031615d8bf080c32ed40a988b080130024010401b801a22640874009818a00245a7801b001a01843ab81130356130c79d854f001e457c0a5826904a608d46fa851b1c6209b42588e5b24c21d84087804f15b603b44d5881f03a622242508caa82971d5c03080c50012006c089800f03563cec0918b4f1e02130c10f400f83563cec091854f169e3c0426181ef001a094430e8213001e4714362851b111a05ac7e882530656052c5388aba8427003411b400f969e3c0479d812310921e2c41f87ed023a153c261800d123a255c4f981310a2e08c4082851b00c62f340b58f8302aa277c17e81d30db6270c7f78efb001e1b3c11a85ee835707bc0c381ab1e2209448e288490ffe06320d5cb4f067e0634738884524ba149405e860f0356471412841ab9ea640d400684b11cb649842b58e090d5e020c81385b10a05044e062800903de2d3c00d8061067e1d5c00a81cb023a05d40d58113206a061c4b38549042639c442292d50a4a02f43078f5309624a9c30f86af0cbe020a089c11304d3567c002888c822709a43ab80c50012006c00a81cb00c206ac0ba8b4f001a044c129857d0f3a136c258854d24c2207c087804f15b603b2134c757018a002400d8015039604ac09184c300c206ac5a7821f801a052c55d855b0ece12c4930821d021d044e2618757018a002400d801503962d3c00686c502260cac0a5821f14b22aea089c06100361b1400480c50eae00540e581750356003471885f70226223428d84c3169e094c11a826d08a205a43b09261021e0ca456d81c51955087e261800d0296297455d414b8d82028c0a541ab802a072c0ba81ef169e0034128861d03561b140c381230256146c446816b043e3f44129832b0fca30da11bc51902d6087a0d5c015039607bc08e82510a96471442487ff0426259c0958123108a1ee43c5883f0fda2d3c006833f11ee0c3416581ab043e257428b8231020a018c7c1815512a204bc18c86db05ea329a118c00d016e2f247728274843f02247a98519020a3c3c41882112b2a160487142138b6a23da0e5c1ef1e22072c79d8251238a259c42487ff29da22520f7c5cb1425072e36293f1030f237400a814f92ce1b2c4b541418076565a089c51b25b504060518aba81331564a914083821e43d4085405d820a4dfc085401b8012031402e8363169e006c03080210f6e02643708083020248bc3548a7924f6042a080c6e107061c6c2ad8009018a00840d68b4f0c6a5654563866d1c62296c229810f021610547df85028107026438d808300ba031401087b7003600340308253065608ac1cf948f0b4e0e9ca18804124922af48c7409980ba002406280210f6e0d8c0d68b4f003601843b387850132094c19783d3247212c44a292608133006c0628009169e1d9c3c2808300ba003403086a9021e042c56d8039082a013c32490dd029e0454314862517c620ec1d38f9706f608c417d408380ba002406280210f6e0d8c0d68175169e006c00680610dee3e1416a86f501061d9c3c280990cee1aa4930810f0efe0a0c56d841512f61a4204cca5b04a60dcc9308de281071b9c02e8009018a00843db8363035a05d45a7801b001a1d8438d8f2d07062aa4970879d07a6061c81a860480bb017437b800906c601847888251004200140d6857905aa284c33b852c80bb4fc4062800906c600840d6805d0106026450586cb17aa047c44a4099835a00541758966810706b4509801512ce23e408f8bc680bb03140048b4f1e2209440108363003601843ab8dfb094a24cc44e916f00ba0cac193827905020a94a5a83a71eca238404186111e22094400a89670ac219aa041c021010600544b3866b023e187447c40839e22184202ec4a5018a01842c7892703de0e9a00dc009018a2d3c00d805d004228dc252893309ca56a444e8113021e12ac89b405d8f6e008200dc021001201741b181ad00360cbc19582af0d820f4a00dc061018a002402e8083074e1bbc3818363169e00340fb82350202) (ReplayFast.packedGroup 6 0x6e61a08347140e27f46bb89f6836f0d041a38a0e83030dc411c416786f208ba0b1c59b150d04f62b485710be5040628d95d681d7205c05e40a380120d8c0c381ad18ed01f65478bf6803701f400480eb0146006c03e8e2f001646f40048325277604e400992c50a4600841a5813d17ee074c0d68c2b14ba4834a9a80a3003601f41a580210a46002419293bb020204f4717800b237a2fdc0e981ad18561bac52e88c502724b1435e800d1c0617ac0a186450ee504f60108e2f001646f419581fc82030d2c0108e2f001646f4195901f0d7a3f1c9658f110012173c109873281d73f1c9ce407d81460604010801b01d60c7c03e80a30df61bac18d852300120404125815d02ea058c0ed813d09fa23fc14781f715324f9c0db874b075a04d45aa88bc82c715742ac8a4b14cd04f6075831f020205d40ae80a30496006c03e86fb0dd60c6c291800903b63cc465d9383117a3f8c7b78fb10cba299a080c0eb063e028c00d816302020436788867682030404075831f00360c6c29180090b5e231455b90511fc650b4413810c820303ac18f801b01461bec18d8523001204040b38cbd027a26a465d83628203028c07586fb00121ad435686eb0a46056c08041638012156c48092e517ed050e17995b68203002442f81791e7614cc9d687b5270101f605180eb0df61bac18f8523001a0024080865300fa50b40dc80211e223f1c6c78731038a32d4356865b10be05e40a1853302c507160048135118a31ea0a1c00902861d2a0dcc0a30303006c0c041438286041203ec0a3003601f40c0c5a30372008203ec07d0a4600340808653014603ac18d831f001200847888fc7225e19dc8b781c503024eea0e2cd8f071e0cf4117809f020901f600680eb00e201f44d3810122f2006c18d910502b6021c05191bf0a46194c375831f001200847888fc71e3a363c42f916f02f21cc4299850f038a4eec7d883271bf253220e2c009071e0cf407181c5035a2fdc49c8c0a838b0e3c00481d5181631a45a38c7518360714221868e83ab17d40888c631832099c5ca4101814603ac00685230d0e0574125801b250e1bec18d831f02020e3c00494cf14f222f449c8d00820300840ae80a300364a1c004855b27761c6c193810f04a607dc229867681d7075407580090dae438400680a30b2a0ddc1938fb10036227c01091bd194503ae0ea801b0a460024a9081010db63bb409f80eb04d22a52080c0a3001a07547e38d8f0042148ca90801b113e46f434383b303be2a94080838f064e4adc398825283bf227c8de8fc7076600246008fbd1e222fdc7d98111035a074c6264101846e028c00681d51f8e363c01085232a42006c44f91bd0d0e0ecc0048175020223341198231232a077c136839503ca24f2136c00918ae06b41b141018042075444f800d0a46028c00d91bd076600244628bf7232a06b40e98a6514c6040434842378042028c00d81d5113e46f41d98009046e2fdc0d68c4b073a0c044774237801223c2118c009118a191c399832f120d0756004801b1b7a431c1a582370a460024118919501460034092817504da3e2c0b681d50bc6141c5b883c50b0202844c98b3684db00840ab8127024a09b40ab812702ea04941a582370a46002411891950146006c193832f17b6444c13b88210a7a3b1c74c8ec117ee4d343a542778012233453d8bf684db028c00d87110a4600240fb8253046a166c7638ec084d30dec5ed42378462148c7d0800d0012028c2ca837707621a6c01080a300361c440c04231869600241188021118a2b7a118c009003636f411880a300123e34870859504d208dc12942698012268211bc0091f1a438400680a30b2a0c9c1bb4233801229dc55882a3158108c601080a3003646fc004834b218e2b7c0ba879d03760606193825281470d2c00494e7003600840c087b701462b5c40e87da830300847dd8009003608cc0c0832d06560c9445d823127050606010800903021d2c010801b046e06047dd827704a506062918269046e08cc09280211f76006c1368bf7035a06040048edd001a141429d87071f7217ac9a58be5022229aa0c0cfbb046e09b43cc801b17ee09a411980210012539c2918283291e15f40ae86cb051a076c3e1810f03020dbc479428d82ea00341c381ab14250a0e0108fbb04ef0c9c118426d80122442134c2370012231448842418e96008211bc0210a4600249dd86d71f620c9c651870684670abc1928009277600847dd801b12b208c65fb8799035a30bc61c83970d96284a109cbf7035a20f41ec8111186107f6004938283a70c2c18089de8147002498a8e1d0e11006e00483210036225c00d832102ca002401084c500360c8429183171572431a00dc3210a4600340048175024204940938af101464f047c68b711dbe3eb49b983dd1f16363c36886470d763f2c990801b069602841e28232814700341908af1024e04840ba80090a46021404581d31f5a30fc38592e711d217a498192eb1b1e1b4432386bb04a63f2ca1180a30c26150c319885a83a71b5436d829f0daa141427f808b010a00242d08321001a074c0fe8543014610d4456825283a74b740e941fd8daa00340fe85ed217e1ba439785fd09e107f636d86d500121c2499492cb0456094a0e9c32100124c5438482091f1906ee9fa88c483570054074d54112d9)) (q (ReplayFast.packedGroup 6 0x20c33b81490afa024e4468186810705d401c815d001a002425892610436013c86e8093079617ac81a87070496020a0dac07d036a067c0869433014605d411a8253059e37d401c815d063a025404695170fba0fc426e41b5821a01f4a19803902ba0284051823b169e05d42ae845504a637d403d80210c1e003c00681bf118a1e8428f8199142a284c38a85970f3210b425683ca821b06d40518253004208d408641b5836a028c1298f11059d06d601080a3036a0b1c5e380a1001e4fc40f341b5814615f401040a18ab601f400780a30012006c36b93f50742008438d8f99036a00540ba81f70a864134a168b4f0f7a55448fd80830142042a0e5c54316ee11bc08541b58146094c2ad810d001e4fd419282ae826b2c8c2218b2a818b1f4c3c1407d8042006c0518253194e08d403e90c7026a031203ec0a3046a07dc12981751bea06d403e8e46836b028c1298009269901f6051825303ee08d40ba8df5194e0d2c03e800d00120c540e581b50bda31147378fef14e626ac5a78ecf08a6020a0e5c00d0012392c7fd886f28821c8a03ec00f001201f472588fc836b003c0df8303042505e60cc9342802b028c129400f80420904007824d0369003e007800917e5003e010800f000a0902007c00f048e047401080a300124e0c12181e5001605e473785511229003e123811d003600841a581fd014600249c184a502f215440e58b4f2b2a005408786a7001d091e0da8020835700240d54243801216e209ac9930b3604d43ca4241814600249c18020847700345a791db152d04d609a92ea845b006c19141fd804208b405181fc84631ad422d8b8513f50006000852b0f021b2c148422d807600840f2d5970369075e10284e2836b028c00481919a460d3c5b640a3814600820c2c6db08c105be0f28d1c82c700c44c740a7833e174a051c0a3030a05bc1a581910656001410c80090036058c05381d7036a258a0b1c0a3030a058c300873102de0d2c0ba832710ee0eb49308b4e83af028c0c281630bda006c30087310b3605bc002800d0012072410b820f026a18249309254836b006c307811d0d8a0cfc5fb807d035a0b2c3dd87a9048d06160c880a3000a0d2c004874b118a006c0c286fb0bda2fdc03e940a830b06441a58009014600143a5801b064e12bc0b78397118a06d40ba86ad0d6a16c40c78b4f142612ac2588957016a378c0c2861d14ad06d654c8a5b0486293a0b7c16f032300243e6416f81460014004832b0b5e028c0b7859b069618043988551065e36ac42f878d2626114c32381910656002436681e7036a06b45fb8be70c0617b45f581d72b362e3a0dac0a302de0d2c2cd86010e6215441978dab10be1e3498986cd0f32079c00d81bf0c8e00140da86fb0bda2f2c5fb41b590be05bc0518dab065e18043988453000a2f443c68bcf0c8e06440048bd303ae566c5c6416f90be0cac0518005069600243a590c702de2f1c0da81e780361e6408f81bf923a24dc3ad8934836b0cbc00480a3000a1d2c1a5800d0df61b3c3668d2b118a2d4436041918146001459e832b178905be6a2886281470d2c0514135801a00245ab851b0849028e195832700124eec0108135037e1c24051819102de231436d83190d5a1c1c51e84d68323028c00481350481028e00481bf0e1204d419380212776006c197832b001a064446287b3150e56543d881751c6240d44bc80a311ca0c8c76784531bca350c18283ab211e2a4a051c009037e1c2409a80210db60c640da80a28323180409a802100360cac116859d111a06441179035055d0646193822d0b3a223431481bf026a008400493bb00360cbc19587bf03221c1c3c8850d09fe1b6c2a18de302de32d4a968661099e1acc76c925503ce1d720c8c1bf064e0084004801b065e13cc27a84fb0476378c65a86610d66079c0c8422d8c0206fc010832b065e3ee40068009062a2f8c2a8870711fe377427a831108a652f20dfc02106560cbc7dc800d037e18042c98a75104906fe09a832700420cac1978fb900124eec00687e518521d2c43088c5056617842ea8bc70b06182c1e9413580420cac0df8135040e22d209ac009026a54bc1938ed8837f04d4010801b001228dc3c7870904620c8c27c81b4826b0cac1978fb9004204d400680090c02167c2528bdf11460984284818c826b0c9c0108009098a4eec195822d146e1d7404f822f0ace0de40df8f1104ba462c89b813509564262116c32700420024262832b065e3ee49dd801b045a09b43c7870904620c8c3b184d684db567c4468009098a003439780090eba16c435688c5030e34a20b7c32b02de0aba0c6d13917c6422c2c1416f864e06ec195832f1f7200340048175031a09b42f085d5111624240b7418d864e00240c681abaa5e3b620c6c009064e4eec01081ab00360024384832304ee08445a780890d4207bc0318175023a084c006891d0a2e3e0c3c484a10ba212bc0c686010a36199493c8be284ef11740ff875c84db09b4010832f0656002447284cf0f6209dc3608df284ef0cbc1958009045a006c7dc87050de21132136c327046f002400d93bb257e2312119c12d28520104a1a42318036002440d4213aa52277a0f2cd230cfa349a0efc49b0f41075601f944683a733ac7498cf0838b286c48f89f7140e283c4f0855500ce145c1f184bf0f0d) (q (ReplayFast.packedGroup 6 0x141e64337800a0cda22ec00514fd116e002887a88b300149a042d7800a0b5a14dc0050535115e002857e839b00140e64455800a176221bc0051e0d10d6002888e88670014441442f800a40fa216c005218910ae0028d72884f00144cd4425800a291220ac00512190fde0028ac887e3001432743e5800a13820e3c005038d0246002809087bf00144d843dd800a26b21eac00510b10f4e0028e26879f00148f543cb800a1f221ddc00515690ece0028aa08763001454e43ab800a29521d4c0050fd1009e00280268167001405943a7800a51e21d2c0050cb103f600280fc802f001400b43a3800a52fa1d0c00528b10e7e0028c1e8233001408c439d800a301a1cbc00523d90e56002858c87170014a424387800a47621b8c00511510dbe00286c286d700149744369800a18e21b3c00525110d8e002913486af00148ff4255800a09521a9c00523310d3e00290de8697001486d433f800a448219ec00510e50cee0028c42867300145be4335800a4232199c0051c650cbe0028e82865b001471a432b800a29ba194c00516f50c9e0028c94864b00146bc431f800a2de218ec0051a990c5e0028d7a8623001458a430b800a33a2184c0051a690c160028c9285f700146bf42f5800a33c2179c0051aa50bbe0028c6085d7001454442d9800a2a2a0bec00502f9093e002824e85ab001466242d1800a35f2165c00519d90b260028d4e858f001467942bf800a355215ec00518fd0aee0028c2c8567001467542b1800a2b62152c00515e50a660028b5c852f001457d4291800a0cea147c00506690a360028cd4850700145b94277800a352a13ac005174109b60028d8284c3001458f425d800a362a12cc00519e9067e002819f06d20c74564425784ea2c12126c00519d609145b1424ba5de05ba123c00514bd090e002857302f230f2120c8cf017908ee0028338827304e4011422d800a1daa014c0050051046e002902d0c0208b408d4239800a309211bc601062908b60028c25069905de002817702fa14cc9f1421b800a1472105c0050ec200a20fec005216d069e00281a70d621ab42eb84b683ef0e1466041ef809e2cec07341e7800a291c4e641e580623cf20efc0050b7a562c12b41cb800a3a020dac0050b3227620d5c5950351068600283ba833b00146774189800a0d0c3658d80830f21dc085417b80420c520bcc0050b3611cc3b58601202e0c520bac005085d0546006858282970014013886d0145052646389948033231438d800504b2006421987b71ae637acaa58a0a803304340dd88c50dae1d3413f83311f722ee400c86071a76052439786648293001412c88c50dae009c69d872f2b3e1c2440a8d73036d0436002823881e7001443690de81470d1c50940a1800a05ea049c6231425020e002886c80fb2324482403b80824d2a010c005202d006e0028258802b0014acc400f800a05da004c0050f321472002c00f003600141a588c4800b0d2c0108009002a0014acf801b001e302416c888d017a284c0c3924e8013006c00a80090042167c404401b869601f400a801b004212940f1959700760014acf862d0cf6003c00484df0bda14240f39435010605440d04083802a0084acf862d17cd01f600a801b004200142cf800d00121d441928c5d2871006e0108015000a01f440e80930356006c041803f01420024356959f2a5e22340c5812d214a0a249964083802a207400280828143024c2ae801b0012005403e881d0d5a1ad456b8005095612c408280cf01860284041c0830355028600a845906f205d41d2856503961c6c33c4093802a028c1a580051722567c0494083802a00140518325124d01f600a800500122edc0a580158696008400a80a1001e028c79d81e720fe2f1a00ac34b0042028c00a81f701e5005600a80210652003c050807d014632ac1cb84a0802b00542fe8713001e028400d81bf118a008403e860f0106002436d8b4f03de043c2cb84b10f323d6c18a40f38042028c11a800f0142006c00a802102ea23140418df50a8605a40868731111a40d421b80f30956043a086c0150106114c08780f380362d3c03ec0150c1e0474050807d001e15740ba810d0742006c1be83810652231411685ed02f237d42a180f309f6146c28f8799206a1a840a48ecf074606720a4c427001e231405a84371e9e53440ef40f380fa0e841be822d001e028446285ed02f20e040798149031505e600484ff11fd052603e822d001e028446285ed0aba020c4a788bc81e701f41d0837d045a003c05088c50bda006c0df83290aba0084041800d0012140428581892a5e05a433b8b3f0842498422986a10f42019c0bc8b2901e62b92086c34b00123b6427d850d002a01f485e855d02ea14046fa8edb12460084050800f014608dc0df88c504260c54a9783a304961e842fa8cab03320d8450a410180720402041c10d01420d2c0ba81b500fa50cc0ae811d00c6003c051800d001200840df88c50106082c04480730632094c11a86a1042637d428b8f830f1217440a483a30c5212c472d81ef18a21acc3d3946113ea1e620a4c00f00fa04340ae80a1069606fc0418319042604cc0da80890d42028c010823504a605d4a19811d00c60bf405a8677029223ec446879881070d2c00780a1118a00840868175036a01f4a1980a3045a1b6c7378253046a) (ReplayFast.packedGroup 6 0x4120c6c0610bda041c284808f03f2081435a805d06420c64330825b003a567c44683c7286a0d1c1a081b7123e071408f88d7096206e2083c05d0cb619542d195ab03521aec1b4852704fe0cda047c05d0bda023c083820f04f6094a083c05d0cb600347ea85ed011e063431d8eeb020d06367ea86610bda007436488d10a4e13147ba8214811f003402e865b0caa3f542f6869f269a1dcc0d486bb011e05e40bdcf110629023e047820f02d709ec116405d80ba00342f686ad1ece3f549a68c4502f6153c28d8bfd0c7605ac0c68601045905ee2f686ad00ba3f549a6896f1b1e05ec083c17d04461152047c249052101762f686ad020e017437e800d09ee422c047880702fa14dc7dc8223053a08b440a800e846b0b0c1608c1082d331dc17782c517ad023e0108061011d041e030800d0daa1b644e88be5011f052c00b89dd047101762f686ad001a1c1c85e805d011e0e041118875084d023e2f686ad02f2003a02ec05d011e17b4356870702f242f44088021158a0c54965880f0c02153c0b5823502d1023e04781b10121023e2f686ad0e0e0ccc9658571217a4bac40886b3011e07e4048c2230459023e006808f25fa0caa047c321063217b4108817d0a62477c0078c510a1e4dfc20484ab011d01762f686ad0e0e1aec19992ca803b1b5c3b0801d012217b4383870f00ba4b7c242916e80bb1d8400e86d7012217b4383867f0ab650e432b865d28561c6c7b68107052201741b98777013e43d4076821100b6512c287405d8ab61b5c00e809125ee17b43b0867f2872195c32e942b01720e1c082805d0692003a083c00d203e1cdc138409180c21d841ba80911c960c8a048c01d0ec21b5c00681070fea1c1c5bf85e10d3602441bb410786ea1d8437d810722921ab438b8c8e820f01841c183750df64af4006865f221e041c53c801b0dae1d8437d8c3f024e047432e86570ab6183c0bc869f1fda0d3408793e3106e4acc6fc83c511ce22fc461879f1181041e3b083830cae194400e86d706ea1bec00d90bd035216bc013800d2ac24af422c82a3020d0e0e1ba86fb003a1d8436b80150fc10dd6006801d1f4220e434d801b003a3e841b6d45b001d024619882530122095216ac10f0d3e0432138c33104e1041e030898701e70d0c4ce401da856018400e876101e650c437e80830a46146c0068b4f020e003c81a8f0b01da041408082052852045c488420b80c223f4191836c814728c45128935147e43b451c401d8a3e146c3b086d70e363ec4aa8863d01460184010801d13f204741058a0b277a280a105c06113e5028e03080a3041506061ba818085a727440c08be28577018447e42b988b6043a151c4c70ae226cc65d428da87a042a139c6f7058d093e16a828d05720a8c16392870575044e00d8113021908ce11982450036003c2398333145a0b1c126c6cb146108ce00d8439088211ec84482328227043c313811284670934688421980c244420ddd065075a39b46ad8424827b15b458c40eb99f62bf41fe8cf68033008400c40af822a08ca00cc08300c2284c03080af0eae231400c94ef0dae156c0dd8027027a392c1c28fb1064602e41a3801b021a06cc10381d71022485c075413d80c223143ab8019015e2474013872729de392c828830319bd03ae13f90a11ba6153c9d6401980c2112400c851b0a3e009c1cd8a1301d62374ac483570e4e366471e8d9680330184462851f096a1d5c36b8fb10cc604f403088c50a3e12d43ab86d71f6219a400c80610a36147c3ab85c9004e0e6c50995890e4e341a00cc0610eae231436b8fb11c961c6c29181bb06461bf400c810d003606cc574413d80c223143ab86310b3604f49a6419f8a6e05f205cc061169d02be7e38061142601843ab8ab7017a112412780af08d2231436b8fb10c7a392c828942d03760e1438d852329de0d4401387250e4e255c05c93ad05a6198c1c1819f263209cc7f1821906420a440d590e0833f018429188c50dae1d5c3d588290d2617140cf870e8707369423b8bc285a7540c1dc84b90da23692127c0610eae231436b8fb1285a148c7e393ad033e1dc48708d8f0b2a45dc90b867283870184509419f80c20c6c82883211fc61d5c55b81c30dae3ec431e813d03761c6c362835105fa3f1c505819f049e0a44138ceeb1009093e030831b20a20c847f18757156e070c0dd8351043209c20cfc061004e1eb43d785d10f8a13ac16982ab09a61ca4509413d80c2067c0dd813d0be2093c1bf8322849f01840cf8705027a17c40dd87571a76179c2ed8c9b0dae156c1c1802129de006400e817728b60f9c6e98252827b0184013839b033e06ec09e831b0642284c39283470706069489295911f760d5cac48ca0827b0184013839b033e06ec69d8757027a081c2f485dd19362a04230872f1f72284c1a38331049d04f6030819f027a11e438286d703761d5c1bf844c859f399c2da419f80c21d5c36b87070a4619943b780270736282c030802707361b5c3ab82fd209a3ec47258b4f029641440d2801d0892047448e89f310ce04cc03188fa80c301848368ff524e60b3c0cf801a88f7110c122830a88f3159c9a441d388aa05f2002c00503a503e600280f8830300140c0436d800a0db2131c00504c50f1e00283c68573001415c4471800a251a237c00509dd118600285fa879b))))) (q (q (q (ReplayFast.packedGroup 6 0x8433888e31c9e18540bd861308190f2618d86db06fe481a1a9c2c711d61d7c1ef8307803a02f20fbc1f7058d0a562648ce683ef003c20a838b022e04741c28635116639544588307052a0b3447592c50dba0d0c0fb83c911cd07de1c5811707ca0e142ae854f0256146c1a983d103ed105645988eb11da0ccc44943df91d61d6c47643cd87ce05ea1e5d3ab02f5096e30b825a878f122c24c822485030a0411643b98d5e16c4086406180c244ea0cdc0610335084e03082128463018411843b580c212821d6c06108bd0e7e0309342873b018445e439580c24afa0e8c06103a10e3e03088aa871b01841c6411180c204421c1c06117ed0dde030895486df0184a38436b80c217d21b3c0612b210d76030933286b70184ac440b580c202d21abc06113790d360308798837f01840df434980c21e9219bc06106d50ca603089b68647018441a431780c2261a188c06111010c36030887c85df018419142e380c2278216bc06113fd0b5603089f8858f018446b42bd80c2280a158c06114150a8e0308a06853b018450b429b80c227f2149c06113110a3e030891c851701843b3428980c22712143c06113750a1603089c084f701844ab427180c2256a126c061071d080e03089c683d7018450c41dd80c228520ecc06113bd06e60f18e0119750526acf801a820f01841e640a38a3e4dea049c061003a00340a6830d012606544b589d314921574a688021001e0e1c0838a39206a1934051871906de2e2c76c864506fa08a4191867919c1041ea6880211ea628e432680a280fb01840df8799293a084a022c027085900ee0308009003a04740ee81071e1a03cc01d804502920d3416b8092808b018445780450aa60ed410f835b17ee363403e414980c24fa40bd81490372009c08880930e4a2c920dcc42d0b7e2ccc18982c323f22bba0a4c061016a28b41268b32807703cc0ee81071e1a002400e85d50076516c22d856300c2003400d88071f2e0c8c0dc820302920e72079c1dd020e3c34079945b057103ce030841503ba041c1e58f0d0012007408e870903d61ab4307831323f203cc17181d9086d07ae0c081eb00361ad48fc84ab2b71041e28f85eb020d0776004801d1b1e09c41a692cb233e15c413d81dd2a5a19e442141dda50e3c2c965857103ba0d348cf896f0c1e047478680f30df606e44b140f380c205ec45e8cbb085a03cc22f427b84e2166c1304271a50e006a130c0612a2e4a1c6c780091e16003408e86d125d62f8c2b8871d066e07741a8817d0a8a1544818826115062d3a130c0610646082c47e87c700c2007474581b9115e01141da85cd0125029601182270149097e043817a84b70d140ce42558f3e4ef433e9514846b14c40be408b811605ea112cfc302f5083e8dd801a83fb10b435480f883ef0e141b38a6903ed077e0868b17045907167f081de835b4f5c38d838507162ecc35f832e8353018433d8767005105ee03089f3038a289c11289e502f606a4492417b944a01840bd834313e505ee03089f3038a0ccc510822513ca0c1c51386d303fa27244f180bd02f61fdc0d78a2482f7018410788df038a289c11289e50da627cc0fe89c9035a25740bd8e87173a534450f420f80c2083a112c06113e607140d68e6f12b907f603089f3038a06b44ae9363070224948248990838b01844f9855b0e361b5c0e283b708ba4b7c97085b1144a02f41a2861705d609d40ce95951c1a114c3c695ad02ea0a64185959b0671071603086d713e6007411288df03fa018436b801d044a237c4f983851db60712112c71b044a25741c28ea31766540c197422580c227cc05e8a250686008450e8615032a067449291d71f8e4b2c51086cb058d083e0cc89f283fb065c4ae41c5833224920d6d285144e05ec51281a913ca0c6c1ae817d001e3b342a2811d0b9a28820d4ca2510d23f1c510417b80c21a820b5c6a50d4e083a0b4c44302970ff4194411b8622110c158409183fa0af2047c293092501ae0d4832a80bb08d40b4400980c2007402e809100d637ec3db871109ca1294215800880d7024402e806b011e10cc00d86010b3605ea047c239004e0e7c16183de80d70184048806b0036052c08d406b812201ac0bc801a80d7006c030805d001a01ac314862517c61da47cb829b2272023a035c091047201740b5801d035a1c1c3328523020248f403541ad80c208e40b5801d09f2041c7dd8bf706ae04440d68c3082d700342f5851f003605e438381070a123b7436a8fbb17ca467c384815d28690246048805d02d607141b48313001a274402e82252272023c403422580c20174006836913a207147cb8768841f0c5c13083fb04d901ae0308bf7037e1a84088806b0106237459241c580ba0db404841b980c22fdc0df86a1022201ac1878b10836f0e5400a822c82d700548de410780c2206a047c0611dba29443b4405d803a00342f6805d0cb6023c18c8321020e1a7c0db880717fa05ac102822d001e0a0411280391986029a0b5c1b902d608420dcc061036e003412481b105aa003c5a785b70512097a0dbc655036e06e42cf862d02f506e603082390422009c142828708960d1c1a0823b051e32ac38e85c1051506de0a08239031b01840a541078036023c10285ed0d6a003402e86550cc2041c0c681b317c61c1c28f81b70c6e12da0dbc2550502) (ReplayFast.packedGroup 6 0x37ec6ef870c810f00ec3b08001001e01c4080838700ea06dc02b803902fa0cb4298854f0026045408b8f0d0e8210dc2f58645021609f496480c51f0a254c11492871bf61abc386952d2bc901c603a803b036e003c0008039001a01c409080e30046021c10787b7044d021e00080750042021c01d8057001e0a2c36b80b3114e0db423c8e2b003502ce94380af8036166c1394075807606dc02b800f000200e402980750242055c0af821d015e034c145855b02fa008429995b70816050c9d5870d016603d43a19287056a30ca069c03b0ec202bc000800f00ae01d40af8157036e00e4006817d0a6214cc3e881430a1e56dc205822704560f9ca718f1902f21aba057c001001e00e40db8057007601d4090821d02ae062c37386db0daa0a7c23887b70446061203ac00f0666545a01dc1b70076015c007800100720034a4d801b0c024d345f18075015e0e3c1c38106815f526c00d934d001a18045f1803902ae4c54870930315463b1a03ac0570002003ca4d801b269a00340db860117c600e403a808700e205f4090815702be438407185b3051901d619980570002003ca4d801b269a06dc300803b06aa03cc010863080c30c14494403b833e0f4c030855d1a5600643ab800f000200e40db85b7043a2e0c09080c50075018600c8757001e000401c806102fa153c0db821d0242063401d4061801e00043ab8057293606dc0308019021612cc0c6875700ae003c000800d0036116c300831300ea049c3a9407580321a7c3ab80390e82136402a89531a5e0e0a030c18d0032009c02b800f000200e40068053036e02e41cd82f3024e055c0af81c303a21b2c393817d0446089c0d285310a66527c559806100ea006c7c286a720a901d69438e071a41016e1a383410385015e0008459001e00e400681b705de0e1c36d8101074a39bc02d807500ae038c04f8115022e4eac87a837304fa15d202dc235145d015e22c8387001e042c2048419066602bc4d1817c80030034007810500ae15740be80210a6600040db809f00b60bbc090812502c23b6c55287f901ba0cc45ff80c507161b5436c86ef045221fc52980d30d0e014a069c0ef01a6006425c87431711034e18981a680b739bc02bc00100ae1564082800f00b606dc04f827d066205f40d085330a9e0bbc78582e705ca20bc23a850f021e12ac90b87050e061bf400c80bd02de3834488405b80ae0414006800f036e027c02d80d301be2a9405c405b820a06dc04f80570ab2003c08e81a105de0e1c0be843705be0b7436d93ab0a9e2634785801b105e11d4307810f0956485c28780190c6a1c0c5868029075a0d0c0034057800204140078057024204940db80e300b6068413e800f02fa10dc298873502ed0686082800f024204940db80e300b605f4298817710ba06161a48436819f1aa414540578172043c082800f02fa153c2a881b71e1640d407682230f6e006caca86a90011001e31081c28003001c08281b704fa05f4198854f0aa20314000824900ae475c965948e80af04140db800704fa03140008249001e05f42a785330a620cc404f800d291e0dd44e892cb0ae24b24067839d0372015c1a786a90dea043c3e882c8819f0c4c4e8817d0a9e14cc298800f0df20ae435287d104c1015e0dc8316800304140db800704fa03140078331003600540de8dfb1c0a159402b92c90cf607b418b801b250e0f5400082a1049d00060d08265055a0a0c18e82bf06e20002062c3f710ee006a02bc01b1bf64a1c797870902f60a2c71f837f05761f62003c105001a003c0db809f000e006c1d78ac3154a0e8a003c1b700ae003c0628007025600843008e0d2b2a47948eb86311c564b2c9a6828b0dae1c3427d948f1b66088c13740c5836e041404f800d001e0ebc0118117086d015e0628105001a003c0db809f00ae2b0c55280cf0576005494381bd131a232a02bc00700b2015c1788dc10575033e08281b7013e0314006800f154a0aec49180b90036041408784ab08b61aa41b98184818b0414006800f04ca014c08783af066603141e483691556033c06481bb002a03cc354801a818b06dc062836d003618040108e2a818b0d2c1e88e0d018a0c5a1e8c00f001a0ebc082809f154a0ccc00d83a3931a10da1b4c4ab0792027c07680090d520e8c1b443c9821a08b435486a71f0d0ebe08280571b82004c003832d001d041608283ae878b2c7413c83af878a014a1aac2391412086a193c5ad03d238a2164c32700a50b1e16482c686a717ac2ea86ff0dda0fcc6734327862e066448143058f260b5217fc7011b810bee1fe830a85e724ac18b41fd85660b2c1fc830a82d705ac0fe42c98592065406dc0db12d50b2649a861d12510b1e16a861d03850a9633e82ca84ef0a9418283fd064d03e620f80f902f5098e259817a83ef0bec1cc8d62820f0404517405383ee014c0a680b880a722c41318053058e07dc47588d311da21a408388e684e7006c8f3822c84c70b1c0fb88b700a6234c1aa835311d60bfc1d78343003a098c139825884c70d0c05e826304ee0afc379874905920bcc33e8ed28713007400c407b80f605ea029c353058e07dc47588b701720d0c72f831b023a049c4738b6f11da014c1c4834a80a70b1c1a981f70172370c72f812711d60d0c45b811d11ce2dbc476801d017a0c6c29183c900a6)) (q (ReplayFast.packedGroup 6 0x273c2e689d4812b003c006810b018600040878bcd022e00e40cf809525fa0a4204ac00f001a009c0878001040a0d3c1458aab02fa153c08980190127024c49a4083ab2a1d2a034c06902f612cc013828b0cea0904693407d8002375c010801b04e6479483b8e6f03c101a6007802107ea12d40068aab02fa153c03a8069003224d40498341008901a603a800102fa153c007802107ea4fa40138dd70036116c0678e6f00d101d60be854f001e00e408185b680d330ec108816b03c20b0c2b892cb1a5100660008069033e0d8c555817d0a9e40d42998f051cde375c010811d007e26345c585b701920e2c0e991a306a24bf403a8343003101d601382b100d6043c044802c80d7009c01684b305164e8c693838d06ae07aa016c17b0f4e1fdc74381dd1f2a076200cc0b71f220064035810f00ea122c259817b005a28b4365902f0f4e1fec05687f70a525554515402d82f601d40ce8b8b003215740f3811b06a600b40b4894f03f20c7418486f5054e0c92035cf910112505408181fd02f501a60cf8363155605f42a790351e0a0d1c022803901e616dc08b81d310ee08bc1bc801a80af070c0cb896a807714840bd402787120066041802703860d1c01d8053003201f42f5817b0bda0e0c034802703861c942e280fd00d6084c02b85e10baa02541a684050d8e02d204ac9c30b060d1c218407d8eae01ac1098eed007639bc05c4057804e070c392872903ba01ac10986db0076014c07c836b00321d5c15e805701463a2c0bd846b0fde174403e8757003201ac10986db1d1603e401d80951dda04fca7388d50bc2441c72f82f7024e4022051c05700d6084c01d80f906320c6c0f78f1f0171015e01d805300d6084c02b831b037e064c73780e880af008402b407da7f6144428d834d0396134a02bc2bd01f20dac0ee803b00a61d5c00c806b04261b6c745817b07c60e7c326802703861ca439380b5096e015c566834d077a146c9fd8383160234dc10f406b859a00ec02980f906d6009c3ab808303860774390872500d60e0c1b3896106020af42ac807d037e0bbc0328c7c80fb0b3429181db18b22f64645824d237e4a1c65e406b80d60c840df813305fa00642f680f906d6020c0ee83610da6009c0e187250e5201f4199834d0a2a06bc08f87f7059e1f04031930903820e7203ec32105fa00642f68205066606fc0138083038607742aa87250e5200ec029834d097e14540d7811f0fee0b3c010880300ce3e441f080de80d700642f68083004e070c1a382cd007603f407c87570bca3f54622932900d63b0497585230a3e44b41cb81bf02f6495418187d880d7146c2a78bfd0e1e201c4ed405781f20dac0e181dd057a1934268403b81f20dac01380190106070c0ee87270e520d1c02b817b0076122c25884ab016a0af41f1864d159a0d6c2a7862a8077043c00c80270106070c01080b500ae05ec1a3872701fa1d5c031803b0a22146c291834d037e06bc08f88010f3e1dd415e8f8329a210c40ec827b026223ec18780a7070602dca9594030d2a009403f80a325fa01aa01dc019004e020c0e1834701fa1d5c03e86b513a200ea03ec0190bda000201dc0630032008405a805702f61d5c38782fd08b206fc01d834d023e01f49fd80008077009c00c808303860d1c3ab870711d208b4113870f08b2008402b80fd0a9e4d3c0918bcd00760e0a02bc019004e020c0e1834701fa03e43ab85eb1952210c25981811cea0724044805681d303a413d40fd914211943ad88a481f300643ab8008814700643ab85ed01460c8446a8eed00124ca2051c0b9003609ec0df8131003217b4013875701f23f749fd83192a5605ec28d8217269a4bac1a6806300fe028c121811f07e202d408888fb056a0a8462040f98eae006400485ed04f6084c07e80f900fe01cc08040f9849a03e45d14101803608b40068103013e1acca6382810b62093418983ba81fb08b42f682110012093407c8ba30fae424c1b940f986be0ca410140f58a2a0b3a079c00f00720cb2078c0f1027a0c54300832a81bf50d40bd40d39a360ff468440c59a060ff468740879f721cba03ac28b005101c6210817a808b021c022819d052e01d4062817b00e2009c10d80d324c608cc355814b063d034e022819d00422842062c087021e021c25980bd008a067408681050b6203142f880450036067408681050b621e3c062407582920116022843504590116069804500ea03e42ce8a8680eb01147068045005201d4175833f05161c6c2294075ab2a0116069808700ea037c259804502f6009c11c8df102d5037e08485b10d6501d606980870d5203e4010807481a7021c08786010d4e2092022c4510d4e1aa4256804502f5031615282f481670a5c17d82ca805b01c4354801b005a021e029829701f60a62016c67b01de12c42598df102f609dc14b82cb005a0c2a038c10f00e101d608483b90b3a08da038c0fd00a500ee28d84c30df620dc36687730d6616ec1f5841b12fe27a2000c057001e000401c803b00e20e1c08080750516156c36b930100420cb4059811508161c3203ac07100ae003c000803900ea1edc196801b022e090a03ac08700761d84000800f00e2040403a81b700ae00e400683331e1a04b42f584b3022a045c062801b08de274434e831323620cec111899f132e19344bb40c5a50e) (q (ReplayFast.packedGroup 6 0x3ca11bc67b134905e633d8178846b19ec54d401d803a02f2083c107017905de33d8176838319ec0e041598cf60562057c67b015d08ce33d827283bf19ec0ef423185a602f2004c0090179071633d81c4804b009405e41cd839a02f2117c67b283908ae7f480bc845319ecaca421f8cf60dba10ec67b06ad046633d8118843719ec6fb42198cf6383210ac67b1c55084e33d91e4841f19ec8f4420d8cf6475a101c67b0ce907c635480bc83df17b405e41ed8cf619ca0f5c67b0cdd079e35380bc82eb1a9405e415f8cf60a2a09cc70105fe202c09c41478d06537a041c08300ea086c1fe86ab048d04ce6868b0b07fa3472034c17500d20fe419c40efa3be03ba028c0510276023208dc22d078a073a089c145028e044c09984510b3a010c1394113828e044c0af81e708a205dc354811b008607ac116809f01ce01640e741eb804e490a0f3c223008608b20edc8f7032e0a3a0e8cae3070e383a0afc1470222044c021801903a2057c11641d1828e046c0898043039f084400041c9889e153c0a4418f8086052c189801a828f05142ce845107b63c040a541458086006a027c09f009e039a08ac29f0521010e2d2804320c205f2079c7091c7e0a2a071c133017903860f18000807f063c0e781c91db205140a381151db6038c0708021033e03cc01f832f0ae207840e880011c820e5410841d18ad209ca0e4c1c9039f08b401f8ed9022a3b6c19641c980423b640a28147022a3b6c00c818f013e038c07980e7007e0f1400d80010c02084410683951c5506fe37381be820f041c0998186838302f42318497145106fe377948e82030a5401140e981d20404038415f86e604120acc13f02b2057a0a8cf97047a03f40a841bd87020eca0ddc0b5153d06e612581ce836f126c16a41b38112014a0d6c16b1b85057608b815d065905a60b480bc834f1a0435780bc826f0f340888136834b041c05e41a1833200620cdcdfb22a24a1c84b4191817a041c0c8416f82de02f2065c0cb02090646099818d879a04f20c5c3190a4602147e0418781a20f340a141859efe36ea0c0c2ed27a105ee1e6848281df03bc9e6417981de4cc2046c0ef011905de07784b881cb03bc07240e781de039a087c0ef287d014e08780528217042c02941118222014a040c08100a505be131805281130224029416b84be014a0b4c4ab00a5040e081805280ff01fc029407380e6014a065c0cb00a503360668052818f031c02940198032014a0b3c75b1b1905863ad8b4482bf236400d41578eb216aa00fc01f0d71052e1fa83d682930fd41ec4143884605ea09ec41b02f504de20e817a8267129c0bd411b881e05ea089c41102f50446254817a810302040bd4109881205ea083c5eb02f50226044817a8203177c0bd40fd8bce05ea07cc41702f503c620c817a80f301e40bd40e987d205ea068c51f02f5033e3698136819310cc1d840c5868a0112061c3cf05220dfc6d9401d92ce09ec1a180270b0e00744b640b984460a4205ac5f102f502160428052815b12448ea40a7821a038c08240a598d60b0c6d1409585c248da043c41f02f6021c04a80c5160102561fc83ff15fd021e20f808702f501a6185806916c1024e0698b06810f343c58183fb1a09020e12b804480fb259c4978195056101d61858b61048a341a035cb651a32110c6824069847e30c2016c02700590066034801d003101a60d680199e0a0062016c23913ba086a00cc00f02fa153c2998dd7004201aca688001001a3d4c5558019206a363c2f6802d007e26342d192dd17c615c433c83f319ce1bd403e86ac805b01ac000801902fa153c2f694d11bae006c11692cb0ae239bc43f81e12652084437b80750d650066007802d00d200640e1407d8b3e074c0788248805b01ac0008f5302f6003c00694d100d204740be854f004e008400d860f00fa1aa40878e6f00720ac40648351005a08641518591053501f6035800d004e003c1e98dd7047201f46b0809280fb009c0068001001e375c0618e6f1222045c6d98bcd0ae20ae4834406b80d205f42a78027001e0084145808301a219d4035800104e6006c03e8593233e0224081891913ae066c6cd406b8106034433a80c3051601a4007811d02fa153c29980210aba068c01f8f91155603245c5898d06a2021ca23876d012a363c96e89750dd61bf458b8571150614fc12582b1083e01ac14e40958346003c01f80c90106021c3b680c3288e0084013828b012a05f42a78aab131a034433a819f1f720be473781d314a606cc1774087801e068c0be854f155626340cf82910042003c013828b0106030c6eb81a3012a05f42a78aab131a3e44068867500d2067c8568001045239bc043916703c2029410a824b020608c2052c2090be235d2043c28b010e1c2204ad59502ce0642041c17d0a9e003c053819f06c63584145800f004e0f4c6eb80210106024e0528039020901a61e9802100d2468c06894d11766142c244828b0126367c04a40a7807e16da04ac02700420004082834f040a09ca049c27f0cce077a034cf05004e00840348001021e0224049828b1232345a049c00d001e01a4087803902160254116801b030e030c0008bcd022e2e2c6eb8089155605f42a78533004e00842ae8093069e244496581f10dfa15c429f4093801a05ec7ac803906a6024c1a181fc8147) (ReplayFast.packedGroup 6 0x4601080090452096a004c01d00a200441588021002e0074004806305aa015436294ed10021dd44198e6f03b10046010805100221564032800900aa005c0a6854f014220dc009819103de007a008c01d002e0044120801d057a39bc0108065003a0b54013801103b2019c14282e9060e0772033c055084e06f480f916e80cb008400e82d5038618740048055068e06742cd8141062a18042174009803a070c02383330042007418381dd0386119416a8055002e004415881af0fee1fb400486f30dee1bd4039806700ca041c18b82bd042e325c05685a31dd629cc05c828480e7015400486f70de600740e18017056206bc400877510662be40ec830f062e085c96e86df00a10026010801d0386005c15881af0fee1fb418381dd05aa009c0088009050a02b415e8107036e019c1df8b2d02262c9a02ac017003a0ccc15881c3002206bc36588010eea01540ec883300c64e3a02ace6f00a3007400b82410021007600e80168027004408780d10aba009c01f8039011a014400980551e16066c2af86db03020aec17781bf1a66082c1548c5680d3003c011c13b1f9e061200fc00d0022130c69b854f0a36223475780ef0d9e1b9c1184017803e005c1838936802f009c00f8935051e005c3a38916802f005c491837d002d007e00b8307001a007c0e181dd0e2a003c01082d51db60d447c780270022049409080dd0ff20af46c38284803f008400b800d0a460c1c76d83511f8e3e3c013801101c2007c0118a3f145a266405887150642202c7318aa5023a035c06a80a31b0e28d2011c01701c2007c011832106362674434897c8047005c070801f001a148c76d83511f1e3e2c731811d024a04840b380dd0ff2091c4e9899d14724f6c045401f8042003429183071f1e02dc7e3813b146629044cf832110164f047318aa500c6022c06b84671475005e01180690022005c3628fbb032e053a00bc021004601a418380730636005c4b5895f12da0d0c2a58e5910921ffc00f91430742250200fc021060e25b44b5871512be01a401380112a7625346c389651f8e007c6248966802f008c00b806880e70c1c0348011032e00844b5895f12da03dc4a840698042009c008831105aa0c3413d8557060e070c0ee854b0e2a01a41ae81d91f2a1b4c428885310aa215c2e888410fe23f1c15884bf00ea418c365854700e6186c624843d078610ec0c8852f057a05cc0b880bb23ba414c27384d3019e0aac26040758042009c18381dd03863e5442888411f8e0ac42e882d50a960ef4039c6cb0a8e135415b82ab1c4101a6010813f06361b6c034854f024e379c094885f080d01a613d802105620c1c0ee81c30e2a119416a802700e62144034828524a601d415e801f07220522034c6cb063604fc008806906f602a430e83470dca0ea49fb8447033a4b2c0a84075804221443f1830703ba070c38a82d5004e00441b292530e7a0af427484ed032206dc1df94e5080501ce01081c30d960c1c0ee871508ca0b5401380110ba2210462491c5003e01a415e828506ca361a00fc52301c6007a034c22306f601a419a80c880d30dec11180970e3a0732011c1db0021007e09f83cd0ab206940c881870db60c6c77d855f082500760cc8010802f065c008c0270002004404185230642202c0114011804200040f780110032007c00e80c5068a005c163807f011206740f880a7086a01a200ec33300420064030801f00220d0c039807502de0c1c03e85872422007203ac00106320064183819f001e014c085807f02ba0cda039c021003e00441a1800103de0d3c03980250666063c0fe4073822607c40ce830b08860a62016c053010a001a008c0110032020c00340118022008c00c80068023003c000800d0032004403b8006803f00b403a822d001e00040398019003e088c0be854f1e1607bc183824d086e045c6d9812d0ae201fc0f081ce80eb00b403a810d00e6006400f8015001e088c1968117086e0c1c126407580420054039959d008b067c0078291022e0cb2016c02d008a0d1c0e1402d80ea005e0108027005a005a03ac02100e60064099816f03e2006c03090d100ea05f41df854f00f904ce01080730032000403f808903860d1c163819d02ea050403480a7804243c2039c073010700840138fc70002003c042812508ae014c016816f03e205240414073801a00040078023002201da011c001010a014c089816f001e04840928027014e07c40f38132803f003c01186db000207bc18c822b1fde00e400f402380460a12023c3470089008e01082d5060e008a00fc00f010a08140fd801f0659008e0238023001d011e0b7802583660002011c00d008e014c08e824f02d2156402386db003200e40008319004a01cc0cf83d3021634ac0638abd0046091408b944d291e006c362860f004e001c03e85131f021c540ee424f831600020b4c2bd008e00640b481a501a210a4013801904f607740e18365017e193495c88550fe211b41f08143049702240004169804e12341f1827b03ba070c38a8f48808f009c00c816902de09ec0ee81c3008e0af2124c0cd158506460688190848f00845184245803e45040114101820256c2121c74902bd09060c9827a827b034409e423f9a5209643958d22847b156c0af40bd8cf6382a041c083017908e633d8250831f063c05e40f38cf6)))) (q (q (ReplayFast.packedGroup 6 0x66405c80c927263e3c38083cd030e063401e807902b63f3c080404786860aca01ac00b03e21d5c024801f0e021c0c377804706660ac436580b70142152c0c7804d05fa00d4037802102ee012c02e83cd00c60a3c1c3850f023e04bc07a406f8d9602dc050818f009a36641df83b7031a0a140af82bc80bb11640254047816e011c19982b0806b05bc01a8171001d00d60ce8035068e044a023c0d700ba002c3818701003e07c43ab804909961b2c023848b015a0af41e68187031a05440b58089010205bc56582ef03a202541574047803209ec365854b01ae0bf403787890fde01b414782210bf2047c098851502aa14a43fe80630fd6011c22283b7077a0a1409b815d057901be2e881af00da0a3a02ec0b7001e0174036c3210001017600581f1003e1c0c377817d0a66153c06b805d03da01b408e80a900323c2c0008319207a02640828063040a08b403e80031ce501b60ce834700da005400d406d876e2b8c28780990f6a0fbc1f6923f03c209ac142405d801605f42a780410152035c00c8701009201740368da51b2e2e1c6d086cb07fa04d422c807c80db01b4703820500a501b6024805f80be000c116405f814a0b4202ec03900a501060208148806b06746d282c318d900be0df80dd005d002e0138035001601360df802f868e0672005c00b0092096469482c31875002e0058d1d0092010c11f859f025a04cc0eb94df1a522db46938b0b01f632dc5b6802f28fe47e40fc8c8c806b0124307823e80271424038400b836a002c06b860f0092094c007819f12221cd4198803f0e9e004c12e86cb01763eec030401381ae037439583431b2a088c0c8801306ca033a005c049006a36bc12e8167029e05a42c986010bfa002a01ac049006a059c0a781690b2618042fe802900170034195823b05b636cc14f805d0016081c7024035833a0b0c1628c7503aa303a017cb6d196e2fcc686809d006a204c0174049804e1bdc0248aa30b36053c96593030a9e05ca024c01b001e25d42d186f70df61bf40879287010e0124086404b8042037a024c1b9009211dc08240498c0e07b4074808300de023201bc1a3018e003c03b80448067006c02185a88057345c000808900fe05f40e4854f056202dc1df8d0c800706fc09680330b8a000c6198113186200ac57583fd02220414018c12d016500ae0df8003025a00cc6198113186229741258001010a00640cf83d31a5601841df807c800706fc001803316c600ac56a8103166a044c5b080370532000401881ff16920134193826716be0cc41548b5880630a6415a8b5a805706fc001803316c6044c5b083fd03ea044488c804b00922d240518b34800718042e280910006082c04340038122162c09681bf0b8a044c02f80030b1617140158163197636e416082a905862b9c57b8b09022e56d2001c5c5037e04b404881130062000c04d80ff03ca03043cb8ba515fe1dec03680010422071406980a7028d03fe09685c503c607d403a8cbb15c2044413c910d1cde0dca060c09b000617140df812d0b160244089805f01820ff405782c3161103060df812d0222446457080b380020844051c01906e5017e1d3829701660c2c02f8162812304b4057858b025a06fc01985c50146026c0b181e300ea07a40f9816b07ba0bbc068809105860aa464582dd19a1024616c82eb0566024408480c0814700cc051827502060aca051c03301460b0c5d440a382060b0c68a4033820e00cc0518601025a082c6868c31014f0c2c16182b51a161bdc66c40a38066029c0a28d068067029c24580a3006606dc2d88ba72b362d9a019c58907f200cc05180a716cd028e1fc8589014606fc019813d16d100ce07f843f00663f7a09ec1bf0b8a0ef424583f902ce088c0e683cd0279082e2ce80d482773b8c09d41518b3a0544099822484070e6466d40df82ee044c1e680de83fb0f340bb4009848600220f8c23d0011051e0a38008817b02f400441ef84720022079c0f3001105e611b8008804300840bc800883db00240108234800b00140044177801200840bb4149804205220a5c0210295070601081c1001105660ac8008815f002401080ae83d70f1c0044061804201820f3c009004208ca0efc02103be00220d4c1a90011076e12a8008838b0714004415782ae00220e6c22f001106fe01082290011036e01080da837b540400441b7927600220d9c73b001106968f8800883370e34004419180420ddc004418f8042087c0044185a7e600220c0c21d001105d6a7c800882330024010811882e70024010821a82e300848cf416f80423e420b4c021042a00220b3c0090042084a0afd2010011057690e800882a3083c004414f8042083400441419fae002209dcf45001104ce004802121dd04b610c800882533a3c004410f804220da085c2030011041e346800881ef190400440ef8c7e0022071c6190011038633e800881bb185c00440d78c2a002206ac0211c360022067c02105ad03260108928818b008451940bb804228b205cc02112bd02de01082d48163008444340ad891e0022054c4990011029e344800881471a1400440a1893a002204bc021145102360f68008810707ac00440758b8e0022039c49f0011019e3ac800880cb1d7c00440558c860022028c6970011007e0af8008803b1a6400440178042272a009c021050d) (ReplayFast.packedGroup 6 0xc601b802702ee0acc68b803d005a007c1c28cf88037000408280330111002e0068017006e027c00d812d0086003c000800b003201dc002400b82ee002a00dc01b013e003400b860102d2003c0008031011201ec0278039011e0392018c09f039e046c018805901cd015e03281bf00b6067201bc06100a5008e00c8057037e01940bb8d10802f004408880370045001e0358016800b00140034071838e005a037d3bd002d01b67ae801680270d3c00940698802005a033c3bf002d0196071801680c302b400b405f8152005a02bc0a1002d014e0028a38809b001451f404b800a2672024c005126901061ac8012806b00144e9402b800a25aa011c0110046044400a802b000100ce04580148047004408880f101f200cc00a8023197900ce002801100ae0442014c12700810046008802900d200b600280568053004400ac013000a18ba008c005003200444328049006a014c00b80110032009c0148033003600b40d38015002600144a18009040a0d2a014c02d0022006401480610096052c043804d015e017a026c017002a02a4026812d1a262d8c6818caf07820efc04e893f015607ec3be87a319090186014813280bf005c01680a900bd00a62cf8028809b06fc06d8d108097003479d81230256121c0638248805b005c0098027015200b2024c0c7019a003c5528006808b0014aa98006806b0f4c0bd402d8566345c38082028053005c054801b045a180400181691a1d005600b80a900ea343a008c0050022060c01680008023065c009400b80922d8a002c0170026035c026819d000a05a42ff8593026600440a780150566028405480ad03d602d44b28195125a002c7e3816b02ca3704965836d02b10016009806500160044026800504b200241a54011802600a400a8011006a0004015805c806b00a4010804a8053000400b801301ae01340ce806101aa18040b3803500ce041411680290dfe15ec00881b1016a07b406381390089019e078822d041205e201ac067002e035c026819d00c2035400580d1006a0ccc6c740678026005c007811d01ae01340ce806101aa122c0328015081a0ccc03e8d8f001603ca031c0cd2371018600980170916035c026819d00ca00542cd8593001603cc01a80d10a36080403e405d80ba004a01ec393002500ae01e8021005501760cb819911ed01361a18012802b004c1a18015035100de00b81bf034900be00b80bf0281004e0078013005e005413d81c300160edc14286d70e36156c006804d06fe017480f8291044e00da02ec0170026070c06b800b00ba076436b888d05621b2c0308d691b3a0c0418183bf062e06ec14740618e36053c6d980c3025a523a02ec043021e523c19e814f1b650136009802f002a09ec0e1800b076e0a1436b871b0ab600341d5803782fa005c08e80d7004e153c15886cb006e14440688f810152281201bc0170a9e0ac4299811d01ae009c3e8828f064606bc11087f70a521fb40ae82bd006e02a47a7401380260772017c02f0385012e05a8000802b0e1400a4049802e46146884047801e00345528085019500fe00b81cb03b500f601081fc805700ec045803c8027070c0098fc70562005c015806700261ce400f803f0e2a152c06b93630d961cb441f81d9231209ea01fc13f06f60c6c13494e71dda0ea437281aa8057005c39c803f0152011c00c8027003e00ac0098dc3049a0124190800b05260a24138818505c501267e385231f1a05b43858b7125d610da023c017007e02a439c8027003e008468b403f8e72011c085819b007e0064013801f002606b412683b51b2500fe39c8027003e00fa023c739003e01240888013008e04fc77694e70db603f498183ca808f009c02381c28027004c1474049802e1ce400f8027002601240c38d17014205ac14740498b8a005c0138013051e0a140e180f70e2a05d44148e8702521cfc85d827a807b050c08980708027004c7378013007a070c0098019004e011e00b81d9050a55d407b813a807f005c050873902ee06040858da8807b0e0400ac03f001d004e013803d002a0534003801701ae1ce400f8047091605dc15e802b002e1c542a580d701a210a40ab81b30b8a1f9c41f84450e5a0ef43628012808f005c39c801f057a02b40778da71b52059c05e403d802e005439c80a9007a007c0f681c3165a054c0058d66807b005c054873904f6007c0c9802a802b09ec00a8241006f044401240158326005c39c801f0066005c0a6800701521ce400f802b00020414005934d01aa079c3008015006d005e1238017029a018405b81a1002f032401e80b1016e0194005800f06860484092819701723e3c76d80230ff2070404b8177002e015413681ef03ed00f67e380bb016e004400c80b9001e04740058161018a1b5c2ad800f0a4600340cf817d0a661f4411380c30aee077a01ac70d0e121b5c00f400b80161bbc01a870300922234021854f023100d60058703001600d4008803d008e1c040f88387004205dc02583cd0a1e003c01c8ae2808f01b40058035002200f4381800f00320d0c0f88757070e40d4785801f00020c6481e850f009a04141db8046809b04742458109040a006c03e80610c1e1032023c09901d900f601a803d003201240368025008e062403e40478152018201ec03500160034381801f008e07040508073032e)) (q (ReplayFast.packedGroup 3 0xf8406387f2800f002c007811d1f8e00ac026806d0ffa20b400480030082009c02f8051037a17140258045010a001c009401b801e04740058011000a3f1c029804d00aa01ba004c00b00520012003c60f0016001c07580e10012024a001c0030056009c017800b00a60044089801b009a019c68340038056009c01780530022044c00180270016017c00d804d00e220ac00e80750096062c00240038056009c01780530022044c005805f000600744158071009a006e69b80048007003c0a780031b66074a00bc0190009002e00b80310032001400d800b002e00c40868001029e0094081819f001e00ec0bf81210229) (q (ReplayFast.packedGroup 2 0x53402e8023004e000c02f80351a2e0edc00f4001809200140018035005a3f1c026800700a6015c0004007807e002a000c0d9008e0002001c003000a005400c40058032002c7e380210022014c01f804c800700b402b80051f8e0034005801b03da003c08e83d30006017c02680070c7a03840318069154a) (ReplayFast.packedGroup 0 0x814d002e002c01080110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33377 : (runProg 6 (evenMask 217) (s33377,get4 s33377 0) p33377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h26 h48 h70 h78 h88 h90 h93 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33377 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1024,Z5768,Z1024,Z1024⟩,⟨Z1858,Z7256,Z1858,Z1858⟩,(R u113 Z2714 113)⟩,⟨⟨Z180,(R (R Z4571 u48 48) u112 112),Z180,Z180⟩,⟨Z1190,Z6448,Z1190,Z1190⟩,⟨Z2043,(R (R Z7504 u24 24) u88 88),Z2043,Z2043⟩,Z2843⟩,⟨⟨(R u16 Z371 16),Z4946,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u26 Z1415 26),(R (R Z6823 u24 24) u88 88),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2234 107),(R (R Z7666 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3096 124)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z5373,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u93 Z1612 93),(R Z7008 u70 70),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2520 113),Z7785,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1067 u29 29),(R (R Z5802 u48 48) u112 112),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1887,Z7415,Z1887,Z1887⟩,Z2758⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4702 u48 48) u112 112) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1308 26),(R (R Z6490 u24 24) u88 88),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2076,Z7550,Z2076,Z2076⟩,Z2872⟩,⟨⟨(R u78 Z486 78),Z5020,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u124 Z1459 124),Z6856,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2277 107),(R (R Z7683 u24 24) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3162⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5426 u48 48) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1652,(R (R Z7109 u24 24) u88 88),Z1652,Z1652⟩,⟨(R u113 Z2556 113),Z7833,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1113,(R (R Z5856 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1959,Z7437,Z1959,Z1959⟩,Z2796⟩,⟨⟨Z323,Z4791,Z323,Z323⟩,⟨(R u26 Z1324 26),Z6566,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7629,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u107 Z551 107),(R (R Z5203 u48 48) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1530 26),(R Z6938 u70 70),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2325 109),Z7719,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3236⟩,⟨⟨Z936,(R (R Z5546 u48 48) u112 112),Z936,Z936⟩,⟨Z1744,Z7152,Z1744,Z1744⟩,(R u113 Z2617 113),Z3572⟩⟩,⟨⟨⟨Z139,(R (R Z4234 u48 48) u112 112),Z139,Z139⟩,⟨Z1161,Z6308,Z1161,Z1161⟩,⟨(R Z1995 u70 70),Z7460,(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2823⟩,⟨⟨Z346,Z4875,Z346,Z346⟩,⟨Z1390,(R (R Z6736 u24 24) u88 88),Z1390,Z1390⟩,⟨Z2204,(R (R Z7649 u24 24) u88 88),Z2204,Z2204⟩,(R u107 Z3042 107)⟩,⟨⟨Z607,Z5288,Z607,Z607⟩,⟨Z1590,(R (R (R Z6975 u24 24) u70 70) u88 88),Z1590,Z1590⟩,⟨(R u49 Z2491 49),Z7752,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u124 Z3295 124)⟩,⟨⟨Z988,(R Z5670 u126 126),Z988,Z988⟩,⟨Z1784,(R (R Z7227 u24 24) u88 88),Z1784,Z1784⟩,(R u124 Z2665 124),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1031,Z5773,Z1031,Z1031⟩,⟨Z1870,Z7268,Z1870,Z1870⟩,(R u113 Z2725 113)⟩,⟨⟨Z186,(R (R Z4631 u48 48) u112 112),Z186,Z186⟩,⟨Z1194,(R (R Z6458 u24 24) u88 88),Z1194,Z1194⟩,⟨Z2048,(R (R Z7508 u24 24) u88 88),Z2048,Z2048⟩,Z2852⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4961 u48 48) u112 112),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1421,(R (R Z6827 u24 24) u88 88),Z1421,Z1421⟩,⟨(R u107 Z2238 107),(R (R Z7670 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3100 124)⟩,⟨⟨Z767,(R Z5380 u126 126),Z767,Z767⟩,⟨Z1616,(R Z7026 u70 70),Z1616,Z1616⟩,⟨(R u49 Z2525 49),Z7793,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R (R Z5818 u48 48) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1892 45),(R (R Z7423 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2772⟩,⟨⟨Z263,(R Z4716 u126 126),Z263,Z263⟩,⟨(R u26 Z1312 26),Z6512,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2082,(R (R Z7569 u24 24) u88 88),Z2082,Z2082⟩,Z2880⟩,⟨⟨Z500,(R (R Z5031 u48 48) u112 112),Z500,Z500⟩,⟨(R u93 Z1496 93),Z6869,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2309 45),(R (R Z7687 u24 24) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3174⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5483 u48 48) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1672 u80 80) u88 88),(R (R Z7116 u24 24) u88 88),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨Z2575,Z7841,Z2575,Z2575⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,(R (R (R Z5868 u48 48) u112 112) u126 126),Z1128,Z1128⟩,⟨Z1970,Z7444,Z1970,Z1970⟩,Z2804⟩,⟨⟨Z331,(R Z4797 u126 126),Z331,Z331⟩,⟨(R u26 Z1330 26),Z6598,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7637 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u26 Z2964 26)⟩,⟨⟨(R u107 Z558 107),Z5223,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1547 93),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2335 45),Z7732,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3246⟩,⟨⟨Z959,(R (R Z5554 u48 48) u112 112),Z959,Z959⟩,⟨Z1756,Z7191,Z1756,Z1756⟩,(R Z2649 u60 60),Z3578⟩⟩,⟨⟨⟨Z160,(R (R Z4296 u48 48) u112 112),Z160,Z160⟩,⟨Z1166,Z6320,Z1166,Z1166⟩,⟨Z2020,Z7473,Z2020,Z2020⟩,Z2830⟩,⟨⟨Z350,(R (R Z4894 u48 48) u112 112),Z350,Z350⟩,⟨Z1394,Z6755,Z1394,Z1394⟩,⟨(R u43 Z2213 43),(R (R Z7653 u24 24) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z614 u80 80),(R (R Z5303 u48 48) u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1600 93),(R (R (R Z6979 u24 24) u70 70) u88 88),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u113 Z2508 113),Z7764,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3317⟩,⟨⟨Z993,(R (R Z5688 u48 48) u112 112),Z993,Z993⟩,⟨(R u107 Z1818 107),(R (R Z7232 u24 24) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u124 Z2669 124),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1038 u88 88),(R (R Z5779 u48 48) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1876,Z7292,Z1876,Z1876⟩,Z2736⟩,⟨⟨Z190,(R (R Z4654 u48 48) u112 112),Z190,Z190⟩,⟨(R Z1198 u88 88),(R (R Z6466 u24 24) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2053,Z7529,Z2053,Z2053⟩,(R Z2862 u24 24)⟩,⟨⟨Z406,(R (R Z4974 u48 48) u112 112),Z406,Z406⟩,⟨Z1444,Z6841,Z1444,Z1444⟩,⟨Z2242,(R (R Z7674 u24 24) u88 88),Z2242,Z2242⟩,(R u124 Z3104 124)⟩,⟨⟨(R Z776 u77 77),(R Z5388 u126 126),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1625,Z7068,Z1625,Z1625⟩,⟨(R u49 Z2532 49),Z7813,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R (R (R Z5830 u48 48) u112 112) u126 126),Z1095,Z1095⟩,⟨(R u109 Z1930 109),(R (R Z7427 u24 24) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2781 u126 126)⟩,⟨⟨(R Z271 u14 14),(R (R Z4746 u48 48) u112 112),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u26 Z1316 26),Z6530,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2091,(R (R Z7573 u24 24) u88 88),Z2091,Z2091⟩,(R Z2890 u88 88)⟩,⟨⟨(R u43 Z519 43),(R Z5045 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1503 93),Z6880,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2313 109),Z7695,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3181⟩,⟨⟨Z921,(R (R Z5499 u48 48) u112 112),Z921,Z921⟩,⟨(R (R Z1676 u80 80) u88 88),Z7133,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,(R u113 Z2602 113),Z3540⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z6056 u24 24) u70 70) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1981,Z7449,Z1981,Z1981⟩,Z2815⟩,⟨⟨Z335,(R (R Z4821 u48 48) u112 112),Z335,Z335⟩,⟨Z1371,Z6712,Z1371,Z1371⟩,⟨Z2177,(R (R Z7641 u24 24) u88 88),Z2177,Z2177⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z579,(R (R Z5253 u48 48) u112 112),Z579,Z579⟩,⟨Z1572,(R Z6964 u70 70),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7737,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3261⟩,⟨⟨Z970,(R (R Z5577 u48 48) u112 112),Z970,Z970⟩,⟨Z1772,Z7196,Z1772,Z1772⟩,(R Z2653 u60 60),Z3615⟩⟩,⟨⟨⟨Z172,Z4356,Z172,Z172⟩,⟨(R Z1170 u24 24),Z6336,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2026,Z7482,Z2026,Z2026⟩,Z2835⟩,⟨⟨Z354,Z4900,Z354,Z354⟩,⟨Z1407,(R (R Z6794 u24 24) u88 88),Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R (R Z7657 u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u45 Z631 45),(R (R Z5322 u48 48) u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1604,(R Z6990 u70 70),Z1604,Z1604⟩,⟨(R u113 Z2512 113),Z7775,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3325⟩,⟨⟨Z1003,(R (R Z5701 u48 48) u112 112),Z1003,Z1003⟩,⟨(R u107 Z1830 107),(R (R Z7236 u24 24) u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u124 Z2674 124),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,Z5785,Z1042,Z1042⟩,⟨Z1882,Z7404,Z1882,Z1882⟩,Z2750⟩,⟨⟨Z194,(R (R Z4693 u48 48) u112 112),Z194,Z194⟩,⟨(R u93 Z1292 93),(R (R Z6478 u24 24) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2061,Z7538,Z2061,Z2061⟩,(R Z2866 u24 24)⟩,⟨⟨(R u65 Z446 65),Z5012,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1448 124),Z6851,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2270 107),(R (R Z7678 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z794 16),(R (R Z5403 u48 48) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u16 Z1637 16),(R (R Z7083 u24 24) u88 88),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2552 113),Z7821,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R (R (R Z5845 u48 48) u112 112) u126 126),Z1103,Z1103⟩,⟨Z1943,(R (R Z7432 u24 24) u88 88),Z1943,Z1943⟩,(R Z2785 u126 126)⟩,⟨⟨Z308,Z4783,Z308,Z308⟩,⟨(R u26 Z1320 26),Z6540,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2099 u112 112),Z7589,(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2916⟩,⟨⟨(R u107 Z542 107),Z5194,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R (R (R Z6905 u24 24) u70 70) u88 88),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u109 Z2319 109),Z7702,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3211⟩,⟨⟨(R Z931 u90 90),(R (R Z5527 u48 48) u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7142,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2612 113),Z3566⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z6232,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R Z1991 u70 70),Z7454,(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2819⟩,⟨⟨Z342,Z4864,Z342,Z342⟩,⟨Z1385,(R Z6722 u70 70),Z1385,Z1385⟩,⟨Z2198,(R (R Z7645 u24 24) u88 88),Z2198,Z2198⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z594,Z5273,Z594,Z594⟩,⟨Z1580,(R (R (R Z6971 u24 24) u70 70) u88 88),Z1580,Z1580⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7744,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3266⟩,⟨⟨Z983,Z5583,Z983,Z983⟩,⟨Z1779,(R (R Z7203 u24 24) u88 88),Z1779,Z1779⟩,Z2661,Z3632⟩⟩,⟨⟨⟨Z176,(R (R Z4494 u48 48) u112 112),Z176,Z176⟩,⟨Z1186,Z6348,Z1186,Z1186⟩,⟨Z2034,(R (R Z7489 u24 24) u88 88),Z2034,Z2034⟩,Z2839⟩,⟨⟨Z360,(R Z4935 u126 126),Z360,Z360⟩,⟨Z1411,(R (R Z6819 u24 24) u88 88),Z1411,Z1411⟩,⟨(R u107 Z2229 107),(R (R Z7661 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z3092 124)⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),Z5339,(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨Z1608,(R Z7002 u70 70),Z1608,Z1608⟩,⟨(R u113 Z2516 113),Z7780,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3352⟩,⟨⟨Z1017,(R (R Z5763 u48 48) u112 112),Z1017,Z1017⟩,⟨Z1849,Z7246,Z1849,Z1849⟩,(R u49 Z2694 49),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1025,(R (R Z5769 u48 48) u112 112),Z1025,Z1025⟩,⟨Z1859,Z7258,Z1859,Z1859⟩,(R u113 Z2718 113)⟩,⟨⟨Z183,(R (R Z4572 u48 48) u112 112),Z183,Z183⟩,⟨Z1191,(R (R Z6452 u24 24) u88 88),Z1191,Z1191⟩,⟨Z2044,(R (R Z7505 u24 24) u88 88),Z2044,Z2044⟩,Z2845⟩,⟨⟨Z386,(R (R Z4947 u48 48) u112 112),Z386,Z386⟩,⟨(R u26 Z1416 26),(R (R Z6824 u24 24) u88 88),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2235 107),(R (R Z7667 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3097 124)⟩,⟨⟨Z724,Z5374,Z724,Z724⟩,⟨(R u93 Z1613 93),(R Z7012 u70 70),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2521 113),Z7786,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),(R (R Z5807 u48 48) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1888,Z7417,Z1888,Z1888⟩,Z2760⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4704 u48 48) u112 112) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1309 26),(R (R Z6492 u24 24) u88 88),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2078,Z7555,Z2078,Z2078⟩,Z2874⟩,⟨⟨(R u78 Z492 78),Z5023,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1460 u90 90),Z6863,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7684 u24 24) u88 88),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3169⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5449 u48 48) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1655,(R (R Z7110 u24 24) u88 88),Z1655,Z1655⟩,⟨(R u113 Z2557 113),Z7835,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5858 u126 126),Z1114,Z1114⟩,⟨Z1962,Z7441,Z1962,Z1962⟩,Z2797⟩,⟨⟨Z328,Z4792,Z328,Z328⟩,⟨(R u26 Z1325 26),Z6568,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7633 u24 24) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2942⟩,⟨⟨(R u107 Z554 107),(R Z5206 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1532 26),(R Z6940 u70 70),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7722,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3237⟩,⟨⟨Z941,Z5547,Z941,Z941⟩,⟨Z1749,Z7168,Z1749,Z1749⟩,Z2626,Z3574⟩⟩,⟨⟨⟨Z141,(R (R Z4236 u48 48) u112 112),Z141,Z141⟩,⟨Z1163,Z6310,Z1163,Z1163⟩,⟨Z2006,Z7461,Z2006,Z2006⟩,Z2827⟩,⟨⟨Z347,(R (R Z4878 u48 48) u112 112),Z347,Z347⟩,⟨Z1391,Z6739,Z1391,Z1391⟩,⟨Z2205,(R (R Z7650 u24 24) u88 88),Z2205,Z2205⟩,(R u107 Z3044 107)⟩,⟨⟨Z611,(R Z5290 u126 126),Z611,Z611⟩,⟨Z1591,(R (R (R Z6976 u24 24) u70 70) u88 88),Z1591,Z1591⟩,⟨(R u49 Z2505 49),Z7756,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u124 Z3297 124)⟩,⟨⟨Z989,Z5671,Z989,Z989⟩,⟨(R u43 Z1789 43),(R (R Z7228 u24 24) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2666,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,(R (R Z5774 u48 48) u112 112),Z1035,Z1035⟩,⟨Z1873,Z7271,Z1873,Z1873⟩,(R u113 Z2726 113)⟩,⟨⟨Z187,(R (R Z4632 u48 48) u112 112),Z187,Z187⟩,⟨(R Z1195 u88 88),(R (R Z6460 u24 24) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2049,(R (R Z7510 u24 24) u88 88),Z2049,Z2049⟩,Z2854⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4969,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1424 26),(R (R Z6828 u24 24) u88 88),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2239 107),(R (R Z7671 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3101 124)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5381,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1617,(R Z7033 u70 70),Z1617,Z1617⟩,⟨(R u49 Z2526 49),Z7796,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z5822,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1918 109),(R (R Z7424 u24 24) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2773⟩,⟨⟨(R Z268 u14 14),Z4737,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u26 Z1313 26),Z6520,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2085,(R (R Z7570 u24 24) u88 88),Z2085,Z2085⟩,Z2883⟩,⟨⟨(R u78 Z503 78),(R Z5034 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1497 93),Z6870,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2310 45),Z7688,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3176⟩,⟨⟨Z883,(R (R Z5489 u48 48) u112 112),Z883,Z883⟩,⟨(R Z1673 u88 88),(R (R Z7117 u24 24) u88 88),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u49 Z2576 49),Z7842,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,(R (R Z5984 u24 24) u88 88),Z1130,Z1130⟩,⟨Z1972,Z7445,Z1972,Z1972⟩,Z2806⟩,⟨⟨Z332,Z4798,Z332,Z332⟩,⟨(R u26 Z1333 26),Z6694,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2155,(R (R Z7638 u24 24) u88 88),Z2155,Z2155⟩,(R u26 Z2965 26)⟩,⟨⟨Z559,Z5229,Z559,Z559⟩,⟨(R u93 (R u78 Z1548 78) 93),(R (R (R Z6959 u24 24) u70 70) u88 88),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u45 Z2337 45),Z7733,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3252⟩,⟨⟨Z960,(R (R Z5561 u48 48) u112 112),Z960,Z960⟩,⟨Z1768,Z7192,Z1768,Z1768⟩,(R Z2650 u60 60),Z3579⟩⟩,⟨⟨⟨Z161,Z4340,Z161,Z161⟩,⟨Z1167,Z6324,Z1167,Z1167⟩,⟨Z2021,Z7474,Z2021,Z2021⟩,Z2831⟩,⟨⟨Z351,(R (R (R Z4896 u48 48) u112 112) u126 126),Z351,Z351⟩,⟨Z1395,(R (R Z6781 u24 24) u88 88),Z1395,Z1395⟩,⟨(R u43 Z2214 43),(R (R Z7654 u24 24) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z3082 124)⟩,⟨⟨Z615,(R (R (R Z5305 u48 48) u112 112) u126 126),Z615,Z615⟩,⟨(R u93 Z1601 93),(R (R (R Z6980 u24 24) u70 70) u88 88),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2509 113),Z7768,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3318⟩,⟨⟨Z997,(R (R Z5693 u48 48) u112 112),Z997,Z997⟩,⟨(R u107 Z1819 107),(R (R Z7233 u24 24) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u124 Z2671 124),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,(R (R (R Z5781 u48 48) u112 112) u126 126),Z1039,Z1039⟩,⟨Z1878,(R (R Z7399 u24 24) u88 88),Z1878,Z1878⟩,Z2745⟩,⟨⟨Z191,(R (R Z4656 u48 48) u112 112),Z191,Z191⟩,⟨(R Z1199 u88 88),(R (R Z6468 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2055,Z7532,Z2055,Z2055⟩,(R Z2863 u24 24)⟩,⟨⟨(R u1 Z414 1),(R Z4977 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1445,Z6843,Z1445,Z1445⟩,⟨(R u43 Z2244 43),(R (R Z7675 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3105⟩,⟨⟨(R u16 Z782 16),Z5389,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u16 Z1628 16),(R (R Z7070 u24 24) u88 88),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2549 113),Z7816,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1100,(R (R Z5831 u48 48) u112 112),Z1100,Z1100⟩,⟨(R u109 Z1931 109),(R (R Z7428 u24 24) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2782 u126 126)⟩,⟨⟨(R Z272 u14 14),(R Z4749 u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1317 26),Z6532,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2094,(R (R Z7574 u24 24) u88 88),Z2094,Z2094⟩,(R Z2891 u88 88)⟩,⟨⟨(R u43 Z522 43),(R (R Z5047 u48 48) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1507 93),Z6883,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2314 109),Z7696,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3182⟩,⟨⟨Z922,(R (R (R Z5501 u48 48) u112 112) u126 126),Z922,Z922⟩,⟨(R (R Z1677 u80 80) u88 88),Z7134,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,(R u113 Z2603 113),Z3542⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z6100 u70 70),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1983,Z7450,Z1983,Z1983⟩,Z2816⟩,⟨⟨Z336,(R (R Z4844 u48 48) u112 112),Z336,Z336⟩,⟨Z1381,(R Z6716 u70 70),Z1381,Z1381⟩,⟨Z2178,(R (R Z7642 u24 24) u88 88),Z2178,Z2178⟩,(R u43 Z3018 43)⟩,⟨⟨(R u16 Z582 16),Z5257,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1577,(R Z6965 u70 70),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7738,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3262⟩,⟨⟨Z971,(R (R (R Z5579 u48 48) u112 112) u126 126),Z971,Z971⟩,⟨Z1774,Z7197,Z1774,Z1774⟩,(R Z2654 u60 60),Z3617⟩⟩,⟨⟨⟨Z173,(R Z4364 u126 126),Z173,Z173⟩,⟨(R Z1172 u24 24),Z6342,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2028,Z7484,Z2028,Z2028⟩,Z2836⟩,⟨⟨(R u16 Z355 16),(R Z4903 u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1408,Z6797,Z1408,Z1408⟩,⟨(R u107 Z2226 107),(R (R Z7658 u24 24) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u45 Z633 45),Z5328,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1605,(R Z6992 u70 70),Z1605,Z1605⟩,⟨(R u113 Z2513 113),Z7776,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3337⟩,⟨⟨Z1004,(R (R Z5756 u48 48) u112 112),Z1004,Z1004⟩,⟨Z1833,(R (R Z7237 u24 24) u88 88),Z1833,Z1833⟩,Z2677,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3795,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1045,(R Z5788 u126 126),Z1045,Z1045⟩,⟨Z1884,Z7410,Z1884,Z1884⟩,Z2751⟩,⟨⟨(R u1 Z195 1),(R (R Z4694 u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R (R Z6484 u24 24) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2062,Z7539,Z2062,Z2062⟩,Z2867⟩,⟨⟨(R Z455 u77 77),Z5015,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u124 Z1449 124),Z6852,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7679 u24 24) u88 88),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5408 u48 48) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1641 16),Z7092,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2553 113),Z7822,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1104,(R (R Z5846 u48 48) u112 112),Z1104,Z1104⟩,⟨Z1949,(R (R Z7433 u24 24) u88 88),Z1949,Z1949⟩,(R Z2786 u126 126)⟩,⟨⟨Z309,Z4785,Z309,Z309⟩,⟨(R u26 Z1321 26),Z6548,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2100 u112 112),Z7601,(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 Z545 107),Z5196,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 (R Z1517 u77 77) 93),(R Z6933 u70 70),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u109 Z2320 109),Z7703,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3232⟩,⟨⟨Z932,Z5543,Z932,Z932⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7143,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2613 113),Z3568⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4032 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,(R (R Z6302 u24 24) u88 88),Z1148,Z1148⟩,⟨(R Z1992 u70 70),Z7457,(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2820⟩,⟨⟨Z343,Z4867,Z343,Z343⟩,⟨Z1387,(R Z6725 u70 70),Z1387,Z1387⟩,⟨Z2201,(R (R Z7646 u24 24) u88 88),Z2201,Z2201⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z599,(R Z5275 u126 126),Z599,Z599⟩,⟨Z1581,(R (R (R Z6972 u24 24) u70 70) u88 88),Z1581,Z1581⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7745,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3268⟩,⟨⟨Z984,Z5664,Z984,Z984⟩,⟨Z1780,Z7206,Z1780,Z1780⟩,(R u124 Z2662 124),Z3633⟩⟩,⟨⟨⟨Z177,(R (R Z4496 u48 48) u112 112),Z177,Z177⟩,⟨Z1187,(R (R Z6356 u24 24) u88 88),Z1187,Z1187⟩,⟨Z2035,(R (R Z7501 u24 24) u88 88),Z2035,Z2035⟩,Z2840⟩,⟨⟨(R u16 Z364 16),Z4938,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1412,(R (R Z6820 u24 24) u88 88),Z1412,Z1412⟩,⟨(R u107 Z2230 107),(R (R Z7662 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z3093 124)⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z5353,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1609 93),(R Z7004 u70 70),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2517 113),Z7781,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3357⟩,⟨⟨Z1018,Z5764,Z1018,Z1018⟩,⟨Z1850,Z7247,Z1850,Z1850⟩,(R u113 Z2708 113),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1029,Z5770,Z1029,Z1029⟩,⟨Z1863,Z7260,Z1863,Z1863⟩,(R u113 Z2719 113)⟩,⟨⟨Z184,(R (R Z4604 u48 48) u112 112),Z184,Z184⟩,⟨Z1192,(R (R Z6454 u24 24) u88 88),Z1192,Z1192⟩,⟨Z2046,(R (R Z7506 u24 24) u88 88),Z2046,Z2046⟩,Z2846⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z4950 u126 126),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1418,(R (R Z6825 u24 24) u88 88),Z1418,Z1418⟩,⟨(R u107 Z2236 107),(R (R Z7668 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u16 Z732 16),Z5376,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1614 93),(R Z7021 u70 70),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2523 49),Z7790,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3384⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨Z1071,(R (R (R Z5809 u48 48) u112 112) u126 126),Z1071,Z1071⟩,⟨Z1889,Z7419,Z1889,Z1889⟩,Z2763⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R (R Z4706 u48 48) u112 112),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨(R u26 Z1310 26),Z6494,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2079,(R (R Z7567 u24 24) u88 88),Z2079,Z2079⟩,Z2877⟩,⟨⟨(R u78 Z496 78),(R (R Z5024 u48 48) u112 112),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u93 Z1493 93),Z6867,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),(R (R Z7685 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3171⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5468 u48 48) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1658,(R (R Z7111 u24 24) u88 88),Z1658,Z1658⟩,⟨(R u113 Z2558 113),Z7838,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3519⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3876,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1115,(R (R (R Z5864 u48 48) u112 112) u126 126),Z1115,Z1115⟩,⟨Z1964,Z7442,Z1964,Z1964⟩,Z2801⟩,⟨⟨Z329,Z4793,Z329,Z329⟩,⟨(R u26 Z1326 26),Z6570,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7634 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2946⟩,⟨⟨(R u107 Z556 107),Z5207,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1534,(R Z6942 u70 70),Z1534,Z1534⟩,⟨Z2329,Z7728,Z2329,Z2329⟩,Z3238⟩,⟨⟨Z953,(R Z5549 u126 126),Z953,Z953⟩,⟨Z1754,Z7171,Z1754,Z1754⟩,Z2628,Z3575⟩⟩,⟨⟨⟨Z158,(R Z4246 u126 126),Z158,Z158⟩,⟨Z1164,Z6312,Z1164,Z1164⟩,⟨Z2017,Z7464,Z2017,Z2017⟩,Z2828⟩,⟨⟨Z348,(R (R Z4884 u48 48) u112 112),Z348,Z348⟩,⟨Z1392,Z6742,Z1392,Z1392⟩,⟨Z2206,(R (R Z7651 u24 24) u88 88),Z2206,Z2206⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z612 u80 80),(R (R Z5293 u48 48) u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1592,(R (R (R Z6977 u24 24) u70 70) u88 88),Z1592,Z1592⟩,⟨(R u113 Z2506 113),Z7757,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u124 Z3308 124)⟩,⟨⟨Z991,(R (R Z5675 u48 48) u112 112),Z991,Z991⟩,⟨(R u43 Z1802 43),(R (R Z7229 u24 24) u88 88),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2667,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1036 u88 88),Z5775,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1874,Z7282,Z1874,Z1874⟩,Z2731⟩,⟨⟨Z188,Z4636,Z188,Z188⟩,⟨(R Z1196 u88 88),(R (R Z6462 u24 24) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2050,(R (R Z7511 u24 24) u88 88),Z2050,Z2050⟩,Z2857⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4970,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u26 Z1425 26),Z6829,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2240 107),(R (R Z7672 u24 24) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3102 124)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5384,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1618,Z7038,Z1618,Z1618⟩,⟨(R u49 Z2528 49),Z7797,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),(R (R Z5823 u48 48) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1924 109),(R (R Z7425 u24 24) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2776⟩,⟨⟨(R Z269 u14 14),Z4741,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u26 Z1314 26),Z6526,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2087,(R (R Z7571 u24 24) u88 88),Z2087,Z2087⟩,(R Z2888 u88 88)⟩,⟨⟨(R Z509 u90 90),(R (R Z5037 u48 48) u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1499 93),Z6873,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2311 45),Z7691,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3179⟩,⟨⟨(R u26 Z894 26),(R (R Z5494 u48 48) u112 112),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1674 u80 80),Z7125,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2579 49),Z7850,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,Z5988,Z1139,Z1139⟩,⟨Z1975,Z7446,Z1975,Z1975⟩,Z2807⟩,⟨⟨Z333,(R (R Z4808 u48 48) u112 112),Z333,Z333⟩,⟨Z1360,Z6696,Z1360,Z1360⟩,⟨Z2175,(R (R Z7639 u24 24) u88 88),Z2175,Z2175⟩,(R u124 Z2975 124)⟩,⟨⟨Z565,(R (R Z5230 u48 48) u112 112),Z565,Z565⟩,⟨(R u93 (R u78 Z1553 78) 93),(R Z6962 u70 70),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u109 Z2360 109),Z7734,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3258⟩,⟨⟨Z967,(R (R Z5567 u48 48) u112 112),Z967,Z967⟩,⟨Z1769,Z7193,Z1769,Z1769⟩,Z2651,Z3613⟩⟩,⟨⟨⟨Z164,(R (R Z4350 u48 48) u112 112),Z164,Z164⟩,⟨Z1168,Z6326,Z1168,Z1168⟩,⟨Z2022,Z7475,Z2022,Z2022⟩,Z2833⟩,⟨⟨Z352,(R (R Z4897 u48 48) u112 112),Z352,Z352⟩,⟨Z1399,Z6783,Z1399,Z1399⟩,⟨(R u43 Z2222 43),(R (R Z7655 u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z616 u80 80),(R (R Z5306 u48 48) u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1602 93),(R (R (R Z6981 u24 24) u70 70) u88 88),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2510 113),Z7769,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3319⟩,⟨⟨Z998,(R (R Z5698 u48 48) u112 112),Z998,Z998⟩,⟨(R u107 Z1827 107),(R (R Z7234 u24 24) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u124 Z2672 124),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u88 88),(R (R Z5782 u48 48) u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1879,Z7401,Z1879,Z1879⟩,Z2748⟩,⟨⟨Z192,(R (R Z4674 u48 48) u112 112),Z192,Z192⟩,⟨Z1254,(R (R Z6472 u24 24) u88 88),Z1254,Z1254⟩,⟨Z2056,Z7534,Z2056,Z2056⟩,(R Z2864 u24 24)⟩,⟨⟨(R u65 Z434 65),Z4992,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1446 124),Z6849,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2246 43),(R (R Z7676 u24 24) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u16 Z783 16),(R (R Z5392 u48 48) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1631 16),Z7075,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2550 113),Z7817,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,(R (R Z5838 u48 48) u112 112),Z1101,Z1101⟩,⟨(R u109 Z1936 109),(R (R Z7429 u24 24) u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2783⟩,⟨⟨(R Z273 u14 14),Z4768,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u26 Z1318 26),Z6534,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2096 u112 112),(R (R Z7576 u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R Z2892 u88 88)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5049 u48 48) u112 112) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 (R Z1513 u77 77) 93),(R (R (R Z6889 u24 24) u70 70) u88 88),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u109 Z2315 109),Z7698,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3183⟩,⟨⟨Z925,(R (R Z5502 u48 48) u112 112),Z925,Z925⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7135,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2604 113),Z3543⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z6124 u24 24) u88 88),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1986,Z7451,Z1986,Z1986⟩,Z2817⟩,⟨⟨Z340,Z4859,Z340,Z340⟩,⟨Z1382,(R (R (R Z6719 u24 24) u70 70) u88 88),Z1382,Z1382⟩,⟨Z2180,(R (R Z7643 u24 24) u88 88),Z2180,Z2180⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z589,Z5269,Z589,Z589⟩,⟨Z1578,(R Z6967 u70 70),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7739,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3263⟩,⟨⟨Z979,(R (R Z5580 u48 48) u112 112),Z979,Z979⟩,⟨Z1776,Z7200,Z1776,Z1776⟩,(R u124 Z2659 124),Z3619⟩⟩,⟨⟨⟨Z174,(R (R Z4402 u48 48) u112 112),Z174,Z174⟩,⟨(R Z1173 u24 24),Z6344,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2029,Z7485,Z2029,Z2029⟩,Z2837⟩,⟨⟨Z357,Z4927,Z357,Z357⟩,⟨Z1409,(R (R Z6806 u24 24) u88 88),Z1409,Z1409⟩,⟨(R u107 Z2227 107),(R (R Z7659 u24 24) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u78 Z716 78),Z5331,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1606,(R Z6993 u70 70),Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z7777,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3339⟩,⟨⟨Z1005,Z5757,Z1005,Z1005⟩,⟨Z1837,Z7238,Z1837,Z1837⟩,(R u49 Z2682 49),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,(R (R Z5791 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1885,(R (R Z7411 u24 24) u88 88),Z1885,Z1885⟩,Z2754⟩,⟨⟨(R u1 Z200 1),(R (R Z4695 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1299 93),(R (R Z6486 u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2065,Z7543,Z2065,Z2065⟩,Z2868⟩,⟨⟨Z459,(R (R Z5016 u48 48) u112 112),Z459,Z459⟩,⟨(R u124 Z1457 124),Z6854,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2272 107),(R (R Z7681 u24 24) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5410 u48 48) u112 112) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1644 16),Z7093,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2554 113),Z7828,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R (R Z5853 u48 48) u112 112),Z1105,Z1105⟩,⟨Z1955,Z7434,Z1955,Z1955⟩,Z2787⟩,⟨⟨Z310,Z4789,Z310,Z310⟩,⟨(R u26 Z1322 26),Z6562,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2101 u112 112),Z7608,(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z547 107),Z5198,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R (R (R Z6934 u24 24) u70 70) u88 88),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u109 Z2322 109),Z7711,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3234⟩,⟨⟨(R Z933 u90 90),Z5544,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1731,Z7144,Z1731,Z1731⟩,(R u113 Z2614 113),Z3569⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4102 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1159,(R (R Z6304 u24 24) u88 88),Z1159,Z1159⟩,⟨(R Z1993 u70 70),Z7458,(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2821⟩,⟨⟨Z344,Z4870,Z344,Z344⟩,⟨Z1388,(R Z6729 u70 70),Z1388,Z1388⟩,⟨Z2202,(R (R Z7647 u24 24) u88 88),Z2202,Z2202⟩,(R u107 Z3037 107)⟩,⟨⟨Z605,(R (R Z5280 u48 48) u112 112),Z605,Z605⟩,⟨Z1582,(R (R (R Z6973 u24 24) u70 70) u88 88),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7746,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3273⟩,⟨⟨Z985,Z5666,Z985,Z985⟩,⟨Z1781,(R (R Z7215 u24 24) u88 88),Z1781,Z1781⟩,(R u124 Z2663 124),Z3635⟩⟩,⟨⟨⟨Z178,(R (R Z4569 u48 48) u112 112),Z178,Z178⟩,⟨Z1188,(R (R Z6402 u24 24) u88 88),Z1188,Z1188⟩,⟨Z2038,(R (R Z7502 u24 24) u88 88),Z2038,Z2038⟩,Z2841⟩,⟨⟨Z366,Z4940,Z366,Z366⟩,⟨Z1413,(R (R Z6821 u24 24) u88 88),Z1413,Z1413⟩,⟨(R u107 Z2232 107),(R (R Z7663 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z3094 124)⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R Z5358 u48 48) u112 112),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 Z1610 93),(R Z7005 u70 70),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2518 113),Z7782,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3372⟩,⟨⟨Z1019,(R Z5766 u126 126),Z1019,Z1019⟩,⟨Z1853,Z7248,Z1853,Z1853⟩,(R u113 Z2712 113),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,(R Z5772 u126 126),Z1030,Z1030⟩,⟨Z1867,Z7263,Z1867,Z1867⟩,(R u113 Z2720 113)⟩,⟨⟨Z185,(R (R Z4630 u48 48) u112 112),Z185,Z185⟩,⟨Z1193,(R (R Z6456 u24 24) u88 88),Z1193,Z1193⟩,⟨Z2047,(R (R Z7507 u24 24) u88 88),Z2047,Z2047⟩,Z2851⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4951,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1419,(R (R Z6826 u24 24) u88 88),Z1419,Z1419⟩,⟨(R u107 Z2237 107),(R (R Z7669 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3099 124)⟩,⟨⟨Z750,(R (R Z5377 u48 48) u112 112),Z750,Z750⟩,⟨Z1615,(R Z7023 u70 70),Z1615,Z1615⟩,⟨(R u49 Z2524 49),Z7792,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R (R Z5810 u48 48) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1890,Z7422,Z1890,Z1890⟩,Z2764⟩,⟨⟨Z251,(R (R Z4708 u48 48) u112 112),Z251,Z251⟩,⟨(R u26 Z1311 26),Z6496,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2081,(R (R Z7568 u24 24) u88 88),Z2081,Z2081⟩,Z2878⟩,⟨⟨(R u78 Z498 78),Z5028,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u93 Z1494 93),Z6868,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2301 45),(R (R Z7686 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3173⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5476 u48 48) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1664,(R (R Z7114 u24 24) u88 88),Z1664,Z1664⟩,⟨Z2574,Z7839,Z2574,Z2574⟩,Z3521⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨(R Z1117 u24 24),(R (R Z5865 u48 48) u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1969,Z7443,Z1969,Z1969⟩,Z2803⟩,⟨⟨Z330,(R (R Z4794 u48 48) u112 112),Z330,Z330⟩,⟨(R u26 Z1327 26),Z6594,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7636 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u26 Z2953 26)⟩,⟨⟨(R u107 Z557 107),(R (R Z5217 u48 48) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1537 26),(R Z6945 u70 70),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2334 45),Z7729,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3239⟩,⟨⟨Z954,Z5550,Z954,Z954⟩,⟨Z1755,(R (R Z7190 u24 24) u88 88),Z1755,Z1755⟩,Z2647,Z3577⟩⟩,⟨⟨⟨Z159,(R (R Z4294 u48 48) u112 112),Z159,Z159⟩,⟨Z1165,Z6318,Z1165,Z1165⟩,⟨Z2018,Z7467,Z2018,Z2018⟩,Z2829⟩,⟨⟨Z349,(R (R Z4889 u48 48) u112 112),Z349,Z349⟩,⟨Z1393,(R (R Z6752 u24 24) u88 88),Z1393,Z1393⟩,⟨(R u43 Z2212 43),(R (R Z7652 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z613 u80 80),(R (R Z5298 u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1599 93),(R (R (R Z6978 u24 24) u70 70) u88 88),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2507 113),Z7758,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3314 u112 112) u126 126)⟩,⟨⟨Z992,(R (R Z5682 u48 48) u112 112),Z992,Z992⟩,⟨(R u107 Z1815 107),(R (R Z7231 u24 24) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u124 Z2668 124),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1037 u88 88),(R Z5777 u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1875,Z7289,Z1875,Z1875⟩,Z2734⟩,⟨⟨Z189,(R Z4644 u126 126),Z189,Z189⟩,⟨(R Z1197 u88 88),(R (R Z6464 u24 24) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2052,Z7527,Z2052,Z2052⟩,Z2861⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4971,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1427 26),Z6835,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2241 107),(R (R Z7673 u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3103 124)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5385 u48 48) u112 112),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1623,(R (R Z7041 u24 24) u88 88),Z1623,Z1623⟩,⟨(R u49 Z2530 49),Z7812,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1091,(R (R Z5828 u48 48) u112 112),Z1091,Z1091⟩,⟨(R u109 Z1925 109),(R (R Z7426 u24 24) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2779⟩,⟨⟨Z270,Z4745,Z270,Z270⟩,⟨(R u26 Z1315 26),Z6528,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2088,(R (R Z7572 u24 24) u88 88),Z2088,Z2088⟩,(R Z2889 u88 88)⟩,⟨⟨Z512,(R (R Z5042 u48 48) u112 112),Z512,Z512⟩,⟨(R u93 Z1501 93),Z6879,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2312 45),Z7694,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3180⟩,⟨⟨Z906,Z5495,Z906,Z906⟩,⟨(R (R Z1675 u80 80) u88 88),Z7128,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z7851,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R (R Z6054 u24 24) u70 70) u88 88),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1980,Z7447,Z1980,Z1980⟩,Z2809⟩,⟨⟨Z334,Z4817,Z334,Z334⟩,⟨Z1362,Z6710,Z1362,Z1362⟩,⟨Z2176,(R (R Z7640 u24 24) u88 88),Z2176,Z2176⟩,(R u124 Z2986 124)⟩,⟨⟨(R u16 Z576 16),Z5234,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u78 Z1559 78),(R Z6963 u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7736,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3260⟩,⟨⟨Z969,(R (R Z5572 u48 48) u112 112),Z969,Z969⟩,⟨Z1770,Z7195,Z1770,Z1770⟩,(R Z2652 u60 60),Z3614⟩⟩,⟨⟨⟨Z165,(R (R Z4352 u48 48) u112 112),Z165,Z165⟩,⟨(R Z1169 u24 24),Z6328,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2025,Z7478,Z2025,Z2025⟩,Z2834⟩,⟨⟨Z353,(R Z4899 u126 126),Z353,Z353⟩,⟨Z1403,Z6792,Z1403,Z1403⟩,⟨(R u43 Z2224 43),(R (R Z7656 u24 24) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z3085 124)⟩,⟨⟨(R Z617 u80 80),(R Z5308 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1603,(R Z6986 u70 70),Z1603,Z1603⟩,⟨(R u113 Z2511 113),Z7774,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3322⟩,⟨⟨Z999,(R (R (R Z5700 u48 48) u112 112) u126 126),Z999,Z999⟩,⟨(R u107 Z1828 107),(R (R Z7235 u24 24) u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2673,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1041 u88 88),(R Z5784 u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1880,Z7403,Z1880,Z1880⟩,Z2749⟩,⟨⟨Z193,(R (R Z4676 u48 48) u112 112),Z193,Z193⟩,⟨(R u26 Z1258 26),(R (R Z6476 u24 24) u88 88),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2059,Z7537,Z2059,Z2059⟩,(R Z2865 u24 24)⟩,⟨⟨(R u65 Z440 65),(R (R Z4997 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,Z6850,Z1447,Z1447⟩,⟨(R u43 Z2251 43),(R (R Z7677 u24 24) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z785 16),(R (R Z5398 u48 48) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u16 Z1635 16),Z7078,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2551 113),Z7819,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,(R (R Z5843 u48 48) u112 112),Z1102,Z1102⟩,⟨Z1939,(R (R Z7430 u24 24) u88 88),Z1939,Z1939⟩,(R Z2784 u126 126)⟩,⟨⟨Z300,(R (R Z4779 u48 48) u112 112),Z300,Z300⟩,⟨(R u26 Z1319 26),Z6538,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2097 u112 112),(R (R Z7577 u24 24) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2893⟩,⟨⟨(R u43 Z532 43),(R (R Z5050 u48 48) u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u93 (R Z1515 u77 77) 93),(R Z6892 u70 70),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u109 Z2316 109),Z7699,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3184⟩,⟨⟨(R Z930 u90 90),Z5522,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7140,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2605 113),Z3564⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1146 u70 70),Z6156,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1990,Z7452,Z1990,Z1990⟩,Z2818⟩,⟨⟨Z341,(R (R Z4863 u48 48) u112 112),Z341,Z341⟩,⟨Z1383,(R Z6720 u70 70),Z1383,Z1383⟩,⟨Z2195,(R (R Z7644 u24 24) u88 88),Z2195,Z2195⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z593,(R (R Z5272 u48 48) u112 112),Z593,Z593⟩,⟨Z1579,(R Z6970 u70 70),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7740,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3264⟩,⟨⟨Z980,(R Z5582 u126 126),Z980,Z980⟩,⟨Z1778,Z7201,Z1778,Z1778⟩,Z2660,Z3620⟩⟩,⟨⟨⟨Z175,(R (R Z4404 u48 48) u112 112),Z175,Z175⟩,⟨Z1185,Z6346,Z1185,Z1185⟩,⟨Z2032,Z7488,Z2032,Z2032⟩,Z2838⟩,⟨⟨(R u16 Z358 16),(R (R Z4932 u48 48) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1410,(R (R Z6818 u24 24) u88 88),Z1410,Z1410⟩,⟨(R u107 Z2228 107),(R (R Z7660 u24 24) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 Z3091 124)⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R Z5335 u48 48) u112 112),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨Z1607,(R Z6999 u70 70),Z1607,Z1607⟩,⟨(R u113 Z2515 113),Z7779,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3351⟩,⟨⟨Z1009,(R Z5759 u126 126),Z1009,Z1009⟩,⟨Z1844,Z7239,Z1844,Z1844⟩,(R u49 Z2688 49),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1065,(R (R Z5797 u48 48) u112 112),Z1065,Z1065⟩,⟨Z1886,Z7414,Z1886,Z1886⟩,Z2755⟩,⟨⟨(R u65 Z232 65),(R (R Z4696 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1304 u90 90),(R (R Z6488 u24 24) u88 88),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2068,Z7544,Z2068,Z2068⟩,Z2869⟩,⟨⟨(R u26 Z475 26),(R Z5019 u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u124 Z1458 124),Z6855,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7682 u24 24) u88 88),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5411 u48 48) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1647 u24 24),(R (R Z7108 u24 24) u88 88),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u113 Z2555 113),Z7829,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1112,(R (R (R Z5855 u48 48) u112 112) u126 126),Z1112,Z1112⟩,⟨Z1956,Z7435,Z1956,Z1956⟩,Z2795⟩,⟨⟨Z320,Z4790,Z320,Z320⟩,⟨(R u26 Z1323 26),Z6564,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7619,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u107 Z548 107),Z5202,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1519,(R Z6937 u70 70),Z1519,Z1519⟩,⟨(R u109 Z2323 109),Z7716,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3235⟩,⟨⟨(R Z934 u90 90),Z5545,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1742,Z7148,Z1742,Z1742⟩,(R u113 Z2616 113),Z3570⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4104 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,Z6306,Z1160,Z1160⟩,⟨(R Z1994 u70 70),Z7459,(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2822⟩,⟨⟨Z345,(R (R Z4871 u48 48) u112 112),Z345,Z345⟩,⟨Z1389,(R Z6730 u70 70),Z1389,Z1389⟩,⟨Z2203,(R (R Z7648 u24 24) u88 88),Z2203,Z2203⟩,(R u107 Z3041 107)⟩,⟨⟨Z606,(R (R Z5287 u48 48) u112 112),Z606,Z606⟩,⟨Z1589,(R (R (R Z6974 u24 24) u70 70) u88 88),Z1589,Z1589⟩,⟨(R u49 Z2490 49),Z7747,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3279⟩,⟨⟨Z986,(R (R Z5667 u48 48) u112 112),Z986,Z986⟩,⟨Z1782,Z7223,Z1782,Z1782⟩,Z2664,Z3641⟩⟩,⟨⟨⟨Z179,(R (R Z4570 u48 48) u112 112),Z179,Z179⟩,⟨Z1189,(R (R Z6404 u24 24) u88 88),Z1189,Z1189⟩,⟨Z2041,(R (R Z7503 u24 24) u88 88),Z2041,Z2041⟩,Z2842⟩,⟨⟨(R u16 Z368 16),Z4942,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u26 Z1414 26),(R (R Z6822 u24 24) u88 88),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2233 107),(R (R Z7665 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z5362,(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨(R u93 Z1611 93),(R Z7007 u70 70),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2519 113),Z7784,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3373⟩,⟨⟨Z1023,Z5767,Z1023,Z1023⟩,⟨Z1856,Z7255,Z1856,Z1856⟩,(R u113 Z2713 113),Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33377 ok33377)
