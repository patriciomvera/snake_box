import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s32966 : Store4 := (node (node (node (node (node (node (lf 9733) (lf 216337) (lf 6697972791801898) (lf 9733)) (node (lf 10069198377858070) (lf 14038120556560) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17062723103) (lf 8949360036965416) (lf 17062723103) (lf 17062723103)) (node (lf 59093657) (lf 15350799304764) (lf 59093657) (lf 59093657))) (node (node (lf 27022140041) (lf 202053) (lf 27022140041) (lf 27022140041)) (node (lf 31319216777) (lf 17475181242392) (lf 31319216777) (lf 31319216777)) (node (lf 28641168005) (lf 61484) (lf 28641168005) (lf 28641168005)) (node (lf 118501) (lf 12940773193740) (lf 118501) (lf 118501))) (node (node (lf 7258857692533894) (lf 214393) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25681546895) (lf 45636636) (lf 25681546895) (lf 25681546895)) (node (lf 5984585725245949964) (lf 17483234322484) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 65919723) (lf 25271760916) (lf 65919723) (lf 65919723))) (node (node (lf 28628560531) (lf 15419384053818) (lf 28628560531) (lf 28628560531)) (node (lf 50163367) (lf 14589757511710) (lf 50163367) (lf 50163367)) (node (lf 15421268400328) (lf 27432884296) (lf 15421268400328) (lf 15421268400328)) (node (lf 31780457) (lf 22860551206) (lf 31780457) (lf 31780457)))) (node (node (node (lf 6836920372497540) (lf 218397) (lf 8175854943239218) (lf 6836920372497540)) (node (lf 25946308249) (lf 7894512839983120) (lf 25946308249) (lf 25946308249)) (node (lf 25954184863) (lf 30108860456) (lf 25954184863) (lf 25954184863)) (node (lf 113355) (lf 12116138418184) (lf 113355) (lf 113355))) (node (node (lf 44898955) (lf 216399) (lf 44898955) (lf 44898955)) (node (lf 8200149547) (lf 7472851201331224) (lf 8200149547) (lf 8200149547)) (node (lf 60657287) (lf 8949360842271790) (lf 60657287) (lf 60657287)) (node (lf 30724709) (lf 6626363069977612) (lf 30724709) (lf 30724709))) (node (node (lf 9575649051678728) (lf 17480957361168) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 8737021457) (lf 14043220831260) (lf 8737021457) (lf 8737021457)) (node (lf 31863442061) (lf 13768354467894) (lf 31863442061) (lf 31863442061)) (node (lf 14926257711) (lf 8598063384919060) (lf 14926257711) (lf 14926257711))) (node (node (lf 40185491) (lf 17482178690124) (lf 40185491) (lf 40185491)) (node (lf 95803) (lf 6556821374921758) (lf 95803) (lf 95803)) (node (lf 6128983214411523092) (lf 30118821966) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65919677) (lf 23936918576) (lf 65919677) (lf 65919677)))) (node (node (node (lf 10231303) (lf 208171) (lf 10231303) (lf 10231303)) (node (lf 22051) (lf 20414740504) (lf 22051) (lf 22051)) (node (lf 8950050334530718) (lf 31483948) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 25475613) (lf 6696731277808648) (lf 25475613) (lf 25475613))) (node (node (lf 10346576397) (lf 217435) (lf 10346576397) (lf 10346576397)) (node (lf 8468586023) (lf 17475181277208) (lf 8468586023) (lf 8468586023)) (node (lf 28104298181) (lf 28499814446) (lf 28104298181) (lf 28104298181)) (node (lf 29150759) (lf 12940773718030) (lf 29150759) (lf 29150759))) (node (node (lf 23798817421) (lf 26216523816) (lf 23798817421) (lf 23798817421)) (node (lf 25816289424) (lf 15418957791260) (lf 25816289424) (lf 25816289424)) (node (lf 32132931275) (lf 25818595386) (lf 32132931275) (lf 32132931275)) (node (lf 16455422287022) (lf 12941583743014) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 42283671) (lf 66649155) (lf 42283671) (lf 42283671)) (node (lf 25684698795) (lf 7261196016713758) (lf 25684698795) (lf 25684698795)) (node (lf 36375) (lf 55384076) (lf 36375) (lf 36375)) (node (lf 17557085609182) (lf 26355992636) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 9804456457) (lf 210235) (lf 9804456457) (lf 9804456457)) (node (lf 8104935923207842) (lf 11565286838296) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 13288409751712) (lf 50364460) (lf 13288409751712) (lf 13288409751712)) (node (lf 130783) (lf 8386955540200456) (lf 130783) (lf 130783))) (node (node (lf 4865508142411944966) (lf 202089) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 23802500775) (lf 44060700) (lf 23802500775) (lf 23802500775)) (node (lf 104011) (lf 48788532) (lf 104011) (lf 104011)) (node (lf 6489412817325690920) (lf 8316450161850382) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 39660179) (lf 30115938356) (lf 39660179) (lf 39660179)) (node (lf 15719492147) (lf 17483234322460) (lf 15719492147) (lf 15719492147)) (node (lf 13040393745) (lf 48820282) (lf 13040393745) (lf 13040393745)) (node (lf 13096641922902068) (lf 13080633310258) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 15482395) (lf 21244165136) (lf 15482395) (lf 15482395)) (node (lf 8202770973) (lf 41480222) (lf 8202770973) (lf 8202770973)) (node (lf 8670640303869078) (lf 31180509267) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 220075) (lf 6274522836128806) (lf 220075) (lf 220075))))) (node (node (node (node (lf 75397) (lf 199957) (lf 8386822664648746) (lf 75397)) (node (lf 21650814607) (lf 6767925729979408) (lf 21650814607) (lf 21650814607)) (node (lf 8471207455) (lf 8949634914874408) (lf 8471207455) (lf 8471207455)) (node (lf 47691) (lf 5005819820644360) (lf 47691) (lf 47691))) (node (node (lf 7048438653193348) (lf 211273) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 7931189803) (lf 8949357889481752) (lf 7931189803) (lf 7931189803)) (node (lf 7473132551373956) (lf 12805191788590) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 117411) (lf 22853735436) (lf 117411) (lf 117411))) (node (node (lf 7259959083209862) (lf 221561) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 6697148857535630) (lf 24979728412) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 31864494795) (lf 61492) (lf 31864494795) (lf 31864494795)) (node (lf 62772939) (lf 32787982356) (lf 62772939) (lf 62772939))) (node (node (lf 28494080658) (lf 25007288378) (lf 28494080658) (lf 28494080658)) (node (lf 64843431) (lf 17475986544670) (lf 64843431) (lf 64843431)) (node (lf 15421267873936) (lf 30117249096) (lf 15421267873936) (lf 15421267873936)) (node (lf 33355323) (lf 25544916006) (lf 33355323) (lf 33355323)))) (node (node (node (lf 18092549) (lf 215327) (lf 7331431348993084) (lf 18092549)) (node (lf 30249665183) (lf 26881331216) (lf 30249665183) (lf 30249665183)) (node (lf 34276212383) (lf 34135407656) (lf 34276212383) (lf 34276212383)) (node (lf 128735) (lf 16376746007560) (lf 128735) (lf 128735))) (node (node (lf 53288587) (lf 212309) (lf 53288587) (lf 53288587)) (node (lf 14645746219) (lf 27420301336) (lf 14645746219) (lf 14645746219)) (node (lf 14112034373) (lf 12805208044590) (lf 14112034373) (lf 14112034373)) (node (lf 30722629) (lf 6697144131543052) (lf 30722629) (lf 30722629))) (node (node (lf 9575653213214728) (lf 20432569880) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 8737018385) (lf 24459111452) (lf 8737018385) (lf 8737018385)) (node (lf 8317833031813260) (lf 14180671331382) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 12886153764588590) (lf 46219312) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 41758355) (lf 17483252431956) (lf 41758355) (lf 41758355)) (node (lf 8471209515) (lf 7893827524258846) (lf 8471209515) (lf 8471209515)) (node (lf 32939281045) (lf 17482429034574) (lf 32939281045) (lf 32939281045)) (node (lf 62241469) (lf 27963465776) (lf 62241469) (lf 62241469)))) (node (node (node (lf 39654023) (lf 197939) (lf 39654023) (lf 39654023)) (node (lf 91811) (lf 15413589063704) (lf 91811) (lf 91811)) (node (lf 17071665) (lf 14043220831276) (lf 17071665) (lf 17071665)) (node (lf 59095765) (lf 6697143594672136) (lf 59095765) (lf 59095765))) (node (node (lf 14038137640068) (lf 211297) (lf 14038137640068) (lf 14038137640068)) (node (lf 14914708015) (lf 13215362726940) (lf 14914708015) (lf 14914708015)) (node (lf 31329718981) (lf 15416548180014) (lf 31329718981) (lf 31329718981)) (node (lf 61197991) (lf 25270188046) (lf 61197991) (lf 61197991))) (node (node (lf 28093784713) (lf 99884) (lf 28093784713) (lf 28093784713)) (node (lf 15449482771) (lf 14045636759580) (lf 15449482771) (lf 15449482771)) (node (lf 32132402831) (lf 8950599403475002) (lf 32132402831) (lf 32132402831)) (node (lf 30729779) (lf 12254925841450) (lf 30729779) (lf 30729779))) (node (node (lf 40184457) (lf 7469551592681488) (lf 40184457) (lf 40184457)) (node (lf 33737762475) (lf 13215377424414) (lf 33737762475) (lf 33737762475)) (node (lf 114393) (lf 14525079779342) (lf 114393) (lf 114393)) (node (lf 8989227831901374) (lf 31993158716) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 4758337232222555140) (lf 220475) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 86569) (lf 39868440) (lf 86569) (lf 86569)) (node (lf 102083) (lf 17481623703596) (lf 102083) (lf 102083)) (node (lf 30257033889) (lf 6624438924614668) (lf 30257033889) (lf 30257033889))) (node (node (lf 27821153931) (lf 207213) (lf 27821153931) (lf 27821153931)) (node (lf 25682075303) (lf 26862442524) (lf 25682075303) (lf 25682075303)) (node (lf 54368971) (lf 25801293876) (lf 54368971) (lf 54368971)) (node (lf 31333140648) (lf 12116141563924) (lf 31333140648) (lf 31333140648))) (node (node (lf 47001235) (lf 51179572) (lf 47001235) (lf 47001235)) (node (lf 10844766129644564) (lf 61468) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 13040390673) (lf 7262025213843520) (lf 13040390673) (lf 13040390673)) (node (lf 126583) (lf 15968193531964) (lf 126583) (lf 126583))) (node (node (lf 49100435) (lf 12526286297104) (lf 49100435) (lf 49100435)) (node (lf 8201198109) (lf 11979751185448) (lf 8201198109) (lf 8201198109)) (node (lf 31765077) (lf 58545194) (lf 31765077) (lf 31765077)) (node (lf 200969) (lf 6626778876502054) (lf 200969) (lf 200969))))) (node (node (node (node (lf 75399) (lf 214297) (lf 6909079831214128) (lf 75399)) (node (lf 25677346447) (lf 12526303603728) (lf 25677346447) (lf 25677346447)) (node (lf 17062194735) (lf 8950047231737896) (lf 17062194735) (lf 17062194735)) (node (lf 42571) (lf 6624300948789256) (lf 42571) (lf 42571))) (node (node (lf 3938827) (lf 211277) (lf 3938827) (lf 3938827)) (node (lf 5372024291182003210) (lf 7894101596861464) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 101959) (lf 15416541866030) (lf 101959) (lf 101959)) (node (lf 118435) (lf 25538100236) (lf 118435) (lf 118435))) (node (node (lf 10876100109) (lf 210303) (lf 10876100109) (lf 10876100109)) (node (lf 8386960926002318) (lf 27669325852) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 31863445133) (lf 7471893155181622) (lf 31863445133) (lf 31863445133)) (node (lf 8812479994762410) (lf 6697145205284884) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 6565395) (lf 50364451) (lf 6565395) (lf 6565395)) (node (lf 50687641) (lf 7893277768440862) (lf 50687641) (lf 50687641)) (node (lf 109267) (lf 17481623728200) (lf 109267) (lf 109267)) (node (lf 128699) (lf 23935345706) (lf 128699) (lf 128699)))) (node (node (node (lf 39129733) (lf 197927) (lf 8176268602279996) (lf 39129733)) (node (lf 30249665169) (lf 27686640656) (lf 30249665169) (lf 30249665169)) (node (lf 25684696735) (lf 23385365548) (lf 25684696735) (lf 25684696735)) (node (lf 108187) (lf 25268615176) (lf 108187) (lf 108187))) (node (node (lf 3896777227) (lf 221525) (lf 3896777227) (lf 3896777227)) (node (lf 14642600461) (lf 28494047256) (lf 14642600461) (lf 14642600461)) (node (lf 14114132549) (lf 25815449646) (lf 14114132549) (lf 14114132549)) (node (lf 64346853) (lf 7331287467587596) (lf 64346853) (lf 64346853))) (node (node (lf 28089589389) (lf 17480959458328) (lf 28089589389) (lf 28089589389)) (node (lf 23802499729) (lf 14593515615260) (lf 23802499729) (lf 23802499729)) (node (lf 106063) (lf 8951423500331062) (lf 106063) (lf 106063)) (node (lf 34288293583) (lf 51462212) (lf 34288293583) (lf 34288293583))) (node (node (lf 19244814706696) (lf 30115950688) (lf 19244814706696) (lf 19244814706696)) (node (lf 5660817894048289818) (lf 6768202486936606) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 8599858840176788) (lf 55636052) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33616410812) (lf 32795322416) (lf 33616410812) (lf 33616410812)))) (node (node (node (lf 43855495) (lf 214325) (lf 43855495) (lf 43855495)) (node (lf 5299825134215644166) (lf 6414433812757528) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25954187937) (lf 24459111468) (lf 25954187937) (lf 25954187937)) (node (lf 113365) (lf 8175024672367624) (lf 113365) (lf 113365))) (node (node (lf 27418237572) (lf 218465) (lf 27418237572) (lf 27418237572)) (node (lf 14910510631) (lf 14589757504540) (lf 14910510631) (lf 14910510631)) (node (lf 31327621769) (lf 17478134067246) (lf 31327621769) (lf 31327621769)) (node (lf 64868007) (lf 6626363338413070) (lf 64868007) (lf 64868007))) (node (node (lf 7329364009621640) (lf 15419380908078) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 32664022707) (lf 53516316) (lf 32664022707) (lf 32664022707)) (node (lf 8389164252630158) (lf 14181208202298) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8813030826419378) (lf 16378094476330) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 56967833) (lf 11976528377872) (lf 56967833) (lf 56967833)) (node (lf 8809175004828826) (lf 27690310686) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 108231) (lf 15349715073044) (lf 108231) (lf 108231)) (node (lf 31769153) (lf 32798992446) (lf 31769153) (lf 31769153)))) (node (node (node (lf 27015844487) (lf 213313) (lf 27015844487) (lf 27015844487)) (node (lf 14105727497) (lf 23393754136) (lf 14105727497) (lf 14105727497)) (node (lf 11427678725) (lf 54041644) (lf 11427678725) (lf 11427678725)) (node (lf 15491736383648) (lf 6202638773266444) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 23529857679) (lf 205711) (lf 23529857679) (lf 23529857679)) (node (lf 32128197295) (lf 31479836) (lf 32128197295) (lf 32128197295)) (node (lf 54367883) (lf 17481623703604) (lf 54367883) (lf 54367883)) (node (lf 120427) (lf 13490531108884) (lf 120427) (lf 120427))) (node (node (lf 11415071251) (lf 47793718) (lf 11415071251) (lf 11415071251)) (node (lf 10911423350197270) (lf 7048440515153950) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 28105874065) (lf 7895893671979072) (lf 28105874065) (lf 28105874065)) (node (lf 33353319) (lf 14319194513470) (lf 33353319) (lf 33353319))) (node (node (lf 9998687764228108) (lf 19358832656) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8740697655) (lf 11979769011240) (lf 8740697655) (lf 8740697655)) (node (lf 25473561) (lf 55408700) (lf 25473561) (lf 25473561)) (node (lf 216331) (lf 6697972254930982) (lf 216331) (lf 216331))))) (node (node (node (node (lf 83595) (lf 211229) (lf 8386823469955120) (lf 83595)) (node (lf 7824008820896910) (lf 25002275856) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 25954186935) (lf 14041353328680) (lf 25954186935) (lf 25954186935)) (node (lf 63003) (lf 11015016163336) (lf 63003) (lf 63003))) (node (node (lf 19682827) (lf 218445) (lf 19682827) (lf 19682827)) (node (lf 16105367754402) (lf 7190826466705432) (lf 16105367754402) (lf 16105367754402)) (node (lf 60658375) (lf 7190142224722990) (lf 60658375) (lf 60658375)) (node (lf 124611) (lf 31712139276) (lf 124611) (lf 124611))) (node (node (lf 6581131785) (lf 221567) (lf 6581131785) (lf 6581131785)) (node (lf 8737021485) (lf 34124359708) (lf 8737021485) (lf 8737021485)) (node (lf 29717011085) (lf 8949636793922614) (lf 29717011085) (lf 29717011085)) (node (lf 62245581) (lf 6697969839011860) (lf 62245581) (lf 62245581))) (node (node (lf 14429715) (lf 52528712) (lf 14429715) (lf 14429715)) (node (lf 50424984) (lf 12528165349406) (lf 50424984) (lf 50424984)) (node (lf 109141) (lf 15420574711884) (lf 109141) (lf 109141)) (node (lf 65922747) (lf 31183130666) (lf 65922747) (lf 65922747)))) (node (node (node (lf 51718789) (lf 197931) (lf 8319479992864828) (lf 51718789)) (node (lf 15418974878864) (lf 37810192) (lf 15418974878864) (lf 15418974878864)) (node (lf 34275684015) (lf 26862446636) (lf 34275684015) (lf 34275684015)) (node (lf 8811378329097370) (lf 31711090696) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 6047408653) (lf 217431) (lf 6047408653) (lf 6047408653)) (node (lf 6589011495) (lf 15413595389976) (lf 6589011495) (lf 6589011495)) (node (lf 5912387943877872708) (lf 27426068526) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31248999) (lf 8597924872222732) (lf 31248999) (lf 31248999))) (node (node (lf 28097979023) (lf 99868) (lf 28097979023) (lf 28097979023)) (node (lf 25816292520) (lf 17479744648220) (lf 25816292520) (lf 25816292520)) (node (lf 6020685853485732934) (lf 47771702) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288291503) (lf 62472302) (lf 34288291503) (lf 34288291503))) (node (node (lf 19253271211016) (lf 61507) (lf 19253271211016) (lf 19253271211016)) (node (lf 25416263339) (lf 12803060560926) (lf 25416263339) (lf 25416263339)) (node (lf 61017) (lf 34150087776) (lf 61017) (lf 61017)) (node (lf 33355375) (lf 31185227826) (lf 33355375) (lf 33355375)))) (node (node (node (lf 3359904263) (lf 213303) (lf 3359904263) (lf 3359904263)) (node (lf 23532490375) (lf 7892177451498520) (lf 23532490375) (lf 23532490375)) (node (lf 50690737) (lf 15418152481836) (lf 50690737) (lf 50690737)) (node (lf 65119) (lf 8175711867140104) (lf 65119) (lf 65119))) (node (node (lf 10611335695) (lf 200035) (lf 10611335695) (lf 10611335695)) (node (lf 8468057615) (lf 17475986537500) (lf 8468057615) (lf 8468057615)) (node (lf 8177095005538440) (lf 47737908) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16267907625) (lf 6697281838933006) (lf 16267907625) (lf 16267907625))) (node (node (lf 7330465535301768) (lf 26218131502) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 16654588003474) (lf 54041628) (lf 16654588003474) (lf 16654588003474)) (node (lf 13040393805) (lf 8951424037201978) (lf 13040393805) (lf 13040393805)) (node (lf 16271067733) (lf 15966582919216) (lf 16271067733) (lf 16271067733))) (node (node (lf 8141339) (lf 13213483677712) (lf 8141339) (lf 8141339)) (node (lf 8740173357) (lf 8951420279105566) (lf 8740173357) (lf 8740173357)) (node (lf 114327) (lf 114336) (lf 114327) (lf 114327)) (node (lf 206083) (lf 31736256616) (lf 206083) (lf 206083)))) (node (node (node (lf 27015844485) (lf 220481) (lf 27015844485) (lf 27015844485)) (node (lf 44387977) (lf 14176633776152) (lf 44387977) (lf 44387977)) (node (lf 5840189336935760900) (lf 17483234322476) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 54887) (lf 8595176093132812) (lf 54887) (lf 54887))) (node (node (lf 27824823947) (lf 207221) (lf 27824823947) (lf 27824823947)) (node (lf 32123999911) (lf 12805191785500) (lf 32123999911) (lf 32123999911)) (node (lf 14651005509) (lf 27680349236) (lf 14651005509) (lf 14651005509)) (node (lf 29152843) (lf 22318959636) (lf 29152843) (lf 29152843))) (node (node (lf 11422415381) (lf 26220228662) (lf 11422415381) (lf 11422415381)) (node (lf 10915272581729302) (lf 11566109970462) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 30253882057) (lf 30115151936) (lf 30253882057) (lf 30253882057)) (node (lf 66973415) (lf 16381584137284) (lf 66973415) (lf 66973415))) (node (node (lf 9998691925764108) (lf 7259957187075088) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 8740695599) (lf 22580062248) (lf 8740695599) (lf 8740695599)) (node (lf 59093717) (lf 61980268) (lf 59093717) (lf 59093717)) (node (lf 208143) (lf 6274935689863210) (lf 208143) (lf 208143)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 220433) (lf 7331291494119466) (lf 4650039322884967428)) (node (lf 10069198377858062) (lf 37775376) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8471211567) (lf 7260785042027560) (lf 8471211567) (lf 8471211567)) (node (lf 56988313) (lf 15352409923644) (lf 56988313) (lf 56988313))) (node (node (lf 27022144137) (lf 206149) (lf 27022144137) (lf 27022144137)) (node (lf 61166217) (lf 7893826718952472) (lf 61166217) (lf 61166217)) (node (lf 28642216581) (lf 66649132) (lf 28642216581) (lf 28642216581)) (node (lf 120549) (lf 13490529011724) (lf 120549) (lf 120549))) (node (node (lf 7259957204161670) (lf 215971) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32128196263) (lf 23385365532) (lf 32128196263) (lf 32128196263)) (node (lf 5984586550283113484) (lf 58769460) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62248651) (lf 25540197396) (lf 62248651) (lf 62248651))) (node (node (lf 28628560517) (lf 48788515) (lf 28628560517) (lf 28628560517)) (node (lf 50163351) (lf 15414394378270) (lf 50163351) (lf 50163351)) (node (lf 14390073069712) (lf 27701320776) (lf 14390073069712) (lf 14390073069712)) (node (lf 31779433) (lf 23665860646) (lf 31779433) (lf 31779433)))) (node (node (node (lf 68101) (lf 220445) (lf 8176267260102706) (lf 68101)) (node (lf 30241275545) (lf 25807585296) (lf 30241275545) (lf 30241275545)) (node (lf 34276212407) (lf 15415742873640) (lf 34276212407) (lf 34276212407)) (node (lf 128733) (lf 12940772145160) (lf 128733) (lf 128733))) (node (node (lf 53287563) (lf 221519) (lf 53287563) (lf 53287563)) (node (lf 6588487181) (lf 7895063669542936) (lf 6588487181) (lf 6588487181)) (node (lf 8106588688450694) (lf 6768204634420270) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 27576901) (lf 6696731814679564) (lf 27576901) (lf 27576901))) (node (node (lf 4902734445166467080) (lf 15419375140888) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 8737020457) (lf 14592978742300) (lf 8737020457) (lf 8737020457)) (node (lf 31867640461) (lf 27428165686) (lf 31867640461) (lf 31867640461)) (node (lf 17074802255) (lf 8177087867297812) (lf 17074802255) (lf 17074802255))) (node (node (lf 41759383) (lf 54101582) (lf 41759383) (lf 41759383)) (node (lf 8471737907) (lf 6767927609027614) (lf 8471737907) (lf 8471737907)) (node (lf 6128982939130169364) (lf 15420843147342) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 64346845) (lf 25279100976) (lf 64346845) (lf 64346845)))) (node (node (node (lf 18619911) (lf 216365) (lf 18619911) (lf 18619911)) (node (lf 26147) (lf 12527360030744) (lf 26147) (lf 26147)) (node (lf 8950050333482142) (lf 34124359724) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 24422989) (lf 8174474916549640) (lf 24422989) (lf 24422989))) (node (node (lf 27552717451) (lf 218459) (lf 27552717451) (lf 27552717451)) (node (lf 6589009423) (lf 21217950748) (lf 6589009423) (lf 6589009423)) (node (lf 31327621831) (lf 14591914453038) (lf 31327621831) (lf 31327621831)) (node (lf 62771943) (lf 16376747580430) (lf 62771943) (lf 62771943))) (node (node (lf 28093784717) (lf 30107549740) (lf 28093784717) (lf 28093784717)) (node (lf 91699) (lf 50364444) (lf 91699) (lf 91699)) (node (lf 32132931271) (lf 8950049647657018) (lf 32132931271) (lf 32132931271)) (node (lf 17486886575278) (lf 13079022697510) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 40185481) (lf 66684542) (lf 40185481) (lf 40185481)) (node (lf 25684694683) (lf 7472302250819614) (lf 25684694683) (lf 25684694683)) (node (lf 60951) (lf 58529804) (lf 60951) (lf 60951)) (node (lf 17557085600958) (lf 27966611516) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 9808650761) (lf 212283) (lf 9808650761) (lf 9808650761)) (node (lf 8104385361822854) (lf 7470652178059288) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 35395) (lf 15420031537196) (lf 35395) (lf 35395)) (node (lf 114335) (lf 19095624716) (lf 114335) (lf 114335))) (node (node (lf 4866635141830415366) (lf 207209) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 25682075307) (lf 22580056092) (lf 25682075307) (lf 25682075307)) (node (lf 20748875) (lf 24995984436) (lf 20748875) (lf 20748875)) (node (lf 31333388969) (lf 8386818906552334) (lf 31333388969) (lf 31333388969))) (node (node (lf 40708755) (lf 83508) (lf 40708755) (lf 40708755)) (node (lf 15717393941) (lf 58769436) (lf 15717393941) (lf 15717393941)) (node (lf 13040392777) (lf 34140126266) (lf 13040392777) (lf 13040392777)) (node (lf 64349909) (lf 13081975487548) (lf 64349909) (lf 64349909))) (node (node (lf 41760403) (lf 7470651104317456) (lf 41760403) (lf 41760403)) (node (lf 8740170285) (lf 34132786206) (lf 8740170285) (lf 8740170285)) (node (lf 111193) (lf 31985818707) (lf 111193) (lf 111193)) (node (lf 222127) (lf 6626366559638566) (lf 222127) (lf 222127))))) (node (node (node (node (lf 83589) (lf 206101) (lf 6626917657633840) (lf 83589)) (node (lf 25677872795) (lf 7190138198191120) (lf 25677872795) (lf 25677872795)) (node (lf 17062196783) (lf 7894516061208616) (lf 17062196783) (lf 17062196783)) (node (lf 63069) (lf 5216926054750216) (lf 63069) (lf 63069))) (node (node (lf 7048439726935172) (lf 213321) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 6320051723) (lf 7049676660438040) (lf 6320051723) (lf 6320051723)) (node (lf 8036082504795268) (lf 13767268132910) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 120551) (lf 23659044876) (lf 120551) (lf 120551))) (node (node (lf 74257) (lf 199555) (lf 74257) (lf 74257)) (node (lf 8386960926004390) (lf 25786607644) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 28105348749) (lf 66649140) (lf 28105348749) (lf 28105348749)) (node (lf 62772907) (lf 6696458010512404) (lf 62772907) (lf 62772907))) (node (node (lf 28493292676) (lf 26221277242) (lf 28493292676) (lf 28493292676)) (node (lf 25683644055) (lf 11978409008158) (lf 25683644055) (lf 25683644055)) (node (lf 43603) (lf 15420037840968) (lf 43603) (lf 43603)) (node (lf 130811) (lf 31182082086) (lf 130811) (lf 130811)))) (node (node (node (lf 18094597) (lf 217375) (lf 8175856285416508) (lf 18094597)) (node (lf 25946305169) (lf 13763254194192) (lf 25946305169) (lf 25946305169)) (node (lf 25684700847) (lf 17477328760872) (lf 25684700847) (lf 25684700847)) (node (lf 114331) (lf 22315813896) (lf 114331) (lf 114331))) (node (node (lf 44906123) (lf 214357) (lf 44906123) (lf 44906123)) (node (lf 14641550861) (lf 14039205845016) (lf 14641550861) (lf 14641550861)) (node (lf 9816541705) (lf 8949635720180782) (lf 9816541705) (lf 9816541705)) (node (lf 62247653) (lf 7330462833860620) (lf 62247653) (lf 62247653))) (node (node (lf 19499129481) (lf 21917397016) (lf 19499129481) (lf 19499129481)) (node (lf 10699422554935312) (lf 17479207775260) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 8318658068976780) (lf 7895892329801782) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 12885122300288046) (lf 46743602) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 41758343) (lf 58803808) (lf 41758343) (lf 41758343)) (node (lf 5658706694147429402) (lf 24469072926) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 8600134121530564) (lf 30120394836) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33618516188) (lf 31184703536) (lf 33618516188) (lf 33618516188)))) (node (node (node (lf 43848327) (lf 202035) (lf 43848327) (lf 43848327)) (node (lf 85543) (lf 39860248) (lf 85543) (lf 85543)) (node (lf 21998972991536) (lf 14180660309036) (lf 21998972991536) (lf 21998972991536)) (node (lf 59095757) (lf 8174887233413128) (lf 59095757) (lf 59095757))) (node (node (lf 14038137640068) (lf 213345) (lf 14038137640068) (lf 14038137640068)) (node (lf 14911036943) (lf 13765120637980) (lf 14911036943) (lf 14911036943)) (node (lf 29178038921) (lf 8952247060316206) (lf 29178038921) (lf 29178038921)) (node (lf 64872167) (lf 31712663566) (lf 64872167) (lf 64872167))) (node (node (lf 28097979017) (lf 42790956) (lf 28097979017) (lf 28097979017)) (node (lf 5516420680164066322) (lf 52465692) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8389164252632262) (lf 27429214266) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64349875) (lf 12942120613930) (lf 64349875) (lf 64349875))) (node (node (lf 56963733) (lf 20438855696) (lf 56963733) (lf 56963733)) (node (lf 6697975103968410) (lf 8950045889560606) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 111303) (lf 28361959444) (lf 111303) (lf 111303)) (node (lf 33354337) (lf 32798468156) (lf 33354337) (lf 33354337)))) (node (node (node (lf 4758337233296296964) (lf 205119) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 6587436553) (lf 20432574488) (lf 6587436553) (lf 6587436553)) (node (lf 104131) (lf 53516332) (lf 104131) (lf 104131)) (node (lf 30255981217) (lf 7328126371634188) (lf 30255981217) (lf 30255981217))) (node (node (lf 21378702983) (lf 197999) (lf 21378702983) (lf 21378702983)) (node (lf 23802498703) (lf 28476200988) (lf 23802498703) (lf 23802498703)) (node (lf 61709003) (lf 17480549957684) (lf 61709003) (lf 61709003)) (node (lf 16042568028328) (lf 12253580518420) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 47003283) (lf 34142485556) (lf 47003283) (lf 47003283)) (node (lf 21181183846932) (lf 66649116) (lf 21181183846932) (lf 21181183846932)) (node (lf 11827525788405776) (lf 27430787136) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 33354359) (lf 16243071440956) (lf 33354359) (lf 33354359))) (node (node (lf 49100427) (lf 12801165252624) (lf 49100427) (lf 49100427)) (node (lf 50690747) (lf 6415535471877160) (lf 50690747) (lf 50690747)) (node (lf 23374361) (lf 55402544) (lf 23374361) (lf 23374361)) (node (lf 201993) (lf 6626916315456550) (lf 201993) (lf 201993))))) (node (node (node (node (lf 83591) (lf 217369) (lf 7331292299425840) (lf 83591)) (node (lf 25677344399) (lf 8949356815739920) (lf 25677344399) (lf 25677344399)) (node (lf 17062194719) (lf 7472853348814888) (lf 17062194719) (lf 17062194719)) (node (lf 42523) (lf 6905775927597064) (lf 42523) (lf 42523))) (node (node (lf 19667467) (lf 212301) (lf 19667467) (lf 19667467)) (node (lf 25144678027) (lf 25004373016) (lf 25144678027) (lf 25144678027)) (node (lf 20746823) (lf 45639726) (lf 20746823) (lf 20746823)) (node (lf 124651) (lf 26343409676) (lf 124651) (lf 124651))) (node (node (lf 6581132809) (lf 211867) (lf 6581132809) (lf 6581132809)) (node (lf 8386960790473870) (lf 30089963548) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 29717011141) (lf 7894105623393334) (lf 29717011141) (lf 29717011141)) (node (lf 121453) (lf 7330463907602452) (lf 121453) (lf 121453))) (node (node (lf 8139287) (lf 50415168) (lf 8139287) (lf 8139287)) (node (lf 48059033) (lf 23395327006) (lf 48059033) (lf 48059033)) (node (lf 108227) (lf 27702369356) (lf 108227) (lf 108227)) (node (lf 66975475) (lf 25277528106) (lf 66975475) (lf 66975475)))) (node (node (node (lf 51712645) (lf 200999) (lf 8177093236006972) (lf 51712645)) (node (lf 13215790084240) (lf 28491950096) (lf 13215790084240) (lf 13215790084240)) (node (lf 34275686063) (lf 17478134029356) (lf 34275686063) (lf 34275686063)) (node (lf 128715) (lf 26342361096) (lf 128715) (lf 128715))) (node (node (lf 6047406603) (lf 210263) (lf 6047406603) (lf 6047406603)) (node (lf 14645746189) (lf 14588961663000) (lf 14645746189) (lf 14645746189)) (node (lf 10890807817) (lf 8950048037044270) (lf 10890807817) (lf 10890807817)) (node (lf 62245573) (lf 8175712404011020) (lf 62245573) (lf 62245573))) (node (node (lf 21647138441) (lf 30107549724) (lf 21647138441) (lf 21647138441)) (node (lf 25950510737) (lf 15418152481820) (lf 25950510737) (lf 25950510737)) (node (lf 14919441995) (lf 30112530486) (lf 14919441995) (lf 14919441995)) (node (lf 34288293551) (lf 54607952) (lf 34288293551) (lf 34288293551))) (node (node (lf 9857674860046344) (lf 17484863044704) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25685227179) (lf 7471889933956126) (lf 25685227179) (lf 25685227179)) (node (lf 8600133718083732) (lf 34146942036) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17212680288444) (lf 25279625266) (lf 17212680288444) (lf 17212680288444)))) (node (node (node (lf 52252295) (lf 219445) (lf 52252295) (lf 52252295)) (node (lf 5299825683971458054) (lf 6555171302161432) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 50691761) (lf 17479207775276) (lf 50691761) (lf 50691761)) (node (lf 113357) (lf 6697968228399112) (lf 113357) (lf 113357))) (node (node (lf 73231) (lf 220075) (lf 73231) (lf 73231)) (node (lf 8468059663) (lf 15414394371100) (lf 8468059663) (lf 8468059663)) (node (lf 31329718921) (lf 12806265531444) (lf 31329718921) (lf 31329718921)) (node (lf 60657319) (lf 6696732083115022) (lf 60657319) (lf 60657319))) (node (node (lf 7330463521249416) (lf 45696558) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 32664020627) (lf 27411912732) (lf 32664020627) (lf 32664020627)) (node (lf 8389164117101710) (lf 7895892866672698) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 125557) (lf 12942925920304) (lf 125557) (lf 125557))) (node (node (lf 56963721) (lf 19340998672) (lf 56963721) (lf 56963721)) (node (lf 8809174868251802) (lf 7895889108576286) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 126675) (lf 82003) (lf 126675) (lf 126675)) (node (lf 197891) (lf 31193092176) (lf 197891) (lf 197891)))) (node (node (node (lf 27017941639) (lf 215361) (lf 27017941639) (lf 27017941639)) (node (lf 46486183) (lf 11977621527576) (lf 46486183) (lf 46486183)) (node (lf 11428727301) (lf 17482429013036) (lf 11428727301) (lf 11428727301)) (node (lf 15491736379552) (lf 6624851241478156) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 27824824975) (lf 209263) (lf 27824824975) (lf 27824824975)) (node (lf 32124526223) (lf 34124355612) (lf 32124526223) (lf 32124526223)) (node (lf 8247326714725514) (lf 53516340) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29153899) (lf 14315164835860) (lf 29153899) (lf 29153899))) (node (node (lf 7121154581) (lf 47744566) (lf 7121154581) (lf 7121154581)) (node (lf 10915272581735462) (lf 7189178004557854) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 30253883081) (lf 28504533056) (lf 30253883081) (lf 30253883081)) (node (lf 33353271) (lf 16243339876414) (lf 33353271) (lf 33353271))) (node (node (lf 9998691925767188) (lf 17474107496464) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8740697647) (lf 8948810281147432) (lf 8740697647) (lf 8740697647)) (node (lf 31765065) (lf 58554428) (lf 31765065) (lf 31765065)) (node (lf 200975) (lf 7331290957248550) (lf 200975) (lf 200975))))) (node (node (node (node (lf 99979) (lf 212253) (lf 6697973865543730) (lf 99979)) (node (lf 7824008820894862) (lf 12801181512720) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 25954186927) (lf 27692932136) (lf 25954186927) (lf 25954186927)) (node (lf 6237280849675981850) (lf 19899885576) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 4794436536768141323) (lf 210255) (lf 4794436536768141323) (lf 4794436536768141323)) (node (lf 16103756350602) (lf 7472301445513240) (lf 16103756350602) (lf 16103756350602)) (node (lf 52792967) (lf 7893829671742510) (lf 52792967) (lf 52792967)) (node (lf 8530729332999330) (lf 31980575756) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 10876099081) (lf 15419373043728) (lf 10876099081) (lf 10876099081)) (node (lf 6589012497) (lf 12806265531420) (lf 6589012497) (lf 6589012497)) (node (lf 31864494733) (lf 7894517940256822) (lf 31864494733) (lf 31864494733)) (node (lf 31871060172) (lf 7331288541329428) (lf 31871060172) (lf 31871060172))) (node (node (lf 8138247) (lf 15420594372684) (lf 8138247) (lf 8138247)) (node (lf 47796376) (lf 13215362738206) (lf 47796376) (lf 47796376)) (node (lf 15725791765) (lf 53538892) (lf 15725791765) (lf 15725791765)) (node (lf 65918651) (lf 31720003626) (lf 65918651) (lf 65918651)))) (node (node (node (lf 13488918433925) (lf 199979) (lf 8389848737566780) (lf 13488918433925)) (node (lf 7894515137982608) (lf 34129116176) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 34275683999) (lf 28476205100) (lf 34275683999) (lf 34275683999)) (node (lf 113245) (lf 6626087655197704) (lf 113245) (lf 113245))) (node (node (lf 10342375949) (lf 221527) (lf 10342375949) (lf 10342375949)) (node (lf 8468586027) (lf 8952244107526168) (lf 8468586027) (lf 8468586027)) (node (lf 5911824443228325896) (lf 14042158635054) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27577895) (lf 42015758) (lf 27577895) (lf 27577895))) (node (node (lf 21647137417) (lf 34142485532) (lf 21647137417) (lf 21647137417)) (node (lf 23802237072) (lf 13769684058140) (lf 23802237072) (lf 23802237072)) (node (lf 6020121941324106766) (lf 34139077686) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288279215) (lf 64045172) (lf 34288279215) (lf 34288279215))) (node (node (lf 19253271209992) (lf 99960) (lf 19253271209992) (lf 19253271209992)) (node (lf 25416263323) (lf 8949633572697118) (lf 25416263323) (lf 25416263323)) (node (lf 45591) (lf 17484844953696) (lf 45591) (lf 45591)) (node (lf 33349183) (lf 31722100786) (lf 33349183) (lf 33349183)))) (node (node (node (lf 9802355207) (lf 214327) (lf 9802355207) (lf 9802355207)) (node (lf 31050257063) (lf 21246262296) (lf 31050257063) (lf 31050257063)) (node (lf 50690721) (lf 48788524) (lf 50690721) (lf 50690721)) (node (lf 48671) (lf 8316449356544008) (lf 48671) (lf 48671))) (node (node (lf 10615529999) (lf 207203) (lf 10615529999) (lf 10615529999)) (node (lf 14914706983) (lf 22562230300) (lf 14914706983) (lf 14914706983)) (node (lf 8177644761352328) (lf 24459111476) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12674634408839240) (lf 6697969033705486) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 75283) (lf 24470383668) (lf 75283) (lf 75283)) (node (lf 16655124874386) (lf 15421642156060) (lf 16655124874386) (lf 16655124874386)) (node (lf 10892384785) (lf 30113579066) (lf 10892384785) (lf 10892384785)) (node (lf 16271059509) (lf 16241460828208) (lf 16271059509) (lf 16271059509))) (node (node (lf 7616019) (lf 37763088) (lf 7616019) (lf 7616019)) (node (lf 8740173341) (lf 30106239006) (lf 8740173341) (lf 8740173341)) (node (lf 126663) (lf 22858999338) (lf 126663) (lf 126663)) (node (lf 207763) (lf 32005741676) (lf 207763) (lf 207763)))) (node (node (node (lf 27022135941) (lf 222127) (lf 27022135941) (lf 27022135941)) (node (lf 61166247) (lf 15413589075992) (lf 61166247) (lf 61166247)) (node (lf 28642218693) (lf 58769452) (lf 28642218693) (lf 28642218693)) (node (lf 58983) (lf 42014732) (lf 58983) (lf 58983))) (node (node (lf 23529856647) (lf 203659) (lf 23529856647) (lf 23529856647)) (node (lf 25681548943) (lf 13767268129820) (lf 25681548943) (lf 25681548943)) (node (lf 10891856397) (lf 17482429013044) (lf 10891856397) (lf 10891856397)) (node (lf 29152811) (lf 22855832596) (lf 29152811) (lf 29152811))) (node (node (lf 4974931403244577796) (lf 17479217511478) (lf 4974931403244577796) (lf 4974931403244577796)) (node (lf 50163379) (lf 21220055070) (lf 50163379) (lf 50163379)) (node (lf 28105347729) (lf 15418964099136) (lf 28105347729) (lf 28105347729)) (node (lf 66973367) (lf 15970877886544) (lf 66973367) (lf 66973367))) (node (node (lf 81439) (lf 7893275889392656) (lf 81439) (lf 81439)) (node (lf 8740695583) (lf 17477328726056) (lf 8740695583) (lf 8740695583)) (node (lf 56994505) (lf 64071284) (lf 56994505) (lf 56994505)) (node (lf 211217) (lf 6626779413372970) (lf 211217) (lf 211217)))))) (node (node (node (node (node (lf 69253) (lf 210195) (lf 8175716430542890) (lf 69253)) (node (lf 10069198377856014) (lf 19358836752) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8471211551) (lf 25008567336) (lf 8471211551) (lf 8471211551)) (node (lf 48733) (lf 16383604743228) (lf 48733) (lf 48733))) (node (node (lf 5921439234722948) (lf 209221) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 15966585310344) (lf 24467500056) (lf 15966585310344) (lf 15966585310344)) (node (lf 30791797381) (lf 34124394540) (lf 30791797381) (lf 30791797381)) (node (lf 124645) (lf 16239308101644) (lf 124645) (lf 124645))) (node (node (lf 7259959083474570) (lf 217465) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32123997839) (lf 17478134029340) (lf 32123997839) (lf 32123997839)) (node (lf 5984586550283110412) (lf 30096277556) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62248619) (lf 27956125716) (lf 62248619) (lf 62248619))) (node (node (lf 20440228996) (lf 48842298) (lf 20440228996) (lf 20440228996)) (node (lf 64847543) (lf 41441310) (lf 64847543) (lf 64847543)) (node (lf 15421268400272) (lf 14183087250504) (lf 15421268400272) (lf 15421268400272)) (node (lf 13237654830239832) (lf 23934297126) (lf 13237654830239832) (lf 13237654830239832)))) (node (node (node (lf 3412485) (lf 210207) (lf 8177091893829682) (lf 3412485)) (node (lf 25946308241) (lf 8950044010512400) (lf 25946308241) (lf 25946308241)) (node (lf 25954180767) (lf 8952246255009832) (lf 25954180767) (lf 25954180767)) (node (lf 113307) (lf 14315161690120) (lf 113307) (lf 113307))) (node (node (lf 40705675) (lf 203089) (lf 40705675) (lf 40705675)) (node (lf 14642600491) (lf 26883428376) (lf 14642600491) (lf 14642600491)) (node (lf 102985) (lf 7894104549651502) (lf 102985) (lf 102985)) (node (lf 30726757) (lf 6907838048785420) (lf 30726757) (lf 30726757))) (node (node (lf 9575653213215756) (lf 42807320) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 6588486161) (lf 15417615608860) (lf 6588486161) (lf 6588486161)) (node (lf 8318658068976836) (lf 14043232376886) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 14925209135) (lf 43597862) (lf 14925209135) (lf 14925209135))) (node (node (lf 40185479) (lf 15421668114516) (lf 40185479) (lf 40185479)) (node (lf 8471737899) (lf 7049402587835422) (lf 8471737899) (lf 8471737899)) (node (lf 32940337861) (lf 54063182) (lf 32940337861) (lf 32940337861)) (node (lf 64346813) (lf 25547537456) (lf 64346813) (lf 64346813)))) (node (node (node (lf 4722237929827078151) (lf 198961) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 85667) (lf 13214557419544) (lf 85667) (lf 85667)) (node (lf 98881) (lf 12806265531436) (lf 98881) (lf 98881)) (node (lf 24422941) (lf 8385581150655496) (lf 24422941) (lf 24422941))) (node (node (lf 27552717445) (lf 221531) (lf 27552717445) (lf 27552717445)) (node (lf 14911036967) (lf 21220047900) (lf 14911036967) (lf 14911036967)) (node (lf 31325523593) (lf 8951422426589230) (lf 31325523593) (lf 31325523593)) (node (lf 64869095) (lf 22854259726) (lf 64869095) (lf 64869095))) (node (node (lf 28097979021) (lf 30115938348) (lf 28097979021) (lf 28097979021)) (node (lf 7933291059) (lf 25801293852) (lf 7933291059) (lf 7933291059)) (node (lf 32132931215) (lf 26892341306) (lf 32132931215) (lf 32132931215)) (node (lf 17486885526702) (lf 16377557605414) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 21649238665) (lf 10464701460496) (lf 21649238665) (lf 21649238665)) (node (lf 33738815147) (lf 7894514719031326) (lf 33738815147) (lf 33738815147)) (node (lf 6165082517612825622) (lf 14523468636172) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17557083503806) (lf 31187849276) (lf 17557083503806) (lf 17557083503806)))) (node (node (node (lf 9808654857) (lf 215355) (lf 9808654857) (lf 9808654857)) (node (lf 8104935117636742) (lf 22588444696) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 36419) (lf 52465708) (lf 36419) (lf 36419)) (node (lf 115297) (lf 5991120222297100) (lf 115297) (lf 115297))) (node (node (lf 21378702987) (lf 209257) (lf 21378702987) (lf 21378702987)) (node (lf 23802500751) (lf 13654044) (lf 23802500751) (lf 23802500751)) (node (lf 20223499) (lf 15418957791284) (lf 20223499) (lf 20223499)) (node (lf 31332864681) (lf 42018836) (lf 31332864681) (lf 31332864681))) (node (node (lf 47000211) (lf 99892) (lf 47000211) (lf 47000211)) (node (lf 15719492117) (lf 30096277532) (lf 15719492117) (lf 15719492117)) (node (lf 10891858449) (lf 17479744679994) (lf 10891858449) (lf 10891858449)) (node (lf 64342741) (lf 13494292351036) (lf 64342741) (lf 64342741))) (node (node (lf 41760395) (lf 22586347536) (lf 41760395) (lf 41760395)) (node (lf 8740170269) (lf 17475986583582) (lf 8740170269) (lf 8740170269)) (node (lf 25473621) (lf 58543142) (lf 25473621) (lf 25473621)) (node (lf 216327) (lf 6696735304340518) (lf 216327) (lf 216327))))) (node (node (node (node (lf 99973) (lf 211225) (lf 6697286402335792) (lf 99973)) (node (lf 25677872783) (lf 7471613176998928) (lf 25677872783) (lf 25677872783)) (node (lf 17062196767) (lf 25813876776) (lf 17062196767) (lf 17062196767)) (node (lf 47643) (lf 18826139656) (lf 47643) (lf 47643))) (node (node (lf 7048439728771718) (lf 214345) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 7931188747) (lf 7190414149841944) (lf 7931188747) (lf 7931188747)) (node (lf 8036632260609156) (lf 14042147088430) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 124647) (lf 23927481356) (lf 124647) (lf 124647))) (node (node (lf 2285640201) (lf 201607) (lf 2285640201) (lf 2285640201)) (node (lf 8385998717799566) (lf 26862446620) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 31863445189) (lf 34124394548) (lf 31863445189) (lf 31863445189)) (node (lf 65918635) (lf 6204151675507732) (lf 65918635) (lf 65918635))) (node (node (lf 28494080644) (lf 17480968371258) (lf 28494080644) (lf 28494080644)) (node (lf 8668436843023510) (lf 6556271619103774) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 58963) (lf 52490312) (lf 58963) (lf 58963)) (node (lf 128755) (lf 32792700966) (lf 128755) (lf 128755)))) (node (node (node (lf 18098693) (lf 218399) (lf 8386962519522364) (lf 18098693)) (node (lf 30241272465) (lf 27418204176) (lf 30241272465) (lf 30241272465)) (node (lf 25684700831) (lf 12805191785516) (lf 25684700831) (lf 25684700831)) (node (lf 108235) (lf 22852686856) (lf 108235) (lf 108235))) (node (node (lf 53302923) (lf 217429) (lf 53302923) (lf 53302923)) (node (lf 8200149517) (lf 27688737816) (lf 8200149517) (lf 8200149517)) (node (lf 10890808841) (lf 7261198164197422) (lf 10890808841) (lf 10890808841)) (node (lf 64344805) (lf 6697968765270028) (lf 64344805) (lf 64344805))) (node (node (lf 21647138445) (lf 20432586264) (lf 21647138445) (lf 21647138445)) (node (lf 10700453750263824) (lf 13219120837660) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 8318657665534092) (lf 28501911606) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 12886153764576302) (lf 49365052) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 48053911) (lf 58820192) (lf 48053911) (lf 48053911)) (node (lf 5660817894048293930) (lf 12528182651934) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 7755433910044820) (lf 15421648453716) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33618516156) (lf 31721576496) (lf 33618516156) (lf 33618516156)))) (node (node (node (lf 39657095) (lf 211253) (lf 39657095) (lf 39657095)) (node (lf 7394316839) (lf 20432566296) (lf 7394316839) (lf 7394316839)) (node (lf 50691773) (lf 15417615608876) (lf 50691773) (lf 50691773)) (node (lf 115421) (lf 8385993467518984) (lf 115421) (lf 115421))) (node (node (lf 27418237578) (lf 215393) (lf 27418237578) (lf 27418237578)) (node (lf 8468059687) (lf 14039999593500) (lf 8468059687) (lf 8468059687)) (node (lf 31325522569) (lf 45674542) (lf 31325522569) (lf 31325522569)) (node (lf 62770887) (lf 6626088460504078) (lf 62770887) (lf 62770887))) (node (node (lf 28097987217) (lf 34134096940) (lf 28097987217) (lf 28097987217)) (node (lf 5516420955310408722) (lf 26875039772) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 7825252091006094) (lf 14043769247802) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64874163) (lf 13079559568426) (lf 64874163) (lf 64874163))) (node (node (lf 42283657) (lf 10464719286288) (lf 42283657) (lf 42283657)) (node (lf 8809175004832938) (lf 26885001246) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 126681) (lf 55388180) (lf 126681) (lf 126681)) (node (lf 33354305) (lf 31188373566) (lf 33354305) (lf 33354305)))) (node (node (node (lf 20573393543) (lf 209815) (lf 20573393543) (lf 20573393543)) (node (lf 14105727527) (lf 17475181238296) (lf 14105727527) (lf 14105727527)) (node (lf 100933) (lf 27411912748) (lf 100933) (lf 100933)) (node (lf 15491736383696) (lf 11015017211916) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 23526186631) (lf 203119) (lf 23526186631) (lf 23526186631)) (node (lf 32124526247) (lf 30089959452) (lf 32124526247) (lf 32124526247)) (node (lf 53843595) (lf 52465716) (lf 53843595) (lf 53843595)) (node (lf 31333126312) (lf 12940775290900) (lf 31333126312) (lf 31333126312))) (node (node (lf 7400970914441363) (lf 15419383005238) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 93751) (lf 34124394524) (lf 93751) (lf 93751)) (node (lf 28105874121) (lf 14044574554176) (lf 28105874121) (lf 28105874121)) (node (lf 31780407) (lf 16380510395452) (lf 31780407) (lf 31780407))) (node (node (lf 12803069781130) (lf 15412515330064) (lf 12803069781130) (lf 12803069781130)) (node (lf 50428602) (lf 6556272961281064) (lf 50428602) (lf 50428602)) (node (lf 25473609) (lf 58548272) (lf 25473609) (lf 25473609)) (node (lf 206089) (lf 6697285060158502) (lf 206089) (lf 206089))))) (node (node (node (node (lf 99975) (lf 218393) (lf 8175717235849264) (lf 99975)) (node (lf 7821947101064334) (lf 6768200607888400) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 17062190623) (lf 26887622696) (lf 17062190623) (lf 17062190623)) (node (lf 63051) (lf 6202225919532040) (lf 63051) (lf 63051))) (node (node (lf 7085579) (lf 215373) (lf 7085579) (lf 7085579)) (node (lf 31590276779) (lf 12802255254552) (lf 31590276779) (lf 31590276779)) (node (lf 5876288089845695494) (lf 23385368622) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 120515) (lf 27954028556) (lf 120515) (lf 120515))) (node (node (lf 10876100105) (lf 217471) (lf 10876100105) (lf 10876100105)) (node (lf 90673) (lf 26652) (lf 90673) (lf 90673)) (node (lf 31864494789) (lf 25012237366) (lf 31864494789) (lf 31864494789)) (node (lf 25028547102796) (lf 8174888844025876) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 6565383) (lf 50366016) (lf 6565383) (lf 6565383)) (node (lf 50680473) (lf 11978426833950) (lf 50680473) (lf 50680473)) (node (lf 124627) (lf 28507678796) (lf 124627) (lf 124627)) (node (lf 66975467) (lf 25545964586) (lf 66975467) (lf 66975467)))) (node (node (node (lf 39131781) (lf 202023) (lf 8388199470112828) (lf 39131781)) (node (lf 15414813339792) (lf 8951418400057360) (lf 15414813339792) (lf 15414813339792)) (node (lf 34275686047) (lf 24441808940) (lf 34275686047) (lf 34275686047)) (node (lf 104091) (lf 27952979976) (lf 104091) (lf 104091))) (node (node (lf 10342373899) (lf 213335) (lf 10342373899) (lf 10342373899)) (node (lf 10559441249522700) (lf 8951419473799192) (lf 10559441249522700) (lf 10559441249522700)) (node (lf 14112033289) (lf 7191379175313454) (lf 14112033289) (lf 14112033289)) (node (lf 64342725) (lf 8316449893414924) (lf 64342725) (lf 64342725))) (node (node (lf 23798817423) (lf 30115938332) (lf 23798817423) (lf 23798817423)) (node (lf 25950507665) (lf 48788508) (lf 25950507665) (lf 25950507665)) (node (lf 10892381711) (lf 15417621921846) (lf 10892381711) (lf 10892381711)) (node (lf 32139746991) (lf 60899432) (lf 32139746991) (lf 32139746991))) (node (node (lf 19253271211028) (lf 61475) (lf 19253271211028) (lf 19253271211028)) (node (lf 25685227163) (lf 7894102402167838) (lf 25685227163) (lf 25685227163)) (node (lf 48729) (lf 17483234340948) (lf 48729) (lf 48729)) (node (lf 32811104444) (lf 25548061746) (lf 32811104444) (lf 32811104444)))) (node (node (node (lf 6977933276680327) (lf 220469) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 5299825684776764422) (lf 6766277536267288) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 50691745) (lf 14043757704236) (lf 50691745) (lf 50691745)) (node (lf 49759) (lf 6909074462504968) (lf 49759) (lf 49759))) (node (node (lf 10607664651) (lf 221537) (lf 10607664651) (lf 10607664651)) (node (lf 14914706987) (lf 41434140) (lf 14914706987) (lf 14914706987)) (node (lf 8177645701663940) (lf 14043220831284) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 119401) (lf 6626775655276558) (lf 119401) (lf 119401))) (node (node (lf 7330465535302796) (lf 51207214) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 12806297306258) (lf 17482160576540) (lf 12806297306258) (lf 12806297306258)) (node (lf 107089) (lf 28502960186) (lf 107089) (lf 107089)) (node (lf 16271074901) (lf 13080364874800) (lf 16271074901) (lf 16271074901))) (node (node (lf 7610840062175368) (lf 12526286288912) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 96829) (lf 28495620126) (lf 96829) (lf 96829)) (node (lf 108183) (lf 108192) (lf 108183) (lf 108183)) (node (lf 201987) (lf 31729965136) (lf 201987) (lf 201987)))) (node (node (node (lf 20573393541) (lf 217409) (lf 20573393541) (lf 20573393541)) (node (lf 23800925833) (lf 13214557431832) (lf 23800925833) (lf 23800925833)) (node (lf 5840188786643076100) (lf 15421642156076) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 15491735330976) (lf 6906326220285964) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 27829019279) (lf 218023) (lf 27829019279) (lf 27829019279)) (node (lf 25681548967) (lf 23367539740) (lf 25681548967) (lf 25681548967)) (node (lf 105037) (lf 27411912756) (lf 105037) (lf 105037)) (node (lf 28628523) (lf 15964432289812) (lf 28628523) (lf 28628523))) (node (node (lf 11416121877) (lf 51211318) (lf 11416121877) (lf 11416121877)) (node (lf 10915272581735446) (lf 7259546749259806) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 28105872017) (lf 14594330372160) (lf 28105872017) (lf 28105872017)) (node (lf 66973427) (lf 16380778830910) (lf 66973427) (lf 66973427))) (node (node (lf 9998691925767180) (lf 6767375974161424) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8740697631) (lf 12804386482216) (lf 8740697631) (lf 8740697631)) (node (lf 23368217) (lf 58555454) (lf 23368217) (lf 23368217)) (node (lf 203023) (lf 8175715893671974) (lf 203023) (lf 203023))))) (node (node (node (node (lf 83603) (lf 215325) (lf 7331292567861298) (lf 83603)) (node (lf 7824008685366414) (lf 7190825392963600) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25954186911) (lf 28498241576) (lf 25954186911) (lf 25954186911)) (node (lf 114397) (lf 6202638236395528) (lf 114397) (lf 114397))) (node (node (lf 37558923) (lf 213327) (lf 37558923) (lf 37558923)) (node (lf 16105366963338) (lf 25809682456) (lf 16105366963338) (lf 16105366963338)) (node (lf 60661447) (lf 24473267246) (lf 60661447) (lf 60661447)) (node (lf 117349) (lf 32785885196) (lf 117349) (lf 117349))) (node (node (lf 10884489741) (lf 42803216) (lf 10884489741) (lf 10884489741)) (node (lf 8737021481) (lf 13218583964700) (lf 8737021481) (lf 8737021481)) (node (lf 31867640517) (lf 25817546806) (lf 31867640517) (lf 31867640517)) (node (lf 122479) (lf 8175713477752852) (lf 122479) (lf 122479))) (node (node (lf 14433815) (lf 53560908) (lf 14433815) (lf 14433815)) (node (lf 25817600152) (lf 41445406) (lf 25817600152) (lf 25817600152)) (node (lf 6128983214411523140) (lf 34144844876) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65923821) (lf 31988440106) (lf 65923821) (lf 65923821)))) (node (node (node (lf 3936775) (lf 203051) (lf 8600954971672636) (lf 3936775)) (node (lf 15418974875792) (lf 17474107535376) (lf 15418974875792) (lf 15418974875792)) (node (lf 34275679903) (lf 30089963564) (lf 34275679903) (lf 34275679903)) (node (lf 25475669) (lf 6204150064894984) (lf 25475669) (lf 25475669))) (node (node (lf 10346570253) (lf 210267) (lf 10346570253) (lf 10346570253)) (node (lf 6589011471) (lf 39907352) (lf 6589011471) (lf 6589011471)) (node (lf 5912387943877872648) (lf 27694505006) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31252071) (lf 11428945218574) (lf 31252071) (lf 31252071))) (node (node (lf 23794621065) (lf 42810398) (lf 23794621065) (lf 23794621065)) (node (lf 25816292496) (lf 14044563013660) (lf 25816292496) (lf 25816292496)) (node (lf 6020685853485732878) (lf 17479207809078) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17486886587598) (lf 11704633152550) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 40185493) (lf 66649123) (lf 40185493) (lf 40185493)) (node (lf 25416259227) (lf 7050089782607902) (lf 25416259227) (lf 25416259227)) (node (lf 42567) (lf 66649208) (lf 42567) (lf 42567)) (node (lf 6885977045520137278) (lf 32795846706) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 3359904261) (lf 219447) (lf 3359904261) (lf 3359904261)) (node (lf 31052357287) (lf 10878109891608) (lf 31052357287) (lf 31052357287)) (node (lf 25953657505) (lf 24995984428) (lf 25953657505) (lf 25953657505)) (node (lf 115423) (lf 8386818101245960) (lf 115423) (lf 115423))) (node (node (lf 6316367371) (lf 199017) (lf 6316367371) (lf 6316367371)) (node (lf 14910508559) (lf 13216704909340) (lf 14910508559) (lf 14910508559)) (node (lf 8177645701663880) (lf 13219120837684) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12674634408839208) (lf 7331287736023054) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 13380115) (lf 26220194868) (lf 13380115) (lf 13380115)) (node (lf 8527424342803602) (lf 55617564) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040393801) (lf 15418158792762) (lf 13040393801) (lf 13040393801)) (node (lf 15729994293) (lf 16378899782704) (lf 15729994293) (lf 15729994293))) (node (node (lf 7616011) (lf 19358824464) (lf 7616011) (lf 7616011)) (node (lf 8202775085) (lf 15414400696350) (lf 8202775085) (lf 8202775085)) (node (lf 102039) (lf 28369305660) (lf 102039) (lf 102039)) (node (lf 208131) (lf 32811051116) (lf 208131) (lf 208131)))) (node (node (node (lf 22722978441) (lf 198981) (lf 22722978441) (lf 22722978441)) (node (lf 46486153) (lf 39872536) (lf 46486153) (lf 46486153)) (node (lf 27567426181) (lf 30096277548) (lf 27567426181) (lf 27567426181)) (node (lf 52803) (lf 11703822603276) (lf 52803) (lf 52803))) (node (node (lf 27829026447) (lf 211321) (lf 27829026447) (lf 27829026447)) (node (lf 32128196267) (lf 14591904996380) (lf 32128196267) (lf 32128196267)) (node (lf 5984586550283113540) (lf 55617588) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 28087851) (lf 23661142036) (lf 28087851) (lf 28087851))) (node (node (lf 4974933052512019460) (lf 13219146793018) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 48064167) (lf 12528165345310) (lf 48064167) (lf 48064167)) (node (lf 30253882001) (lf 50393152) (lf 30253882001) (lf 30253882001)) (node (lf 64868023) (lf 16386415975528) (lf 64868023) (lf 64868023))) (node (node (lf 8463855119) (lf 23391656976) (lf 8463855119) (lf 8463855119)) (node (lf 8740691487) (lf 6556822717099048) (lf 8740691487) (lf 8740691487)) (node (lf 56994457) (lf 64077428) (lf 56994457) (lf 56994457)) (node (lf 213265) (lf 6697285597029418) (lf 213265) (lf 213265)))))) (node (node (node (node (node (lf 71301) (lf 198933) (lf 8316453919946794) (lf 71301)) (node (lf 5155429569463331854) (lf 17474107500560) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062196791) (lf 12804402738216) (lf 17062196791) (lf 17062196791)) (node (lf 47699) (lf 16797532219452) (lf 47699) (lf 47699))) (node (node (lf 7047339141565572) (lf 206151) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 87595) (lf 12527377345560) (lf 87595) (lf 87595)) (node (lf 8036632798268098) (lf 12530312833070) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 117443) (lf 16376747056140) (lf 117443) (lf 117443))) (node (node (lf 7259959083474566) (lf 219513) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 32128196239) (lf 24441808924) (lf 32128196239) (lf 32128196239)) (node (lf 28105348805) (lf 17484844941364) (lf 28105348805) (lf 28105348805)) (node (lf 65920747) (lf 31714236436) (lf 65920747) (lf 65920747))) (node (node (lf 14588969297028) (lf 51213370) (lf 14588969297028) (lf 14588969297028)) (node (lf 48058007) (lf 21237880862) (lf 48058007) (lf 48058007)) (node (lf 15421268398224) (lf 28506630216) (lf 15421268398224) (lf 15421268398224)) (node (lf 128635) (lf 25276479526) (lf 128635) (lf 128635)))) (node (node (node (lf 5509637) (lf 213279) (lf 8319478650687538) (lf 5509637)) (node (lf 30241275537) (lf 7472850127589392) (lf 30241275537) (lf 30241275537)) (node (lf 34276212399) (lf 44101672) (lf 34276212399) (lf 34276212399)) (node (lf 114379) (lf 15964429144072) (lf 114379) (lf 114379))) (node (node (lf 44899979) (lf 211285) (lf 44899979) (lf 44899979)) (node (lf 8199099917) (lf 13764327936024) (lf 8199099917) (lf 8199099917)) (node (lf 10890808901) (lf 25010140206) (lf 10890808901) (lf 10890808901)) (node (lf 28625477) (lf 6626775386841100) (lf 28625477) (lf 28625477))) (node (node (lf 9575653213215752) (lf 51195928) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8737020433) (lf 47737884) (lf 8737020433) (lf 8737020433)) (node (lf 7754883078391948) (lf 27696602166) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 17074789935) (lf 44646442) (lf 17074789935) (lf 17074789935))) (node (node (lf 48050839) (lf 55674452) (lf 48050839) (lf 48050839)) (node (lf 8202774059) (lf 7471615056047134) (lf 8202774059) (lf 8202774059)) (node (lf 32940337813) (lf 34145369166) (lf 32940337813) (lf 32940337813)) (node (lf 64338621) (lf 26352846896) (lf 64338621) (lf 64338621)))) (node (node (node (lf 37556871) (lf 203057) (lf 37556871) (lf 37556871)) (node (lf 87715) (lf 14039194286104) (lf 87715) (lf 87715)) (node (lf 17071677) (lf 13768341875756) (lf 17071677) (lf 17071677)) (node (lf 24418845) (lf 6626774849970184) (lf 24418845) (lf 24418845))) (node (node (lf 19364385924) (lf 207763) (lf 19364385924) (lf 19364385924)) (node (lf 8468585999) (lf 12528165338140) (lf 8468585999) (lf 8468585999)) (node (lf 28104297097) (lf 30110433326) (lf 28104297097) (lf 28104297097)) (node (lf 61198023) (lf 23659569166) (lf 61198023) (lf 61198023))) (node (node (lf 23798817417) (lf 83500) (lf 23798817417) (lf 23798817417)) (node (lf 7933290003) (lf 17480549957660) (lf 7933290003) (lf 7933290003)) (node (lf 32132404879) (lf 13768891338810) (lf 32132404879) (lf 32132404879)) (node (lf 124531) (lf 12117486886954) (lf 124531) (lf 124531))) (node (node (lf 42283669) (lf 7047339124469776) (lf 42283669) (lf 42283669)) (node (lf 25145726619) (lf 25811255326) (lf 25145726619) (lf 25145726619)) (node (lf 111315) (lf 14525079255052) (lf 111315) (lf 111315)) (node (lf 17556546632894) (lf 31724722236) (lf 17556546632894) (lf 17556546632894)))) (node (node (node (lf 4758336132710927364) (lf 219451) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 8104935922943110) (lf 15413589071896) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 101059) (lf 26875039788) (lf 101059) (lf 101059)) (node (lf 12391577405141072) (lf 6202226456402956) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 23526186635) (lf 200045) (lf 23526186635) (lf 23526186635)) (node (lf 32124526251) (lf 24979724316) (lf 32124526251) (lf 32124526251)) (node (lf 20747787) (lf 50364468) (lf 20747787) (lf 20747787)) (node (lf 31333140680) (lf 11703824700436) (lf 31333140680) (lf 31333140680))) (node (node (lf 40709779) (lf 42790964) (lf 40709779) (lf 40709779)) (node (lf 21173665817620) (lf 17484844941340) (lf 21173665817620) (lf 21173665817620)) (node (lf 13040392721) (lf 26893914176) (lf 13040392721) (lf 13040392721)) (node (lf 32946899156) (lf 14318926078012) (lf 32946899156) (lf 32946899156))) (node (node (lf 49102491) (lf 11564230922256) (lf 49102491) (lf 49102491)) (node (lf 8740166173) (lf 44062760) (lf 8740166173) (lf 8740166173)) (node (lf 23374409) (lf 55399466) (lf 23374409) (lf 23374409)) (node (lf 198921) (lf 6274935152992294) (lf 198921) (lf 198921))))) (node (node (node (node (lf 71303) (lf 213273) (lf 6697973597108272) (lf 71303)) (node (lf 21381328527) (lf 24465402896) (lf 21381328527) (lf 21381328527)) (node (lf 8470158879) (lf 13216719601704) (lf 8470158879) (lf 8470158879)) (node (lf 48667) (lf 6202088480577544) (lf 48667) (lf 48667))) (node (node (lf 7048439728771716) (lf 216393) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 5372023466279846922) (lf 7471889128649752) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8036632797480068) (lf 14591904999470) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 118467) (lf 25269663756) (lf 118467) (lf 118467))) (node (node (lf 6581132813) (lf 213919) (lf 6581132813) (lf 6581132813)) (node (lf 8386960926004366) (lf 27400366108) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 27567950477) (lf 7049680686969910) (lf 27567950477) (lf 27567950477)) (node (lf 61707947) (lf 6626776460582932) (lf 61707947) (lf 61707947))) (node (node (lf 77335) (lf 15419385626688) (lf 77335) (lf 77335)) (node (lf 50687657) (lf 6767377853209630) (lf 50687657) (lf 50687657)) (node (lf 42515) (lf 34143796296) (lf 42515) (lf 42515)) (node (lf 128747) (lf 23666909226) (lf 128747) (lf 128747)))) (node (node (node (lf 37032581) (lf 220447) (lf 7331843665856572) (lf 37032581)) (node (lf 30249665177) (lf 14038132103184) (lf 30249665177) (lf 30249665177)) (node (lf 34275686071) (lf 45636652) (lf 34275686071) (lf 34275686071)) (node (lf 128723) (lf 23657996296) (lf 128723) (lf 128723))) (node (node (lf 72205) (lf 218453) (lf 72205) (lf 72205)) (node (lf 14645748269) (lf 7895888303269912) (lf 14645748269) (lf 14645748269)) (node (lf 14112034313) (lf 7894516866514990) (lf 14112034313) (lf 14112034313)) (node (lf 61196997) (lf 6909074999375884) (lf 61196997) (lf 61196997))) (node (node (lf 23794622093) (lf 26212364312) (lf 23794622093) (lf 23794622093)) (node (lf 25950510761) (lf 14043757704220) (lf 25950510761) (lf 25950510761)) (node (lf 8318658068973708) (lf 14592988194870) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 12886153763527726) (lf 49889342) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 78361) (lf 30107562080) (lf 78361) (lf 78361)) (node (lf 5660817894048293914) (lf 8949358694788126) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 8600134121530516) (lf 8952252160589908) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33618507964) (lf 31990012976) (lf 33618507964) (lf 33618507964)))) (node (node (node (lf 43851399) (lf 212277) (lf 43851399) (lf 43851399)) (node (lf 13838868007) (lf 17475181230104) (lf 13838868007) (lf 13838868007)) (node (lf 25954187953) (lf 47737900) (lf 25954187953) (lf 25954187953)) (node (lf 58043085) (lf 6626912288924680) (lf 58043085) (lf 58043085))) (node (node (lf 27417449604) (lf 217441) (lf 27417449604) (lf 27417449604)) (node (lf 6319525391) (lf 14177439071260) (lf 6319525391) (lf 6319525391)) (node (lf 31329723081) (lf 34136980526) (lf 31329723081) (lf 31329723081)) (node (lf 62770855) (lf 6204150870201358) (lf 62770855) (lf 62770855))) (node (node (lf 6203464102779016) (lf 26218096686) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 25146779283) (lf 17481623703580) (lf 25146779283) (lf 25146779283)) (node (lf 8389164252632206) (lf 27697650746) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 65922739) (lf 16240655521834) (lf 65922739) (lf 65922739))) (node (node (lf 29167530633) (lf 10877012555792) (lf 29167530633) (lf 29167530633)) (node (lf 8809175004832922) (lf 27421874206) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 111255) (lf 58533908) (lf 111255) (lf 111255)) (node (lf 33342017) (lf 31725246526) (lf 33342017) (lf 33342017)))) (node (node (node (lf 22720877191) (lf 211265) (lf 22720877191) (lf 22720877191)) (node (lf 14103629321) (lf 11977603701784) (lf 14103629321) (lf 14103629321)) (node (lf 11428729413) (lf 17482160576556) (lf 11428729413) (lf 11428729413)) (node (lf 7931769028452512) (lf 19900934156) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 27821153927) (lf 204143) (lf 27821153927) (lf 27821153927)) (node (lf 25682075279) (lf 22556) (lf 25682075279) (lf 25682075279)) (node (lf 61710027) (lf 26875039796) (lf 61710027) (lf 61710027)) (node (lf 31332602024) (lf 13078214245396) (lf 31332602024) (lf 31332602024))) (node (node (lf 76309) (lf 47737891) (lf 76309) (lf 76309)) (node (lf 8470160935) (lf 6133646834028574) (lf 8470160935) (lf 8470160935)) (node (lf 30253883085) (lf 27699223616) (lf 30253883085) (lf 30253883085)) (node (lf 31254071) (lf 16792827258940) (lf 31254071) (lf 31254071))) (node (node (lf 9996488740972556) (lf 37771280) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 97855) (lf 23397948456) (lf 97855) (lf 97855)) (node (lf 31769177) (lf 55403570) (lf 31769177) (lf 31769177)) (node (lf 208137) (lf 8175028698899494) (lf 208137) (lf 208137))))) (node (node (node (node (lf 75403) (lf 220441) (lf 8316454725253168) (lf 75403)) (node (lf 7824008820896918) (lf 7190413076100112) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 5733016363414871070) (lf 27424495656) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 38427) (lf 6624438387743752) (lf 38427) (lf 38427))) (node (node (lf 11279883) (lf 216397) (lf 11279883) (lf 11279883)) (node (lf 12805221467274) (lf 8949632767390744) (lf 12805221467274) (lf 12805221467274)) (node (lf 54366919) (lf 17478134032430) (lf 54366919) (lf 54366919)) (node (lf 120483) (lf 31175266316) (lf 120483) (lf 120483))) (node (node (lf 10884489743) (lf 219519) (lf 10884489743) (lf 10884489743)) (node (lf 6589012521) (lf 31483932) (lf 6589012521) (lf 6589012521)) (node (lf 28105345677) (lf 12806281786422) (lf 28105345677) (lf 28105345677)) (node (lf 62248653) (lf 8597101312237588) (lf 62248653) (lf 62248653))) (node (node (lf 14430743) (lf 51216448) (lf 14430743) (lf 14430743)) (node (lf 50425000) (lf 8948808938970142) (lf 50425000) (lf 50425000)) (node (lf 108179) (lf 30118297676) (lf 108179) (lf 108179)) (node (lf 66975419) (lf 27961892906) (lf 66975419) (lf 66975419)))) (node (node (node (lf 51714693) (lf 208167) (lf 8599305704218684) (lf 51714693)) (node (lf 15418974878872) (lf 30102568976) (lf 15418974878872) (lf 15418974878872)) (node (lf 25683648159) (lf 24979728428) (lf 25683648159) (lf 25683648159)) (node (lf 128667) (lf 31174217736) (lf 128667) (lf 128667))) (node (node (lf 3896777221) (lf 214359) (lf 3896777221) (lf 3896777221)) (node (lf 89647) (lf 30104666136) (lf 89647) (lf 89647)) (node (lf 14114132489) (lf 26889195566) (lf 14114132489) (lf 14114132489)) (node (lf 29151847) (lf 8386818638116876) (lf 29151847) (lf 29151847))) (node (node (lf 28093784719) (lf 83484) (lf 28093784719) (lf 28093784719)) (node (lf 13217941770384) (lf 24995984412) (lf 13217941770384) (lf 13217941770384)) (node (lf 14919441935) (lf 8952248134058038) (lf 14919441935) (lf 14919441935)) (node (lf 34288291535) (lf 61948012) (lf 34288291535) (lf 34288291535))) (node (node (lf 9857674860046344) (lf 83576) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 33738816187) (lf 25005945886) (lf 33738816187) (lf 33738816187)) (node (lf 45639) (lf 58781792) (lf 45639) (lf 45639)) (node (lf 130687) (lf 27963990066) (lf 130687) (lf 130687)))) (node (node (node (lf 70153) (lf 210231) (lf 70153) (lf 70153)) (node (lf 24607806119) (lf 7469964983286808) (lf 24607806119) (lf 24607806119)) (node (lf 25954181793) (lf 14593515615276) (lf 25954181793) (lf 25954181793)) (node (lf 48719) (lf 7331286930716680) (lf 48719) (lf 48719))) (node (node (lf 6316368399) (lf 197987) (lf 6316368399) (lf 6316368399)) (node (lf 14910510607) (lf 21237873692) (lf 14910510607) (lf 14910510607)) (node (lf 7614145052117128) (lf 15417615608884) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16267921993) (lf 7330463102296078) (lf 16267921993) (lf 16267921993))) (node (node (lf 7330465535302792) (lf 23396675630) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 16655125669538) (lf 14596199980060) (lf 16655125669538) (lf 16655125669538)) (node (lf 10892384841) (lf 14593525065786) (lf 10892384841) (lf 10892384841)) (node (lf 15733664309) (lf 14317315465264) (lf 15733664309) (lf 15733664309))) (node (node (lf 79387) (lf 12801165244432) (lf 79387) (lf 79387)) (node (lf 8740173365) (lf 14589766969374) (lf 8740173365) (lf 8740173365)) (node (lf 114375) (lf 82015) (lf 114375) (lf 114375)) (node (lf 203659) (lf 32803711056) (lf 203659) (lf 203659)))) (node (node (node (lf 22720877189) (lf 219457) (lf 22720877189) (lf 22720877189)) (node (lf 31319216807) (lf 13764315342872) (lf 31319216807) (lf 31319216807)) (node (lf 5840189336398889988) (lf 55617580) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 51779) (lf 7328538688497676) (lf 51779) (lf 51779))) (node (node (lf 23529856651) (lf 199029) (lf 23529856651) (lf 23529856651)) (node (lf 23533014671) (lf 12530312829980) (lf 23533014671) (lf 23533014671)) (node (lf 14649955909) (lf 54041652) (lf 14649955909) (lf 14649955909)) (node (lf 32300651) (lf 16239310198804) (lf 32300651) (lf 32300651))) (node (node (lf 11422413333) (lf 24470417462) (lf 11422413333) (lf 11422413333)) (node (lf 10915271640894486) (lf 22590017566) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 30253883025) (lf 8951424842508352) (lf 30253883025) (lf 30253883025)) (node (lf 64874167) (lf 15969267273796) (lf 64874167) (lf 64874167))) (node (node (lf 5119330265992800268) (lf 7189588442373136) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 17062723131) (lf 44066856) (lf 17062723131) (lf 17062723131)) (node (lf 31765017) (lf 60931688) (lf 31765017) (lf 31765017)) (node (lf 206095) (lf 8386822127777830) (lf 206095) (lf 206095))))) (node (node (node (node (lf 99987) (lf 217373) (lf 8175717504284722) (lf 99987)) (node (lf 21650813585) (lf 7261194137665552) (lf 21650813585) (lf 21650813585)) (node (lf 34276212411) (lf 14591109146664) (lf 34276212411) (lf 34276212411)) (node (lf 113363) (lf 42012680) (lf 113363) (lf 113363))) (node (node (lf 40704651) (lf 215375) (lf 40704651) (lf 40704651)) (node (lf 8245948290253962) (lf 13214572118040) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 54365831) (lf 12530330135598) (lf 54365831) (lf 54365831)) (node (lf 28627557) (lf 6626088192068620) (lf 28627557) (lf 28627557))) (node (node (lf 10884489737) (lf 51191824) (lf 10884489737) (lf 10884489737)) (node (lf 6589010449) (lf 13768341875740) (lf 6589010449) (lf 6589010449)) (node (lf 29715958413) (lf 26891292726) (lf 29715958413) (lf 29715958413)) (node (lf 17074804303) (lf 8597925945964564) (lf 17074804303) (lf 17074804303))) (node (node (lf 14429703) (lf 53577292) (lf 14429703) (lf 14429703)) (node (lf 50417816) (lf 21237884958) (lf 50417816) (lf 50417816)) (node (lf 6128138514200037396) (lf 28508203086) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65923773) (lf 32793749546) (lf 65923773) (lf 65923773)))) (node (node (node (lf 10228231) (lf 207147) (lf 8390123615475772) (lf 10228231)) (node (lf 20003) (lf 10878086297624) (lf 20003) (lf 20003)) (node (lf 6768549873409182) (lf 26668) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 25475661) (lf 6626362533106696) (lf 25475661) (lf 25475661))) (node (node (lf 6047406597) (lf 212315) (lf 6047406597) (lf 6047406597)) (node (lf 14911036971) (lf 34131213336) (lf 14911036971) (lf 14911036971)) (node (lf 5912387943877871624) (lf 14179597589550) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29150791) (lf 12116139991054) (lf 29150791) (lf 29150791))) (node (node (lf 28089588361) (lf 51199006) (lf 28089588361) (lf 28089588361)) (node (lf 13217941770384) (lf 14594320924700) (lf 13217941770384) (lf 13217941770384)) (node (lf 6020685853485730830) (lf 7894518477127738) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17486886587566) (lf 12116950016038) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 21649239689) (lf 66668158) (lf 21649239689) (lf 21649239689)) (node (lf 33738290859) (lf 7190827272011806) (lf 33738290859) (lf 33738290859)) (node (lf 60999) (lf 58527752) (lf 60999) (lf 60999)) (node (lf 34290392767) (lf 25550683196) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 5509489161) (lf 220471) (lf 5509489161) (lf 5509489161)) (node (lf 6415535501558918) (lf 8947708622027800) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 50684577) (lf 17479744648236) (lf 50684577) (lf 50684577)) (node (lf 114383) (lf 8175849306094600) (lf 114383) (lf 114383))) (node (node (lf 10615537167) (lf 201065) (lf 10615537167) (lf 10615537167)) (node (lf 14914706959) (lf 15415736553500) (lf 14914706959) (lf 14914706959)) (node (lf 8177645701662856) (lf 15418152481844) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12673603213496360) (lf 8175712672446478) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 4938833749578622995) (lf 26221245492) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 8201201173) (lf 28485658652) (lf 8201201173) (lf 8201201173)) (node (lf 10892382737) (lf 8952248670928954) (lf 10892382737) (lf 10892382737)) (node (lf 13096848487663668) (lf 12943194355762) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 15481371) (lf 6766276462525456) (lf 15481371) (lf 15481371)) (node (lf 8202775069) (lf 8952244912832542) (lf 8202775069) (lf 8202775069)) (node (lf 126615) (lf 25543353918) (lf 126615) (lf 126615)) (node (lf 218023) (lf 6204154091426854) (lf 218023) (lf 218023)))) (node (node (node (lf 27017945737) (lf 200005) (lf 27017945737) (lf 27017945737)) (node (lf 61170345) (lf 20432578584) (lf 61170345) (lf 61170345)) (node (lf 30791799493) (lf 17484844941356) (lf 30791799493) (lf 30791799493)) (node (lf 6381115388755739682) (lf 12116139466764) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 6132957785691270) (lf 213369) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32123999887) (lf 15416541862940) (lf 32123999887) (lf 32123999887)) (node (lf 5984022775292528652) (lf 28485658676) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62773995) (lf 23929578516) (lf 62773995) (lf 62773995))) (node (node (lf 4974933053048890372) (lf 13426116558906) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 48064151) (lf 12803044300830) (lf 48064151) (lf 48064151)) (node (lf 30253879953) (lf 34141699136) (lf 30253879953) (lf 30253879953)) (node (lf 17487962426550) (lf 16386952846444) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 10069194215795726) (lf 12526286301200) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17062723119) (lf 24471694376) (lf 17062723119) (lf 17062723119)) (node (lf 59093705) (lf 14525088692272) (lf 59093705) (lf 59093705)) (node (lf 215313) (lf 8175029235770410) (lf 215313) (lf 215313)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fe8b5d43cd0f643c522b48a914347a91418d6c0c20dc63570ba83698d4ccba895634f3b6a0958d2c83e1f588c1830c68a8306347331886a827628f84aa28d8d0cb2a31c628f215879e1e886a28a3631b1f5a3198cfc0c20d96333331a3318ceccc6210a2aa88da3370f180412f6cbda2b48ccd8ccc83a82761e32c8a1e1417d0f6417632f3258afa337632b31b8f5d42dd20642d63270daa323466a31f48190218c6cf223d763171b0922642b86e98c4ccc2214842e31b8f858abc32e202a311412e2ae41263132f88caa0f0a2ca100630f3ca8f2634d630b2269dd98c1c06a0c2a30300b819d8bfcb2a3c98ea18bec5ae80c62f73308f2e21a8f918bcc1e62a662ef2c88b5d8bac8f62d562e72c88b55468d1a646862e337fa2098b7c3262f583698b6c2ca1aa62d70ef87b60f962d30f9a2cf40d901d892c3b20c9a24a10062cb8328369047c3268a0411b046800a04762c73c5a2c33268f5d8afce6639c8d358aec0c225d62b70baa2632c5a2618acccc23c58f8580dc68a80d62af48991918aaccc6210835a10b62a70f281ca10a62732f58b1689c50bf43d90bd8a8d1a28a7d1a643b629b2c58bd60c982ee0da901a4079226487904a45484023068b418a5ce0a14d522348992218a4c21a0f8628f14a8d358a2c85a0d6a09d8a1c4ba1c66223217a2218a0ccb61fa83c2100627f1a286d125fc97e89ed15289dd21e4455157481915589ccb420daa26f454921e407626b330883e3e16267454921e41362632d09156481903a0f9625f3618f81896d1a641650374879035895cc9a33862534129226437624f0eca0a2892c3e6891d04a4899031890c346827616732ea16588fc92625d623b2f88ccd88dc3ca10b623332788f62d6622f278a0dd85ac14217ca16988acda63688bc1889ce1639f62233cba21f3bd8f85886e1d23a5803e34d61ab1228da686a61df122872e1c48bc2369a1dd483c48e1e6920e14d621701a819d884c06a063502b4699029883cd56374620b3558e3586cc48e86c62073dd8e5141ad06a3dd91f64768e51880cd9e39f61ff0558c7187ec5c63828531068cd623d7419b066800e0684a5f3678e1629784cd87ac49287a61f71758d9213ba18587cc1fe0268bc13f0cb962e68fc187bcf163d761eb0b2a171879cd8239461e33248b5d877c0a613161cf053a1cd876c88a1cb61d731ca082287819d874c4923a586b1441d18e44161cf1728535872cd0a3498e35871c19e291ca222918c71870c35e86461bf13984c9405c14240561bb229866d86dc93601061b3050853986bcbf62f061ab02984c9848c07284851c347d91c1869c3d60f48041868cca63d7619f2118e7d866cd2639f4fa73e98005865c5ee027853634584cd864c88a1cc442710981fd47cce1a31c50933d48f42820502f85e8659247c8ce290891d23cc8c63548b3623c4a3b28e8a1a31c4fc748590913edcfc640b4f6b3ed91f13d6cf5a3118f69863c8ce247618b0298bc1861c09e131618312f84c20078d1614f506348590613ebcfae41a617f3808e0631c617b41892164225077419921a41d501738285393edcfb64055073485907185dce0a38d4a5f0078535294ca5e3108a51440d1f644061733a586b585bce1e056853985ace1614d61673248bf23376163120808216784a1857cff6856d226412420f3598f55082c20a007820d730d7c251c81b26d25c9b3a58ecd724dc9a724945a2ab9461726d4526c08ab66c15c932b28abe6c95c8b50294fe03099dd720c07e35d84a171edc7a7209c9216a9c99720c57e15d9cc171edc7a7228592720520f0568c71482c14e382853d3f0ccba3358f823198a95377cdde5e64fbf482920e3ef8fc2447902a25e8b820db615747a911d854ccba2ff8afe3374ddf5bb8db25f04ddb3778d02376614f19094e1852c636630614732e8b222fc8bc1850c4da71b613f32e8ade2748a99838ccbe838613b11f84827c06137050818d84cce163a0612f386853584acf363cc8d35849c3ca01049bf06f93f926cc9be2e589b1848c8ce2d48d6a2474e133848e0e31c611f2778c723838aa5846d21e45461173228b3e844c3e2843d156842d20640e610732083e2333a10340d921e46560ff1f2889583ec9c627f60f72788aa583ccbfe32e8ae68378c4233660e72ff8ae624ba0de83989ba277a0ef3618e7d83accbe24b89d22b68a99839ccba2b9a0e324b8aa1837c92e836ccba2b98a99835cf2e3e260d332e8af23258cd93a2ce1614f4e873a28d163a160cf0dca0cb412922640660c741691a648b60c30ef87be1d760bf3878c711e6c77a05585391e5c79a31b879582ecd6e37d8e5582dc3520f1843982cc60a13360af3568dcd82ace2e829ce3234d60a332d83b2823609f0f3842d826c7e2825c68a1ba60930cb82ee0db52bb2ed8b9a04189b54adceca4ae92b634d608f1fda085302c3aa03e872d2dacb162da8c0a2d0608b2b39471821c33a100608304f814631c5d270b286b1719dd260129c65) (ReplayFast.packedGroup 6 0x46990413ead1f63ea4fd747d8fd545cd21a45c50ff48690fd404d21a404518748691cd04dd1ea04d408b47a808944bd1ea44b508747a9085400d1ea4004fcb4818fc9460d20648050a348190a1402d21e40251274879125427d21e427510f489910d0afd2260af50c348990c1436d0da479517f43691c9442d0da442492b46389293fbd18e3fb4fdb4638fd9435d1e24354cff4858cfd3e9d2163e9517b48591d533fd1ae33f517746d8cfd45cd1b233f4c374628c3545bd18230d516b4618c35443d17a30d500b45f8c352e2d1722e24fe345d8b893f2d16e2e24fbb45a8b8924ad10e24a42bf40282bd04dcfe204d408b3f28089001cfba0014fab3ea8005129c47e12964e30ce840332d8401937cbe2333ccaa33346ff00b86b50b4ce960b486fe1ac62eb2fd8c9e8ba608f32da08d23fcca223f625f330a25d8cbccba8cb6487301a48588dccc688d62db124a2d9895ccc289548f301688f1873c48e8736187122a18585ac48e85a520b123920985cc49285c612f123a12d835ccc283560f732fa0f53a2c48e3a2490f233890d246c8ce2464ea32ca8ea11e6c48e1e642db2cb82d9132c48a13244cf12284cd14bc48e14b4ce732e8ce5338ccba3384cdf32e8cdd336ccba33644c712284c5130c48a13044bf12284bd2d9cb222d94b5b2c88b592d8cb222d849e723589e5244c8ce244491723389152a6ccbe2a64ceb32e8ce9251c8d2251453f123853d14cc48e14c453b123853914dc48e14d4a9f32f8a9d2a5ccbe2a54aa332f8aa12a9ccbe2a94f933308f913e0ccc23e04f8b3308f891adc4921ad46bb12486b91acc4921ac46ab12486a91abc4921ab5d271249d2510dccc610d442b3318429827ccc6827442f331842d10cccc610c4f873308f853e3ccc23e363bf216a3bd8bfceea8bf5017123901587dc48a87d616f123a16d834cbfe83460b7331a0b510eccc610e64db31ea271935c3c21f7a49d934c9322f064cf0ff8c2e29d64cb24b8aea26e63230cba23b2f88caa0dca32288e64c72748a55930c05e04264bf3468dd123fcb223b288fd897cef289764bb3c5a21d915c2ee91564b732f892e2f062a7331a2a592cc32e89c511f44791ea4098361454d152487901e0d85133469913189dc92683e897689d912589ee27a25c63974548b86487901e0db41d78e58f09072c1ca075804192bc14a0f664ab0d1a345925e2d20d864773258ade2926243111a289888ccba111a241725e41272598c288897ce62da47663d8bfe2fca495927ccb60c98401922cc8a0baa2d591dd7ce88898c29279c9690498b63c58cc263d94d2326a256336a48a91d8465925d4d263ba49663264a70ba98ed725d8c27258c0292998f5725d8c292a87b6927a4a633097ce64098f6326a256111845a336970a8fb86824f78aaa1fa9c96225a0d22b990ea63598e247a817606c900209264ab88898b5929cfa264064a30b78361922c44e2bf970a92298c9927d8c2926e43e641629f3c78f1a34d511b48191192cfcb160baa2d68438b3d416d05a8a78895911e446225504743d9045925c0ca924cc8a0ba83628b3a2d5923c7aa3d7648b2fa80ca0c98372832a281921c34610f80fe0ea509747d9095920d03a8c7836191fc7da3d7647b3c4880e830647788787398bcccc624b8aea8bc64733898f6191bc63e1269e7d887ccc621da21d91ac18a01064672c58b3d918c1760fa645f0c9a45b0b98c8a915ceb689c6453322a44f0baa271912c0c6094644740d90e1910cdfe8da62239068cba9109906888872d725d7ce8fb8dda63293de36c80c60e69c953ffd11a4818ffd910d8c290fcf9a640643b36c98c990dc7aa0f96433249897990bd1363fd63b7323a3b590ac45a8546263322a261909c2f289864230bc83e5907c6c61b083e5906e41263d641741490b61bc641390499013ecc0064638fb1904cfa2630640f0c983692d7cb223288b5d902c0be0dc58934f48176624608732d88268216407330a221900c3aa0d3872d8ffccb6207a0858fed0363fe515f469915d401d0f640163f78c78ffd44dd22644d63f33a98f098fbc6524f76297017818d0ddc48e8a543630dd8b760d863eb208a3c58f9cc9a8ddccba111a3758f8cc3230583e58f7e31e43963db2c58bd20bc8eb63228b418bacb228ba63d705d8ab609262332c8a2318f4cdb22f980c62498abe25e4b573298f5523fc8fe2d563cf0eb83e58f2c1e211e63572f5a3558f1c49a1bc610b8b38369408c3663238176408a10a0f863c33a98f5d8efccc60d683ce10e63bb0ef87be0b983e58edc1760f863b32748c718ebc30201063ab40c83e98e9c2f23228eb689863a33bda2b18e7cc46312879d8a2ccc68a2639b32ea3758e5e11a47f639303a80da010638f3308f163bd88463e1638b0f0a3871ba875e8e0d0b2431d21e431637f2c588de2ce637b017819542bd22642b63773008ce18dcce668da636f249916748991662e2636b3ba8ef234d63673d78f628d8cdfe8d7cd6238d4b5f)) (q (ReplayFast.packedGroup 6 0x9bed5662f89b599bde6ba8a766f39b99a119aecd5a9ae66ef55f9a7692c9b659bac32e93666e76818f9668566e30cb83699b7c8de91966db0c997599b5d15e42966d3203a34d40ad0ba40a83699b3c32e9b2c68a2038ee69b1e47a8e086e99a9d4fe85299b50c6c31a63b659b0b983690c6c31a53453d340d83e90c6d8c20c693d2577655f0c9a59a96853d32f582ea114846232293de5c283b20c9a1ee3a98c9a8c698b64f4a5a2413905240da31e0f8836605d80c2635a0d263253d3641a38e4f4431b95794d10c4c31a004831199ce15a98e655f957a6a663d659b8479051957d5de63082ea32299068e3989e0cb990289c8eb661f63673c587d620fa6728c662933c588aa22da3668ac8f5e3d88e2e358a36989bc00e04361ef0c983b22f582ea322a26e2d0914e458a15a411a2920ff58934439031623cea693753d30ba8c8a11493d25be832e5c3a2723ad96f54f4cbd60ba8c9a32284620ec83264f4a1ee62998923c5988e030a26e3a98f5e1eaa49587bc3260ec82ea322a14a89c901a4078ea685690368c6a5c20f998be1eaa1ed4f4c2ea32293d24f9a2724078f1695758973a9a271624c3260ec8bfe33698922b983e29669895957cea640da55d966c1b29446267100a2662d058936248c968348cda6238aaa2b780c2625892696666c305d816223aa6bf442800546dc14e46d53d385293d19aecd563d666b738585f214d66b395a8a7d9abcc423365c9b3589c99619e31e0d958636188f9661966ab05085359a9cf9664066a342b90199a7c096930669b2358c719a5c1be0ff49532548f099a0c82a9a0669331e8ccd9a3cea68c663673c588aa22da3663e2668b2ef84399a1c81e9a0c1ae102667f053853599ec81210166770c982ee0daa2724068c1a856a085372cdc63728d3599ccf62358a2b29108f8999bcd623b3666b3e5988545dd17644188e9999e0c696866633cb879d96fc1b296f8a79997cc2e281665b06c8241995c1b20ff65a30f0a5a1994c0be8c8664f39b8e6234d664b8bba2e63d58306991cd6624563c31eaa3c1990c8de0bc921998fc2f289e66273e08f8638e87de9898a7d98ec3b2821663744d8a7598cc3b2100662f2518bc1943cb3a9438a0998acc8683ea50e2ce5d072379d05989d1464178405988d0328569136972e5ca0ff661f8568405827c7de827661b04e818d985cf2e3e466132ed89b9983cd8e82b660b24b8a95981e0aa8a78f55980c3b20f965ff17fa13197ec9c644365f72e68bbe0ea65f3249a21997bc91a3598a5597ac43a979c1ee07d804143dc09e43d60b3249a0b18f3c7aa8f365e34128ccd977cf0e976ce263d565d71a88ea1467d14246765d32d0a11a973d19633365cb2e08a75971cab2886647391c8a05970c80a0f0a4e196fcc2e0ff65bb326a58996dd0360f865b3030836196bcf223d865ab2ed8aa5956c17695665a721d842d25fc8de321897e91963278c98ccd968c81a927659f01b8915966c32606c8366965e31e94f659304e8195963cbbe10b626f89b8b41962cbfe338658723682de2d6653b2fa8ea62d988da94e8975960cef621d8f9195fca0695ed12e40f60b306ca0b195dc86a95ccf2e3e1656f3e18f821f78e3a1028a7a95ad1424156567292806e246656304e806e063655f92383e5956cc8e40d91260f8a55730b89fd954e0aa2758a49149c5261e840f703d890226b654f2e2a15625e654b0f38439951c062043654300b830994fd05244fa0b194ecb820dc4a8f3848a8e279653724b8a9994cc9da293652f0cb837194ac92629d65270198911948e116043651f01b819d946cf4231c651785683fd944e2460ff650f44b915989ecc86237a27a919522f45a922d942cbf28d465070d48041940c95691964ff35a891593ec9d22a564f73268ce593ccc2e29d64ef19882ad93ac3520b664e73848e81937ce263d664cf3c58f8986fcc8e0baa1bd3eccfb245d64273bd8f858fbcc9a8facbfe336626f89b83658cec14206762b73248bf2336500f3e9900d8a6ce1614e624b3c58f81886c9c629c6207320a4dd87ec07224561bf237a19791991623eda355860cc96336614b0cba355850cc8a937919a847e31e8d5611701880662d6610724b89ad27ec9fa29c913644860b332ba4cd824cdfe38d5c83322a4254adc35a8ce522732da249487cc8a8ad4fbf2fa8fbd486cb16845521732aa105481cec64ad52033b9a3e947dccb68a651eb124a219479cd6e88151e332fa11d475cbd682451cf191a3ed2f6ccaa2f651cb123a18146dc48e86551b3123a1f946bc48a86f4a5f1238a5d469c4d6850518f190a149462c4de720440732d840543dc48a82c469b12186991a5c4861a544a311f84a112ac47e12a451f120851d148c48214848eb23188e923bc8c623b4b472c58b4529dccae29d4b432c58b412cecb162ce440f32d840d0ffccb60ff440b32d84093deccb23de4a7f32b8a7d29cccae29c4a7b32b8a79434d0f643450ab43d90a945ad1a645a5043) (ReplayFast.packedGroup 6 0x22d88aa0cf84620ec83fe0f88eae4ffa63a32691d65034eaf086821e70e8f061419e290cfc462114833e53f99fe58ba6a65cf940a4968c8a0ba901a40783b285690360ff83e206c822205d821e67c99ea2b79e250cfc452222916a32691d60cf96be594949a5b695ae9d38bd63b988260daa67678ca316406433f495925a4948f220cf8c8a8d5901e40da3ba68b8eae6b2433f6979b6a5eb9aae209833d494d25a3d78ea64979a5e6da92525eb525f322a271496c32e9b6525754394ba56092532099e3248cc7d20c651d78ac8f163ba8f5e99b8f6145ad16a5af82ee526516b0b982f25594b470d5a505049d4265b4871e1ca94260498b4645a91d696e8bd60ba8c8a2d091623eda4b2690a5b250851d71c7872a509812645a8bd60ba8b463228b424588fb6903914e2c599f647597c26a49a720cb8cae6de9b1a3b9a36d475e4f62bb9b4945ad4266d8515f2bba4f52d1d4262d19b61434c1e210c4b471c7872a9c994262d18125432cc969ce4b470ba8c8a3a98c9a8d4a58a8c68b9a2e7a3822d19a7a6909a2e66d83be1efa49643480c2205881a508993e98f97592d1cea66848c9a8d48b9a8e08b9e8c682ea2d19aca1ef868a43290d38c29ddd432daca1f7880a5f2842e0f1a7312d1e3522e78c9a8c6a58a0ba8c8a3ab8b461f7880e10b9a8e0eb8c6e4328f5e40ea4352d1c32e9628bd62c5833e6a38b4686f9a992d1e58a6a38ee60cb8ce62b78b466a850cb3b98cb20cb8bd62c5a31e4558fca94091d50cfcee60cf4eaf3b9832e9c483325dc833f1a2a6c50ccc2ea2f583b28b24127559949a54381269d8949a53f95660bc8c8a495925e326a3528d98b9e2f195828cc8b4252ea672453412753f950e54a868a1ef83be0bc8c8a2c59252496915e3a98eae3ae8c9a8d4a58a2e68bc6553a3825608cb23b9a47a3c4880e43490ca433916a48c916242d90423dea4661b986ea0fb8d8237c88e20cc833e0498fb1457d52a1a287be0bc8c8a1b490a64578b422f1a351509c72a1c79896509a7565d295620bc8eb68f6916242a95261ef86d21a295095d2c72a509974a8d48b9e8cc94b55d2d4261ca95629d598968f6914e856872a509871e5d2950a98e957d9dacaee33967672f48be655067633a9a75f326a3199d6e3322e7a3519d5d4269d0c72a525574b3cb883e3e18b9a8d45427509974a5ae63833c5a7415d2c71e62594263ad82ee5d296d66a4a3819d3c32e0c9958d8e0cbee59395aa3b6832e32d836e5a5a58a31da2715d2cc9a3b58cb22fba58a59396960cb836d509d74a50998961c79a926969b660cba3522e7a3328e09aa998fc84a8c4c1e210d5a939638ce22e68b9e8c4574b50997aa0ec8bee62582e6903901a856a49e1f794261c7a3522e6a2b2696a63a6d9542762582e62fb871e8f691623ed9426903a14a5d55427625871e6a4894a8f691623ed8eb60b98bee3268ce63388b9a2e7a3128cc94265d2832e9cd836e32c8cae51d8aee6d3574b8f691624118fb64538c8a3ad8b165d2941e69d9a2a2be8aee32c83be3c49a4697e9a4d509caaa252a3da45890463ed8eb62fb8b7e3b68ed63c0974a509a63e2be9a456a4d8960b9871e326a3da45890aa45390c23ada58a3388b9a2e7a3128cc9a3e9d39a929d4c68a1ef86d19d3e47a6a2658f3128c46214a58e687c8523e1574b32282e687b83628ee80c2687a3325d263839b4a38291e674b21284359d1ccae8db512b83ea62a44aa54f44689733c1897167dcbfe2bf8ce9625d89658a59e332b8926953589732699fa9c9872a1c7a74666c94fa322a3522e68c9a9628ce60cb82ea62599e2852a27240799c23c190360ef9dea0f884fe1419dd208c9c31678c2ea3228bd22c599e268599f63c18b4167dc32e3b6a74e45359e30cb8eda2aa8bd22c5a74a919914e456a1569d399e250389722bb892667d674f32c916667694062498aee67b674b67694062378afa67941d72f481d62d058970ba8c8a3c5a2b222698963d767478c68ea666c94fa913cc8a0cba44d9d0cf5e9cfc89a8ac673b2be8ce59cdcbee030a52d9ccc6aa77567230cea72142ee25a42e672f06fa6b19cad73e53fa706722a0ce97066b39ac840d943cc86237a50d9c9c72a0c46723202a34d8b2c33a8b2a4e19c7e6d61b4671b6a9868a69567172e78ce19c4c80e20997719c3e70e7d19d161539f1d9c3e70e744855a7c9670f1518542747670b3468ecd9c0c80a7b05a3364999c2144987d66bda563ad99ad52fcbde9c051ff6a989533e59ab10dbcb16254914e458a11a4598fb647f836e2578f0952cd4be3e594b154bd5223e5952d544d5063e5951147eda263e59a3142fc3268b2a49d2dacf1a3d84b4732c89263f890be1ba89571a29ac1254cb162da8b46255836e4068fb645992122544957255896a45991fa3c267070ce832e52e67032f48bee55766ff3218b41261c99e2618bc1362cd8e3628bc19becc7a2d0627f1eea27d551e6fe9be8bde2fb8be655166ff2f28bd62f39545))) (q (q (ReplayFast.packedGroup 6 0x1b3d64a0bb83263ada27252f8c7699d96ce49a92668d9433f049872a1c7833e0ec86ce52f8eae497923245a833a42982e60daa2ca4078826846a3da6d750a70ce95765578c8a0bc90a5497d16a0ce94ba548a45a6a9523320f8eae1b3833e049872a1c787d64758c7652f83b245a92325578eb672087d253352330ce83b20b9836a407903684683e68f687d263a516b5419a5666b83260b9925d3abc72a1b38eae0cf916a04994be0ec956272087d253451fb1ac802e14d516b3ad95613abc33e320872a04986ce52f83b20c982e60da901e40da11a0f9a3da52146cf0cf83b21ca871e45a86ce3208eae5439a5e0c98be2553836a9369a2e407a31e3a9a31a40da11a4668ca60f8a46688189f66924eaf1ca833e0fda7061b38c8245a83b29c98eae47e8be20da901e529903690d51fb3ab872a0cf83f69c186ce320916a0ec95662f290a65608f1648c904e47e903684695560f98b42329a3c148cc72a970a3fe54a94e6197a3493abc72a3ab957947ecbca320904e856903684691920f8a46627d8ccd429c3b23b9882698e904e414903684690b62d0a41e1ba4eaf0cf83f61caa7061b38c8245a83b22228be20da901e40d92320f946cf0499b6d0cfc1261ca871e0cf916a3ab94a21ea88b622691fa5ee9a6a6d68c8a2f587d663e9aba1a294ae3a986ce0ef935e4d8909a42990c2410a47a0fb9b76060a2b23c5a58e3e29b323bc8eea3d594b337fa0a552bcb429b5a27d47ed4a222688b222d8eae1ca833e45aa7261c78be21ea9dd255a87d652b942247e943552bd4ae0c7832e496a63e88d98a268b993e14b851277354af7748be2320954e0da977262e901e8c7903646683f2881815e15185622aa82aa7739dee0789209528c33e5f08eae049833e1ca916a52894ae1129b6e0cb8be2966a31e466a2065539ac28229b626cd925e329a68d52be7260cf872a45a94a777687d264054a31c7a726049833e1ca916a3ab9a6a6978bca52887d262854a377688be1129e1e55a94213abc33e3ab50ab2f28c8a2b3817633392164658c2e449a11a281988e2d04eaf1ca9579254c16e9b0433f1ca812652f871e0cf8eae254885220f90aa5e997665d391fb0cb954d42acc8a8f691623ed90468eea14a5d049531c7872a049833e3ab88aa22694be9c991fa20e8952322a3da42a91623ed90468eea14a68949532549a565669aa5254c2e677687be25451fb04991fa5ec8f965e951fb1c7872a049833e3ab88aa8f691623ed90aa852975142ae3da4588fb685291f93abd4a23ab883a52c4eaf3ab8eb68f682f2544916254b90aa9d454a3214883e52b94a2529969f3ada3da0bc87be1a2a71d598cdbe03491ff3f691c50cfc33e1ea871e1caa72604988b622c91fe51ac2f23ada3da506d16242a86d547ee3da45890460bc8c8a3ad925e8ee8f960c791fa8cc975d47fd41a51a8eae52f959a1f591fd566c32e553a6ca6d7554f0b98c824e3541b1ea94be8ac87d63ba86ae55882e6506a71a775541b0b98f163e2a2b22ef9dde7749dd655a954e5d3941a688a23698f87523a29dcd553c68a6aa538f842a3b90cfd38e0cf872a558433f049938e6d5871e1ca81260cf938e0b994be320954e4758ca6566563f2a28b09566da5a6ca832e2b3a325553d38e566954d56bc1428de559b519844a5ea556b320956a0d8823e08c8cce84083f155acc82407a31e40d919a0fc823a881554f4e3833e9c9872a55382e677694871f498ed4e3e7261c7938e521a7261ca82f2222831a1f49e014e3c33e1ca81269c98eb632282f2553a3da846919622291d68ac8b9a2ed8ed23ba81d64e3923278f538f36a8ca652f8ece35a956e9a494b65548aaa2b1844a2b389aa4e3554f52da58e47554878f691623eda14a0bc9dda1f4989d0cfc72a049871e0cf946a3ad82f23229a663e5a6ed51ada563e59a610cfc72a049833d503cf9655f433f52f833e0cba59a407a11a8f69b663e59b553abd55e3e595690cfd57e3e5956d049e7261ca871e04988be22d88aa114833e3ab940e51a975652d8bee0cba59a407a11a8f697a951ad3fe0cf946a542947f2fb83260b9836a407a11a8f69a5951ac33e51a83b2222947e98e904e846a3da558547f55a8bd23ad82f248ca26151ac33a0ec84622228bee96682e68b2901e2099036846a3da51a831a1f481720f7540f3ab871e1caa72604988be22d88aa0cf8452503948651f95a256395b22fba74e3ad82ee3b68cb289c836e32195968349599521ccb6553964652196562f48eb60bba74e3b5a2720db8c8658fa0d2590554f52e95ae553949556bcea63ada75e598554f2fb833a3b68cb65ae82ee99da2720db8c865a7a0d25aa54bb9c890ba9704eaf3ab9629509cf221e74eaf1ca8eae53e52533198f893abc71e04984524948eae67e540f04988aa22d93ff32691d5495c3d21ac52530cb83265cc4eaf0ba8c8a1c7872a9c9812622f88b622a833e2fb84520daa272406901e85690365ce871e1caa72604988be) (ReplayFast.packedGroup 6 0x1a287d61eaa2b22ef872a32095260cb82e6966901e40d83e698083ae10b976d75cdd721f598b5773c4de7c15d738e39b6a627868a61f5c9b201849a7a1575b0faa3fa092573f7aa86de79f49578e387d62559b69594d62e59b868a594495769c8956684502b5cf902a5d65c3b6829aba1a29a6942cc3c29c8880a42c5bbf7c89f761559d196edc32e553cbe25535b6b8e387d65af9e556d6df227dd854a7d05aa700b83153f3cef22ef8b9a3c5848a13084ca399800a008802a025a36a0ea83163288fcd69eda7a15d859a7f35a7b80685727f6416b2e6950666ba36a00a8169698e082533818d695cb9a566a2e635999ad690cbd28e95a2362e98a29c0970d67acdfe291818e0f699df5ec843566bc03a00fa3695ece63e0798e815d3ceb6075556701a8315541c016006a3694b5dd1a7c885467d050b342c90c61d550f732381820fb43f336790f50f7c3de30683f1404c9aa14189ad05ac30a01088ce2d6413704d816a5ce4fcf3b28f5505ad74e68180861ca92c605a803e00688ce4b48f964b588528ac8ca22e68cef0c28b5905ac16a68449cb29e8c12333416b5d39a063e5816a2149a1505ad74e1c7808666ca6f2328a2b23c58b9a3e2816a37fa36a0ccceca359a2e505acf163e28ca205aa3668ac83323d8a36a22d8e663859a3264988067a6495f75c8f0675943531449e990ccceca0cc41f32ee83520d581f22a6495b21481c907cc1f201046ef01ba5911a3c0c2559451b0508191121d1c636f42ff3478d2a3a041bb1338ef23678f9104dc1365d3a6f104dc95a257808632886ee684974e68184d204d816b4b292c68d999c104dcc7e0ce8eda2f78b328ab880a0f0a5c20b79052415a15a460a31e42d91920dc84861bc86ea333804e01f868e2b38ac60348fce3f48fde418901245f82fe5418ea63c28d764628dbe33b8fa606e851a05a89ca04d495f1ca94f9256c72a53e974e681808632886ee0ce9a123b692ca4b199e68d999c28ab880a97082de414a15a464895a54b99d9256cbde8c783724608ca24b192ca8d98f1632a895a3d88f5e38c8e2e3a98ec68a4a36a34d8f0a3e08e722579a3214c9bb63f2495b8c7837232a88b62269bbe58a8fca256a2051bbc71e66c448711f84861bb575f1e5879e0f585355d3c0861ca871e3248bf25d088aa11484628ad8aaa5d394fe66d962e5cf925a50283b25eca0d22b9975e67a99f223681b22d683fe0b797a55ecd40a5cf94fe6779c8a2fa83729ca901a671a15a44da686821a0b264a9a1a5eb99f15d7c3b22aaa0d22b999ea67c817632389c627f81b294591215d3d742114973a5d3871e1ca80865d084623248bf25d782de2d688da66ca2b622a97b250190528c7904e449833a66b99da2f9a35a53e589741591424148cb662559af2aaa0d22b999e658a99ee05d8c8e83e57b382197b15d7d742118845222a872a1c7975d625c1b22498fca623cc2229d575f66c975e5ce94fa0ce8bee0da901a856974e5ece5c20cea3fe0ff97b206c94055ecd9c2685992667b97af39da0d55d7d73a5d794f95e9d04e05d8c8e96d575f2098bee8b2974f0ec96295d2cbee0da57439428085566e2e6566a2ed5ccc8b633856bf1ab8e9e3a68f855adc3ce11a564b8bba2e60b2959b01c830955dcc4631287a155acca28bb556705d8aca090555f2c3952e2c2555731a843954bcbf688c552b2c88ca2548cf2231c55131619e89543cd163735507328a3822e6a2ed533c06a01b8b59072d16a07254bf3558509072c1ca52bd16a10d84320d5a125529e36a3e341db07381da01054a304e8205524e30e497cf868dc8f890cfcf2e89a40870cf872a02194f948cc44a20e88c144ac8de2498c7a44a4fe73198a493acc8da86541270f38431021c086049833e681494f214a6e5021c33e68480860cf99f91b3d19a88140870cf871e02199b10cccf165248f59021c33e1b38eb248c962a015c32e3b68c7a2c58be232a82ea85283b20cc901a407a31e207a15a4599036846919a0ff83e2919a69229a80860488056088894e27d81c623a90fe3f9523349792320cf973948cc33e31e885248c82ea852901e40d94a222d844a4758ca650190aa67954a33c59a1e2ef8852963842e8f391d5524cf5622da58d077c93e0778a99497c33e049a6f11b3c6ce0ba92330cf96291b3c33e1c7a6ea66c433f1b392324978eb631e94920bba4b21c7833e59354930cfa741521cd263b352677959dca1af9e59497c33e5ae52330cf96d145ac3c60d4842d429cca68c6502b1a297711b3c33e04986ce5b24eaf0f1a4e91b3c33e049872a524833e049a7261ca871e1b3902a5ad8eb60bb8f221f5964a569832e20e83ce89c879e31d8eae8c6502b5ad82ee52f902a429836a40690ae59296ce9b49665429c32e592502b3ad82ee42987de21497525da832e40aa34d429c2ee8ac964a5998eea0cb868a1aba2727758c7622d91d51b3c1260cf871e1b3964a52e96651b3c1261c7872a0cf86ce5ad4eaf7268f61)) (q (ReplayFast.packedGroup 6 0x9ae816a3bc8eea2ed8f8a8e388c2021920613284c2008809639da2923268ca655d86ba78c8b0a26e980f7249f6d5ecc25e0a28a99399cef213084ca3998025597c4da7d1414b104814a07f529f1238e164a785394f5d3d6573817662a565328d8199541c5ce5d79b694c4c3da31c438b0e28109009c02600aa3694afdf4a7e7855e7df529f00da36915acbca974416b05a929e1a2856a8e3989d4a7c56a61f416b0d4868605aa39e15a98b54a0c44210b520717c84c1475c7be720508705d825105ac6860d4a2b22e68f163e291d63d88dfe421848e4b488ce2d6816a4b39b6905ac3528ac88c20e38169421c6860d487968ac8f163e28f6237f8b9a475820e66b8f5e3bc8ba62efa38e33090864b4816a00a80362358c720f6844223084361ca91ae17992064c4868a4ba52073bc92064af929e7269281421d2c60d4a38e1a187964b8868a4c4456b1a183528ac8ef22ed8ba62ef8b9a3c58f8a33092ce15a91d63d8820e37f950666b965e421942e1998e363a08ae22748c722a6826a5eca4ad50bc8c29c3844a82083da87150873c58f8a0d4942e15a86864b39e2a5949402597a0028e390864b4848a7f186de4b850873c58f8a0d4942e15a86864b39e2a5949402597a70e8e392ea800868a42186de4a785da7f1565f3c58f8a0d48f6237f848e14e80364b456531d1874e7489f2a1569b6a7d2561f2b78cd950bc6864b3856a4c45417117a3514c4d30a4c392d14bcd312060817250b502b0bc90a915ad2f240a8ca215a86864b399c259a946a6aa53af9ae8dd14bcd02a1a192ce4bc99c14c5c2ea42a53134eb817a59752f31f4966940acca632886864b383528aca38e40a88c278c80861cd839a78a92f21ee87461f093a658795b605e864a75452f33298c9a2ed8b9a3c58f8a9c3848e385853a77b803639da36a2c2a6ba26e9c927e1502b3298c9a1a192ce0d48f163e2a38e6da902a78a92f24c48e7617985da2c29316500a0021b79fc5500c7527df531750087527569db64c5a051500dd42768a0064c5d40208893a94c4d2f24c4868a4c59d4250093aa05e9641500c18205c94154c5c7521449d5a57b818264c53134bc93121d4851275695ea06099194c4e00275093120608172500531357a880658352f31ee87461f0874e4e9961e05e9d4540acf163e286864b39b6a0d4a2b23bca38e19a8666130902a1a2992620185124219fca1f0849a56d50872018512800502b3299086583990e66a87c20609029421c7ba64e85127c9502b144a0027509fc609785b2768456b1a192ce0d4a38e40a99b64bb9a2e4bc87ba4b496523288c9a32983be6979a6a69282f206090aa43d942240f9e32421862a199993e144856940ac6864b383528ac8ef28e3902a1a293124c5966e1f492d23288c9a3299aae70e9a9a0bc90aa50d9e3219a866660384c2654849a7c35e332308456789c0861cd52d30d4a2b22e68f163e291d63d8820e91052cf0d4a2b22e68f163e2879e1e5a39e0f5848e38591d68d9853605a88ce1738b5a0e3a34940ac6860d492d24b3902a8e7a36540ad62e0d4a2b23bc8f163e2a38e67187c240a9b6a789940a05c9e2a75087527565e2b0d4a2b22e98b9a3c58cc20668ca669891d5789c66a19997f264a84c212688061449fc940ad9c61f088c240a9dd704d873540ad9c60ef8442115845e40a940a70ea5c205c8c824f4d3d24135d73620868a62e5a57385a1b15c5c80a201971505acb9a3c58ca208381690d4c8b60d4573f820a211083cca23b2820e8b9416b695803605a4fcf84083e9255d03697343538e3973e66c88b28e38f163e2a2b2255973e1ea835237f8f4a3d48b9a4b892ea8da8d668b99e2678f43538e38f163e2a2b22e987d62559d725cf83521cd9dd61ea8fce78a8f563a992e24ba9e3e3b2a36a399993a78c9a2978fd64e696a3da0bc941978cdd721449f1e7ca85827c05e2b8e3a2b23c58f8a2e987d62559d725cf9dd63288f4e7899f3e7ee854a7d85dd73c58cc2385a1b268c8ca23d48f4e7759e273ad9a59775dd3a7ee85627d85b6b1739ded68ce16e385879a31c43535cf9d728ac87d63c58f8a8e39a320d4872a02192e24ba9a5637f8e167aa9e9a1529ee50d4c65e77b9a2a0d4993968ce38e8ac973e6da87d63c58f8a1ca80864b892ea68a9a561d48e16793573f77581367759b6a8ac87d63bc8f163e2a38e5cf84c277b9e261b79a327c05e273c58f8a1f5973e77b9dd67ca87d668c59bf648851266f5def38585315cfddd675c9b6a8ac87d63c58f8a8e38bbe5fb99c222c973e5ce880a797573f10da63e0fc9406192973d777df4a1369f99775ddd66da868a8ac87d62e6a3526ad5dd76da87d67759ddd695cca23c5a36a3b29a563d55ddf1a29669775db6a1a29d728ac8b9a8d487d63bc8eea2ed8f163e2a38e7759dde22c87367979e521b7864a792848a0fc84c21328fce39d8e6600a809652ca20e38d8d6650c82ae26d8b01777ddd66da868a1f59809775c9562f79b6a) (ReplayFast.packedGroup 6 0x2668a4d806cf966bc5fff3e597c17fed99e6639e873e599996e1de866e15ff30508375195c082195518b11f91897f7c27a9a75fcf34585357f0c48e14e8d2a0105fbb005819d7e9c14214b5f9b1c08d921305f736e19bda1569be5611cf9e6115f3f0f0a49d7c8c0fa11b5ee73759eab3458e357a1dbe61599bf178fd5e63e695e178cca6e5185e2b0258d9e1325dcf26881115a0d6825a28f965a35d5336484c9751c09602386196a1c0961325797331971a5e5882a20597615e5ccc233197962049a85728d6d65b18f965b45bcb36784c16dfc5be3dd999d5ddc09e12f571b5dd9719656dbda6f284d66df572f65681b24fa571b3308cc65cb995620097195cbccc233187ea1fb972d720c0961315c5702584bd70ecd921315bef6f69bca1369bed659e0c63de59473308cc6651971e20699656efc07e68857773308cc61ff87fa1f99775129c07e1295aaf06b81b65e85a9b37d851d69ecd6e36f5a4b02085ba688cd8212859eb32f8cc23a159df0ec8c820f859b72b0983566bcbca9a459ab36f917f45f906d1b9cd9e86146e31b98b861b8590f05385ee14d583f029809e2a65833382a1cd5fcc5fe14d4657161865685e84a123cc04e25988f25ecc0d2551d10a3f750d321290d150bcc02116a32d4f3c9262ae8a75434c44a43452d307ea3bd1c5cbbe3e08f8636786061c584cd4b3c05e095a5914a7d29e6c08aba6c9529f2ac8ac66c152932ada6594a3cb42843a3b547ecbce94351eb02781b9412cb6e2e08cce4128401399c35a210844a10d43533b68db23c2416b09d829229340578ac8eea0d4816a3d68e660158d0e3c599aa3d8478f173853505ac16a329878d05ac16a1e3ce660158d2a3438e3505acf163308e6601588d68ac8ba631c8d0e3e2816a4a7878e4b3416b3c583523308e6601588d68ac8ba631c8f5e0068d2a00f80363438ef22ef8f8a8e3816a47e91ea1e599e947ec18e11283da47a879505acf160d48e66015a2b23d78d2a343816a3bca38e47e91ea6a651fb3999292015512b3288ca6863502b123848a1249a7a7fe9fc21609ff1399ce664a3848e0d484921e58d2e00e801600c8d1205aa2b23bc8ba62ef8f163e28cc26a6902a3d88e3650b828267a502b0058032329819d399c48e124816a0d4856a6a6928d15ac01600c818d015cf160d499ae5418f8a4b491fa230a2923268e768ac8ef25ec80864eb89aa15a8b02015a38e78c9c927e9456b2ed8b9a15a49ab3598d6a3d640570d491fa23092d28a48c9a3c58f8a39d99ae541a2b23bc97b202193ae2ed8b9a015856b26d89aa0a48b09015c35247e88c24b4a2923268f163e28e7666b950634e97b2021a38e40a856a115844a5518dde6038e665a59b0e5529a3e0159b11399cdb2570984260d983a60b81822b1912915acf160d499ae54191fa230a2923268c765ec8086399a38e1cd80860e6975e5fb983a3ad856940ac35247e88c28a48c9a3c599ae54197b20218e668e39e321cd839a5d797f24f395c660c984640a983d5d7d9b613684e271552d33c5835266b8d068ac8ef247e97b202193ae4b4990e3d78f5a359975d66dddce717575f0d48086230a2b22ed8b9a8e3975d643cf160d48d0602188c28ac8bb62e6a38e3588d6a3d8975f78c87360e689b60d4a2b23ba8f163e2a38e78a99b6603975e77ba70d62adf8a7d585427cc585b7e293ff74b855a7d552d35ec91fa0d4a38e4b49e3232993fd5eccca24b453ff0d491fa02188c205aa2b23ba8bb62e68f163e2a38e4b493fe1cd839a61697b23d6585b37f99b67dc57b33c58f8a3d18ece35a8d0626d99b62c4a39e80fa046728a04a77b98aa25998c915ad3ca570984260e982e2b382f215a51fb3c5835266b950647e97b1541cca638c8f6147ece6666b91fa3c5a2b22e6820e0d4a6ba341816a3bc8eea2ef8f8a8e3866a199990e5f38e8267792d21cd99b68e79506688985a90e80fe932585b7ff9fde80fa0421d2859a61659b71ac86ae00b853655d580f5f3a43a64057b366b97b20d48f168ac8b9a083a6ba05a8bb63e293fe66d8d6a60359b73c5a2b22e6820e0d493fe9ae816a2ed8f8a3d68d66603da4a39d8b0a26a980d5ecd7b20d4a2b23baa38e4b495761ab57b366b8f168ac8b9a0838f8a1739a4952cca9a3a051fb66b8d060d4a2b23bc8eea2ed8f163e299b652c8d623d78c4247e97b206651fb3c5835266d8d623d78d0647e957605aa38e5af9a9b7c89f661539d19697df861539d2947ecf160d4a2b23ba8f8a8e391f9692c08619d59b7341816a0d4a2b23ba8f163e2a38e3d88c4266d9a4a47ed50617391f9692d5765af9bbd66de2b23bc8bb63c58f8a78a97b319997b23a059af0d4a2b23ba8f163e2a36a37f8f623d699ab3288ecd64cdf8e74785567c9591b74c854e7cd590f22284560c658ab7ff85528134e670d4a2b23c58f8a8e398aa3418dfe3998f62328808562ae2b28da8f168ac8b9a0838f8a8e38ef262a85da02184c162acf168ac8b9a0838352)))) (q (q (q (ReplayFast.packedGroup 6 0x9cbc9260f0a72da18c93a2f0685f1f490f5831e0c6103685b44a8f55149e1a61498041a15c7c26306287215a285954c2ea2d0403b005803a0c24dcb820819d371cca62bd81028ba88f63b189b2371a552372618f2ae9add608cd6686358176058f9660868538978dce82b8f5547dceb647d64ff436906d547cb5a93fa2ed546d51e54641cf073a0820a765db3a9a5d9a13c33a1fd8409a12cc060c18075a11c866a10e2562e6a2b1a0fc3b20b990bd975cec6975683b1359bbda0de15a8a064ef040a4eda0cd6320bb96c1a0bc49212387953e4cec63e467fb1f3a7f9a0ac1de869682741190f5a08c9262ab89755a3c866835563b5a3a40658e63c70ce881e8f164170ce881e8ff849a905681f451905e0ff681b8b3a40da05ce0a1e668130c9a0ce0ff680f0238041a02c176237921997be5ee293680730483e9a00cafa85967ff33f91ed9fecc8e06083e99e1e78610167f73bda51721c8f85473d1ce94593c99fcc1720fa67ef1fe87f657b67eb02781fd2cec8de2cea5f101dc90284594ce01d65f32aba5f13e4e2be3e4657b8539395688c9c695e89fd3ebc07e3eb9a219f9db0236c982d9f8c64250167df8698c71987e61e43766eb2bea6e99f6c4ae1cf662306c89c698883e99f5cfce57067d341191459f3cdb260e67cb2f48eb69f2657f05da57e8c267cb0ec82f21f2a2619d8c7f668a4b3b9d88b399f1c8de2ce67c3271a7a19efcae66b34b3b2f48c862ce64d33bea4d19ecc1b2271a7b19eecef6217a6159edcbfe9de67b3102a56a9e867af38789e59eacab683e67a71908249143c50e1d867a32ad8a759e7cba63e0679b3408e81878cbf287867972ff892e2b989ad86dc8d286d67933c887a214a8e359e3cff609262bb2b2a2b99e2cae66b74f933bd88723e4678785782499dfccb69df67833bd8f819dfc9c606c8ab694383fe2de900a413677b2b98cd9373cd563736777663863263d6773663863a610676f3b2a2ed9d9caea8386763450915945bd14245b675f1fe87ea652675788a84c99d4cd1e34c8efe92b67433438d1e373673b3628dcd5d7cd1e2348d2a235975d344cd123488dd13d9d4863d954c702381fd4e4d4c603193917bbc8de7bb551f237951d9ccc9aa24363f789793ad093e3f6093672b3418d1637467272688dd99c7c13a07f671b3448d2e38d671712f84c2028a2299c4cbf2878a4fe30c4917263a11624566ff056853d9bbe16e31c4a0b3828539280ca023048a09689da26206880a69b5a276af8826689663f20fa63e33866eb2bb89e59b7c1b229d6427211a4259b6cbd22fb95619b5cd6a01ba18d9b4c32699566c73bd8f8d2e4cb9231c66c33588d662d966a738285319a4cf163d861af32f892e86b668f38991f9232c14e188448723284859a1c83e83548132049f3d99dcb7a29d46a31a88ecd99bd2e24ba8041996c1b2989663f2e6a571980c92e07465d30258111973ca9e2a9892e2c465b7030a539521cd0652165a706b8405966c84e015658f144876194de1160ea652f002800e07f6517473864e5f3650f27181b20ffa50795a8a75940c6b61c66457321a45593acefa24ea145936c8728e864b35c498e606c93e592bc8d22c98bc191dd69636c95c1918ccc22c88ca23c5a081916e20e3559ea9910cb9a2ef8ef6302541b506a6fd90dc3420b6641f023805e04463cf30183aa041872d0d2c34a03983a98f0c862049639f10c8436312a7158decaea94d63733c58f864978b9a083636f3bd8eea1ac63270d6886e10d4cdf2bb8cde2e58b9e2a68c6a10a6317321a6dd4f5cd22122848e34b8e7a18552f34bc93d542cc68a42c630b323a46189ec32e966497f2f3897d651cbce89e57975e599450e2c0620e240f72fd80f52c7cbee94b492b320a6010afcb1e0af48cb23289297f7c4ea7f7579715b97958b2cd8688352073679205587cc9658752830d192811c5c0a21c5478f385878d8abcbee9d96293112a63d89fc35a9694a5f17c8a5d89cc34689c4c332fc8c31505cc025055a931149a9123fcbf623f6273110a33186bcb2286b4a8f2ae892629c415331c81522a349fb27189f989ac3ce3318f223298c71899c3ce10a623327193cd873c1022c061973e5938585ec8ce235a475849cbf2324a2e57c5c8d634a88d23478aee2a681ea39f8a955d7ce7e2a951a731b8f613f3d75e3f391a67c55a5f6979f2d842c2ea73961031e18c710fbd0460fb6047322a045822cef682260b303f8c0626b4fcf5d79f5531ecc7a3f399ad829c3be487608b0d38bc1821c7be0ef83e5813c852015604b881a1028ee60470bc83b28995c0f1f29c0d810c1820f75c0f0bc8c8a89349e3911a489074c1d22788a9930ccc922d6475b219a5711d5c75a30c8755487cbd64875c033618e0e34d5bdb300a2555fcc14e38597f16f4dbda6f485426f95bf3050837620d90156e8c00a00781956bbdbe66f6855e6fc491f01b8d662475aeb6e89c0e2cd9c016b8daee6b88f966ba4c4f3138c3a268a03f) (ReplayFast.packedGroup 6 0x1e84baf2eb8b962ee8ba236285022628dd5802e00a7fa859e76f4dbb128917e36e69c30ec81b2a045c670149c65a6fe50a0e3a1e1997c1769979215a6ec09e17b84bda6de16e382a1fe14e69b32c2a2ea2c369af124848e1e969ab13e83a92cacb2a1ad69a713f8dd9a68c34610a699f3b6833a2028be606c83c2103d896103699b666864251c6893a249939a65d73a5db868a5d551cf47398c2606864a51167631faa761822ccc282269931559f1da63c32e89e82e61f2901a407916640d8c2630383e53f8cb1692290463f8698b326a399a61e406a349dee3e069837d19f8e1529f25a5fc1e6399697b0668ca682063f73c5a3f5a5dd8323d666b32498abe06ca6b1a0dcb76a0d9031908cc8a908697310fa4a9893c44633a5d531f28c828934b3713d9d51013c04e350896a2cd88eea1c8dc10e0c3a20e08bc1877e7161c3a1dda5bc7721ad696b1628e55a59c9262fb8fe23eda1b5a58c83e015695f3b6a415a56c8aa01569570ef87c2963695342da099a53e34e9a8a2799f4e7d28ee440b1fc8896894840942cc7ba42c694b8daa2494e3c2e64e364e3416a4e1a51e11654763cb10ba3ca10e51772319175a15c53620d8539550c7b6a15544f9b08b668bb8a422fda59d4f1c5ee364a1854e4d3924f180ca02f944d4e4d392550694327c896623a4ceb3008ce9a49cdda35682d23a58dd23628bf63b35f7b75d9e5e1699e4d2b5ca6e2b55e7f2e7870e0285e130a2819977fc6c679d5a0f30e8c523d547471d39ec61d187527a559d7806a9251d3c7461d39e99028e1aa13280a22f051d368699d63e89a0d441d1064748e29761c8b21a05d7f050878d4fcc22e29b93f175ed92e64a8f96648551375e9eba5449d8575edd7a16585ba79f5d7b75f858a75e4113007800e044562758c962e3e596251b0c6c277f9f961b19f6577fc6be1b29f791b0ddfe78086c2784693f007800e04259330f182d9646d93264685661549d11a4ec27aa4dc05e84d499f2678dd91a5ce921a546ef1bb92ce26b693331b8439a19c802489684b11399f5102c1be0ce84098facafe8fa635b116a39986dcbea8d640e7301a1b601080e626b678f02394a194cc1b22dba78d941c45e8e65a2344da15a0eca865412cc8e878a1260b788da68883dd337caee3374f6b06f87fa101904a9414ec303f8c0632788f654b8af6a1289ae0c0a1b6061a5310bec2ba2cd8e920be8f6a3b0692f2778aa5a4ac02200b8205a49dafa6db8f9e6de601ba49a01a6bf69273e68fa26dc692336293ada47c00a00883160d243ef0fb9161a42e90a613691b0cea6c9a45cdd23f365130eca51267749572f78c822558929a44d84ea43d842a42cf966146907113a1519b9c86a0f3a5728358bbe5fc8439551d54623a494f25380569b9666b99a9879a40d0c61d568ff053852da3ecb2e2c88315946cf5294668f75fb8db267665372fe830694d68f33a586ada3bc07a012821a034668b351918a23a90fe41951eb8f682f245890460f74153054a689232c53223285390d5c3ce3cba2f65fc87a106ec1ba47a835610e40772fd8075a3ace1a14e68af2b0a8ad07fca962a7893e07f68e700784c5a38c08216184a1609e8e26099d161599f45609c55e60968e37d69d321569f8da37de767728b3679868db88aa62d215c8362158731a35cee61bc68d33868531403c2e648942f740382f5a33d136856a5c990bc9c62ad81b629ea42e8f568cb3288f163d5686f0b183098f1ceda8f15dd7775873114fe4063bd853e3868f81337c1e6337844e3108c4a2a68bba10a66172b0a6162729192a1b68c73cb8f81a30c96a23a68bf1aa86ae0088d1a13351d70ef91d5387ce1e14d667f382a67da2ec2ea42f68b70ba9225a2cc3c21fa8405a22cef639d88723e3686f10284062dda86d2dbd136856a5bd272d05627291422db8a7d789de261cc4cdf1138cdd0d4cbe60d466fb2f2a6f9907c3d2a2263172f3a3155e5c256907434b30183495c6d71a5e566ff387a6fd0dbcbea0db528f322928d698cb22698664b328a649625cabe62561bf2f5a1bd990cbce99062772aba275a2bcad26c165ab96a8f8da2acac26d268a782a8f61a07c1b2a078a79a28e8a21e7656f3e187de06c8ac23068b762dba56e30ba6b1985cac2a25652371a893e9485daf219a615609c56274753c74f180c26095cd7735823276b68a32cb8b2a1ac689f06f94e1a26da4e06f99399ffe7fe3af618f8639acda25d13685681b293cc40a1018b8293c6893190941d9e9c1ae9e966032baa6019a6cb269a646a31a8879d294ca5a29489d22c3688f2ca8ecda22c69e90d688707a8ae2a20c9d22a7687f193989da1ecac269363b332fa3b1241c9062d6687728d8a222a5687343f91bd96fc1b296f8b8229f667b0f0a6792b6c9d22b6a609467c8664974c1b3e08f8638e87de27284063068c2e333919e29e634334da12a8d0686f3068ccda1acef62118f8da19c9c6972c1b297249cb415a15a4509192272667b06ba679)) (q (ReplayFast.packedGroup 6 0x881919a8c78b620b7a0e6691a2eaa7960e7022950a593a20646a90064659126464913605d89c6a77a7a288c8242236892268f80ae2fd89ad2d8c08a542964ea1ea206466a31e4469196449919244d9a4e3a9904a691a9de88c88da68f8bf62d8504b3a9808a542a2ea327a539256cbf2412895a6f69a39412cea6849a1e20b788da3248bf201c81a6593941e41283de40fa23e4009a4e07ea9ea68ea8920928aaa3365bdb114a351412dbda50749572afa52901ccea650789569e99a7201c9a2a412a1e20b78c92593941e3c89bda92383dd412c08a542807268aa1e20b7a126236903a88fa31e693974a0d8831e02b80c29529a3e21a88628394073849a1e201c8c922fc964ea7a9a3a1ed8f9a69da8ca3368a2a9918aaa6918ae605d904a69369eb114a509a79e5b268f416305883dd256c95a59369e32aaa2b58aec08a542892224b9a3e2faa2b988fd03e44b903a446808a542964ea779a468ba9a3e2fa80c22afa23da77cc8e05da7a99e9e7a669c589332c8c8a2c583be9228f1262467a79e99a59a76c0c292467a73ad99b1255d41e6998956696a9de5079a66854a7a668a964e022950a3208be2333919a8c7847aa76a265a77e152696a7a668a964e022950a3208be2333919a8c7883a952a9db0c7a3559e9d64e022950a0ba8be20ef8162485495769989569d89a3994eda3e030a4a294e67638138eb196dda468ba9a3d8b5cca231c4957699941e854964e022950a3208be2333919a8c7911a4659036222847a2559a2a0f3843221aa9d1255cea6593808a54283be1eda2d68c282de691a2ea327a5b668f408b255808a8f09a75854e1522b49a3d33ac45a33a495768e8df2255644b192a4499d2c346110a749879c8da0b7a559854cacea1ea0ea691482b20a84053acceb269d5bdb058964d5d6c2de8ed4eb33e59a7137cda72854808b0228df28139a3937cc33e6879a650cfc08a0cdc4466f6408b0cf9a66022a56e507408b0cf9a66300808a2aa816f3268cd9022d64e3ac9a3a9e99a2a1ed97569d8833e6998c020ec808a05b993a8609a4632381760faa62240c9a4e8568e7610181a69ab8a9d05bd64e0eca15e05da9d9022d64e3ac9a3a5d583b2022a15e058c172627408b5938eb268ea7a668a87b65d5a7620cf9a660ec8f6e4b992de5d6816e05c81760589a462bc8ade68f9a4e24981b2a25a8b240c904e41590c64508a7e9b78df230a8c121d8875e8b5851e0ae907a4208faa43680b60cda1e6022575b64e989e3ac9a3a1938216593a7a668a87b65d5a7620cf9a663008cc24b892ea3c58c9a5d6a9de696820e69887da3d89d4e17885de3e09cd22eda36a06c8e062a99a4da77c64e59387b60ec8c8aa26e4460fa575b3c5964e0ec92e24ba8f8a8dc8e766969a4e32281b25d667a759397563ac9a3a0cf9a6630083b24b892ea3cba89a5078c9a3368aaa6278172857993a467820e69c9a5a9f299b1857e5a6857a7a5a1fd0029e9575b593989ea1f81725d666230ec81762ada621a76ccda3259a45a29e0d2691689b0cf9a6695bc45a6f64eb30cf89575059a650cfd756255833ea754c1b1449e950cfe24aa2999b2966964e0ec92e24ba8e3a0cf9a722f78f168e99a5a2fe820ea76a64e693a89a95b8c1a3ac941da76cca23b18ea28b6a2ed3accaba3ac68a766c964e1efa96268a4eb32ac9a3e3b09a45256c7ca66c49575d59a72a769a5a256a8a650789565938c820ec99b2a588eb268a904e85687be40d91920fa8bda05d9a3e54b9a45a29da723e89a3aa2989570b799b269c8bb659383b2015a9621f7884e3df9a2a1ef892a25590322aaa15a10181a62a8a899a29cb9a2ef9a723e89a3a1158eea3bc92e24ba83aa03f8f163288056a51889aa2969db5d59a722ed964e0ec8fa268e80561f7884e3dfa9da413919610199ae069a89a2aa8aa1a76d64e846a3da66c65a71fea5a53acc056a588eb1894c896894811da74cf9e69d63c33e69a718bcc1e28f061533e59a753acda2a213a67a64e495b3e89a3924dc8fa4b8a2f224d950a50b9a6625697560f1831692149374ba92e28bc9a5a32288fa0eb8af60ba8bd624d9a6625697560f283ce2d19a2a03ca9c62e1a11d24dcbd60ba8c8a31292e24baa152a418bfe118975668e8326a74a1a603889363ac89ada74cc8a68aa7621eda8b5256d2e28bc895a69662f323e952e3b0a86d256c95a0bc99b1256c95a54283268bca11f84790398bccc820eb83e662787d266c495b2cc88faa7584566968bca4b892ea66ca91e8699a2a4758eb669c48fb31a8c4a2bd88fa25640f35938c820f39a2a31a83ae8bc9a4ea748cce2aa8ab2691a9c640c922203ca9d768e9a1f3e89a71256c18a29340f331aa2f269383ce68a8c6e4b892ea8a4844a64ea9ce69d9a1e2568b9a2ed88fa03c89ada71e9c60f969d30f39a2a5939192465922240da2d668ea292813993a69da9cf2058e4e3c48f79a72d03624aa9c71f0989da30ca8a3a14dd7351a8c12eec3ce3cb886a) (ReplayFast.packedGroup 6 0x9be8d522a393ce05881220d983228504123048812a40143672c5964e01c8216022950a4b992de3ea8fea0d98d7a3ec8eaa69c4d7b3208caa37b8e4244383b207043672f88caa3928d7a07083263f2416301e832a0d940f707881ca533a1160a7407350780f62aa80728ad9a668548ad22b3a87a68f9a46274892e23d8bf632789ae293a116986407303d941e69681626998ace691a87a274964e022950a01ca1ee5d582ea5d69a2a0f3a26a0c4929211e9b955d6c08a5428bd601c964e32282ea2d09162411956b0efa9c54a4cf2289a87d620ea8a1058c08a5428bd601c964e32282ea2d09162411941e87b975603d8aaa326816269c8cda68e8f9a2e6a48a69d8d4b95d9a291b5cc8a954416332680f62aa8d4903dd9b2507808a54280f668e964e0589a4605d80721f282e60f7903a42886d54a3c2e646ae4820f7416303d9a3a0588072593808a542941e8349a3e66c80c21f282e60d8909f407909e1b55153454a55103dc162593808a542941e03d975a46a9a4e8349a3e030928e114a9c25d5528f5938072022950a507a50a6969a72322a552456a156021a3d25ff51ab3258ade352c072507808a542964e8ad8ce6696845287b975503dd64e3529a2a0ef816201c808a542941e69181764089a5a03d91aa40c903e8569002090a9ea06997564a4a49e204a5a269387de64e9a76494ce76494a5a946ad64e323808a54290f38ee99b103dd64e022950a4458162507808a54280c268f964e01c8d4a68a83be6919022696a9ea5d591aa03d50230ba8bd64a34d4b3528162022950a43c97560c9975a55aa0ce408556b507808a54280c255a575b022950a2fa956b8349a3d408c162593941e022950a01ca1ee6968c922fc83b20c9a6560ff9a4e0698ade83aa52284f4d4b593941e022950a43c97560ec83266918d4a68f8bea030956a4084d4b43c97565079a46593808a542807287b9a5a0588c922fc8d4a4a4a77a693529305d9a223fd9291412cc922fca779352d0f25d591aa507808a542964e02f97fe35280f7022950a50780be5ff80ae691964e01ca1ee696816241281760eca3b640c9a226938ae688ba79624b80f60648b5273b51ab507964e691808a54283b20c981a60ff904e40d91168ed50f30588072593808a54284528cc831e43ca45269650f3a7a816301c964e022950a5079a663208be2881919640da11a9549a5a5d69a4683690f266c82e68129a2a0f3883a46a9a3e8ba952e05887aa827cec63c89d261e751ab881919a8c7a5b143ce0da0229a665079a3a11e99b2022950a593a20646a90f2466a31e46590362f88c821f282e681283de68a836a0d882320c7a09e22560db5d69a46022950a5939a66881919a8c79192856941e5d583260eca6560ff9a4e069a0ea86d9a3d5d6c08a542964e699a206465903650781765d69116677575b022950a5939a66881919640d941e5d5975a68a83be9d8a30a1ed9a395d6c08a542964e6998c822f8a206465941e05d912640d956a99783de38987aa96b964e022950a699a2064658be23208072846a5523289a5955ac08a542964e445c2e666c46cf218a5490eee2ee879a2e501cd64e022950a5078ea601c97560c983b20ee86ce0309a3e4459a66320a206464919685690360ff821a40183e269682de2fd9569445d41e022950a1b380c268f80ae0ee80725d58ea6a29964e0ec808a54281764129a5a0ba8bd6486900623690329e59a22693504b593817632383b2022950a0c9a12687888da0b7a55a8ed904e40fa23e0ff912e69381a627f89c283746cf0ee964e01c97560ec808a54283263a9941e5d69a5a1b39a463238176412a12687888da0b7a55a8ed904e445901e40fa23e0ff836644b9a4e0698bea27fa2ba68f89c2836504b59386ce6918c8e0ee80725d5808a542832688e9a651b3d41e01c97560ee975a696808a54283263a9964e8ba9a3e2faa0e60d982de878904a699911a1b360e750780725d583ba5d69a5a3a9a2ea59383b2022950a0c9901a8c7a15a466a6560ffa20669381a6699a13e2b7a1e224fa54671a575b59383b2022950a0c98c8a0ba8bd60d9901a407a31e8569036846919a99590068eda4668819a4e0579a462369a6627490ab3258ade29343bb59380725d583b2022950a0c98ea650790aa0ee9a5a0ba8bd60d9901a407a15a40d83fe08890050eed41e3a98aaa0eea2b669950ab59383b2022950a0c980c208d822a68f83fe41390364019a5a0eea2ea6999a465d6a1e1401cc8a0ba83e101cc0729e94b638fe83dd256c08a542a35659340b305d83de1ea90a901cc0720698ea6593808a542941e2569a662d881fa64e83ba88180b246691aa68e911a8c79006a24904a092817669143bb2b48ace96d40b3022950a2f88b3259392e64b7a206465919a46a911a8c790064129a4605d824a090863e02e80c202c97fe0ee8d4b0b981350eed12640d8c82997a55a8ed8d4a23b83b60eea6bd2d8c08a5429a663a9964e5079a4ea1ea9b2))) (q (q (ReplayFast.packedGroup 6 0x155854a044de5273d956a70f404779385561528046252896a2589e5273d9c3e0af84fa04442e32fea2e50afc27a0a29c49011de4e152804679440d71379189011c2be55d9e4e1559cf60119e4a0359d7612084a60b885ae7de9e72121c7026f242e31298daa23684aa1318d9e0b8889e19b827a12144ab236800a007809606584870a29e6626c89f265a42e379784860b844a7121856e17485da79782e379c82e227c84a50b8cd4e0b888e9121c05270f827a0664483793855673d80467928d4e27a848215b85d21769e5e79c82e223a80520169c3e77283927f742e337a82e243e448327a9e4e1559cf63538dea120827a70f80524418dd5120d5760af88b219b42e345e91e5035c25e1758675011de4e1558dea152848235d80460b89c3e1378486462a16214585a203542e30118d76793855673d82be55d8d4e37a827a01788b219b856e0b89d76066818e27aa93e12a839277244ab020812e231848245d88ea3a390fa4188fa612a82b60ae9e561b686b11a4e61a75d4047793855673d82be01180520169c3e772827a0638392a4f42bf79382be01489ee13e9c3d0afde4e1529e520af8d761a444a77849e650afde4e1529e5212982be1a4c4e679244a713484863539e4e155a1621a491be47190fe3f688ea27a8a7a129807a03482160669cf529ede4e27bc54a7944693134964d129dc3e13a9e49121cd4e66a42bf13482be4629e4e155854a70f9e5273d9d760b8c05e09ea6190afc4d23539e4e1558dea1528482145859e16880d670f8dbe46f90fe23a89ea7949cf675d805e09ea591035cd4e231807e59391ba46f91c64188cfe3e990fe3f684a62c6a94237588ee03580d20cb86923b789ee2f582e20928ff640091360af8a7a30784862e2564f3538dbd55dce2651f518b35d896a35399aa462556b09e92e1024c0920e18109542c01e063411301781120634a3f13f873d287c06e8488b5228f8a1e0c582c63cf8c7151fde4e79b8552796541f178a2494f3ccc267552e735d8db94b8c4fa7614db73508f0636d52df51681824ed5293793854e796519b466817205e96a548bc19a489d192794519b51781824ee404f3c1804d464dcf61519e4d445c5467a550f3740854273e50a742985621559e8d429de9e1519eb53fedcfe742854a73e4feb06c83b205c864e0928ff63fea8ce40da8053ecc44e3524fab113a2893ace3de2254eab1eca58d392cbfe2b9a6ae9824e4344e904e93c4def611985535ee27e31ba21d352c1e28c94a8f11e84720d1a54929fcc8a0ba87ea1ed9225256c0c22af824124dcb462f0440f0ce8ee6209840d239c9262af8a7d238cf9e3e69a090d9cf96674412b218a221048c7f62029a8103cc7ce18c8895038c2ea919408b022950a593911601c964e0389a6632680f268e84628faa3529428ce64329a7268f8bc66968aaa2bb9a463229a4e8c588de2718926453915a6519136855912e36c8a76a08a0fa5ff81a602b815e19a829d03cc0e26998c9a01c808a542964e8f09a768fa9a3e03c9756113a84294290ca21a9a5a6919a2a8c5a10e92240f38f09a76022950a59392e24ba80f21f787fa64e9a728dc947e66c40f359383b2022950a0389a6632680728fa9a3e2fa90bd038e9d60389a5a03c9032856812268a8eb2022950a8138056935975503cc08a542964e32080f20389a5a048cca24ba92e28d98eb1038c08a5428be25938c82038901e8c79036846919a9bea4668818ea604897566779a1e27d9a3aa729a464299a29048c0e2407a11a9be8ea601c9a1e68e844a0489a2a8c687d620e92320f38432a5d9575048d64e32080e2407903655a40e3022950a5938c8201c80e240e895a0c783265d59a1e68e844a8cc80f343c9a29038c08a542964e45580e2693a35632f964e320808a5428be291988da01c92e24ba83265d581e603c9a3e8c59a463298ae22748a9e2a681de2938a4a3668ba2062818638ca29e8cd8c7103cc072022950a0c997560798b860c78be203c842a112a9d5038d64e320808a5428be2455a466236a6fa3a98b1632a807204a9a3e038812269d836668e895a0c78b860c99756112a2928cc993a68a83be3c4922ea734367a74812304a9a3e455a6fa3a9964e320808a5428be291988da238919640d919244d80e235489366918ab2239a1422e083220caa5c629d81220d949373c5964e32092e24ba8ca63d58f5e38c8e2e1eaa36a0f9892a0ef8d4a5d548e33c5964e320808a54292e24baa2062ac9a463298f563d78e3238b87aa8da8f861f7a8b65d5a04ea7540e3022950a593807230b8c2a27089c66918ca62bd8936293815e0628186627900640ca15a43088e269d8cc23c58c722e38ba22cb89ae038a66d238c08a542964e01c8f9e68ea31a68aa5a25d590d264e8163205a95504ad64e320808a54291569be8ea68c58aba691a206329919640d812a30b83e662787ce1f09a3a8c69a2904ac08a542964e2aea206465903646491362498c822f8915691988e2) (ReplayFast.packedGroup 6 0x8e94b8b0ec849aa579d721b890ba98c4b7f0ce970d2dcd86a0ce96f52a0e47a0ef87be4339042908497f03282ea25f47530bc87511ceca7a0c682ba2a0888aa6287392a0d8c20c682ba505873529ed5de0ae9c96a568a8229e9e3e6304a7b29e831a0ae873611795d92a0c2ba725831a1cd845e1c14a7b332870529acace99446930ae831a0d787350dcd7029428a690c6ca1e8e3831a1a483721c14a6b5c48f965c1497b02fa4950dccc9a0dca5891a4d5de0c68a1e1c8a38e64082ba5f3869253698866348bee0b98db203287060dca50a63ca3da8e587511a4c31a28787228e399020ae8ed61a487051d4cc8a5d346935f38c9a5348bee0dca50a3398aaa929987e90e98ca63b80ca3ef8eb63c2437311497090c6ca1e1c894d2577831a0dc8a1e64082ba5f386923e58ed61d4987e3b583262fb82e65d28fb648498b6326a31a3a9980e3c247530c98bee61e98b263182e69178db25d298ea3ed8ca2484a3f28c646930c999022fb8a1e8e382ba5f3988663498be0b9a45e36c80ca5d298f24098fb6328a156484a31a3a98f0a2df897a2aaa2b61c1431b57799022fb8a1e1c8a38e0ae97ce1c1888a326a3ea96293de0c680bea70904a6384373287a38e6408a6a0dc95de0c983c20fd869262182e6917954e5d298f263f901a324904a8faa15a92c83fd1a4cbee0f0881a42f82e661f43736408a6a2fb83f6287a38e0dc98d261c95d220686910dcca6a287a38e64082ba5f380ca57783262fb8372406901e85690369689886917954e8ee98f263f8c8e9428bf26378462587875129aca1e1c894d1287c2ba27bdc96577499398788951dbc4629da449f0f0a8110aec2ba127871e630a3a2926469b322a8b5127c76e1ca98c290f82ba1a6876e27ba2221ca98c2264a49a5c2989e95c8ed22e9a0d638e87aa3008c9a336a35a3c898c232e84d21fd833a1278a1e83495de4f798ca63883b29ac4a1f57793de63598e2195cc8e988449f0ce98c21fd87aa39d8a8a3988a82617920e31c83ae823905285690b643786f2225849e15c918e1959da5264c69a1db82ba1ca98c2264a49927bc76e1a6989e27b990a62198be8f994ba5c449ef0ae869a1db872a1f689933008c9a8d4a2c68ac8f16336838e3ba8f8a3d88dfe3588ece38d8a2a30c48eb1f8a035221c68a8e2476f1a682ba1cc9e267758056942a2b611484625c2876e64298a253595e24f888269c182e698c83b21a4904e2fa9036633a3b62bc98d91dbc08a534a50a114970a0ce84622fc8bee1db95e64f982e60eca40e406901e8569036995a3b6639961e637476f2fb970a2098692577475363495e64f998e6030a9c11c3e14a8b3a4891a6d8f690482ba01587050afd8a23e598a50aec2ba04d872a1c782be22a88a61a6470b4a18f964a6469b1a6870764098f63e599051a6d4d28d2a04e1a698fa62e925a55395e11a6e04e022970a52e98b51a4c2e65c284a70ec90bd0cfccaea59424f030824e86d42bb90684a61cc833e0ae466f2f998950cfd8c215b87de326a3e68d688860cf987e5c295de4f787ca0ec864293844a790698c20ae87261c1870a6408f9a53484a685199061f7885e21da24a5c2a2b62a189222aa832619b8af22bf98d6638a7b24f7466f38e98b6632a72e63844a72fb87de19b987663c885e21d98ae5c083c212990bd19bd8c219b9886217887661b96f629f95c919bcbee1f78eb647d866e5c4885a62f91d6579466f21788765bf91d65614523225a2a266b4517908903240d90ae43090e21b8875615c889512acb728e144a70bb82e657544831908e4e90b43fb249a98d0d2cc8e40342bb61782ba64083fa0d298c10fec1361c7884a21388360fe989a5c194ba62c43fb3e598a65c4836b52e98bd0d2cfa263d42bb0af98c290f82b90afc08622aa5090aec88a0ae873221c99050aec72664187de219833e0ae82be57395ca52e95e10afc33a828905242d990261fa34e62d42bb5c2887a64141ff1da876e29141c707f8209070d96266381133e89999033c06e87540470a281c1000c04679385561528e2651f81127949cf679880ce0009e66070ca2e066400303380024b89c3d000c0ce01b8d3e37a869202b81a604b807a08a8001033cd3e37a821609e825e0a29c3e75d9e6604b807a000c00279c85ae29ba0ba12081c5000dc3e75d896e0af9e4a139807a04b9ba66eb9bb26ea85da3679bca13186da1c486fa1c387020299e567979f7a2f087522f1852241e907e42591c23f58fee07181c229a83fa0d28cf635c869a45980020ae901a0da80cd0d2c06e22c9bb26ea8db679d8d6a2d2873e287834a24642bf35d84de36f917e85841130449cf679a82be79844834368ff10afce267949bb26ea80ae12084fe22c82be287a9a6264a4010afcd5e01b82bd120c8b228f42bf1f68f22a1640477938556152957601182be0148d4e37a9e5273d9e6a22c84fe1209e66a5090fa41c868219c825e15b9d7604b85221d087d9120c28a1a042bf55d9e4e)) (q (ReplayFast.packedGroup 6 0x7789dea25a8fc94f8cc9a32e93e14f7e04e4f74cef32888ce006803e33b570b0d1a2915bfd6fe21492815bfe2aa5c455e78659359577cf9a4d953db10f83465d64b734dd96fe4cb95de5d392722c988d22ff8b724f6924e82297094f6ca7e3e6927e4e18ef64f64b730228f9a4e195e6493832e2dc55df4d396fe4cb93760068bf62338ca22d6803e0c28f9a4e18742577974d5d6c87a8c456ff5bf97574cb974f4dd97033e893595bfd32e5d3a7421d093324dd95de49c83be1ed8be6006803e49395864d3830e32282ea5c08b3e92496fe4cf896625a923e2be9e455d3d70e4cb57130d1a7515c3d3765c2cf9a4e1570711390c95c0cc8e2378b3d5bfc0c292556fb323a57d5bdcb262348bfa8224a772ab89c6249a5f229d85ba16585ae7ef564f300845a8d45607113a801579c742577ccc23268f168f98b7d1d3dec61d39ec1228c8a201555db2268055352c44a35255d764682b9574df4a7ca854674855cf0c9a77d572d0369fe4b732dc9271561c8ce006803e0c28c3155dc3b255ae2d290354d33c894d1553c0c270954db111a255535cbfa2d654d333183ce9a653e71f58f22233801a34c803e3438f5e0c28c323b353e36a493df3c58b7d0afc44a0af53db331835a92b53d30ec97a698c52e33178c522f0529b382990d4a5c67a12b86814a1d4765f181b26d351a71f0a7f1397cc4a4694e5b66587e66af4cf33968cf2397525b320a04948ce6f63d85213a0683dd483c77a31c52030a181993eec8aa01c884a2148fba483998d3eec84a66644d71efa0c20bca3e101ce5ba01c884a65b4073212885266792022c58fba13588422128cb201c93fa3b9999a5058c9a5388ce60cb921265c8adea599979484c9725805203942884a6604fbb20e884a6534beb060817a4e849730ef8bea23781760ba9219135c84a214999e480884a663844a43299f69428cde32c84d6210884a6f68c9a2f18ce62aa808a666997a660996e65c832e3b98b1624988de3ee9166846911225ca7c5135c4d621294e1480c4d621294e2480883a212885248492320cb9956553992d48cd94e9b39925484c84a580520f3e5999d480c84202244d720e884a21484d665599523e5941665244d7210884a21484d6650993e5058f9664d44d7212920e64a885221284d64809605483c84a48392125059921484d20e21288523e5992d483c4d621288525a7960a135969e2128f9650595fd135c842212885248392124a984d5484d9423e5993d135c852212883a48384d66558f9665444d748c872a2128842214883a112920e4848b223318bfa9c583469d4889a229a2a6328925a64b97e61a287be13583aa8bba392a3c9931135c3928b69c9e80584d67f5525b483884a7a15233214884a483960a3e59605484d98a3e59985483c84a505998d480d69e2a099a1470dc621359f0d028c44a33181e28bc90d28a4866645f8c620f28b9e2ef80a23458d9e14e861d45fc44a078a2f2434866618486220f2a2990afc3ce3c8a33220e87d610c879e1e882be48c517721aa841454e31e3f5513f384a369447c8668dc51073c5a85142ec6d60388d529ff50970cba09541fc2ee3ad836d41ec5e619e50734488a05412c06a8c0830d3fcc2e68eda2ce3f54fcb0ba8c8a2f9911e90c8f06454440f06c840d309d8963f28c269954fef0bba40d2decc8e0ec8cb22718ab6943a656a078b7a4138f724024fd72faa33d3efc1b22af89260c9a59686d4f0b325a5053c0cdfe9e6a0913a3ceda3a3a84d3b7cc8e05d83b24f4a08d3a3c33a625424f06d824d37ae18aa364dd70ec921d00ec01600ea71136dc3b224aa2461004d732688b1133fe0be1e94cf70cb9201307cf1a868a1c92f4cc820eca5e28ff4b8b953913d2dce11e9224a7b0148dd5287dfd276a859e7fd473b237a2751c2c6066f247079288c310c6c3b22f5a8b90b4c32e90242bf0b4a9750aec73a1c18a1e0af831a0ae97ce6408f02966a962617870a62798b60f0a4151c2ca1e81397090afc2be57746931309bca3bca2490dce25a970436b130977612f8d1e00294ad0afcb720ae873a7258a7a0c697ce63b8b22328837222688b21f580561cd82be2fe870a0da8cc60d1916a2e2a5369d486aa07286924f698fe617863e2089f490dac36a61e98fe62ca6ca0ce97052e2cbfa33183469d2a5369d4a5e51c2c70a4a546935f3a716618849a1a48f962089d727f6469362f98861a288067f643731ce86921c1436b0da9882642970ea4698b90dacf960dc836a62146930ae9c961a494d22fe8ca22c88a7a0c697ce3308f16015a9623d7884e2298ec69c586ae8fd8fce0e4926661f4b7f00d803e0f6a6992dcc2ba1ce9c960c697ce2df8bd22dc986a0af87522e18b892dccb7e2f482ba1ce9c960c697ce3b68c1e1d4a04e2dc8b892dfc2ba1ce9c960c697ce1c198fa2f298a28138b7e2e242bf0af9899307ceda1d4a6692e2c056813a9621f7884e6178b8a5bd970e5be8eda1d44b8b0ec8b8a628986a62287be) (ReplayFast.packedGroup 5 0x16285727a84d2b56d849a5834d0f7a09ea61629ed92dccd0a92f44ab8d18bbe8bd44a71ef868a20283c20ce900e1298c1612a440706f87fa101489320d866623046f332686eb339816e3008465084d7a64dd82121baa96222493591bac2120c3d5e64dd42135e982125c38c9a4cb94164f9421308497a634a8d1ea11a2563a082ff2e6a249084d7a62dca4064ba92721ba830e1fd93763b6833a5e98b725c095220eba08e41490b61bc849685690de006803631d889618a82121de876a83582ba0bf95d2184825a06342131ba93760c397a62dc970254883ae823a15a43787f631d88963b6833a41490b61bc8c9a3c88d2a3438f62084875a2e682ba38d816e1938afa48f42130c383f64d18d2a00d8d1e00a82124aa8e8206f858a7714c771f382b92dcd70e1bac6ea4cb48933e8932d1bad3761ba8f965e9a9624e146eb5e987d63c8830e4d68c9a50584623d79586493927248f8ea687b934d0c3cb724c392424bf9316491927e4dd801a34c803e343926a498934a0c382ea1ba931e31da28a216a3be11e826a4b08ece3ad9e422249e2d31dd26a49192624d282ea2358b2689a93362fb92da9b8901e40d928a1f3a0411bad37649092fe4c5924649f801a00f92620c3926a4d282ea4c692da0cb83ce3c8883a1f5879e1a1a04e4d98ed65348c762358b2689a93362fb93469b8a44e406901e3a990ae44986ea20892a243492362ad92754c6d2624d288d62c9a26a4cd926a0068d3200d8d0e8a2844a4b08ece48d81923ad817673c53175ff927d4c0cbbe95d52ff49f8cc60d192fe4c09316300a2429d453174c0927e4bfa2724909376577931d4c0d27e4bf924221aa2224d652ff49f92422dc930230084468958b724c693764c58f9a4bf53173318c0211196fe312a505490d24249f51673b6832e45952774d189c605da4de281526332894d12a3ca8e04952434dd8fa24cb93763e58b72490a04e4c652434dd8f962358b2689ca04e49d926289a82be53487d64d0924232893164d4585711899f5548ccba2358b263269521611c3b2101580f0ae8feb1f38fe95ffcc9a53457a72dc930d5d6ce4e7ba57130c983b29a553e3114a7592dccb724dd4fcb118a5092dfc4624324b732dc87424d18b7e3f253df33093dd2dfcbde3e592724e18cc2813a59a8e38f1649f92aa0228b7e2f48ca62ac933d3f2cb724d1935a505924e49c8742233801a00f958632693e20c3934e4e1a55e49f8452339a58a2aaa7424cc82ea))))) (ReplayFast.packedGroup 4 0x1b7c56273d46bb3278905107c41e134889a4aa86ba462852e45f819a123853a3418d16349801a2d28ca649d92a11aec89a462852e14e8e163828de23498d0645f92aaa3a841e1239e4a22688b2006925e15b916a0fd888a1ae82ba1b7864a7e7928a7ed46df006925e0ae864a1589d224a29d351aedf4a7d78d823dd8e5247790d620b86da1b786ba7d052ab123916a4629fc214b802a07d94ad4a8cece981527732789062e68b9e2fe871a1cd524777e9cde78385620ae52431b19fad48dcab2518518b123800e00d814e52b4b4b1238b4a14b853a2128d2645a86b52d2c01e003802e00d92b61aa43cba3f852e0f28431107e16e48d916a49097f2a3f814e07e81f6078856e172a8ea14e9fc23458d2638292465d08056331871e0218efe2c88ca231c8f5601d841e2518bc22d2807682b955e2929c9206682ba49d918a7b8928b3dd947549ddd2a49ac17a05c96a1491d242053853a491a50a3498d063b3984e60e97ee3ad9e75462defa7bf9eba1589e4a73d806e0179c3e4629e61491d242053853a3419236a3f81fa084a8ea123925ea44524348d8cc610c8c4a3188c6e0f29a3214b88b218852372278fba212a8fe77b951134ccd327a2857e79e4d33))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,22859012653),(1,7316170302288301060),(9,17556679805063),(14,7931148401460888),(17,28103238285),(19,2111386003336866313),(21,66945726),(28,7929772256607790),(29,15146926024837),(33,55673513),(34,93238),(36,11565176787588),(40,3483476473503891089),(44,5119507912283400209),(51,4511425704496542861),(53,3842321375841801),(56,6128138514196347417),(57,984109663875323186975876),(60,11263474168257053),(61,272870072253681146879520358033),(68,23379345966),(70,13766483845257),(71,19662509981209),(72,13219120573983),(73,13081841319566),(74,15487026937497),(77,50680372),(82,6133165420781190),(84,605631542721451687497252506),(88,5660997938939976221),(90,3970394376047501961),(91,59093200),(102,53551245),(104,17211738929340),(110,2356470166586377715354),(112,30115191854),(113,2198916658883004014218),(114,3501489495608205956),(115,605513308097587940541404808),(116,14321486209675),(117,2183901960995908116),(118,3500961728144154244),(119,14321487258247),(124,1922197484753781599876),(127,2189945772035003479693),(130,14179607584911),(131,33614573781),(132,105667),(147,739295472194643307537),(174,44),(175,25953123985),(180,9857678891561489),(182,12252775786643),(184,16797136160921),(189,203411527983025379720301572),(190,1080938399464895293956),(191,66968793),(195,66699459),(196,55652501),(198,5849485163033),(204,16317309628629),(205,34284584601),(207,1118156606040701152273),(210,1389294246589905433),(212,13237654550507049),(213,4602340057434373775),(216,37587527688),(217,13211210645556),(218,1755725441179205583007),(219,572496795310984970644500),(220,57594899999),(221,31855302282),(224,8670639495398041),(226,5922058382938758),(238,1971481296915779082795537),(242,6697835918344351),(247,19524392069132),(251,6146150981033273356),(252,32125832847),(254,285751208960891890674448921),(255,19657937923086),(256,19662099985430),(257,10068167992557082),(258,1425428596998037023),(259,1172956300338697876497),(263,1783522080497825037972),(265,3446882592060413062),(266,11016497343630),(267,13078217176214),(268,13078217176206),(269,13078217174158),(270,13078081645710),(288,2290613476235426321),(289,16449636225191),(295,3100283360254984),(296,10351220965264902),(297,1064788298824954388),(298,17555459489951),(303,12530342776454),(304,15829952975015),(305,15828877659782),(306,15829951401606),(307,15829952974470),(309,2901257903689260886557),(323,5662546051717953050),(325,105382357036996273589806971418),(326,14041762306692),(327,10492233332577802),(328,1750392833345878064),(329,605380804738976745985215620),(331,25010198154),(332,31455796395),(333,31452649098),(334,31455794826),(335,8988394725660298),(346,42803341),(405,2784864855931409),(411,2649291673991519153169),(419,4902630611650617870),(420,17547939893415),(421,10774465299375634),(422,2994940296313369),(424,1182855461621469750849178),(426,25012299410),(427,32529542323),(428,32528492178),(429,32529540754),(430,14872049166469),(432,16792831993909),(435,12874072009870),(437,11970669802961433),(439,11013935358509),(440,21311373730854),(441,16447352950415),(442,7931629972569232),(443,1996002546301737705101),(444,15489849965712),(447,32529540747),(449,9867114706907656),(450,16449638322343),(451,2995146326817305),(453,34291142295),(462,850138490570293909512),(465,6697972817491507),(467,3429362633680124987),(468,4265431901956637),(469,11052161512006698),(470,34290103983),(475,15491464528529),(483,32124524170),(485,13081982624938),(486,31456581275),(516,19661701529113),(522,10071464107324430),(533,25684696728),(545,577218187818277337841174),(548,6803528219443345),(552,34276211361),(562,4295673070036801190),(568,30098096692),(569,11759150042456590),(570,1755833661215256374837),(571,11406619797654020),(572,553265343155493723443718),(574,14114511200901),(575,60140233),(579,15696548434117),(580,14595962014340),(581,2106899606564699736713),(582,15696547383940),(583,31865277069),(586,9999035523676692),(589,595841864647958121852769412),(593,15833181032070),(595,15419108553268),(596,242125811912511557938190854),(597,11757019067589134),(598,4902700979855825932),(599,4403688948722071564),(604,1533938094405071377),(606,849632535856824985617),(607,960764735757178124825),(609,4439755275993715350),(612,1173121463805031438),(615,31329723048),(618,60132028),(620,15970888681608),(623,6131986959441935),(626,10105486972067342),(632,785159744597941828121),(633,16108059989642),(635,50417708),(638,1016519721563463126084),(640,11688643994617868),(642,31858448010),(647,1737170469836129591343),(654,4511953607518947994),(655,31323153048),(657,4511953607518925965),(660,2180758780640098328716),(663,32125834919),(666,1750638916444369425),(668,11759150178276422),(669,3083782787208475611695),(670,22279223282185),(671,2995146320525849),(672,4474264344095261),(675,4041993747406069902),(677,16383207118022),(678,14321487285390),(679,16383207117966),(680,16383207115918),(681,16383071587470),(693,6056748940984852495),(694,31998188233),(711,19257708261896),(714,28368791186),(717,31320526470),(718,2183831177381321289),(719,850138489812765391385),(720,11970670340647444),(721,6836922120737924),(725,33618516173),(726,15147331848340),(727,32805040788),(728,18768477825036),(729,16797136160916),(730,32676886716),(731,14538715573272081),(732,63820456),(734,2290613471667301393),(735,30252827281),(738,3092013497195602152516),(740,8811240487490714),(747,16042291978889),(750,17548748608671),(756,1750498385116020253),(758,24202299085329),(762,6131986694953485),(770,1995713539045863270545),(774,3392699266222546477),(775,32812948156),(777,1018473647945519507741355025),(780,30254925972),(781,7786519121491432474),(787,8213310707406985),(797,17070621),(798,1750392832666121228),(819,24202299093072),(822,30256771280),(823,30253334161),(824,30256771232),(825,30256767136),(826,30253593233),(827,29046965912),(828,25168269057070),(829,10915890115400217),(831,1182763120097559780877466),(835,4294053624159434799),(836,61165731),(842,6415107583921692),(844,8385585190298159),(850,13287466811025),(860,8213379964543113),(862,34273575071),(866,8213862748890262),(877,1749582213826227220),(878,1108699751950153960966),(881,3844293517495321745),(882,4511425704498371204),(883,31870799048),(885,4087236379032089),(886,61182120),(887,13766485398046),(890,2272956331818542517910),(891,8952246253421096),(892,24467784246),(900,8425243860378778),(903,27291899530),(912,14642206966562318),(914,32002907849),(918,2346778278894571127359),(919,61962395),(921,13287462609550),(929,34154060974),(930,16448965138058),(931,572219426876885858787854),(936,17212950832818),(938,2898338867443280927258),(939,23932512403),(940,19318913398832),(944,7508385767961233),(951,1389399799974607377),(960,16455818647726),(962,30252827289),(982,64084156),(985,8812342417664188),(986,458919543002286356446746),(990,13449173917031486),(992,34291182830),(993,34291182782),(994,34291178686),(995,34290130110),(996,1206513717705308217630370),(1001,7009925527627107332),(1002,15487029034641),(1003,13975829765705225),(1004,15486490066577),(1005,221977),(1006,25954172462),(1007,5438644695569),(1008,8988400374095521),(1009,199475),(1010,30254924433),(1011,15966584508457),(1013,9856644067895313),(1014,207625),(1016,285751209068872729145651734),(1017,8847524773337796),(1018,1443935918967503377),(1019,9857682921242137),(1020,711516564697091681297),(1022,4257602201547987468),(1023,168721),(1024,217873),(1025,9998206727893516),(1026,7516303143849202714),(1027,1659510224232135193),(1028,7614145052117161),(1029,31858448013),(1032,2092666194026312209),(1034,13080365655087),(1035,10383794401464336),(1037,213789),(1040,219933),(1041,221981),(1042,14595949406861),(1046,19731230259248),(1047,221983),(1048,199463),(1050,10387031881973294),(1052,7425738431041672204),(1053,153383),(1054,16449771217039),(1055,1118157028665490420246),(1057,4902736442195976712),(1060,8353980144229003),(1061,5588619562386745881),(1063,19325757975060),(1064,215861),(1065,8315629299849741),(1066,7930736219359372),(1067,211767),(1068,2181821884297139231),(1069,215863),(1070,110412508661818064681757950112971289),(1071,3100489518952980),(1072,211771),(1073,213819),(1074,30252810385),(1076,13286388872337),(1078,208751),(1084,3392699276957342220),(1085,5118802502559740948),(1087,201541),(1088,203589),(1089,34286713032),(1090,208709),(1091,7444245549811274778),(1093,3392699266219923981),(1094,215881),(1095,8986678218546850),(1097,213837),(1098,30659676804),(1099,217933),(1100,219981),(1101,211791),(1103,617720801025755427046507674),(1104,217935),(1108,14817640532420625),(1109,215893),(1111,30253334673),(1113,3811435706829984263705),(1114,25543392915),(1115,6039122466071680026),(1116,7083676930625537058),(1117,17553714659487),(1118,199535),(1120,215929),(1121,201581),(1122,13079693835915),(1123,25782672913),(1124,11703822606893),(1126,14038132087309),(1127,4602483407068159650),(1128,220001),(1129,5119330199421596689),(1130,2113058550847496),(1131,15829953760902),(1132,16312200422059),(1133,24472538767),(1136,6626087655203369),(1138,6556823552086183),(1139,25813917745),(1140,17484862258228),(1141,4087445900257821),(1144,4241138670512977038),(1145,12885122301066798),(1146,4263158245243404),(1148,4241209726855632538),(1149,4263158513679897),(1150,2093475991198667276),(1151,185097),(1152,28105065101),(1153,16448427479207),(1154,16311526184591),(1155,2309849960702910232235),(1156,1587380265362401292),(1157,1750498381620848652),(1158,1588262417285523468),(1159,4087236378506265),(1160,211839),(1161,12117486934061),(1162,196431),(1163,7189729393057837),(1164,4259611841992947874),(1165,7257889295342096),(1168,8599291192174101),(1169,16241457698836),(1172,17551299534478),(1173,16655259887259),(1174,3418389583510041),(1175,4602483407068946082),(1176,28639590047),(1177,12943194400821),(1178,27392221709),(1184,13288402138265),(1185,8951007966985231),(1187,2114708356470792),(1188,12942120606221),(1189,13218747862672),(1190,31854513807),(1191,14183645102673),(1194,6697835512807044),(1198,8706509853774489),(1199,8316593792646189),(1203,27417975433),(1204,14250078461599),(1205,6274935713457197),(1207,14038112411661),(1208,17281662946454),(1209,2165429058339360262),(1212,14043775529997),(1216,34274623127),(1220,1182643179879889628636298),(1251,1660424949186441750),(1252,3826100923738925065),(1259,31333120168),(1265,16034633436815),(1267,58834624),(1268,1389292250501490705),(1269,8951012270366371),(1270,17546996429457),(1271,17553045684922),(1272,30249678495),(1276,1903154219121060895759),(1279,8174887770290733),(1280,6697958027060779),(1283,17475179954712),(1285,59081369),(1286,2092772303349770772),(1287,17556534289071),(1289,13081982624922),(1291,30252806801),(1299,8601302889474189),(1306,8326480947741),(1311,16243074089005),(1313,64345812),(1316,4601779719627169442),(1320,7259957204163206),(1321,4602061611485199522),(1323,3501489495608204420),(1324,2208609392785905769614),(1326,8322989976095),(1327,8354456611933320),(1329,6132957785691273),(1331,15147331820165),(1332,29579114143),(1333,15146924716692),(1334,17553722261145),(1345,33614568124),(1346,19364384388),(1347,31602362568),(1350,1959036363857531794456),(1351,3970782161138690180),(1354,15284365260442),(1355,28642218644),(1360,25785824797),(1361,9330740770671108),(1363,1810307725115122786828),(1365,13975596903566),(1367,7895964702025872),(1369,28493292685),(1370,850137607656002040340),(1373,1660425014953128468),(1377,30254925464),(1382,8600134121500818),(1387,14041762306697),(1394,14677183296715290),(1395,1126911498020117295633),(1397,31724754060),(1398,66945725),(1409,15490524462737),(1415,30255718093),(1417,34150049820),(1422,6768266911443996),(1423,8424486197076111),(1426,8600134121514648),(1427,59060881),(1428,31864463501),(1431,6626770689217063),(1432,496791068624948602080260),(1440,17484862226460),(1443,34288006831),(1447,4263158111562269),(1453,7894171539812496),(1455,17549016788147),(1469,17552106155673),(1470,997568046151027143697),(1473,30252809873),(1474,13286388871825),(1476,10068165572442649),(1477,6132946891992628),(1478,15350261963839),(1483,1903479536090854473231),(1484,15491466887869),(1487,4511425704483954829),(1490,19257700396052),(1491,58820161),(1493,58820288),(1494,4294122888136260655),(1495,17482581367950),(1501,12530342776463),(1509,13766481484425),(1515,17551299540655),(1516,5857215541300956164),(1532,62740111),(1539,2820187338062353),(1541,4583551737476186152),(1544,16315023723140),(1545,16243075651629),(1548,31856088719),(1551,14321487269511),(1553,19662099986958),(1557,30251778705),(1558,8175717245308973),(1561,14818671324571656),(1571,11757294752402446),(1572,2290824376312674841),(1573,2649236575264828042257),(1578,8175717253173293),(1603,31451860623),(1617,1876493624525753364),(1622,15348109217833),(1625,10106658568592446),(1643,47270111824),(1645,7259538562764817),(1647,4041781529419995691),(1653,66699456),(1656,558200063828146558086152),(1658,62766766),(1661,30251761809),(1667,64084191),(1672,7442766773364734481),(1673,4583551327031819807),(1676,2310156276534584112299),(1680,4263158245243418),(1682,20218434833935),(1685,32126883469),(1687,7331291509858349),(1688,4511425705306038413),(1694,12674015933009960),(1697,15829951401609),(1700,34284602015),(1702,10492576929961482),(1705,28493289092),(1707,14177430938127),(1720,8952252177885248),(1722,4403372845578627644),(1723,16247776436269),(1750,8315767546733613),(1754,32126886571),(1759,17478130105871),(1761,16247776417837),(1768,27418237575),(1773,3416945937627673),(1775,10351839440555529),(1778,16448428265639),(1780,15349722469421),(1782,30255710879),(1787,15972895378473),(1788,16312470165133),(1792,4530145099213014178),(1795,2995145789423133),(1806,16035036089990),(1813,12530342776457),(1817,13487843578373),(1822,4294123993434185224),(1824,15828877659785),(1826,7047339137067017),(1830,3428587325617888809),(1832,66699292),(1840,14177456418831),(1845,1921636923615767436297),(1857,3536461239548154380),(1865,32528492181),(1873,8385998717784711),(1876,1749687426298427924),(1886,17484857501742),(1887,32124524173),(1899,17556546614959),(1907,4204719950711295108),(1909,47788084),(1911,8175854663782951),(1915,32126885035),(1919,16789041079829),(1924,28105073293),(1929,55667864),(1930,16448426692233),(1932,7257891174359055),(1951,4439649722866683543),(1962,31870273740),(1977,8354738478354600),(1979,4186247600226474569),(1989,17485000443537),(1992,4041992300807135881),(1999,19662107328025),(2012,15349722454061),(2022,16037319364775),(2025,25010198157),(2030,27423218314),(2035,31049995914),(2039,12185801661065),(2044,31855302285),(2046,34150112302),(2047,21239743006),(2050,2143215012239865051183),(2054,34150121593),(2063,2153016184723300751497),(2065,1071499418283345197590),(2067,66945695),(2080,8811378329066123),(2081,9998691797842452),(2082,8986886527348377),(2084,32140282060),(2086,5588619768545176086),(2087,2263569913887044744341),(2088,19662508932637),(2089,4087236386372121),(2090,8530935485400226),(2091,32944540872),(2092,7332188635869841),(2093,25543124622),(2096,5660817893913029149),(2097,13479879285156878),(2098,147225),(2100,59087561),(2101,34288008379),(2103,15489718391438),(2104,16383207117454),(2106,27836912270),(2107,17486886589102),(2108,30253355662),(2109,16383070510219),(2110,5984022775561750540),(2111,11263474169831453),(2112,2309849960702910756523),(2113,7614145858209928),(2114,1736665005569409823244),(2115,174877),(2116,12004196973291532),(2117,15147331818117),(2118,213845),(2119,19596466991638),(2120,32936921749),(2121,32808217284),(2122,8847113526539938),(2123,33734350474),(2124,16454879108267),(2125,22989052548),(2126,44649507),(2127,15489719176334),(2130,19252876425753),(2131,6132534840930321),(2133,217929),(2134,211743),(2135,1443442098927313420),(2137,30254932128),(2138,32122949261),(2139,53310635),(2140,32932193938),(2141,31869474987),(2142,16248049867459),(2143,8354875116201114),(2144,30255718605),(2145,15828877659791),(2147,7261750340919872),(2148,47788097),(2150,17487424769198),(2151,4313690218268815022),(2153,6838640511356036),(2154,26757124263),(2155,16933634019990),(2156,31455794829),(2158,13149222293648),(2159,2995972832768534),(2160,47743513),(2161,2310120247042841580676),(2162,63822540),(2163,4042592983527531145),(2164,32931145362),(2166,47796289),(2167,4006810750381805735),(2168,32808217236),(2170,32932193941),(2172,595841864647956746922434186),(2173,31319215759),(2174,15695473642133),(2175,4511425704497862283),(2176,17486886558887),(2177,24202295917081),(2178,31871062732),(2179,31870799016),(2180,20036262538),(2181,27419548298),(2182,11759150178277958),(2183,34291150495),(2185,17486885510315),(2186,8142874722520726),(2189,13078217174155),(2193,147229),(2194,66972910),(2195,30253596313),(2196,1173121465285885465),(2197,34284613792),(2198,219935),(2199,34291176167),(2200,2092772301059929108),(2201,12872058743950),(2202,14458657797791),(2203,7047339142091398),(2204,25953123993),(2206,9857678894709273),(2208,19662509981206),(2209,4439682498435833494),(2210,25146769567),(2211,1088250721305269230191770),(2212,13286388870289),(2213,19364385929),(2215,17279518606498),(2217,11016496292491),(2218,13287462878874),(2219,14595412521561),(2220,66972862),(2221,59091664),(2223,4602202692570930850),(2224,33618510524),(2225,34289599164),(2226,32140284584),(2227,146201),(2229,8811377389573274),(2231,19252870132244),(2232,32140284620),(2233,16797136956100),(2234,32805067465),(2235,16797136956052),(2238,2198555448270330287631),(2239,34289608370),(2241,27420338829),(2242,9997661133616145),(2243,8989294401258658),(2245,23376050819604),(2246,32806896315),(2247,215833),(2248,3419217036325384),(2249,12599194369678),(2250,32806893723),(2251,15490927116433),(2254,27425315460),(2256,566865534806481813436712090),(2257,17548607307414),(2260,59093152),(2261,19252869607958),(2262,30256738961),(2263,32945591500),(2264,32946117324),(2266,8989020060222626),(2267,34290362002),(2268,8986678219333282),(2269,30256742041),(2270,14252096430734),(2271,6128983214411520585),(2272,17556548204737),(2275,66945719),(2276,3500503712831706249),(2278,30256742553),(2279,15487425658510),(2280,66944183),(2282,14502291553137676),(2283,1968078747563299769476),(2284,8811239547181722),(2285,9997656972077073),(2286,9998691797842457),(2287,25146769038),(2289,10915477798539807),(2290,2069500797847276695702),(2291,3627662028306721940),(2292,11548799724179985),(2293,4902701257823887886),(2294,23380884744733),(2297,59063961),(2298,30256763537),(2299,59089097),(2301,34286696616),(2302,146193),(2303,19661164658202),(2304,3897877043876276360),(2305,66942647),(2307,19253272785428),(2311,12875144177811),(2312,9998210895723034),(2313,34291155639),(2314,15491462935185),(2316,5912387943879447048),(2317,12252776573075),(2320,4602375375478401169),(2321,19593791305776),(2322,4902736166918562316),(2323,7982882241049),(2324,7982875423254),(2325,4263160526942742),(2326,31870785704),(2327,4263157299952153),(2328,34281429643),(2329,11969020535539732),(2330,1894291770786889143430),(2331,3176385745946169873),(2332,1570135485110602893136908),(2333,13766475698716),(2334,11056628142729757),(2335,17212676079802),(2337,13833995626641),(2338,9998211568384537),(2340,2995146319999496),(2341,1659437721558722568),(2343,19662099985433),(2346,17548607307417),(2349,8670227180917398),(2350,66940575),(2352,5921439235773062),(2353,8318658069502604),(2354,8177645567419016),(2355,66968766),(2356,4169151857939541654),(2358,66940591),(2360,1173121464749014554),(2361,2208537054542600690842),(2362,8143080477519510),(2363,3754078997395350158),(2365,59089056),(2366,16383207119558),(2367,188199),(2368,2273315703342694476946),(2370,59091616),(2372,1748489366777371660),(2373,17557085580975),(2374,8353980147661466),(2375,27432131210),(2377,14595962014345),(2378,11757088458445326),(2379,11978433175173),(2380,1984404021099373068),(2381,7755220623109253),(2383,7568867561991580686),(2384,20440225412),(2386,13081841052814),(2389,5984022775290934796),(2391,4474264337791513),(2392,26478714509),(2393,1116585389422719347036301),(2394,171807),(2395,34284581521),(2396,34290105531),(2397,34290103967),(2398,6132545448337944),(2400,17557083483807),(2401,15147331783189),(2402,30256763552),(2406,66945711),(2407,15695473642125),(2408,19670831480345),(2409,10067203499766801),(2411,31733151931),(2415,6026879402484973073),(2416,38401764895),(2417,11759152459979334),(2418,3085761198471752987665),(2419,4295322396969738382),(2420,7048441742037636),(2421,8813030684325559),(2422,33612163693),(2423,32806860397),(2425,3500961729889246852),(2426,917894696594268122326148),(2427,2032968233056112547972),(2428,22967089928777),(2429,16995225774216),(2430,3811453721503374023194),(2431,16454879106703),(2432,27835835019),(2435,32944525511),(2436,8706511870202504),(2437,1985002157303931406),(2438,19364911748),(2441,1206513730503194565161998),(2442,1071499419523797518348),(2443,1163827537165161588665478),(2444,19662099986966),(2445,14536653853461518),(2446,19670830431773),(2447,8987506343507616),(2448,1533938093599765516),(2450,4512199486209101977),(2451,4602202692574348450),(2453,10068163423644689),(2454,1206513730503194565162001),(2456,8985096865277082),(2457,26336620723737),(2460,28398203977245),(2461,11757294752404494),(2462,19661701529105),(2463,31855302287),(2464,10071464107322385),(2465,34288009915),(2466,969825696179090625028),(2467,4273499685822697996),(2468,34287499452),(2471,5922471102454409),(2472,159513),(2473,31858449579),(2474,31452649101),(2477,32122949258),(2478,61196988),(2480,16317309627028),(2481,34288008375),(2483,4472477100292633),(2484,10068163423646225),(2485,16864779537037),(2486,28494066265),(2487,6019629290723229201),(2488,19253279076884),(2489,34274629279),(2490,8248633055847050),(2491,4511425704493667994),(2492,66699316),(2495,27295046827),(2496,3429009538082956319),(2498,32944015572),(2499,12942928582701),(2500,7931148401453188),(2501,4006810749039628455),(2502,62232739),(2503,6132957785692806),(2504,10915478337514015),(2505,31327604873),(2506,61723304),(2508,14595962014396),(2509,9859949053882897),(2510,4205392174315573398),(2511,34290107069),(2513,7444104398663094806),(2514,13286388871822),(2515,12528158519831),(2517,2051487103507484191878),(2519,4041781529423412767),(2521,16383071298190),(2523,15766344805012),(2524,7893279110627889),(2525,15416541872689),(2528,34291178679),(2529,738988346639628114956),(2530,7930873118760000),(2531,7259957204163209),(2532,2190053646288632503962),(2535,34291178707),(2538,5984022706571452940),(2539,14183645927050),(2541,30256766665),(2542,34288006839),(2543,7930873924063296),(2544,11757019469455886),(2546,4263158916333085),(2547,7470648022837321),(2548,11793094774372889),(2549,8174891544678428),(2550,13218747338392),(2551,605513308098504043514104964),(2552,9904342458927),(2553,7191378381820492),(2554,6133578140294794),(2555,6415521649802780),(2556,5119330268141073425),(2557,34291150511),(2562,813190677333598021649),(2563,3500503231390880388),(2564,3098358543817736),(2565,31859234459),(2569,7802947880472556564),(2570,984165112195654569763460),(2571,25550747299),(2572,8951415958417941),(2573,19597013317151),(2574,10351839844781577),(2575,3100492473055769),(2576,34284600480),(2577,17553714667168),(2578,30251761297),(2581,16106311734922),(2583,5118802021523403796),(2584,4439684908055109270),(2585,1173027864454951612948),(2586,34288009911),(2587,20843670148),(2588,185157),(2589,8390194910039181),(2591,7658938589379305996),(2592,16383207119502),(2593,16383072362129),(2594,34279878319),(2595,32943220947),(2597,14536653850295825),(2598,849723348854443881484),(2599,6132536715259919),(2602,14172343804433),(2603,14183081222673),(2604,19662509981198),(2607,12806297312423),(2608,17486880005263),(2609,34290130107),(2610,34289604821),(2612,33737497771),(2613,10915891057019926),(2615,16793901017173),(2616,10351221367918095),(2617,15828877659787),(2618,33737496202),(2619,9293627406424585),(2621,13766475698740),(2622,55388804),(2623,25010198159),(2624,14676151837156394),(2625,15491462938257),(2626,34135392808),(2627,17484855964200),(2628,34150109224),(2629,4151345811237179433),(2631,14595548852871),(2632,4205180654955090070),(2633,8636212651321000),(2634,14179604701327),(2635,16386830994574),(2636,17274131786894),(2637,22989052553),(2638,23801436809),(2639,11565311006345),(2640,5840507096467247620),(2641,3970782161138690185),(2642,8988401584932002),(2643,572219120138842524627478),(2644,7588218003097676310),(2646,66945697),(2648,66945723),(2650,6597182617747481127),(2651,16655527532178),(2652,17548607042193),(2654,8811376969587339),(2655,14250883759761),(2656,8316454741506093),(2657,17556532190379),(2660,6204146441017869),(2661,12806291744286),(2662,11976547795505),(2663,2182526809497419281),(2664,11016497345166),(2666,3897349347014421652),(2667,17205419656858),(2669,4511953608862430379),(2670,12529940123279),(2671,32808217241),(2675,13449173369910831),(2678,1533796807160902161),(2679,11686650724760081),(2680,59091537)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32966,get4 s32966 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32966 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b79e6d091c89a67c88b622c913210c8c9a962a39e07881360468246520961a4e995b6032864a710424710c8c9a22c88b604d9bda2e7842e0eb8ce62aa91328e781fa07881a69628bf267c87aa09183ba67f9c8a63943bb04d8bf20c488b6326a58a0ee811a7749c420ba9391091d4fe53b938a53c94c205c864a031a3d23ff824510cd9f28139212813962668199b20ef913222c99f222d87d61ea8c82253919640d83e60fa82de5378432107494f22da206775a32635281fa5028f96253540b6779409537c8b6057922544cc8b267ca04e66c88b61f587aa44c94de0f29d7a14499d1537c7aa1f588b666c99f222c894e44ce04e53e9bda2fca39e2e78312a3f813610b83ae44c8512537963268097f60ba862e7865133326a58a5f49132647991603295ea322a495537c5122059f29484d4f6484950110cccfa331918a10c843604d853a3188d164d9513364795ea0ba94dd151c54644c59f3505a04e9bc494f813894e68659df2b099f1674c8167a659b31f599c166acca22d958e732282ea925589737fa0ed44cd132a649d150b5c0120b5a1c5152ddf61529e0d1bfcf1a1bfa8e9600c012043573300b801206352133e594fd2cac00e6a9406301883091ddcb2a1dd51933418d0a1bf8539424df9e1529f29399c6ae1aa8d2600b85391ddc77631c48a305c91e91e6c2e62fb92110eecc9a1ea99d21e694161f58c9a399a3526f6816e11888a22aa94fa58a99c250199da5ce9a162fb83be206a49e0c9a55e3b5904e62599fa0ee99ee2b799e5399ce6604d98e5399cb8e1e687d63268cba1188e665cc87d63d0a9b64644e67326846233990ca2e78b8e1e687d632e862a09f98023d098f24248dce0678136399800a004a17e0f6a29213199a9600c7d65cccf563c798011e6c7d63268cba3cf8f4a66c97322e38bf2521879a151a082017818e2df819d5cccc9a5cc59d32ffa0d28faa7b66f6940658a99e667b86565ce59b33d28f3e1f58c9a32e998a52188b68d4a58a3398b8e2e7879a1518e6604d8dd9399ccba820862a04d98e60988afa9ba819e31c800a00483da8a48e6612f99ab3f397ed639d8e6501598b22da509639c64a5fb581318a823e0899cd5600de6e000a1b21b742cf00882ce98b57fb39c8ef276b42ff0bfa3515f9cd1a866474f4f28ace60b47471d38746639874a7a457d75fe97d65f6880e5f957fb5fe881620198015fed7fa2089811661d84e015a90d529cd0234594a549dd27698e596b2a58a9a38e81a68318f79655c17291240b32b399ae0bc919640d80b159bcf2e1e951331519f59410c1764109132955a30958be44645f47af58b87ca1eb966d58bd62e1ed99c5650c65251c489f227805564ec53638785320f58c7164ce59aa588531429c3b2690479b1e6a6ed3fed0a63fe592f0b18315646e08288541532e98151641cca29db59030d6886e97a58ff849a1fa87858fb843a3154fcc86a4fc4207053820563dc54e6f858f33409ea9109c00279b409b0268425044c11265858eb3298a4d524cf6232981913cac2123a0949239e4f273c98f2a8af94a5566cbf2566586f61b8dd9639c7467af58e3122848e18558df986800a528497b0b9897954dc2f20b99535636c00e95058d70b991ab03091a9634c2ee59f58cf3578d5a8b9437320283728304bdb3208bd9632c1ae26458c767087e664958bf9f8992536ec08235d858636e58bb8e483a962dc25a62958b38fa846542fc2e642f58af16785ae7fb434b1fe8349629e70e0ae58a3a6082b9627d0c243743730dc90cd2cacb2e2ca589b2b789d2959a4c53e9c5f6a3f4cfb17ba8fd263c98e949447f020847e4188fa633ea8e1622c01e3a258871c086025dd58833678606133508337d988235b90824368e51317cc5e9e7588315f9a9936fe87236f587f35da8e161ec58aa0e58733dd928561bcd5e26b586b1c09c554d2c96a4d2586358a82ea67e585f37f8e815ffc07a08980d15e9ca36480575f01aa8f92c9c05e2c98b2e04ea80d2e4cb8e2e4551308a89f254457433609a4a93f8e55151d74215885467cd574374c854a744570f3408d0639f57031449d495bfc5de22b826a19e55e72f3a37d577c3b29e155d31bc847141dcd5a3b3488321fa782220451f37d85a26ef907614755231e2a101544d33625991024528ad54fcc3ce99853e7389a6914f7c96a23b53672ef9e7d467cf2e467535316593f10d5c86a0d5534b014a6894d1cbee9b84c7fa5893dd29acc7e29a40e32f580e14d0cef6a615337353a9414c7c1b298540731148071121c606121531b02b9c651b5cbd61b54f3313d9f993bbcf323bb53175d782114c3df1608452ff056a7ad387c15a38752eb85e82114b6c5ee8618d166434953231895142fcbee42f52c32fea6494adcbe29034eef3bba5d54a8cefa8a1522b48a88e54a2c39a1425277891a309477c2de36d517f1f3a7f1435c05e9864b4b144862e7a3490760982b920bc05e050827e06346e718286e51ddc7760b5a171) (ReplayFast.packedGroup 6 0x6b9907255895cf3e69b65558dae60ec8c9a936a35a02294661fd98ee61d864e938555719382b94f9c1b623946cf0d186cd4f4c3be1ed83e92a3c86a2a3507310b8df26d890723e69b6645bcf1642fe21e1cc507337c95626d897aa0ec90be02287f641c514762ca58942fdb623e69b660eca3a21f7907342f99f9054c3ce3c88c9a32e886a8ac81528358b9a2e98ef2587a4e5417c1fa555a0dd3fccdf26d88fa26d54df310b9ae5224c1fa83a449f2778e2110bc42e709849d10bc42e5059b55127c42e12794168139ced127c49e3db842e5059ced127daaa10b941612797aa6d999826d5a38e37c9c9641490b6021983a8f19b61127c42e96694166e99b5d10bd6ba45b849e4f8842e558468f05d8c8e2719a2241c442f127916e326a96210b9b2a22494663fc97aa6d999820c981ae9a08b7a4159b3e400a7b61a39b0d3fcc42e6ca849e45b88925198f2232687d63d88f5e358a96220da7920eb97aa6d983262de9b3e9ed9b0e3fc99f9224cc9a1f5a96211899f61db88924f49b0e6cfa5f2660914641797125ea53d36d99d0a6cf516f6aa849e4f48452326a58a6c3956245b94660308086376811a713a7ce6d8516f10b9b2a6a484523379b3e2718cae6f68b9e8a48e860ef8c8e6d98f12742a5f26f1916d090d05640082414f4daaa55893e6127842e57394665d997aa0c994666ca9b662069bae4f45767326a38e6cfa7b66c39c4a6d855cf326876e6cf53e76aa95625d9849e326842e6ca8c8e6f094664f995ce6d953e72ad81762718c8e9669cf240c91228c28a061ea93e573ce15a73c5bc310b9b2a2718cae5d9849e323846267da35293d9d166d98f125eaa5a2413900a0219b0e6d8899e60e8db26f05d1711899f610b9b2a01582fe1f79b0e38ea5f2451905e7cf97a9744c45221281fa8e75d0b393998134bcd2234b8e81573cf1257397a95d9c3b20ef976573bdba66d548ef9738b09001c006353910a23b5c8b3198c6a1e75c336ed80896e6caa6627cc4233dcc663d7449f5ae9b5612795626e9a04e015a59a5ea87de660832698c905242d9b62022a3c602198390b4c2d29a88cf5127db9a6d5442f27a989e10b8f0a6d5442f55896ba722849e432946683489ea6279b0e030831210b82e673b9c3101cc0728e7449f1279c8a8349b0d127c49e72284525ea449f74289d21279c8a325846258794662e58bc684f81a655880c26accf222e483aea04449f722a0d26c39c8a11484628349d0a2b789d25878b962f1a13e0699d1255897aa51980c20c9849e6ac9aaa65ac3c23c4881a65a5ab33b59b61127c49e6ac5d13329a59a94ba61a97b5d0b722846251984525589b3e3ef97a973ec1b22498abe989522ba738e4e06d922973bc0860465c8b27a989e6d55c4b0229c96832a735094c3de8fe8251627dc4a5ae4eab6278ea9719c64e58b5c4b7129c8a7199cee6ca5cf35eaa67a6605cef32087426e98ca6966a04e66082ba14487c25ea9cee51991a6891a67973bc056966845622695b67a55c9f430a0c1725c08a97097a9469c3be4695c8b7129b9a7229c656e9dba66d95c8b7228089724e5c2144a9024135c8b5589bb667e5c676aa9c26712dae63e89b6161dc7ce1f29875710caa60845c276e9a9626d95bf705c82b96f7e4066755baf0b999f9296c06a2965b9b6e69ba73e59b616e6e38e6d95b970c987fa98c5aa7061a4696a6e6e62ee5a778b3892969cc1720f759cb05c87d20fa53034c0a345634cf2e054c3ce331886a95d8152835584b7ec9f8a1599d2d607c8420724deb37aa22a3bf55371df877a4bf8c71522c6b21b051d39c397cd37bd5366349489238d84a37b436747488e20d999c9605d816607584b3e88f9a6125a5b5209565693df967d8855a74e5a4777e86ca7d85a3f2fe8392a514dcb2c894ce37259df6779f8568edb9a6f786c66fd45637469f421589f75689cfce5f5587f5dd9c560a74ffb3fe82b9161c58661f5a1f0a19e5961fd02e61f5a0313299ff002801e067566301f8d765984dbb3508f0636e59f3804859676848f301f89f623c59df7cb85427d459d37969e521509e4d66cc8d22358a96084591f0ae9917a609916150855e7cd59177d685527c757bf0509016a3a8f615d4da265d4976a20397bd1b7c1421b758e75408d355fdc2460ae57d30ee82b9589c7d696b561b050a855579cc86579551b2fba83d545d51a54555b79a9a8d23d855033288f1a3b18f5d53fdf027c185427c354f78c1944d502d40a0f654f33a991d5401c3b20c9a11e40154ef00c9fb9537ccae27183be3c4910d530c7c282954af1f08dd5520c02e502c012067454b1529df94e9c5867f153932c8a2d54e2d2260ae52133468efa94051330b984a5091c24644c94fa5059a063e59a1144cd5da6854317008800a0c5509310981420ee43ef0bc8c8a0fba3d93ffe5e652b494f4249f4910cd0626ef4247091973a0d79dd68e3889a66c88b610c9a151b7c05e06744332069e5d10bda0694299f90eede52)) (q (ReplayFast.packedGroup 6 0xa4aa0b5256c44694249536c7817646a48eb1f888964c190de3059c9d223dac66ed9a15200c44e942475f76192c11a5c08a681a6ce6ad451f0229ab623a9a05126ca9a08443b7122848e184412b669991212697e9044d89a22281120ed964e1bc8aaa04aa99a6c598fa66697c251c81ae0ec9bf69e143b755e811222397c1044c51e62681128f9875e6de9cee1b6812aa6699526b0936a4dc957a51c82ea0ed86951d7d89a044a3e604a851ea668b32222867a6de999a55e94721ff82ea333808a2168312788451f6268cde11390ca147989a044a3e66de9ac26d29b3655e89c6624451f62684030f3844e4328cde32e8c9a3c8a3523398b8e2e78b92899a2a69ba92fe098827285f8ff904cc7b6195412b04a989a322880204c8c028f9816e63b8aaa6c597726b097c251c87b668482f2908903240ea15aa259156256a28104cc12a100812a73b86da2008c8a2cc886e2549ac24da937255e94720ef87b63c487ee0ba8bd6922989240c90c2488876204c86960ed938e25e831219399422e1a49212b8f7a1479e151a5d8921fb8f120ef87b69229032430876237e921e1d78e9240e91564888c8a2f58b3e3548cb23af90ba47b8ee23f18f7a1a58d7e0c88fe1254c12a73b835a21b8802044989a3228b166b2958251e83be1eda48a48790323a98952a769b21254cc9a2ff905e834816e6d49b3a2aa89c6694a5de5be48036268c9a8d6812a6269cee3ec840310097727469579100c1126b2958229f97c904adb166268c8a3269a120bc87ca2548c0204aa35a05b97c251c8aaa0ec8802908903240ea15aa259156100895b6d28b765878ae6919993e6cd495368482f2626888a55e888e5f08faa51c82ba33389525558172022903e4b4a3be4009b4a069a3d62569d796c5c1126de59531ff87ee6544fab3ea8731694ccae97e5983312a32964fc8de6c658fb1ff88025ca57731fb88025dc58ef0ec83be5dc589b044971322299d5223c2ea22354f305d94f1573c7da3d850872b280c642154f363e83dd4c1c7b65734ebb1ff87ee652492b5ce94060ec97110edc7ca322889643890e640da11a8c7a48a90883de1b580e28d583624c183b63ae832a24a517f45f82b9508c2f20ba94f9333c2ea8528b638b38951092cb62092488f0c6888e0ec8c8a0f9903a8c7a2dd31ecc966264ac72b7a4f9254cc7669c82b924ac0c225446cf07e86cd148c32e86f45170f388628f24113684892a1eb851604483b290890364388522936a3a2a6698ed148da12148811374581128f997c124ada121f285167458112757888a90186f22aa892a0ec9c0e908942240ca15a44da5a664f88668358e3a39da5be694492b0449d1675797c1145dd1695b811304494f268487ca6db82f21458f1622297c26b08c7a6608ea67614517145811268487ca53c82f22f28f167458c8a22297c26b09c0e24a87ea475808a40c903a40d8db63a9a78244d91564658b827618e3a9198cce6cda5c62368aaa2b19b4a6c6892e82c54f3684811253c59932758e8153cc88a5f09bde148dc0e02245170448f167458c8a2229a0a5ee82f21f29c0e0ec9a6a908903240ea15a45585166ae99828a08ea62dda7f666484066d19b167619b31145da0a04497ba703a40669a411304485166db8bca6848f162228c7a6b094f2761411368482f26db85162228a8e725a5762e983ce3c5a21e1f29472022a99a04480b21fc9b361488ca68eca8a9725e5763ba9c4a3c5a21e17985fe51c82ba6d9864e05ca36e749973273845176db8f168879a1274593daa5c9c96222808a6b081121a28515761cca691f45170ef87ca14559f7821903242b90c267d5b178c5a4667619b153dac9c62ac8f6918ed99a18e984d761c8da30180fe2baa10545fc3b2828a24645f5d7b6cda0d26c65d7782887f64165d732f3a809757c44692a5c2785690de7095d4b2ae9b1931ed4726b09b360ef87b62b3817631e59472498aae6515c977259a2e1fc9951719dc660ae5943650984d74ec44e35e5d23748815174ccc962b7a4c5748dc4a1799ba5745dcf255e9d161f79d1b0c697c1745e3a286451d33f391d1742c47a35e5cf392ea19173bdac2022870e55e5c971f987e264f5baf6eb8dcd713ddaa8be9ff5712c86a8355c2703c81c16f1cf8e3e28bbea4c5bc321e861d6ebe0ea8245ba795d886a2efa5496d9c86a0f387a51a3cab61a35b632858a3231c5b5f008834298b5b5715182b96cfc532628587734698756c3ce76084a2bd6aac6425c9594f1f8994d67dc6e215c8755653c7f265359830ec8c8a0f9a83689858ef1f7889562cd1a60ae588f2379d5d61dcd263a0583b03c82b95eacafa86057670c983b20ba8c8a84783e5573e44682155631c3808941cccae2fba7362af8926406913662391653acc7b69cd87e23ac4ff310b833741c9ae66d895623fc97660cd95cd5d9d9825ea9ae60ec8c0205b8c9a2aaa35a51997136fda15d558db6210b9ae657390723fc95620cd97a9558cff26d8842e) (ReplayFast.packedGroup 6 0xa669af9396cd82a5a42fb01682f91bfc7921bf4dfb0149511354cd464f740a321280a10f4cc8a0f44c1f2ea93652cfcab66884a3f3cb9b65251c25643540e332280e1240c0524cd48eb9f28111221c42e59f46bb2fe86b920acfa204447ff2028885149e82e14942fb35482f91fecbee45940a335280a11fcceba396436b122836912ccc1e3d643d32f58b3d076c3d286981da12c86211fbca6e16e97410f5c3d6276a3411ebd1423a4469f1fc825118ecf9a04444a7834a7b66ce86566d34447069a7c107bcbf25ea411304481ee3fc43b71908251092c87a3c941ef129a2b62aaa50a2fc83b6092844607b808a5f0863a6cd88ea3b7463b129961e1a743b7129a50a092845a51c4253323817618e8895092c1ee86441e3054882903dc1e20ed80f507bc1123fc81ee1298c922fc82522408fb2336a376834961e92e8aaa6d2947209287ae6b0957a1fe87ee6c683be03087fd092c4a609489023ec8bf207b94723248cda2aa8b228efa26a55581a62838c760ae8b5a05c82de09247ef6de87ee6b0490307b84a63248bf22228cda94297aa5878aaa5f08466468869f6039b490d2daa60a941ef12982520d28fb221b835a3248bf22c88cba2228cda8dd8aaa33b9b3625192d20f3a3be3c88eee2c19b4a31c81a607ba9ae083819a31d82ba93489c64bf89e63818fc646685461a7990284580762408a3e0b789b60f7892298d9031251c4a6094834a92e9b36324a3763ec888a2518ebe51c8dfa6d24ebf1ed9ac137ec4a62fc8c923368aaa6de89c605d8c8e6b0957a68487fa0ef87ee3c493d240c93069259136694822699d4947324a3762fc8cee21b835a07e905e93aa0b600e959a85c8eca3b18d3639aa92e2eda7da1c647ff9258362304901a407a31e44d9036439a52a0f7821e225434b23a84a60d2888a942846632484a646897c20ec9b36195a30a6d2903e9ed90026c687266509086613463b43890ee40d904296183dd120c302907434b1298c928d68c76094a4da1209b79094c1123fc863a1298bf21ff834a094482b89597aa119434b12997aa20a425331d863a1ff82520d294e65ca99a265d992a8e88c8e37e434b55e834a684482b1298c9a2228466338434b6cd834a5f047ff094a4ba6de425318e82521ff8c761298bf263e84a65f0957a0ec8ebe5eaa9991ffd99a31d84a62fc8252581a99a1ff84a651c8896437a0d2587913646a425318e825231d84836cd97c255e8c8e1fea865094c482129863a2fc8216a66999a1298c9a23a82521fed57a0b99a11120c4a62fc8c9a51c844e33842531299b3655e81761209b4a336a7b62aa9b1a030825118ec4a62fc863a3da952e20aa3e630c8c9a336961e2839b7a0b3cbf22c88c9a32ea4063c58ef6822a78231c8d9a0b3894600783d918ec4a646884a62228f6a8f9882a4958c9a497863a2fc99068788c322c88cba33691ee245872619fa1de44f83b21fe98c944fd7ca5bca08a3f38982983482b1298f6a8f98bf244f952e46884a650b84a6587999a5f09b1a7309b4a0ec882a393a56a239513f129a3e644f525f2fc872690a845aa51a401495c7ca1eba40668651ef4ac972a66892ae65da4061d7865665f51ab6c68ee26d2513f18e98fa129913e468d64e51c513f129a9e26669b365f081ae05d95dd18ec72618e4f6b1298bf20e3a3513b8ce4e4f94eab32f8efaa184e932718e912f6c34610fa2a662e49cb0b98ee103cc3be3aa80f1129c88a12999d523ac7ca68447f723488d671044a70448ff21298bfa22287f65d39ac24db8f160ef9b6e6848c8246a81c21f988ea5f08bda9e0875e38e9b4a3da840606f931e6cd89ca51c8ec27524bdb3c59ac2222808a21f833a8288f864148ed2a5448eb1fd9ac222281123fc84a62fe9a1246a81c21f99b6e32087b60ef8f16887808a23a82de44fa99a51c8896a26817643b9b36468952e2f69b1923ac68a1f987b667d88e946adb6e0448ff23c5820e328936e5d3a37241688725f0808a0cea0a275490520b790b68bba09a3b18ed26c3a2491d7cf169e08ef60d38bfa0838b2292da64e3b1875d44fc34610f8c093c9cf2649747f70448ff21298bfa2228f2e44f97c25d39bde083808a1fda0a285690de4db919e60e81c144fcf2e33081123fc84a62fe8b2221a83cea6b974e95d9c4a0838d7b328913d129c88a67584a635e91aa222957a5f081c26b087e66e5a15a4379839129d1aa35e87ae1298c825f09ac21fa957a4039a11129c1123fc93624d795725ee9aba68282e6129a37221c9a6946ac88a42edbde1cc4d7b22299d622290ba11e8d7a1cc50bb22299d66db8f1642e9ac2887957a70c9a1142ed0ba0448ff23288f163318b220f3886a6e98f8a3e181e63848ef23a050bb0448ff221e974e4dba371416c87a8dc4ffb3a986d13f8cc8e55a4fc784a8cfe34d4fab1fda4e13b8da764ad4ebf416a49d1a5d56e1a59b713a4caae94a46bb0c186b91e8c79649587a137ec7de4034d7f9b380892ddd0c291e4a7f))) (q (q (ReplayFast.packedGroup 6 0xec80ba2fc8b2206a82523c58cda9eda0d22aa82ce50c946252e808a8228ef6936892226fa6250b3cbf23248cda2aa8f160ec87ca02e80062c882ce022a08a3bda4da8e889221f7a65a6c983b665e42cf1f2832a044425306a8006324803a8d687ca129947506ac1120018c9200ea35a02e8bf22c882523c58cda0c882ce0d8811200180ba324a35a0c881aa50c42cf3c583f62fc8b22587943252e82cd0c8cbf23248cda3c580068d68b220c883520d8e08a9e08a862c143530c887ca02e8112022832b52e8ede6a543233c583f602e80062fc8b2258783220b3c08a82282ce93683f90c8c1123b694ba828833a6a7866e6a242530018c928d682520d8431f10181be1eb9055094c31e6ce80060c8803a1f280ba2fc8c926b19b1e1fa8aca09486521c998510c7c006324803a8d680ba2fc831e6b19b1e58781122f987ea0ec83f61f29b4e4a18abe249a8b23908992a258fea4159036431864244491429b788e630a8c1227387620fa908208ca4310c8c11200e80ba6b181ab52e808900ec1aa0018c9200ea35a4f041ab32481aa9ed800606aa0d202e8bf2324895a5e8979e5db97c6323817689593d240f912e0c8a9dd06ac1121f280ba0018bf2324888a06a961e00e927e5e7979a5db97c649e8c8e05d8f1689591064f4875e4b0903240e9036022a9963a990ae46090e21f886e20d4889612596ee18a928906ac216001888a06a895a2c186f106ac21202e80062fc8b2222281aa00e97c60ca8f1682282ce0fee782366999106ac21202e8006324888a06aa3760cacbf232497c649e8f160839d863b19b0e3e08ef282a95cd06ac08a085888a653a3765f1a99621f972608296be6ab9db102ec03a3c880062fc8c922c8811206a8f9a3368ce28d6820e2aa80ba022a4063bb834e4e19a164df94765f19b3a1f283b205d84a68c2a15e2c1903e6678eaa44b8d3614a89de39a8e223898a020c8c8da0e38b5902ec1aa0448f9a32480068d6803a02e93c2501923a48f94761f2911e0c882b902ec1aa0448f9a2fc8c923368aaa001a35a00e80ba0ca83fa4b292c624a911e64943fb06a81123e680ba0ca83b21f28faa3b786424cf933a44799710cada166ce87ca3b740bb04481aa3e68bf23248cda2aa803a5ce927e5e780ba1f297266aa869d0c8c3b23eaa0a218c904e57293ed06acbf200e8c9204481aa022a4060c78f9a336961e5f18aaa6039b4d0c7c00650b836106acbf2001942e00e81123e6961e31d82120ae81aa02e831e51d923a447431f0ec864e3ea40bb02e97c506ac2ba31d8bf2587800650b803a222867a06a93c24fe9462078c63210241ab2fc8f22324800650b8cba69882ba31d8ce23368b221938172753838ea6f8c323d28a0e483854502ed27a447403b2568007324888a00e9146324803aa418006078958667992c65018c8e05d80ba6708b621ed83be41698c662fa89902ec1e2254800700e8c922229146324803aa41811207883fa0c79cf23e682e60448bee1f2894a2fc8c922cc93824de9b3a51d9ac632381760efa3ba4e3a49640c903e2e083220ca80ba44d912e336a7b62aa9b4e271a7c29ea8a0606a80050c7c3fa0448c9200ea90607895862fc8cba6348f9a0f382e60448bee1f288fe2c8937e6ce947605d83de40e90a28c7a27a5d2808a0c7a4d22168eee3f186863fe96490fecc9200ea90604487ca07895864e595524928c8e05d83fa3ae952692e905a0ef808a95e994ea2643fb0448c926348eb900ec3fa3af81e22fc8c9222299e6676803a5ce863a6858f168958cda1198aee67b905e670811e415914297c8e3a9e09dd500ec3fa6768ebe04481e200e95862fc8f6a2d899c2895a4ba416844e02298be3ac94053dac3fa078895332481126348f9a68543fb3da87ca3af82e604481e20fe8f9a3f843fb2548f6a3af81122fb81e22fc8c923368aee4108f160fe808a9e0a3a238e87dea0f979e5e697a25db8c8e421e7d297c5043222905d3f8c1122fb97c66ce83b23f849533da8ebe0788bf2044888a119a2562544f6b2fc90423af8112078803a3da89533e689513dac7ca0b981122fb958632498d292e905a0228eda89e994e406901e42b903642583de50c81766a549531f282e66ce895251d4ebf53e863a3da8ebe0448bf2324888a52d957e55283b23c58cda2aa8aee5568926417952652e808a3bda4daa27a625417e4061cc4ebf2fc888a119a2563af4f6b2fc8f6a410c44e8d44f6b078803a5618bf23248b223af8f168958cda0838b0663f8ec69938f823e28bb68da841610691e1078e0d22fc97aa2228bf20788f690d8c63a51d41e3581836250190420d896064e58bf2587a4ba5819586222923a022905a07883f9410c11258183623e694750d8e0d22fc888a0858f6a864a4ba0d88b6318e9a150d8e192410a4ba0b9905e0308b620d8505f18e9b1d410e19292e8ebd3dac4668d443fb0cb81123b68bee89e901a42ba09a6a783fa6a24ebf0448ebb3e6957d0feccae0fe4e93) (ReplayFast.packedGroup 6 0x33e990e46d809e8698e1a1be87021e7499324189be62889067e49f8a2649d921fc9f8201b9a1e14647f325a87f1281c5ee9fa49d7628890605089ce281890627389d67e49f8e3799f861fb9d9216282ba6288de62779601281e02680b819e5a8806e27ca02127ec4f657049e308f822676e49df360856e17d9bbe41a92bd1f2c2ba62889de81f987a16287ca41b8de2436853633c85f63dd92bd277df9237987c9275d5c213d9f0d190d3b658086425a149cf687819926fd2027a949930988199256c00a133495337f85ce24ae6a623acf2264e48e736f8a7921fc6063ca48635488fa520ac39a11e47f30148d465ff91fe69e47b726887b51f9c05e09f9dcd1f8c0525ec89011f3d23651647cb61ea4fe39647b70a58b111ebcd66967476329b96b11d7d3b65a580c2525470f62298811b8cc9a9a441bf6af9a6e201999506dc1b65cb81ae06f943d06dd3be5e081b65c7465327186511b3e16e2928a5601b891a341a1b11a7e12628aa1651a1d18a282466f0019af9194ccb6402904e44ea5c918ec0064ef81765df40030009ed5148c9d685ba856722451f2fc8c928ada50a5ea82860a68361145c64a79444a72b889d2a0aa3b1125c2ca559443f6b388de6b543d3001817206094390d8d8269c3833285d434b6b78e4e65841530ba94f1044da4210b40f3212803b11488c1001c03a03c8326001888a0d281523c58ef60ae8f861f78872709a63103cc82a00e835e001888a10f80f20548f1604487da5ed887a88783d1044c75a2ef85165ed40f300181123e6849603c99225c8994a6658f16887836264d40f322284961f682ba10f803a0d7800603c8f160d29342887846e306976903cc2ba18c81123e6803a001888a0d987f26af82e64c18c1603c449700e835e222905e05440f31f980f1102deda1689e95101ceca3e443631f8803a0cb81122fba94d0d2e1c200ec82a00e41df2748ae20778349094c266188403b0448f9a00e403f723a026259a02100ec43e00e825200f840a1c98ef63c5a51600e80060d88ff223a9a050d8c00668180069dc83b20d8a75e83f90de856998e1019b425bd888a4d5875d094c03e05484a60948495129c08a001a77675d44a30a0827a0ea449702281120019ab652e9a0500fc00600f97b5094c006219974e4d59a068dc825110fc7ca0019a0500fc1123e6803d0fec212079931502edc8e0869da900fc82a00f803a10280ba4f6800651b40bb00e803e0ae840a3c581724f687ce331800622283fa1f680ba2fe83ea74743fb00181720fe80bb02e8ff1102c0066dc43fb21883ce3cba9ae1b3821241643d35af851d00fc82a00f41bb128a4fe394403f0ae803a054803ea5c843e1f3888a1f69e5900fc1520ae8cc600e8f160f4803e00183fa1f3888a19e87da7a9838e0e89e1e06e9d4e05c946d06ec88a1f6867a00183fa1f39fa60fa9ff63fc82f266f403f901a4aa0e6886a0f38f1606e888aa6b867a712a5769b98eea28f86b200f8a7e5cca64e52f85450fec63219393f50fac19a3279a610f4c1523c5a21e87643b76338dd10d8c88a6f743532ce8b8a97c4153001971102eda0604487ca47a403b00181123e8956d001cc760018c9a054a35a02e94f9001c00600e97663fc41530448f9a054432b3228c8e6ca41ab5c38c79054c0ba50181520d4803a0fd888a1bc8aaa3c5a78293683b206a82ba4d0819a19e864e05c8fea48ba15e6e28466335997a2a1a08906acaaa00e83b22b782ba05c8fea8579979054c03a0018ff20228c8a45f403b18e8c9a00ea35a05480ba5ce4153326803aa418cde05481aa3c5a21e11390ca0bf8e3a3398aaa0018ff23228c9a044808a1c3954a556955224988de2cea5da27e41ab326a9060018ff25c19b3a55f9b1e23783d1054c03a11381523c5a21e45d8c9aa41844e43280063fc95260229a8a1489a95054dac6100803b0d4803a05480ba06a4153054832a92e93c10cac32a05480063fc95624e5432b50c8153054832a93683be1ed80063fc8c8a02287e2719432b05487b60018ff20caa3a292e87de6aa89e252d432b0018ff255883be1ed80063fc8c8a853808a653962e0ae4153054a4ba5db41530018ff2054952500ec0ba06a80390c8cea69a3403b00e8f223268cba222835221997faa11875a3e284662e68ba63ba8e7653483ce74898d26e9816e31ca5fea6ba0aa0ae8a161514153333808900ec0ba06a80ba0ca803a0d881520c8808a33393c10d8c03a0c8808a33394750d4c0ba685432b9019a150c8d4b6054957d094c8ea3fc413392e9e2502ec1120018ff21f2946900ecff2001c1123e6800632482528d6803a02e83229eda0d26709406679813267b4323324800600ea35a5018bf2324800600e8cda044888a094a35a0ec80ba67083220ca92ca4b19a161d78b050cac1122fc803a09483b202e99c20c887b66798ede022432358799da68599ee3c582cfa679cfa3bd8089094c03a00181ab8f9973900ec1123e681120018c9200ea35a)) (q (ReplayFast.packedGroup 6 0x239913a1d3913e7708f32803a0721678082283ce2a283906144fceba44e874e44f807e7e28d3e19e8a0f134856e4b9819a283a01944fc4fa71845bb16e92e544ec4fe1d3511f0a09ed543bd3ea00193a1439dd020869d81438d0e2758821a76e50e308d822a73450d776e859e801506358080066584c1b08a8c1a15b85ba19e82827b64c1b306865e19a93f9306c1c21988a1f4ed8006511457b15e8a1d1d3d062435874e0648006606a912437a96230650df6068d0fa44884e661474f43598424188192001981a613a9126618bdea1aa59a813a6921f7808a5f796ee3288ca60ce8bd236d8ff21d38d0e0ba845653245b73798f7616d81b9435df0e41890d630590db597a029435d0d641889066f989de37689a66f8805e024a921435d06242550a390da391425d1c27d140d301f80d1420d06a72881761f2506f2a98b0d41adb366cb8f966ce50633af8eed16cc5b616c9f925fc9d9137bcdee53a50570019495410c29a7964eef3bb89d63fe8c79402c0066b54ffb137828f0a39e593fac19a3f8cca658997bd3f1c2827964fab60680065704fa76bc8f9300196c53dac8a60154eef3bb8f6a31ecc7a00198193dac9d61374f3300082b9239c19a27a894698684de718806e2394f1b1378eef20a9e593aeceba0ae4e0f657800657f48473679206131801e9018e89029cd9e1b99bca13188463bd80a63e18c6638394b13b7c27a017a5d13afc8be7964ebb22f947d24dc93687c420702782053acc9d260f4e2371f859a72949632588e21239df8a7c39f8238a8d7625a88e539adcae708822270b4e5b0e79fe5395dc7672d9cba70b9ca6394cde63dd808206e4e43258a062388c96e72a45a71698e21258c9622599cb138acd3e7e34b630a08b61169c5a6766859a76845a716c85a67f14e2376d9fe2167a001386df267c3859e76448e3238981537ec51a36fc5aa5bf840916fdf9276485be7df44df1379f0d36edf7e22b9e59360c4be130801e7f34c2b28185d252984c92e2cbb6a4b44df7e284de718400322f8001102c40a7a045ab2e285aa7fb859a8044b8b800a05a1689fe12cecc5e330a6c63e38b9a9c545ab16d85aa7f145af7e485ba764451b1469fee7f185ae766451b14698ae1689dc5146e01216e9da10e7e06a16e9db9064c39e3268f623c8851a30a8cce06492ea36e966a3c596d62e28e5e628890605085fe17e8d822cea01d064c51a30a839e3268f623c58f223978cce6288906306814217f85fa807819236e96d659a8d822cec81a2ce95a936ecf1a9ae9c01064c01a4c38191360c05e85a850a9f54d6f17e8f25351c56e17c9fd259780824b94cfb2e6875902ec0ba7534cf308a9da930ac39e3268f623c58f223c3851a38e966a5b587f25b48ed6505949630a95c233c80f256a881a9998f7933cd6023a1863e1db93b530ac39e1fc96d23268f623c596d63b58f2259a8f0e1468e3a33c871e03c808a56a880e30a4cf30e78c9a3d88f2230685190e7c7f25b49ca2813a9628e395aa59a808a52e96290dfc39e0df8bc1335d6823358fa23e796d9335d6ca3e696cd333c48e6284c7b57195ba3e895bd31dded67b289f27b34c2b659a5c1306d8a23859b3d045c01e0038115305df0e1369f8911fdf0e11f9d912e2e0d23a1970e2b7a2b631e482720388265db493733189352d8c0020ae4b3b2d184392b2d342297457b15e9da215c9d9915ec57a4e94ac708f823275847631d89c45278c9e272b822e70b46471919d8129fdf0e7649f8a36e9f9506ecd8206e4a633ef95a9295cac62e5961d283cca69a447ff0ce87fd034c04a0344a0721ca6c51fcc7f25a149fb89299d5275e3f667542270899c220879c2d089c22608c9cd126fcf965b547f35b48fa23e696c61b896d51f2d46e51c8f9651d476308f9ecd192c41a11d46470899c4515fd9f215f857a771451b7d1890619189de241805e84d98a102bc0ae62889de14646471f282ba191862e7e484d2628890605091c220b92da76489be4af8f76275864a1fca88627e87627e149fb0a188c25a1464b0ae87ca19293b5275df9262887ca4709c6213492da7649f8e24181420669e5a0a19f8637ea51e7e0482f71884e27e247cb1f2882e2759c627e49f8627ea8821d89d9127ec94624149df09d9e59275c82e1f289066289f8e7e49f867188de656b825676495c21fb84f27c3482f24187ca628882e718451b146805e71849bf17a8f31264cf8236884cd1f2df467e487ca24198a20ae89be7e39f8637995c213d9f0e16287ee58089de76447cb1f29f451fce12e3e296091f2c9922418a322858a2e27587ca7e49f8a7e087f276449d7264890628b89ea7e49f8e7e08de635389fa7c3987a419918638a47cb0ae9f926bb98a224181420989be27e389d63799f0e27787ca29898dd275ccfa6438a060f391f1264c90662889d62649f4626fd9b27e49f8e7e29f863798d3e35b896e69e91ba46f906245e90fe61e89027c39f8201b89be764859629b8e5526fc48e) (ReplayFast.packedGroup 6 0x867a146861a04e819a2888a3681381c5186c40a000867a146884628da4ce02484d21864847102800219e851a02484d2068a4ce186c8ae186451b102851a36f9ff9146c40a1469ff91fbcdfa070440b10285de933809219799d51c3dbce63d9b8d089c4fa08941a323b87ee3108c66068461b7b69e827a5861a7b3440b18980920ae865e675887a102870d1fbce3638188ed1c3c4721fc456b51194723e8946d102c65e67587f6000a24a3ba8ef202bc56a82a8199024c0921c398a61fb80ae10297dd02bc09234380ad1fbc70e02493ca62980020ae819a6298a3667798422b499b62b698291f9ca36784461b37d87ee76040931c398a642589de1c398a6425805e06480ae000809218681924259be6344a20e9c988463639f862c99b926ff9c0a2a89351186dd461f98619211e20e37689a636247f34a49d011f8e72680f47b750395791c3cebe02b461b18686162129d4604e979608089a62628ada1bb45a306698a502bcc7a02b89d6064457f15e861a070440b15e825a102428f7f49ff6168a031064cc164369fd102bc0ae0e7868102bc51a0708c7a764819202b8ff9064cf1a02bc19202b415f3558bae05741933e980063e7a3f65b540af02b84de0a38f19057c7b62688a1241b40af7e480021a0815e02b90427e1415f355a8869d99ee502bca6e6b7404b02583861c883a69d5403f17a870d000c00224198a2050815e0128192001803e02b857e021871e3c587e21fca9623a247f36288f161f88cc224181429a18f823e2a6fe368885213380220f693911f8c5f22138f8915fc48a211857e2138a0617b90de2308f8e3e2a1aa1fd82760a18b9a368a30e61b882d02bc0026288906057804a00f853e1fc87e20218ca202b95b51fce9121e2882e09d88c217a9869057c00224198a267581920019af2012803e1fc8f5a3978f162f78ea63d88c423298ca29b58ff285a80066b58f161c5815e6bc84ee27ea78217a8b9a2ed8da20229962133809e0258aa66b78ab298a8bd210f978e26b828610a404b000804a241484715fa686a1a91c915fc5f2211404b012800200fa16a628453f36785f288944c715f9c4d012c0026288fea00099d6012803e628814214f89fa3c58da22569491012c4c600f804a00098a21f8c4b612285ee1fd80863288f5a3d88eca8a744c700f800213b85ea628404b00f804a36787e202c84c51f8c03e012800217c98a1012c00200f98a21f889ce01289e225280bb02580ba93049e39a19fa5012c9ce00098a200f848a36493c670e87f60129ba1273c7e200098a200f85ea230a4ce1e28912252c82ea4449130e6a69d20bc82e7d147e300098a200f84ee17a870236045b327885b2723474f4399c45089d0e239a400300084e600f400300f800217082261d3478b36493ad1d3c03e00085c24b68672360a86a7649f926df8db9089cd9e011e8e69ad40035758002447804502ec72271540a73bd8691011c03e3ae8045012cca648c404702c867a4a5868212d91ad000c03e089800236785da011866a0a284c667f8d9e13180a63ac8e85011c03e00085da02e40032d8803e0008226122819a7e480467189fde02584ea3b7894619d8ada1fd9d92174a74a30a8049011df8a01180bb1398675011df92379819a27a856e17485d67df80ba47980464769f824408a79089c03e139822513be4ce67542272d88681012d8727df40030ae800201240bb7e49d927e1a88208a9e3102cc00a542404b00f84ee275403f7c3804a00f890502bcca2589407f08980b900fc0b200f804a3f898a100fc04a02b874e012850a02c804a00f98a23f889cd00fc91208580b2012874e62880861ca871e04d8fe26288142064800613494828c1819e71887e201b807e1e2803e7e4858a40b9879244c0b20128fea62847e33428d5a522478b6288e16361801a33398e500fe02e809a02200f87e102cc0b2012890502cc04a06480066758f163d68f623298ca29b580b21e2827e09d8c766b5478b012874e14280b201299d63c58f623288ca63d6a6d6310a25e1e2a0ad239c57a418478b06480063e99ad6687878a0968c751e2e37a6b78ab27e140b36758f163d88ca601281923288ff20018fa66b58a1e02c99cd191c21e76045b333ca02516bc6467a9404b7c388e6012839f09a9e59012c74e2398a0e0e7866219a821644e90620ae84d261285ae16c8e161e39b6a7df800e055878a13e8e2a0ae9b863879c62747804a6f8966264e894a25b896a7e19f822899392244439f198866a418827a097828a0a09d7e0e79c463069d81283c8e62d895d5239cebe2398a0e1728679283ca0e19e47f319b87f1283ca0e28782ba34f9d6a05c87f134fc74e23985c6173856e283913a134914234f84fa287874e1348e5601f90e64b984726f1a019450ddbe0209141283c8e644e874e1349d7e84d867a017856e17285c6395807e283a072450e07616da055239c8e6575513f44f859a7508236801513f81482367564f331679d41239d13a)))) (q (q (q (ReplayFast.packedGroup 6 0x64a1ce14242933fc96b907cc0de01980020098e6e2a28aea373850a03e817e070857a01993421cc41936298ca66f89939037c17e01980260008e76064856a07c8b0a03741f339c8e7637f8e3207c8f2a087c48e62941f317e98a5064c0260198e7639c817e0008dfe07c821e629848e17f8f2a9ae8d6206482b9087c87a18382aa7c882a507cc0260198e7239d800237f98a612385fa3ca8e3287394bd071d0d67f941af5cc83d905fc066a569e5905ac57a7fc82a9059e3623d7415f000a2e200940df62985fe056408f1fc82b9019c00208799d601980de057802667a98963a18a9237f8e7e3478d2236585860238256142408f04e872a0218b22142808e017810e2fd8935057c0de019802617f98a66758066037802618388c2096800208780861ca819a2908a36057851a142415f37f8d8639e8dce2a48bf640440df01999d6087802600080862c88ca203799ea7fe87e215e40ef0c38d35037d9d6019802605a98a617e88c215b821e07c80863288b221ca81ae22284d200082ba7dc81c608580de03b82920809ca20578192059817e3cea9b614982b67d1865a11f9089071cca22c88dfe1f2815a0718a120948f3a3c8a2ea0be8539094c252a6d41c782488fe2c4416b675821e0218ca21ca81ae00980020718a42288851a05a9e59071c08654081361ca871e8248d6207141f306b850608741af019821e009800214294be37f8d866eb8e79019c02608799d619780020ae8e867fe866a1f28dfe39f8d9a63c81aea3098322748ca63658d2234799ea140808e2518a4e1c380661fc837e052810e28e89964b881f211a4503009821e675865e00082ba3a19ffa19a87ca37f8e7e36698f206ba8c260c97e622f88a61c781367a0850244f8e21140c13a5cca2121ac926506bc9d2329a0ea2a68a3619799ea16a817219a850216e89521e39b6a6e482fa89c81ae56a45bb21185a516add3e6e39cd22548f31161d7f262945338199cae25aa05d094d6b631c421f00980028b28645056c15a0878251057dd4e74f815e7594193616a70e0649a4e29f8f063508d4676a451b017818e0be98da54b449b1ca81c604d420323488d6126415b1619cd1009c0260008e0a0568202146a686232884e14c451b0568002009a4ce146814e17d8375146c15a080800200985aa13487f6382848e8928eea3bca36a0aea0aa52fa6ba35886de146985916ac202168c9d60648c79146c5aa3c19a4d094ddaa088a025080c15a0008026080a68646ca4cd080c002009848e382815a60c87f60808c5e330a4ce46c85c63cba8c619c81c20dd993a2e68bb68da8ca683d8d6613e89b62c08e5a4a78fa5080cd56a52415b67585a205680020098e0a0ae8762142872a1c780865408ca2080814e0238252a158a0a2308f225ada31a1e78d6282786b238d952e60042030218ca25408b221ca8e0a16e9f721f8862222a883614682011f8ce0a24a476305686471688192a4445bb7fc9bf218845ab6168d3a3588a7e7f4a03276a808216e4587753822e758452308b9d81140c8be1d342fb007a26d09bc6467a9420304d871e230a856003802e1ac830a1b0415f1619cd1056c26e141800235580263828e36329815e09b99d60be8202094815a1f88dd9080c002009815e09b99d60be82ba1f2820274742fb050805e094818d057d9d609b80020098e0a140a20a329a93a05786660a58e1e293899a376415f009800209b850260c8e0a882815e675a93a376899a31382fa63a8c5a276a926148421f08e821e76e4253382a8560dd8252230457f5488621146cf3aa6d440b6e68b0109bc002355802667585a2425a912021872a2c885aa1469096a44872a0218b2216a8ca2000802638282ba38d9f72284840a15f88aa09b88ca18888e915fc8c2218829d102c0020098e0a1f2840a23088ca5ad9529146c88a14687ca0a9814e425851a15f837516ac0020098e0a4059ff26fc8e362308622288825a89a8469168cebe675451b14685a28098ac672b45a308d823a723457f15b9f46196908e7c39f923eb9c61146dd4e2b19c21102ce0a6fca856053807d0becca633d98e9098c2b22bda459080c172728409381b9e360bea039009c40a009851a1d8857e02482620804093024802610298a614680868928ca29188b9a533819d15fc8aa933428f0969e59098cd320a341c78c194825224027009840a6298092000857e675826209682563308c5e3c5a24a14294be9e08b9a2ef8bb69ce89ae290806e44a8f5e1cca1228f34027146840a629800200987621688a2228d820215e85aa04e8852071420300098a628d99b28928e2e38c92a68da40271468c5e330840a629800215f813a9338f168928bb61688e2e38c8a46a1d802610882011bbcb9a1bb47632138615186c64a1d89ea5146c51a675840a1869ff9146d9d6102851a18545a310285a1186c5aa0a388aa34c451b22a9e59102c092102866a19887ed102c40a186851a0aea4ce211c8ae1fc440b10287ed186c40a) (ReplayFast.packedGroup 6 0x8834093024804e00980de057a4ce17480a5057c0de013815e19c815e037809200985d27e49f7e3dd81676bf80065b5415f037809219988a616f9ff9037c092013802605780de029c0a6892415f0248026037a4ce17a98a5037d9d6024804e00980de0578b3aa1a88aa61f415f03780920138026a449ffa1e2810320b9c561c085bd037c0921fd804e009848a00080de213a86a3c98d023559986132809620b40df02487f6013802612280020378ca638c82ba62985ea2309be27dc845672880ee04084ba8a7a0aa3d7a9b65408ea68a3842e0eb921d040c4561cd40ef1ed956d037c2ba41a9ca20609d1d024c026367800237f804e02485da39f85da6f28ef6121a2b1024c02601398a6011cd9e17c8045019cd9e1c28606867404f00984e601340530148d51013c04e01980260008f16892a4ce9e08da202480de17a9bc221982a9037c1c213384c60078375024c002009804e019a24a368848a1fd8eea82a82ba3c5a7829a1a59a9a984ce002801e067a70d023cd9e1228e7621f4067009804e019808e2b2802613c800237f8d9e01380660238e823c5848a62997560248f863bd8eea133a0aa67f4093009848a5d598a61c0988200881de67f408f3c58026367800237f848a39d85f21818f2a3e18d669ae8e322e68bb60ae98aa13c89b62c0816a67740670098d9e0008dfe013848a96680568e38e823df988200a80865408ca29938d628e0404f00080260139316019808e7fc84c67fe408f6758002009804e4c580667fe84f20a788aa0239daa771859276d408f023a0326dfa01d023c596163a059019c48a37f8d9e5c397e634d404f675808e01982ba000804e3828e2e3818e02187884a20d9bd26f880926778a9e0c388aa93b40930a1827e0218ca24e481ce502404f00984b602384ae1228002013809213c88aa0ab409328d8e368728d62126408f0ae80020238e0a9c3408f01987f600984b6122800213c80860a9950232880ee82a833235888fe2e58409019c02612d800237f848a181853e62999d6013c8c21ca80860a19502328820282a80ee8c1a6c1009c02605f8eee009817e168402705f8026037804e019825e41e40670008026019817e037804e0238f16080809209e8101024c002009806605f80de013808e0808f16024810319e8e721788f863ba80ad024c00200980de0139d7e198828202489ea290815e05940930008026019817e0239d7e824a2e235981c2802816a071408f0a28a362c28e7619e404f037817e040867a0378002013983209a808d013c102037817e19e80de13e804e08080de05781020198f1633080020098dfe089848e1e39b6a387800e05593920248ca638c83d697b8b9236689b9024c0663c5810203782263878cc2009878e05593926da9a9a003804e0a8821605784d205f80028248f026088d622a68bb611b8f860d7838e1e086c2095816a024a05d095e0667fa9d6678e9cb281888f281e4227040817e38681c1064dafa00196d105ac9b22589ace6c68fa26c4404f0198026000810201380de3c08ca60a68cc205a9bba254416b05780de0a5829a0098002040804e3c089ea28a81677609ed27a59e827119eca1679349013c0de0a682962b8806605782ba00080de009a0923c58d623d78ca235984d21fc878e2ca9ed27a09c467b29ede7768d76013415f13f80dd040c0de0198f1605f80260008e7619885e6178856a3e18b9a2ed84fe0898b0a2c38a2a13e89b5037c06605f800200980de0408d8639b8e727fc906215e850a095a78d040c0de000815e7fc8102142894605a41030408ca603780663308f16000802637f817e0579ff26f8a08229181663a081920a38dce070856a4639fd27fd859a8078f7e026842292d94c63018619064c0020098dfe3a0a0ea373415f037819214289460574193037810200080663c580262908166057860e3e18dce2e68bb6404415f0408066000802605f8e320df8e76084848e35b410300080de0579ff2040850a4b3816b05f88e5040c0020098dfe0578e82037810205f80663c5816605a8dce07080027fc8a9206483a21bb8f850e8ca9204e8f7e026864a86b83a22479011064de827a985727a5416b057817e0378192000415f04080de057850a4b380de14295ae059817e019861215a887a05a928a11d416b7b385227a94103000817e0378166040815e1428276095816a41841030098066037816639d815e142810209d830e7b3437f184886621e88720aacfa602281f209bc0063e896d107cdafa5e39a8252e99cd059c0020378a3605f806600981662c2963e39d81937fc82a9059c00200980de28d827e8b88509037d8a600997f203781f205f815a15a40df07c80de0198f1605f8cc2000802637f819258f856a01f8d72059856a01f8f4620a826e753895e3a442ab15e81c107cc0020098dfe0198cc23c580de06498a607c817e82497f277b94be0aa9a9a7c8430f4a79b126cb8aae6d041f303780663c58cc2000802637f81f23a08d86)) (q (ReplayFast.packedGroup 6 0x9ec27a1f642a36a094de6b7428f0689ad509ec192089953a08981a21ea8c9a6309ad605e96862fb99ce0b9928e1e683de030978e40c903a6b391368c7a7b689e974a6b7808a2e084468ef42270248191068c2260688f0a06442270688c025878c963368aaa3c2a35a8348226001827a0a383b23c58a1e6b39ade0a881b2901825602242a32879ace6b782ce6a0428f08980060688c968dd8f0a5e3427b089a0d232581a28d68f0a8dd8c0258782520ec80063368aaa2879afe6b39ade2f9840e0228202444a3d2099c72660642270688f0a0899685095c9262f98cb60ce8eda309a53d089cc960688c02587a3763c2a35a83480663c58a1e56a96965ac82260228ef69019cfa0f09669089cbe606c8e8d078d0a653a41a3068822607890ca11881a9089d496078c1a207890ca1188191078c1a22bea2b609581a243284621f681a22bea2b65ea8bc62e68b8e432844e1188c9683482ba0788df2585959259d82ee3ad8cb60c9836e3b58eda58e41e33c887aa099a4061d6a5721f7876a8ec822609e91f659195fa07896ad09ed60e57a81e258842279d3813a562815a563822656742671ea826609e8f9a5b0427b09e8eb63e6963109ecf9a58ca8324278fed099cf9a56c42573fc90ca118844e1ea9766094c0065e3424f21c8f25089ceda32b907d080cb6e3dda895073d49606ac00654e41a306a81a23258ade22d8ce506ac1aa0739579077c2ba228824506ac1aa06888b60aea50a09183120b99dc9073c1aa06887aa071c8b60aea50a091946a10b4073114807106ad4965b481a2834962a22da3529428b9a10b96969cf96b24ed80c232b82ee3ad96d63b5836e0cb808a1c7811a376a47671b41a3325a0d232e81a22958ade274961e339a2b65748b8e2e58b9a84f841a10481fa8aca51a06a41a3068800654e8a1e83481a207180c200187aa63099ce05c928d071c0066b341a35a19496068a0d24ed969629896b1068d4964ed81a2064a0d28ad96962aa8bf2024a4ba3c5820e084926e5ac808a092832e190824e41841a352593b60688192030809292e96b25ae808a32b89262c587fa4068b1d068e0d25a5417f3b5922905ac32e3b6833d057c5de19e415b5e18006568414b4ef80064e7413b5de800656541270ec9761042ddfe7954103341950d02ed7f204940a745a8ffd026ce4e5564097219966d024c006019cf9a5b5404f321873900fc22e08e9c11009c2367334003019802600f8002175804e0e7867d019cebe000404f00084e60094003009804e00f86e602580a6000806667597760278092099814a02e88aa1be98a65099209025c066009803e01386e618084ee17b809209989126294067009804e00f86e601980a60279c3a2524067009803e01386e618084ee0138026019a59aa44878a20b4067019802600f804e1b99776029a9127fe87ca18f872272380be03b4067009803e01380920968065024d8862304067009803e013800262985ee4f1920aa6e882e20c9985013c02613c804e009803e0278092025a71e01999d63c5a21e0404067009804e00f809e02480969c7871e1338da23698d1e0218b2204d872a33194a204e80027fc848a8139ffa1f280665408ca2a1d810a2c48a96319989e05688c2026883a88aa8be2d39265056c0ee22a9c7a1e89ca203086966c68f966c7410b86b8bf65338b45040c3f2264409700f828e024c03e00098a64a68025023ce4214c40770019695019cdfe880404f009803e180860a13b804e00984b600f860a17b800202198a6540965266c80ad013c02600f860218284ee18085ee62d88c100fc02600f807613a8066013867501dc02600f809601980767209c3a36780a6a4481027fe407700984f200fc066013803e19d804e019803e009878a01d8092023882e6f2a9128e38c79024c07e1d388be19f407715a87ca8e3869100fc026139800200f804e023807615a85ae5e985b1023c0660009ff201384c602493f901dc066000803e013802637f8d9e3a08e7e8e380566209ba228d8eb100fc0261398066013800201f93fa15a87caa58803e9a984c500fc026013807e15a87ca8e3a962015803e629406701d8026019804e139868101dcebe019c066057808e6754067222815e019804e00990de20b809601da4c26f99be201240770098002019815e222a59a437804e1f2882e025815a05a9be662985ea230838a0e6811aa4f810a03b80763298a122829be23c8825101dc8ee31080764209ca2842842d05ac5f2629415f00984f2013800205799d615a85b201f8a362c28e76068415f013800296687ca16c965201f40df1f3946d019c0020198026364a20d024c5b228d81a1019c4f6009404f0248fc6013802605a815e029816a000804e0098dfe3679c82037882e31e8066661416b013815e023ccc2009a59a3c587160238c5e281a24a31e89d62e6882e025a755023cf1696680260008dfe181808e3e1a6ba31e8ef678a882d057c04e02480261e2a912277882d037cd9e) (ReplayFast.packedGroup 6 0xb9840a05482a20af841a0ae42bf2f8903a8c782bd0a8dc3250c40bf05483de102940602281366858be232097ee02fa32229a82d22b48ac267999260a8889267b440b1088cca10284220f7815233287ca1128477000846b1ef8251112cc8233287aa22da2aa0eb897a1c7a911093c246093444782d86b5108ccca9bc441b1f49a71104ccca102c7d6100c0020fcc7d20ae43df81387b5054c1523c583de42f43e70019c326a043df8138153332815267543d700199ce0afe27a02241531ed81520af808a22381521ed82be0228f966849bb609441531128cca2108d4a8a2a97e8aa83fa3a187b67fe82520f59a164df9b4e49681522ae8ab26c788fa41a43d73e588165d69b4903dc44a212a29203d90d102ec4aa02e8bb90cacaae0ca404b1ca804906bc13e06b43a3245898d058cf12058439f17c8ac90e2c06614740f301980f107cceca07c415b10b8159081c5ee081437f2ec8c1d0dbca421eb4353019a2c5076d8e207642d700b82d50cfcb2e6d742cf3cd8cfd0aac1fa084a5e5099e70e2829825094dac63e59ac1093c7c200041f324299a9045e8fe14b9fa6045829d078d78a00195a5068c00656a4153112981d052e2a60fea39104ec4921238a3e4be40f73128b9e03d4127093a88a084409307a9251019c1260248066068813a1188fca10b8c9a1f59416966889e0ae82fe1db8f020c4824677b82f2152413b01981260688cba3268f161f588b622782ba33882fe2e39a3248b412732680920198f1600181a21ea81268f9a35a04e814a05481ab07c8089054c1a2049809201987aa326a35a300816e078815206a41e304980928f9825106ac1a24028091052cb22300816e2aa8c9a8d6800632e8ef6936a3a29e0a08a1f78e3a2488a863668b0606d8e822608e1230c83ae0b7814a32383e640ca15a44d98468869781052d43a5dfa65a6b4413b0018ff204e83b219b9a42673413b001979218e82a9049cc9a024806606887aa052a3ea049a2b69428aee11387323c58006901a3a29e087de38e81e20998c8e06a900e5d8813a4219781099c00654c9ada546977d078c0066734127326a3ea3fc81e2099a2ae1cc82ce901a3a21f7833e3ad800689891d6049433f00197361a694e9078dd3a1cc414b024800601981a21ea833e119a50aa108ff21f7814a099869a078433f45b8065054c3b29018a1e054808a8c28b0640c82a6856a3fe418415330083b20018a1e195a30a6b790329ed8e4a83c892e8568c3e39d81a68229062611881e022414b05280065df846652a815204e8bfe895430f852808909ec3b2908a246611426700197925d9953d024c0660688f1602482661188fca326a59a0bf876e3c08f565218e82340a709099d68609e806602481a20998c9a8d68731099cc9a8faa35a74ea4da58a95aa5a8966a525969658083c20c982660c7a2b62bb96b109ec0660248c9a8d6905d099d496064a4565ae40930ae80920c388b6942827a4ee409302481a206680663c5830e6a4a4260cf824696682664bc817a2fa939e4ea851242c426750588b69428312222888609994950cfc066a58830f2879686024817a06880661f68c9a63486f22aaa4061ea830e0cf83529fb889643aa87e580435305e88660a9a0d638ea5325ac433f01987da0688c9a63495a90ccc7ea894432b2378bce24983510c3c64e4ed42a721997ad0a8d9da9b39a890a3c0066bf41df00199ce54e8d7e6a0404f2f3804d071d066692409306896a1019c1a21ea8066071828e02498561188fca10b832a2c581de32687d693d876e0ae8aaa09181820bc82a6237a316456916244b904683e82a2a1742a76c89b0a6a38cb227183be3c4a82630d42a30ef98ee3379aa1077c1a20719b35024c28e02481de6629465077c1a20718092517828e01987aa32687d650588b696294360ae939a07794550a3c192071c0661ea81c6326806600181a20a9a35a0a88ff2942844e6b58c8e00187aa54e978e2fb828e67342a30a9806600181a24029afe3228b16326a3ea8d68006068953a10f80e245399ce917978e33784020a842cf2cc80060ba8ded0a9c09228741df0ef81dd0a3c2e655d41df23782ea038a10e43d40675b4806606887aa50588b68d4962a9428bc610b8eb65a894960bb9419019c0665a14093024998a024941602481de09e842e06882160c488b606682ba091919a0bc9cd909ed41606896a60858c9a22da4f658a819a578842e5268312962919a0bb969a03088de705898e73a41df0249416024821606887aa07787d632688b693d831206682ba10ba58a2aa824605e8c8609994968f683ee4568c2e0ef912e54589fd099c2460bb9cdd077c09206887aa6ca81de0689b2a0248216326962a22d83129628eb652396aa5a482ee32c8ed6030836e0cb96421c7811a70d409306480926bf809209e8c021eaa3e605b96860a382a65e383b28c2927640f9002300816e2aa98c26b3808a65582650a3c0920a342ab5cd91ea05642a72b9978e1959add))) (q (q (ReplayFast.packedGroup 6 0x30c838e33b419700697564d68f963288c7e4e140372df818d00acc9a9ed401b00a933e329801a00d9272001932e0798c7e4d6930e06384c500ac9ea1488212233801a00d802a4d6934e326a7b64cc88de49c80064cb82ba1db9416065818248f810e553924d148ccca5d581e649c451b22e8425131c21223388d642a44837d09f621b19df9116ca3686044370d6884210d44074c98367001926d0b8c7221c983661a082e10d9c7223288bfa2c8a35a6758efa8228d9a89243071f487ba1f196590b8c34e2c88bfa3be83062f08d9a1c882e201989f90c1c7220b880664f342e30d38bfa2c887220b8a22a12e87021be8c52315879e5c69be90b8c7261c88bfa32882e20c183666569bee0e4899a2d643671c887260b88cc232e88e10c1ccc232e88e23769bed0b8c2e224182e232883063c897be64743070b881f22c88bfa0d38efa2f089423488d1e3458ca28208042120853a64742e307c87221c98b222fe834e9348d8a3be8bc225082e23488d1e3288f3a0c1836e820a3ae2d6430707c87221c98b222fe834e9348d8a3be8bc225082e23ce8ca20d9830668f91d10d9cd223478bfa3288b220d98b5a28ea1a6a6da70e27b43670e383928e68fce31e42e33408ca22d782e20c0838e0e4a1fa3f397ce0d9869e31e43673488d1e6099aa613143072fe8b220d38eaa4bf8efa3488d1e9348bc231c951e25081568eb41f31468ca20d387261c88bfa533a5361ae81f20ae845a1a0836107cc01600686ba0c181f22d7851a10187220d944073b18ca23c58ef63e084069938f023d8451b1c8851a1f6436733584020d9451f3288f61146c0666f741531c88151145c55276242ab731856676542a373d856679b41538e38cca0a8815272842a30ae8cca0a88002091a38e72880ee27281390a8c2a28e38cca0aa42a30a88cca8e39ca10a8c7d68e38cca0a8450759a87ba58a450362a9fa661644f3794855e79b44eb1f49e59135c62e7d29f1e1669f05133cb22327818a9f744c7609a13664544434a49cf5102c4426dd43fb10283fa58d44b732782e1039e436039409b02694e1104cc9a93da58a2c142ab728a6f20aa841112ad55e10b449b322a3da0bca1110f7c3de55b42db0c082d906fc1be203881664d448704e97b511fd6e65b88dde65196e911dd5525528db27bb446b67896b1112cf9652e9a15110cf123b987fd10ae04e72842530949ab5104c7be6ad403b019884200e440b0fe95ee20596550fec3fa201882259c43fb57c880e58243e711888c10f1cb7241d43b77949c3e1389e690daca9a2a7893a88942d326f96c509ee8f668441e709e8412079427b07981f7a588421079c42e2f280be0798f1690981f601587de5db827a68a99c20ce8eb6811427b01587de3c5a4266719a2e0bc833a0fc8db507dc1e63c5a42610b80be07d808a09ea5c2202a59a413905240d90c642d84d668499268f1872a5fb427b5ce969e5f041f70798f16909842e508808a07da5c20ce880a4148db68c787be684934653e41f702f973a6ed94b5079c25210b83be0799a161ef9a426de41e707983be2c58c8232a8f122068f9668482aa0bca08609e8db640c90360698b86488910e4658f7a27099ae38e8a662aa8a9e6d241e702f813b7ff97c502fc1e605480be33180060a3813a07d83ce21a8f2e0b48b222fea4ce95d820e4988d790b4c36a05480063fc9afa673a3da45890460b498c10dac28e02f81f60548ccaa5c85690a3c36a054828d0dac1520018f966be41f7079815207d42d30bc84190afc63665841f70019a81079ccca05487421f6954200041538138151029c84a029415302f872a079815202f844233281f60af8fba21288a60ed42bf02f81f60e4815289c844245a86aa0af88b249984210afcccaa4480be11081e614582b907dc0be89c8cca07d889a0b442ab11a842107dc0be054a272110834645a84361aa81f622c82bea4282aa172874609442ab332808a0949c9a7fe41f7332a91202f84420d1928231282aa10d81fa4f5821245aa23607d804294d842e079815289c808a10882522a085165a799090aacccaa4481e60aa80be0548442332808a91b9ff90aac0be4a08c6231284420d1843645a82160548cc6332848a0da809e0aa81fa2cda75694d8c060e5842ea2b8b0e7799ef67ab9c6a0bc84e25fb43b771583b691ba9110edc15202242bf1758369079ccca1f280be1ca815202f82be03f970a0fe844289c83920e981e62f6937e3e5936d0afc0be89c8cca0af82ba22c80021f0833f1f499c10afc0be11081525c28ccaa4482ba0ed928245a833e3128c620af43b7332889a00087d2108433f110836a3f342d311d84210afc3463318dda9218c063768b7236283b63bf956626182b1079c34633183c63ab842a1ab81e63468e9a0cf41531c880bf10282be332815202f847a11282d24c083e5112c40a332815202f9d09102ccca02f99d50b4c0be07342bf00199ce02fe04e33280be1f582a300083f210840bf0f780be) (ReplayFast.packedGroup 6 0x3a8fce4b6829d03ac4d203f827a13a80db134a4765b4405b006802200c87221159016050805a03680ea8e4a1a62cb814a1e486a604a9bee0b5412b03f836e0e983921c884d204b9a8630e8d022d68ece00b842e6ba9bfa1b29b9d016c4d23f392da0ab8a3663c9a01008c72213482ba6f4a70e6478082016a1aa04b882e04a820e87298f200b837e13084ca96680226f58efe1ac8bc27d083961af9df9083c4d20aea70e6479bd2016812e1c8845628d809e0ab8602230412f00680321c884d2036804a6a18b2e6a998f104ad8aa138882e1509c59016c2ba134a70e647808262a94fe1368059020e20e9168dda24c8a4228da0b1016c4d20ae94fe84e991e9c387220d798aa3f3965e03f839204a97967c787d20db9dfa0839d8e7d386be0168d62020812e2319f428748e960ad8ece2cc82f5027dc56027420f6919f45052c01a0e490a1049e18e6bc41130a89e59037d7f61f5812604480de052806652086b685c86aa3a7a38e3d58ca210b9a5a22c82ba0d18549049c112037a1b23499482a5b411300c820e0378e6646481261b6a16e05280661ea80f60c588b61bf82d20ef833a32881110cecf566ec8775049c1264d0420f052820e0ae431701981526db420f146854503dc06668a81526ad40df037814a0ae88b610940df037831608388b66ec801a050a1b27e988b285b819a520833a0f680a203d80850ced392521420f22c820d0c5c8b622c814a10882b9083c14a0ae88b60ee40df05288b60378ca23d5a8ea22c820d037c0de0529a0e0198b2a14ea8ea3418d163d58c3e22c889a0c483160ce83960de839202187229d5a915037c8b605280662268056122842e03784921c88346781906a72897520d980890d1c2f272840df0ae814a0d184d222688b222da16e01983ca10780a24b68046066a5ce23b856249180de4904493226805622d842e10a82ee772448b22c88b612282b90d1c8b222d82ba0d1848b3288f56108d092a3a434722680660cec086661420f42482b9052c01a00c80660ae87d63d08f523d2824622d833a0528e0aa05a16e9a98a0a38d99322e4800e464820e029842e2ca889a0d1872210a82ee6e79a3aa6d43475d49e5d052c4221c8a1ca1f5833a0ae824601986ae22c814a4b59ab61a29a65052c42263c872a883889a22c87d6576833a22d8032019819a52099fe132848a5d48346028814a689448b0199f12777998510ac06603b442322c88b60ae8f4a3d4922653d9a5a24783ffa37842d0cec89a015833a0e8c066728433b054808a3d2833a1f5a1ca05486ae22d82ba091889a0d9c0be07982ba01583a21a29bb60d9a7020b78b5e52d43a302f9ac62099e5d0d9c0be0ef868aa17a70240c8b765f1433b019833a6cb8152022433b5a882ba0918f4a1f580661ea9b2e6a581e602f9bb65e795520ce880a4778b5d063d26a4b740df06380de2ad8ac26cb418f6d087ce2b39b2500dc0668b040330d9932600d80660ae848e005803212488b222680560ff92d640a818e7fe848e12283a10ffc03622680561f582ba0918066108935605483fd108c68a4c243ff4bd8f964bb40370ff824222982ba123a70e645a71a00d840249b43ff0ff848e12487964c243ff09082ba12487ba0ff9f6500dc01600c80350ffc3fe09082ba1ee94010ffc2420ae87ba1239f250e8d3d607a8611090c42a0e894fa090973a07d9a0601982ba114a50a4f899c258a831261887c277643a3090973a07da3e6681424310a824e68581f6681962a0ec842253e832612c94061318c9209099da9eda0d267b8b7a679424313181f668183fe0b7a1e230c8d6a58aa2b62aa8bf232482ba0ec842253e84b25018172030824267b961e06683a2706424306c82429b443ff07d9a061318bf258a83b210894fa12c94060ffa3b6679a0d258799da3ef99ed0ffc32607d9a0640c903a856a31e0ffa6563f581a667ba0f267644c758a82ba0ec842253e84b2501817240199f912cd62a0ae81f66818fca118985667e986243299da2f599e62378182486442307d9416681424f07d9a0610899ce5058422673a38e77541f710a81f667082ba332824e58a41f710881f6673442b67384230019629084cc463f9402f10a81f600b409f12f987e02799fe6458a360ab412b03f80fa09e8dda62a402f00b84c610a8152115851e2c88bfa148866a04aa716330842104ac2ba054812a084960e57a961212c971614484cd04ac2ba3329e4a0938129148c51e2fe802e131842a1ca82ba0919bd22c88152332a71653f812a09384b1147c42a0799629133c8a67f244b334a95e900bc4c605584ce10a81520ae824600b962a14781e5055cf22a34402f0dda6a600b81563c888a61e7a1d212c86b1133c4c610a82ba09184561338522609a67e0a7452307d9fa5133c01a0ae8246131848e1ca8e1e03f80da376827a61685020509ff21b78f2214d9aee32984ce3d944c7966842210ad64e68142133328429065c472109401b4dd8196233801a2fca50a)) (q (ReplayFast.packedGroup 6 0x3282420c981720b987d2106879a40e91526c640cb0ae807202c81728348f0a09082e61f4841a40e91560328bf26f698d65e640cb0ae82421f480663fc83128f69dda11497c102cc07200b82ba51d947202c93c211493e294294323fc83be1f09a4209040b351c8ed683494522f982ba0c982420b987d2917974a55d842e4068c0e2fca7465879461028c2e6090407300b93b65b580665b4941602ca0d21d780ca1149bda4f8a50a93d966a02896023ee807203c85ca021899e91d811a7219cbe1d29cb1032e0d25a594161d794962fb8c9a3b593b656a83263ef96b25878ade2748b962a6996a0699ab259a40b3505949600b80b256a83260ae818e06680ca5a894165258c9a5b4806603d812f2fc88be0d840f72228df29158241032d6a2326888a019a50a9628df25a5a73274140b300b819a0ae818e5a88c9a222806611493e2942a58a104966a37c96969cc9d12237960256d9701029c2ba09096c61f480023e9889a3e982ba09096c61f4805600087d6002872a1c78695028cade2bc96b205f9695020dbce6f585426f8405f8348e35002c05e00288b61f5808a226805679788265f1880a6b1405f00288b61f5a38e05480662269ab61219e5e2069b71002c8b21f581e60378ca601788b6083a04e00c82ba0198082002889a45a812e07680a23d2944e29083fd028c1be253400b00c88b600280b222680c9020c05e1f588b6079820e81380660ae86da2109ffa03d8b4a661405f22d87d6212916a01780821be86a9020c2ba09188b681381e6028819a00c80a601987aa07e86ba02041fb0ae82461f588b681381e601788b2028819a3298032029806a01b820e01987368aa84361c484ba10a8c6a31b81fa084854a29282ee12a42133d28ea202b405f22c87d622d81e6083884a18481fa185821200c80a6017a04e0198e7a3618fcea4442131f581e6028819a22d820e0ae8e2e109420f00c9fa686c814202980a2345a212002821210741e722c87d622d820e07942134b68436132420f0ae83ba1a1884a9a941e722d938906fc4be5f583fa13580be06f9949076d73201aa212986830a04fa9a1039c4f2796401b00680e5029c01a02940af00680ad075c01a12941cb0068249058c01a076414b006905904bc01a6a9412b0068f25045c01a46740ff0068dc5036c01a86940cb00681c9027c01a993409b006a29d013c01a8da404b006a0a9010c01a34d403b006804100bc462019802200b866619a804a615804e026803a0279b0660d80ca3769b4a36c9cb20a5a4f500ec2ba00e87c23f2842e008802e199804a013809a0ba9856322866a0279b066d39b4a60d9a9e36c8c9a3b5a31a3a981d5027c03a3f2842e008802e199804a013809a0ba985619a809e3939b1e6149b7a36c8b7e6519b39027d96e66697de36c8b7e6519971026c09a55f404f615802e199804a3a1803a19a8dda0ae8fca118806693d8b7e9cc828a0a59efa7bc9c52743896a0609b01012c462457403b118915e2df98565b5802e1998fca10b96025b496965a8804a5ac402f00b803a3f2802252780660c4a832780802e00e96323f2802278980660ae87ba59c88320f9403b00b8fca02195c2615802e03684623f280863769eb200b80da3f2808610b8b1611880220ae862e58096d2525a6da5a580a23b580ca56a832693d8aaa2bb846900bcfca021842e118806600882ba8d4a4f62df83e62ff8dda2aaa7321f7803a027831a00b862e3ee979a5e78dde25f402f01983e61f78fca10b80221188b7e8d48bfe0218dda93d8aee9cc803a027831a0ae804e00b979e9f993e2028850100bc42e0ba82ba060802e03ac7d2090404f6cd9b1a6d28182032804d027c47655e403b01983e61f78fca118a3522ff8b7e93d8aee021842e00882ba53282ea0c6847e4f880a200e8fba045809e60b985260aa31645390c244d816229d9805012ce4e0ca402f787904a75340231ca8022570802e03a8cca00880be012a91103ac022505802e56fa912813804b8e3808a966a96201296de5f894ba5f6404b01587dea58980a0ae87d21a285121d590ce896a5c25bb402300b804a00894161008f6a728405b7e19faa1599d29012c8b2008c4560ae872200c80221ea8066037889a01282461f58f4a015805a0208b5e12d839228a82b1020dca210b81e651a9b6d016c01a72884560628a4207284b6121842e079946a69a840a6ad404b11597d2006802222680de00c872213484560ae818601280fe0e483a60e1827e5e5a3922cb87d60158ca610986ce7e99a563998b5e3b182da188a8863158de9012c45600880de1c883b600680321348dda30180fe2bd8ec20ac83c6a4780826a98b362cb83426568d8a3748d5e0848b55008c4d2115804a37680fe0088082098402300884d201282ba609a72a115961a230404b006802200c82ba03a81420169aee04b80fe8e48b2e012814a04a965e7c3414b7e29fb21579f5504bc4560ed412b134827a1f480d903ac02213484560ae985a) (ReplayFast.packedGroup 6 0x5e380f60c680c90a8c2a20ac82b622f88b662942b30ac82b7382993201c42ab0aa9f910acc0de0ae82a211042ab7ce854e74d42a30a582a20ae80de22a9bf267442a3229829701580710a3c632511403b2ea8ba22cb803902acb962e780a909bc26e764427f7e19faa1549f2d09edc5a1549c7109bc51676542637e29f321539d2d095ce068d7989d05ac0663268169093ce1e5488e1ea34a1fe14b41df0aa9d9105ac1563d840472178045008c0229104163222816904ec022302403f198816100ec0aa00e40270099c6a077803e70a402704e8025092dc72717855e71842477949cf61569e5908bd68a02f9af5014d0fe014403f604803d089cf8667540bb21a80b9054c30605487c21ec961507ec1fa646422351080be4ec42139b999d5083c77ea3a42033d58b5607ecca269641f71ea816603d80ca5a18dd65e341f3013a8c5079c72e1cc839214241df08b8222707413b08a8139009dcd608f8025042c47204241cf0739e05042c10a772416b05a80a5076cef61c641cf7e886c67da41c77eb9f6e1b19e0906fc04e76b41b3019816604941a701999d505fc06642e41777c69df21b19f0905acfa206440479ee8ef6011966d059c26e0198f91011c34e1c687260114153584800666e413b6049cd60869d5504dda7e001966504bc2ce64e411b385853503dc0f652d80f255f81ce6a483dd03dc0f255f824e03d808a415953a0aea962966805654994e21f787ba1a29c9103dc0f255fa38e07340f33db807303d80f201c8cca72840f70ae80ea03c8072332800203c807207d828e054808a33287d604e82520dc844a3c49b7903cc2260599afa3e580c1038e9b618940c301c804b02980e2030816604696860fd821601986f22aa80f26b58ade6b7820240c914e01280363d68f2228a9a820aea1264698c8a032404b08583f61bc8ade6b781b28349ace2aa8c9a101806603d80ca942950204b8466064817e0958f6202282e201240f73a996863228bce2d082f209040f308580c20fd86f22aa8c9a059811a5a183b2019817632380f23a981360328b1605a8e263d88f0e1949ade2b980f66b3416b05d8aaa1a391fa9ef9add04dc3f65a183b23a9813608586f23268406019812e05f8f62389816a1a3a78905fcf2202682e206a416b0fd96860ec8ea604d8c9a27aa39a08586f230081762aa8e260e38b5a9c488da07c8a02022a672448413708581ce119902204d40f308583f61bc96860ec806600d8f5a3c88e266a0868e6b78ae66b380f2073846625c813794280c903cc1925a18176a6f80f203240f79908241030c16604696865e380c26fd80665a18c9a8f981ce04d82ea32283e203d903904dcb320eb83be6a08f223d78f623a98d621b591623ed830e21686a103dd68606491568f68241030c0ca324a376073a2b62c89686059819203d9ad62bc8ade6b39ade030813630489c289a9a8262c903a446a31e06f4137324a3768ad8aaa0738af26b38ade6b7813624980c205a81be44491363b8895629c99620698f7621b817d06fc9262fba2b62aa8976236870505fd686019a3be6a095427df416b0d689265a1901a40990c244da1563b8895629ca3d265881a638e8f763dc8faa21ba3be12b843a6a086260eb9542143413724980c22fb932a4c8808a9cd90720cb816a40690263088b1a42b91368558a728f4a4323dd8e4638f8daea35917207140f704b8c928dd81ce0648bee01995028ad8aaa2fc8b225a1840604d9ace2b99ade2718c8e05da3760198cba090817e06f81de0f58f220f3901e31c912603d41bf0d6a4d105fc06632e80420268f620ae8e2685f87d20eb96f904dd68605d8c928dd81ce03082420fc928d04bc06626a8eca84940f72708c6691c40e301c80a603d8a1e059811a038978e20080c9038cb1632c811a5a1978e1138cdea1290ca6b79ace10f9ad624981928f9832a073834a0388fb245387fa022411b3e6819103dc16628780f603281923268f9a8d6968654ea45e09040f70e282b9032c3365ae40b339783226604073029802f046807200b80b203d80ca326819a01982ba0639d0203d82420b99ce604b8311046c07203a82b903dc45e0ae80ea066818e0199d01032c02e02c819a0ae818e01c806655f939655480f610b8c9a03294b611493e29629526552a7321f0988d032d5520ae83b2032955a00a954a5089d7103dd5524e582ba324a50a8ad84522aa94b6032955a9ed954a03da15a98e808a1c794ca04680c670640f70ec8c8e0ae8ff640ca44a672813653240cb2cf868e19581b23fd855e8f540b301c802e3c2a0d202c957e4e5954a55e8be60328bf28ad961e6f68aaa55694b60ec840e080808a444871e8f494c9032c0723c28ff20ae802e02c939605c957a032955a2b7a4f611494b60ec80f31268241032c0720ae80ea00b8f0a02c9396834954a2af807232282ba05c957e03295264f894b60ec82028ea40cb01c82ba00b8f0a02c939605c957a0ef83ee09040b383480720ae80b2))))) (q (q (q (ReplayFast.packedGroup 6 0x51a9685002d5da3c5801a00c8242328800a2d78f568bb8b661cca6c22e68bf69e0a2b21bda2fe027a09206c8a2a071400b576801a0028f4a0088b9a2ef8ef61cb8732010a9aa011829a037404700695da3d280222e68bbe3bd8732010806a0028f163b2803201380461cb84fa13f806604d8162014406b00284a203740532aa82d60494047398849d010d5da0088ef61cb8ca20068b9a2d68eca3d28b223c58cc200280320199b5653387da03780423728116075894e03f8a2e07081620499f5215d9f2d010cb223c58cc21f6a4061da873203394d5008d5da00c8eca3b18f163e09b0e027a2b23d28ca22c88cc200287da901876a1cc81da3668382109401b5768f1633080321f6801a5d781fa008820207f8e320b840233d287da90187320e3800a109401b1f6a4061cc838e002801a3d28425006cf161f6a4061cc838e008839201981620068216901872e1348cc2002824201992261099cf67939baa13f84e6198818279281c279d9e6a70f859a0148f067979e626b6876a28e40230599cf605c801b0198069002c00a010801a22c8021006c00a01180421d985ce8358019011c0423d3801a1df8766330812e3e1401b00681a5010c7da006c8b2002c072002801a02580320118766901a5728358a5e3bc8eea385804235681e5002c0961f6801a02580723d2800a090924600c80661d9a5728358ef238582ae05880ee5a1401b0258019002c096002801b00887d9002c0fa0069486002a6a9006c01a011c0961f6401b050820e02580661d9801a2e98225006c0fa1d98096521a6aa01993ce3d3877a050820e0338c720248a16042801a3a980666759bde95c8b9a2ef81f60ea813a8a5401b1d980961de87720508032019847211b818a09d801a675a4ce011910685a8509042c0960198211024c06606689e602499d503ecb2202580663b28f4e4f3830e00c80660b187d9025c89a0a540230199bde05282ba1d980661cb873200880960798a5e13b409701999d61dc8766933a6e60e7810a03e8509008c76600881761738095008c77e1dc824201987aa2d781ce2d58022042a6e633597120f49ae247a822d008c7661988072933a572008811a2ed8ef20a681d284c41cf1d98f5201ca4ce330a5722e9895105dc77e0e381763828f520dd800e6eca8fa64e4177387877e1de87660199a0e4e48b2a04684ed052c14a36a876600c806605d81a695c81163b48d56a328162078819105dc72e13d8072387877e1de87721d982420198cc293393920468b2a073848205d858207042d72e6a611012e26a119402f00b80490b2c06632682ed00bc2a200b404b33280490b0cbf20198cba3c5838a0fa867a62940533508051042c242019810904ac12a19e42af3b18eca01042a70b39d9e1539da90a7c29e0a9855a1539e8d0a9d1167a9429f43c9cfd03bc2f23fc40471cf80461cb405325a80ee0348eb60148fd1094cb22a2341e309096861d48ff1076e4e661d8b223b3412f2e9812d05fc87605f41670599445065e3be111417f0d681d9052c4fe1cb41370b69fa903bc96a35d82d637040df03b87da01981962a380de19e40ef1f6806603ba4066d597328748a3e06540ef1f68f226d58b5606640df17985de025e4ce01c40873588129018cd6204a804e507400b018a1ea3d38f4a0908066025813605282ba22688b622c800a021872a1c78b5203780ee094808a1a291326d684864aaa16e296414b069813702580060188f3e09080661ea80323a982de966a7f605f81366bd9a361a2969e1b48ff2426814a42ba722078417f00180be06a409701983a2966806b0589685018c2c22ca817e0e380623d28f4e58980660a7975e01a8496696a21264b82a602599d50a9cf4a3d396263cf80661d982a675f84ed0a9d3ce6d882ae5fc84ed0a7cf4a3d396260ae806600c9bde675872e33082a6045875a3568d6a2e992ba0b286620a79b5617b85090b2c066294953610942c704599d50b0cf4a3d3962600c8eca04581a505fcf4a3d3962605f40633d28f4e5898f3e00c839201883120b082ca3b28ec60b1873214a92a201042c70b1830221587a50c3dfa6055812f1d987721de812d0c2c19a1f9828233943075218ece38d8b690bddf867d4855e7ea42e38358f86088cdfe01340f30b880f208893b28f982f503cc2222fc80f2512830653680f50c1c30692e94110c1c35e1b687310bdd46615a80f60d48ea61b5914e856a44e504a4da901a4ba4fa942a20493bd0b9c3d20b942ef3d882eb3c8a8e909ec27a71842e74ec817a59e41bf123852a06f42e303c94490b6df2e1559d290b5c96a46f91c643f8fda29e817a03442d301982d232582d628da6910b5c2d232582a28608ce62e68b9e3008282119867a21e8f8e3e1907aa4c42d3784819a0a0a4f50a8c2b20a88c96a568ce628d8c963388b9a942808698f90ca019a2b296695b686e98a50b3dcce734854273241af099808206b8a450addb826f8855a6f540cb00180c90acc0661b840cb) (ReplayFast.packedGroup 6 0x88a4cd06dc0f6068829e5468241048cc9a8d682a9022c072058803606881b6075808a048813250b80f607b829247d8241075c1b601c816200d81a250b80f607582920d4a4da0ae8ea60b381f2001863259a85060cc41f30a794ae09f41d707b8161068c1a20a541b705881b607b829106dc0723cb816200c8b3202382b20d481b638b81d63b3987607c41d72748afa3cb8c9633997aa2e38b962e68b92075a13e3e18786062826a06c40a302882a100ad6a200182a5000c00200a40970008095012c002012412b0008129054c002054415f000815d0b5c00228742cf00090610b1c00241e412300081210b0c0021a042bf00086710adc00219e42af00084650aac0021cc42a70009ad50a8c0026b7429f00096850a5c0025e3428f00086e90a2cc4231981750a0c03601c41cb8348075064c16201c80870d480860ac4133000819100dc1628f9813200083520ac8d62326803207280360ae427f0009a8101dc0760009acd023c8660ac8352358808d09ec0023ea427703c8082259817d098c1da86c8115049c00204980065a596b22ae80a5058c162098426f1ec9ac1099c0026be4263090801a00083f25a140030a5800201c425f0118199000c2a220f8001023cf2e0b8400b002808d095c00a0aa425300284dd092c00a0ad4247002830508bc00a09e41df00281dd089c00a16c421f0028249085c00a09f42130028255083c00a5ef420b00282f5016c00a0164203002821d07fc00a09941fb0029f8901fc00a01f41f70029849079c00a69341e30029291076c00a24141d3002826d073c00a7dc41c70029b85070c00a69741b7002950506cc00a62941af0029d3d06ac00a7c341a70029b8d065c00a3d741830029d5905fc00a80841770028f61059c00a80c415b0029d6d052c00a7e4413b0029d1d04bc00a7e0411b0029c61045c00a64741130029bfd042c00a80740ff0029c0503ec00a7f440f3002a02503bc00a75840eb0029c21039c00a72b40df0029d99033c00a71d40930029d4d020c00a72340670029dbd015c00a76440530029cd1000c00a000805259a833e0ae405300280020ae87ba1f09629013cf1601c404701c804601588a601182baa568051011c00a0ae8046629991e28d808201380ce33a8731013c00a013804664798a628d82ba1bc8065020c04e011808200298a60ae991e3c58092330a40606b408300280466478e326298a363c582ba020a4069368352027a2b65ea81520968ece2e580f1020c2ba901800a037404f00282ba01180826478cc23c598a62918bba0548e2e00c8e320138a3632980e63398019039c4168ac40470ae8046033c00a000816203a9685011c04600c82b20d48e2e018867a50b8731011c00a0ae80ce93680e603b82825758e32011846e901835207b97aa0548ece2e580f9011c00a03380ee0a095d638b82ba0a69a5e936867213f826209a84e613e8f161138bba21da5820d6817e82d815248485a606580fa7188e823838b9625ba4ca01140ef03380ee027cf1602740ef00282ba936867213984fa13f80e60338f16330803232980ee061818a0a2825e00e9e6651f8a46290a86e26c80fe04981d603740ff00289b2001824249987c61bd808e16995f503bc0ee0ae40fb3c5826a03cc00a3bda21e3e18882000a13e61d40ef0028441027c09e0bf40e7936872619c40df0548001033cf169fd867902fcde602f40cb002909502fc58a06e40bb00297f264740b300295d502ac96627d9546a3b40a300196b1010c00a7e340370028b22330a6921f882c100ac00a18a8c9a9a4804205b9652087a2563c58036358802a47380a2119872600181a9028c00603c81ca0af40430018bf23008df20108f1600d8ea60019a8253080f5010c00a2e68cc23cb802a0108cfa3e080a2334825a09d80369a48d628248b962e3818a84f8a4634b985e0368d9e02a40a33cb8b9a3e0802a027c00a4328c9a00da3629a44043002862a00a8f2e330821e32680369a4a35a6a68d6204582e201082b61f840431f782c2032402b00a809e3cb8cc2028819a32980b211c9baaa5e973e8a5a5f61d6867a0199ff201040b300297322a393f28db8355028c00a6a6800a00a847215a817203a9d0100ac00a0278f2e3009d5e326803605ba69235880ba594800a00d8c9a9a48d62094800a05b8aaa326a6920018cc202887e200a961e0b082e60958ff231c9ace02c9ad502ec00a219a82e04540a3002800619e81b608287e20b382a605c828e43b409f0028f2e330809e02883f61198c9a00d86f2a11a3520bfa8429a48d622e3824e824867a28d829d028c00a02780063cba40600d9a9a3a9846652a9746942832e9148159027c00a001847a02e978e03d80a60c983b215a81723208be202883e2944921640e822a619409700284720914093002814204f9bd20208a4501ac00a6f49391019c472014c00a674404702f95f5010c00a11c80e5008c00a044401b000800b01c82ba00295da019816209087aa6be9ae6)) (q (ReplayFast.packedGroup 5 0x10812e25a807602c800202d82b6170806501ac21a00a40670ad85ca15b802a019821a03580dd019c02a0ad821a172806500fc0060b04033046803e00c80b201a801a00f800200182c21348032010816a014c56e17085c617385ca06b81820568e52014406b00f8002001802a00c821a01a81de17282b501ac03202c803f001803a28b806e00ca13600a822e085822a98681d100ec00606640230a6802100cc00600080723c5807e01c8f6e00082b615b82c2134802a01a803a3598032011811a015a09238d818e00f807a0958de238188ee06e81d617481ad01fc2c60578f8901acd66000848e01a82b6171812a01c406b01a8d66000a17623d8a1a28a809260c8b2201f87e232e8cc2020407f00085c2198807d020c7e20da812603f406b359800201a891a243800e0118e0a14d85ce14e81be01c407f09e8dda094406b35980be28aa71a63c809a0248246065403f08a821a03b403b290836e63ca1ca024808202b400301f80ba000806e2908d6624794ee067a33a04f814663c809a01a400300680e60028cba00080ba01f80920318d2263c8d86364818a0618a2201180ca7fc90160ba827a00e825a17da32e00f8b9100ec03a15f40c703180e7332800201f828602780c1031c00a02e816e2ff8dcd000c01a01f80c6066800209d81c9000c02a193829e0008071031c0ba594807d02ec07e02e800604581420668a3204582ea05d40bb001802a010807e08980c6082819a9868116087806e02e823e05f81662b6890208198de43e80ca03e856e10c40c701d820a00180c600a823e08740c700a822601fa56209d40bf8fb801901fc00601f40b72bf8019024cc9a00640838fa801901fc02a01f80820068cca06c8e0a05397f299f853a5a380c1022ccca0d480c1020c02a01f9b565fc804203a8082039808a0068cba2bc9d32325807608180c602d809202f85f609340bf03c823205681823dd80bd03cc16616d810903ac02a01f80ea6d5814e0b2801903ac02a01f81b2382929a032827a52f8e35039c11208c81a5020c08203a864e05c829d033c01a33282d2030409303380fa08c81ad022c08a03980f208d8091039c23e08c80ed022c082039823a03a400b26c800a01d403706c81ce09287e100ac2d6001c16201c8032326813200da35a07587de06d807200c81d604888720b3885e326a3ea01da35a03d803606883523a9808a00a800659a83c2047831e41380a28468aee579a2b60a441d70ac8352358a2b2) (ReplayFast.packedGroup 4 0x4d8b120ac8071016c0560088052001819a01081c22c4a71a01c8e760218352892815e2e28061014c022015804201681ea2baa602014819e04d405b0088056010819a0708ae60584023015803217285c617085ce1238cbe0068aa62e8893e008804e0198c71008c0560169e1212385ca17385c600880569738cca07580c1019c0da03840570158ade05840570588cca01940432aa804201d800600a8ad22af80560ad80a2019c0c239d816e3f082fd016c5ce1728a9d015c04201d802a2b480a5014c92e006a0e22a6a0923198d6206540430588aaa8fb40330848289006cc9a058400b054800300280ce000400b04e811a002806a015400b04e811a00c8002006856e175800a09c802a0b0817a04b81aa4d284fe07e400b002800260c813a04681c208d8029006c00a000983204e82b609a81e1002c11a00c931a000812e006800a016813a01089024428fde25980b208d805207785ca87d82be06a84d2034405308d8902440914a25989f23538ad602a814a13485ce0af401b0468002006802202c802a0ad821a17281dd006c01a069806607180b200080522bf806e3268156040993901bc662376405302c804200082c20ad84d2014406704e81f60468032))) (q (q (ReplayFast.packedGroup 3 0x13a9b5008c00a0768022284801a00d824a080800689a801202540230588cca002801a076803606c802a0098e3205381fe5fc81be030401709b8265002c042005800a00880467848215008c00a00580b1002c0160118009004c08e01c400b005804200681620c281c2002802e0ad829a027400b9c6801200282c1004c66200f400b0058012010801a198819a0708b0a2c1a58a01c81d6023887a00282ad005c016171848e064400b0418009004c012005c0060ad401305880560088012005800e32f801a00c80720a08f1639d808e3179311008c05601080220148006066805a) (ReplayFast.packedGroup 2 0x80801205840170008006a4d804600e4003000800a006801605d811605082e9005c002001801a005820e09740170588002001801a0668a36288845a339828e8938b8e012400300281da06c8e0a0088e3635881e60008d564ff801a0658f063c88015008c00a07681b2073824a0068022)) (q (ReplayFast.packedGroup 1 0x14e800e0078022043805e3588089008c01a00180020048016382853a008839a33840232ff8c020be4017005800a06c401300680160028036) (ReplayFast.packedGroup 0 0x2ba000800a00681763c78f220984003058800600080120058e0a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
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
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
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
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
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
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z741:=zu 14 0 [10,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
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
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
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
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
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
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3345:=zb 2 3 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3366:=zb 4 3 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  intro h16 h18 h56 h64 h78 h82 h86 h90 h92 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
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
  have good : Claims4 f s32966 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 7 3 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R Z747 u16 16),(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1582,(zp true [19,26,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk107.2.1.2.2.1.2,(zp false [29,33] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z186,(zb 33 2 (by decide)),Z186,Z186⟩,⟨Z1034,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z1034,Z1034⟩,⟨Z1772,(R (R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u86 86) u120 120) u124 124),Z1772,Z1772⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z348,(zb 59 2 (by decide)),Z348,Z348⟩,⟨Z1191,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1191,Z1191⟩,⟨Z1966,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z1966,Z1966⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [9,17,29] [] 0 0 (by decide)) u18 18) u82 82),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z489,(zp true [28,47] [32] 0 1 (by decide)),Z489,Z489⟩,⟨(R u92 Z1391 92),(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R Z2096 u120 120),(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u64 Z3057 64),(R (R (zp false [17,18,20] [] 0 0 (by decide)) u18 18) u82 82),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 13 4 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z809,(zp true [7,31,47] [] 0 0 (by decide)),Z809,Z809⟩,⟨Z1604,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1604,Z1604⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 38 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1097,(zp true [11,35,41] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨bk107.1.2.1.1.1,(zp true [22,26,62] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.1.2.2.1.1,(zp false [5,20,29] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z375 u16 16),(zp true [7,62] [32] 0 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1209,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1209,Z1209⟩,⟨Z1988,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1988,Z1988⟩,⟨Z2803,(zp false [9,30,57] [] 0 0 (by decide)),Z2803,Z2803⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [37,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1466,(zp true [14,26,28] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨Z2178,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2178,Z2178⟩,⟨(R u126 Z3193 126),(R (R (zp false [17,23,24] [] 0 0 (by decide)) u18 18) u82 82),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 20 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,13,25] [] 0 0 (by decide)) u78 78) u90 90),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1622,(R (R (R (zp true [21,25,59] [] 0 0 (by decide)) u86 86) u90 90) u124 124),Z1622,Z1622⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨Z267,(zb 44 3 (by decide)),Z267,Z267⟩,⟨Z1153,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1153,Z1153⟩,⟨Z1864,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1864,Z1864⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z393,(R (zp true [19,25] [32] 0 1 (by decide)) u90 90),Z393,Z393⟩,⟨(R (R Z1253 u86 86) u120 120),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2025,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z2025,Z2025⟩,⟨(R Z2836 u120 120),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u92 Z597 92),(R (R (zp true [55,62] [32] 0 0 (by decide)) u56 56) u120 120),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1503,(zp true [14,31,38] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp false [5,17] [40] 1 0 (by decide)) u18 18) u82 82),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3258 u128 128),(R (R (zp false [17,29,33] [] 0 0 (by decide)) u18 18) u82 82),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z159,(zb 28 0 (by decide)),Z159,Z159⟩,⟨Z984,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z984,Z984⟩,⟨(R Z1675 u128 128),(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,30,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z321,(zb 51 2 (by decide)),Z321,Z321⟩,⟨Z1175,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1175,Z1175⟩,⟨Z1890,(R (R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1890,Z1890⟩,⟨Z2652,(zp false [6,29,53] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1314,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨Z2058,(R (R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z2058,Z2058⟩,⟨(R Z2971 u62 62),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1527,(R (R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1527,Z1527⟩,⟨(R u107 Z2241 107),(R (zp false [15,51] [40] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3337,(zp false [18,20,24] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 9 1 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z752,(zp true [7,26,31] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1586,(zp true [19,28,62] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk45.1.2.2.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z190,(zb 35 0 (by decide)),Z190,Z190⟩,⟨Z1044,(zp true [11,26,62] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1779,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1779,Z1779⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [5,17,20] [] 0 0 (by decide)) u18 18) u82 82),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z352,(zb 59 5 (by decide)),Z352,Z352⟩,⟨Z1195,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u90 90),Z1195,Z1195⟩,⟨Z1972,(R (R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u90 90) u120 120) u124 124),Z1972,Z1972⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [9,17,57] [] 0 0 (by decide)) u18 18) u82 82),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u92 Z1395 92),(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2101 u120 120),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨bk45.2.2.2.2.1.2,(R (R (zp false [17,18,30] [] 0 0 (by decide)) u18 18) u82 82),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 14 2 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z813,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z813,Z813⟩,⟨Z1608,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1608,Z1608⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 41 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1104,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1104,Z1104⟩,⟨Z1840,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1840,Z1840⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,23,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [11,59] [16] 0 0 (by decide)) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1218,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z1218,Z1218⟩,⟨Z1992,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),Z1992,Z1992⟩,⟨(R Z2809 u56 56),(R (R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u18 18) u82 82),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [41,62] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1477,(zp true [14,26,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨Z2201,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z2201,Z2201⟩,⟨(R u126 Z3204 126),(R (R (zp false [17,23,39] [] 0 0 (by decide)) u18 18) u82 82),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 24 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u64 Z1634 64),(R (zp true [21,26,37] [] 0 0 (by decide)) u86 86),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk109.2.2.1.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 47 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1157,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨Z1877,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1877,Z1877⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [6,17,29] [] 0 0 (by decide)) u18 18) u82 82),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z397,(R (R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u86 86) u120 120),Z397,Z397⟩,⟨Z1270,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1270,Z1270⟩,⟨Z2041,(zp true [28,35,62] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u92 Z605 92),(zp true [7,11,41] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1510,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1510,Z1510⟩,⟨bk107.1.2.2.2.2.2,(zp false [6,29] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3263,(R (R (zp false [17,29,54] [] 0 0 (by decide)) u18 18) u82 82),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z164,(zb 28 5 (by decide)),Z164,Z164⟩,⟨Z989,(R (R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z989,Z989⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2474,(zp false [5,6,29] [] 0 0 (by decide)),Z2474,Z2474⟩⟩,⟨⟨Z330,(zb 53 4 (by decide)),Z330,Z330⟩,⟨Z1179,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u86 86),Z1179,Z1179⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R (R Z2676 u120 120) u124 124),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1330 u28 28),(R (R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2067,(zp true [31,37,38] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2999,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,21,26] [] 0 0 (by decide)) u86 86),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1536,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1536,Z1536⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [17,20] [46] 0 1 (by decide)) u18 18) u82 82),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3352,(zp false [18,23,29] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 11 2 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z764,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z764,Z764⟩,⟨Z1590,(zp true [19,31,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk45.1.2.2.1.1,(zp false [3,5,29] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 37 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1068,(zp true [11,28,47] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1784,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1784,Z1784⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [5,17,30] [] 0 0 (by decide)) u18 18) u82 82),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z357,(zb 62 0 (by decide)),Z357,Z357⟩,⟨Z1199,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u78 78) u90 90),Z1199,Z1199⟩,⟨Z1979,(zp true [26,28,41] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨Z2731,(zp false [9,23,30] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R u92 Z1445 92),(zp true [14,22,47] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (R (zp false [17,20,24] [] 0 0 (by decide)) u18 18) u82 82),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 18 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z823,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z823,Z823⟩,⟨Z1612,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u86 86) u124 124),Z1612,Z1612⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [3,17,29] [] 0 0 (by decide)) u18 18) u82 82),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z249,(zb 41 5 (by decide)),Z249,Z249⟩,⟨Z1111,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1111,Z1111⟩,⟨Z1849,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1849,Z1849⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z383,(zp true [11,62] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1233,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1233,Z1233⟩,⟨Z1996,(zp true [26,41,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2827,(R (R (R (zp false [15,17,33] [] 0 0 (by decide)) u16 16) u18 18) u82 82),Z2827,Z2827⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1490,(zp true [14,28,31] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨Z2205,(R (R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z2205,Z2205⟩,⟨(R (R u126 Z3208 126) u128 128),(R (R (zp false [17,23,57] [] 0 0 (by decide)) u18 18) u82 82),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 25 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z959,(zp true [11,14,26] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1654,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u86 86) u124 124),Z1654,Z1654⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [3,24,51] [] 0 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(zb 47 4 (by decide)),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1161,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z1882,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1882,Z1882⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z401,(zp true [22,47] [32] 0 1 (by decide)),Z401,Z401⟩,⟨Z1293,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1293,Z1293⟩,⟨Z2047,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),Z2047,Z2047⟩,⟨Z2942,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u92 Z610 92),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1516,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1516,Z1516⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,29] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3283 64),(R (R (zp false [17,30,57] [] 0 0 (by decide)) u18 18) u82 82),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z174,(zb 31 1 (by decide)),Z174,Z174⟩,⟨Z1008,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1008,Z1008⟩,⟨Z1746,(R (R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1746,Z1746⟩,⟨(R Z2484 u128 128),(zp false [5,9,23] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z334,(m.conC 3 (by decide)),Z334,Z334⟩,⟨Z1183,(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86) u124 124),Z1183,Z1183⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2681,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨Z463,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),Z463,Z463⟩,⟨(R Z1381 u28 28),(zp true [14,19,35] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2079,(zp true [31,41,47] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨bk43.2.2.2.2.2.2,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [7,21,59] [] 0 0 (by decide)) u86 86) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1573,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1573,Z1573⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [17,29] [40] 1 0 (by decide)) u18 18) u82 82),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3366,(zp false [18,29,30] [] 0 0 (by decide)),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 13 0 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z774,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z774,Z774⟩,⟨Z1599,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1599,Z1599⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 37 4 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R Z1090 u86 86),(zp true [11,31,37] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨bk107.1.1.2.2.1.2,(zp true [22,26,37] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [5,17,53] [] 0 0 (by decide)) u18 18) u82 82),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z365,(zb 62 5 (by decide)),Z365,Z365⟩,⟨Z1203,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u90 90),Z1203,Z1203⟩,⟨Z1984,(zp true [26,28,62] [] 0 0 (by decide)),Z1984,Z1984⟩,⟨(R u126 Z2777 126),(zp false [9,29,30] [] 0 0 (by decide)),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨Z2155,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z2155,Z2155⟩,⟨bk109.2.2.1.2.2.1,(R (R (zp false [17,20,51] [] 0 0 (by decide)) u18 18) u82 82),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 20 0 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R Z827 u78 78),(R (R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1616,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u86 86) u90 90),Z1616,Z1616⟩,⟨(R u109 Z2328 109),(R (R (zp false [3,17,53] [] 0 0 (by decide)) u18 18) u82 82),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z261,(zb 42 3 (by decide)),Z261,Z261⟩,⟨Z1149,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1149,Z1149⟩,⟨Z1858,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1858,Z1858⟩,⟨bk49.2.1.2.1.2.2,(zp false [5,29,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z389,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),Z389,Z389⟩,⟨(R (R Z1249 u86 86) u120 120),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2017,(R (R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z2017,Z2017⟩,⟨Z2831,(R (R (R (zp false [15,17,54] [] 0 0 (by decide)) u16 16) u18 18) u82 82),Z2831,Z2831⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R (zp true [55,59] [32] 0 0 (by decide)) u56 56) u120 120) u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1497,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1497,Z1497⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u64 Z3213 64),(R (R (zp false [17,24,51] [] 0 0 (by decide)) u18 18) u82 82),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨Z146,(zb 26 1 (by decide)),Z146,Z146⟩,⟨Z968,(zp true [11,14,47] [] 0 0 (by decide)),Z968,Z968⟩,⟨(R u92 Z1662 92),(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,29,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z309,(zb 48 1 (by decide)),Z309,Z309⟩,⟨Z1165,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨Z1886,(R (R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1886,Z1886⟩,⟨Z2648,(zp false [6,24,30] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z405,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),Z405,Z405⟩,⟨(R Z1304 u90 90),(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2051,(zp true [28,41,62] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2960,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z2960,Z2960⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1521,(zp true [14,41,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk107.2.1.1.1.2.1,(R (R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u18 18) u82 82),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3325,(R (R (zp false [17,51,53] [] 0 0 (by decide)) u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z180,(zb 31 5 (by decide)),Z180,Z180⟩,⟨(R u92 Z1023 92),(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1756,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),Z1756,Z1756⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,9,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z341,(zb 57 4 (by decide)),Z341,Z341⟩,⟨Z1187,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨Z1955,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u90 90) u124 124),Z1955,Z1955⟩,⟨bk49.2.2.1.2.2.1,(R (R (zp false [9,17,18] [] 0 0 (by decide)) u18 18) u82 82),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z478,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),Z478,Z478⟩,⟨(R Z1385 u28 28),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2086,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2086,Z2086⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z697 u16 16),(zp true [7,22,38] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1577,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1577,Z1577⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [17,53] [46] 0 1 (by decide)) u18 18) u82 82),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3390,(zp false [20,23,24] [] 0 0 (by decide)),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 7 5 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R Z748 u16 16),(R (R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1583,(zp true [19,28,38] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk107.2.1.1.2.2.1,(zp false [29,39] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z187,(zb 33 4 (by decide)),Z187,Z187⟩,⟨(R u92 Z1035 92),(zp true [11,26,47] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1775,(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1775,Z1775⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z349,(m.conC 8 (by decide)),Z349,Z349⟩,⟨Z1192,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),Z1192,Z1192⟩,⟨Z1967,(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1967,Z1967⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [9,17,30] [] 0 0 (by decide)) u18 18) u82 82),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z500,(R (R (zp true [28,55] [16] 0 0 (by decide)) u56 56) u120 120),Z500,Z500⟩,⟨(R u92 Z1392 92),(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R Z2098 u120 120),(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u64 Z3063 64),(R (R (zp false [17,18,23] [] 0 0 (by decide)) u18 18) u82 82),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨Z35,(zb 13 5 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),Z35⟩,⟨Z810,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z810,Z810⟩,⟨Z1605,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1605,Z1605⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 38 5 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1098,(zp true [11,35,47] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1833,(zp true [22,28,31] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z376,(zp true [11,47] [32] 0 1 (by decide)),Z376,Z376⟩,⟨Z1212,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1212,Z1212⟩,⟨Z1989,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1989,Z1989⟩,⟨Z2804,(zp false [9,39,51] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1467,(zp true [14,26,31] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨Z2179,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z2179,Z2179⟩,⟨(R u126 Z3201 126),(R (R (zp false [17,23,29] [] 0 0 (by decide)) u18 18) u82 82),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 21 3 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1623,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u86 86) u90 90),Z1623,Z1623⟩,⟨bk45.2.1.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z277,(zb 44 4 (by decide)),Z277,Z277⟩,⟨Z1154,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u78 78) u86 86),Z1154,Z1154⟩,⟨Z1869,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1869,Z1869⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z394,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),Z394,Z394⟩,⟨Z1254,(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1254,Z1254⟩,⟨Z2028,(zp true [28,31,62] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R Z2837 u120 120),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1506,(zp true [14,31,41] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [5,17] [46] 0 1 (by decide)) u18 18) u82 82),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z3260 u128 128),(R (R (zp false [17,29,39] [] 0 0 (by decide)) u18 18) u82 82),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z160,(zb 28 1 (by decide)),Z160,Z160⟩,⟨Z985,(zp true [11,19,41] [] 0 0 (by decide)),Z985,Z985⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [5,6,17] [] 0 0 (by decide)) u18 18) u82 82),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z323,(zb 51 4 (by decide)),Z323,Z323⟩,⟨Z1176,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),Z1176,Z1176⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u124 124),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2664,(zp false [6,29,54] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u90 90) u120 120),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1317,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1317,Z1317⟩,⟨Z2060,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2060,Z2060⟩,⟨(R u126 Z2978 126),(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,19,41] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1530,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1530,Z1530⟩,⟨Z2242,(R (zp false [15,54] [40] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,⟨Z3339,(zp false [18,20,29] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 9 4 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z753,(zp true [7,26,37] [] 0 0 (by decide)),Z753,Z753⟩,⟨Z1587,(zp true [19,31,47] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk45.2.1.1.1.1,(zp false [3,5,9] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z191,(zb 35 1 (by decide)),Z191,Z191⟩,⟨Z1045,(zp true [11,28,35] [] 0 0 (by decide)),Z1045,Z1045⟩,⟨Z1780,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),Z1780,Z1780⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u18 18) u82 82),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z353,(m.conC 0 (by decide)),Z353,Z353⟩,⟨Z1196,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u90 90),Z1196,Z1196⟩,⟨Z1973,(R (R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1973,Z1973⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,18,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1403,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1403,Z1403⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (R (zp false [17,18,51] [] 0 0 (by decide)) u18 18) u82 82),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 14 3 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z820,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z820,Z820⟩,⟨Z1609,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1609,Z1609⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [3,17,18] [] 0 0 (by decide)) u18 18) u82 82),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 41 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1105,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1105,Z1105⟩,⟨Z1841,(zp true [22,28,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.1.2.2.1.1,(zp false [5,23,39] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z380,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),Z380,Z380⟩,⟨(R Z1224 u56 56),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1993,(zp true [26,41,47] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨(R Z2810 u56 56),(R (R (R (zp false [15,17,24] [] 0 0 (by decide)) u16 16) u18 18) u82 82),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1487,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1487,Z1487⟩,⟨Z2202,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2202,Z2202⟩,⟨(R (R u126 Z3205 126) u128 128),(R (R (zp false [17,23,51] [] 0 0 (by decide)) u18 18) u82 82),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 24 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z936,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z936,Z936⟩,⟨(R (R Z1646 u16 16) u28 28),(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨(R Z296 u86 86),(zb 47 1 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1158,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z1878,(zp true [22,47,62] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [6,17,53] [] 0 0 (by decide)) u18 18) u82 82),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z398,(R (R (zp true [21,59] [16] 1 0 (by decide)) u86 86) u124 124),Z398,Z398⟩,⟨Z1278,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1278,Z1278⟩,⟨Z2043,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z2043,Z2043⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1513,(zp true [14,31,62] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3270 64),(R (R (zp false [17,29,57] [] 0 0 (by decide)) u18 18) u82 82),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z165,(zb 30 3 (by decide)),Z165,Z165⟩,⟨Z995,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z995,Z995⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2479,(zp false [5,6,39] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z331,(zb 54 0 (by decide)),Z331,Z331⟩,⟨Z1180,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u78 78) u86 86),Z1180,Z1180⟩,⟨bk109.1.1.2.2.1,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2677 u120 120),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1333 u18 18) u28 28),(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R (R Z1333 u18 18) u28 28),(R (R Z1333 u18 18) u28 28)⟩,⟨(R Z2072 u56 56),(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,21,28] [] 0 0 (by decide)) u86 86),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u126 Z1549 126),(zp true [19,22,26] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [17,23] [40] 1 0 (by decide)) u18 18) u82 82),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3353,(zp false [18,24,29] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 11 3 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z767,(zp true [7,26,62] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1591,(zp true [19,35,41] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,5,33] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 37 1 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1082,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1082,Z1082⟩,⟨bk43.1.1.2.1.2.2,(R (R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [5,17,33] [] 0 0 (by decide)) u18 18) u82 82),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z359,(m.conC 6 (by decide)),Z359,Z359⟩,⟨Z1200,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u90 90),Z1200,Z1200⟩,⟨Z1980,(zp true [26,28,47] [] 0 0 (by decide)),Z1980,Z1980⟩,⟨Z2734,(zp false [9,23,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1447 92),(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [17,20,29] [] 0 0 (by decide)) u18 18) u82 82),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 18 1 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R Z824 u78 78),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1613,(R (zp true [21,22,62] [] 0 0 (by decide)) u86 86),Z1613,Z1613⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [3,17,33] [] 0 0 (by decide)) u18 18) u82 82),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z255,(zb 42 0 (by decide)),Z255,Z255⟩,⟨Z1115,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1115,Z1115⟩,⟨Z1850,(zp true [22,31,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.1.2.2.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z384,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z384,Z384⟩,⟨Z1235,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1235,Z1235⟩,⟨Z1999,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1999,Z1999⟩,⟨Z2828,(R (R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u18 18) u82 82),Z2828,Z2828⟩⟩,⟨⟨(R Z587 u16 16),(zp true [47,62] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1494,(zp true [14,28,41] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨Z2206,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2206,Z2206⟩,⟨(R u126 Z3209 126),(R (R (zp false [17,24,29] [] 0 0 (by decide)) u18 18) u82 82),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 25 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z960,(zp true [11,14,28] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u92 Z1656 92),(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u126 bk109.2.1.2.1.2 126),(zp false [3,29,30] [] 0 0 (by decide)),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩⟩,⟨⟨Z300,(m.conC 10 (by decide)),Z300,Z300⟩,⟨Z1162,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z1883,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1883,Z1883⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,20,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z402,(R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u120 120),Z402,Z402⟩,⟨Z1299,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),Z1299,Z1299⟩,⟨Z2048,(zp true [28,41,47] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2946,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u78 78) u90 90),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1518,(zp true [14,41,47] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk107.1.2.2.1.2.2,(R (R (R (zp false [15,17] [40] 0 0 (by decide)) u16 16) u18 18) u82 82),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3317,(R (R (zp false [17,39,51] [] 0 0 (by decide)) u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z176,(zb 31 2 (by decide)),Z176,Z176⟩,⟨(R u92 Z1020 92),(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1749,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),Z1749,Z1749⟩,⟨(R Z2485 u128 128),(zp false [5,9,29] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z335,(zb 54 5 (by decide)),Z335,Z335⟩,⟨Z1184,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),Z1184,Z1184⟩,⟨Z1939,(R (R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1939,Z1939⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z471,(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),Z471,Z471⟩,⟨(R Z1382 u28 28),(zp true [14,19,37] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2080,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2080,Z2080⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z694 u16 16),(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1574,(zp true [19,22,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [17,29] [46] 0 1 (by decide)) u18 18) u82 82),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3384,(zp false [18,29,39] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 13 1 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z775,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z775,Z775⟩,⟨Z1600,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1600,Z1600⟩,⟨(R u45 Z2312 45),(R (R (zp false [3,9,17] [] 0 0 (by decide)) u18 18) u82 82),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z218,(zb 38 0 (by decide)),Z218,Z218⟩,⟨(R Z1091 u86 86),(zp true [11,31,41] [] 0 0 (by decide)),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨bk107.1.1.2.2.1.1,(zp true [22,26,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u113 Z2521 113),(R (R (zp false [5,17,54] [] 0 0 (by decide)) u18 18) u82 82),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z366,(zp true [7,47] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1204,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨Z1985,(zp true [26,31,47] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨(R (R Z2783 u86 86) u120 120),(zp false [9,29,39] [] 0 0 (by decide)),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [37,47] [32] 0 1 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨Z2175,(R (R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z2175,Z2175⟩,⟨bk109.2.2.1.2.1,(R (R (zp false [17,20,53] [] 0 0 (by decide)) u18 18) u82 82),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(zb 20 1 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),(R Z87 u82 82)⟩,⟨Z828,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z828,Z828⟩,⟨Z1617,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u86 86) u90 90),Z1617,Z1617⟩,⟨Z2329,(zp false [3,18,29] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z262,(zb 42 5 (by decide)),Z262,Z262⟩,⟨Z1150,(zp true [11,47,62] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1859,(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),Z1859,Z1859⟩,⟨bk49.2.1.1.2.2.2,(R (R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u18 18) u82 82),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z390,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z390,Z390⟩,⟨(R (R Z1250 u86 86) u120 120),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2018,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2018,Z2018⟩,⟨Z2833,(R (R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u18 18) u82 82),Z2833,Z2833⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120) u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1498,(zp true [14,28,62] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u64 Z3220 64),(R (R (zp false [17,24,53] [] 0 0 (by decide)) u18 18) u82 82),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨Z148,(zb 26 2 (by decide)),Z148,Z148⟩,⟨Z969,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z969,Z969⟩,⟨(R u92 Z1663 92),(R (R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z310,(zb 48 4 (by decide)),Z310,Z310⟩,⟨Z1166,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u90 90),Z1166,Z1166⟩,⟨Z1887,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),Z1887,Z1887⟩,⟨(R Z2649 u56 56),(zp false [6,29,30] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z406,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),Z406,Z406⟩,⟨(R Z1305 u90 90),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2053,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2053,Z2053⟩,⟨Z2962,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z2962,Z2962⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1522,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1522,Z1522⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,20] [40] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3326,(R (R (zp false [17,53,54] [] 0 0 (by decide)) u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z183,(m.conC 11 (by decide)),Z183,Z183⟩,⟨(R u92 Z1024 92),(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1768,(R (R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1768,Z1768⟩,⟨bk49.1.1.2.1.2.2,(R (R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u18 18) u82 82),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z343,(m.conC 2 (by decide)),Z343,Z343⟩,⟨Z1188,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨Z1956,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),Z1956,Z1956⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [9,17,20] [] 0 0 (by decide)) u18 18) u82 82),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z481,(zp true [26,62] [16] 1 0 (by decide)),Z481,Z481⟩,⟨(R u92 Z1387 92),(R (R (zp true [14,21,25] [] 0 0 (by decide)) u86 86) u90 90),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2088,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z2088,Z2088⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z724,(zp true [7,22,47] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1578,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1578,Z1578⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [17,57] [40] 1 0 (by decide)) u18 18) u82 82),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3392,(zp false [20,23,29] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 8 0 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z749 u16 16),(R (R (zp true [7,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1584,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1584,Z1584⟩,⟨bk45.1.2.2.2.2.2,(zp false [29,54] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨Z188,(zb 33 5 (by decide)),Z188,Z188⟩,⟨(R Z1038 u82 82),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1777,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u86 86) u124 124),Z1777,Z1777⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z350,(zb 59 3 (by decide)),Z350,Z350⟩,⟨Z1193,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨Z1969,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),Z1969,Z1969⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [9,17,39] [] 0 0 (by decide)) u18 18) u82 82),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u92 Z1393 92),(R (R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R Z2099 u120 120),(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z3076 u28 28),(R (R (zp false [17,18,24] [] 0 0 (by decide)) u18 18) u82 82),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 14 0 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z811,(zp true [7,31,62] [] 0 0 (by decide)),Z811,Z811⟩,⟨Z1606,(zp true [19,47,62] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 39 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1099,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1099,Z1099⟩,⟨Z1837,(zp true [22,28,47] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.1.2.2.2.1,(zp false [5,20,33] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1213,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1213,Z1213⟩,⟨Z1990,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1990,Z1990⟩,⟨Z2806,(R (R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [41,47] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1468,(zp true [14,26,35] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨Z2195,(R (R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z2195,Z2195⟩,⟨(R u126 Z3202 126),(R (R (zp false [17,23,30] [] 0 0 (by decide)) u18 18) u82 82),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨Z113,(zb 23 0 (by decide)),Z113,Z113⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1625,(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),Z1625,Z1625⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,20,54] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z286,(zb 44 5 (by decide)),Z286,Z286⟩,⟨Z1155,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u78 78) u90 90),Z1155,Z1155⟩,⟨Z1873,(zp true [22,41,62] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [6,17,20] [] 0 0 (by decide)) u18 18) u82 82),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z395,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),Z395,Z395⟩,⟨Z1255,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u124 124),Z1255,Z1255⟩,⟨Z2032,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z2032,Z2032⟩,⟨(R Z2838 u120 120),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z602,(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),Z602,Z602⟩,⟨Z1507,(zp true [14,31,47] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R u43 Z2225 43),(zp false [5,23] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3261 u128 128),(R (R (zp false [17,29,51] [] 0 0 (by decide)) u18 18) u82 82),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z161,(zb 28 2 (by decide)),Z161,Z161⟩,⟨Z986,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z986,Z986⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2435,(zp false [5,6,20] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z328,(zb 51 5 (by decide)),Z328,Z328⟩,⟨Z1177,(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u78 78) u86 86) u90 90),Z1177,Z1177⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2670,(R (R (R (zp false [9,15,17] [] 0 0 (by decide)) u16 16) u18 18) u82 82),Z2670,Z2670⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u90 90) u120 120),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1326,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u124 124),Z1326,Z1326⟩,⟨Z2062,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z2062,Z2062⟩,⟨(R u126 Z2989 126),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1531,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1531,Z1531⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [17,18] [46] 0 1 (by decide)) u18 18) u82 82),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3345,(zp false [18,20,30] [] 0 0 (by decide)),Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 11 0 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z758,(zp true [7,26,41] [] 0 0 (by decide)),Z758,Z758⟩,⟨Z1588,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1588,Z1588⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [3,5,17] [] 0 0 (by decide)) u18 18) u82 82),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z192,(zb 35 2 (by decide)),Z192,Z192⟩,⟨Z1056,(zp true [11,28,37] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨Z1781,(R (zp true [22,25,37] [] 0 0 (by decide)) u90 90),Z1781,Z1781⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [5,17,24] [] 0 0 (by decide)) u18 18) u82 82),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z354,(m.conC 1 (by decide)),Z354,Z354⟩,⟨Z1197,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u78 78) u90 90),Z1197,Z1197⟩,⟨Z1975,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u124 124),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,20,23] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [28,62] [32] 0 1 (by decide)),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1412,(zp true [14,22,28] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (R (zp false [17,18,57] [] 0 0 (by decide)) u18 18) u82 82),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 14 4 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z821,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z821,Z821⟩,⟨Z1610,(R (zp true [21,22,28] [] 0 0 (by decide)) u86 86),Z1610,Z1610⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [3,17,20] [] 0 0 (by decide)) u18 18) u82 82),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 41 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1109,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1109,Z1109⟩,⟨Z1844,(zp true [22,31,38] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,29,30] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z381,(R (zp true [11,59] [32] 0 0 (by decide)) u124 124),Z381,Z381⟩,⟨(R Z1226 u56 56),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1994,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1994,Z1994⟩,⟨(R Z2811 u56 56),(R (R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u18 18) u82 82),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1488,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1488,Z1488⟩,⟨Z2203,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z2203,Z2203⟩,⟨(R (R u126 Z3206 126) u128 128),(R (R (zp false [17,23,53] [] 0 0 (by decide)) u18 18) u82 82),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 25 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z941,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z941,Z941⟩,⟨(R u92 Z1652 92),(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [3,23,54] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(zb 47 2 (by decide)),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1159,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z1879,(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1879,Z1879⟩,⟨bk113.2.1.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z399,(R (zp true [21,62] [16] 1 0 (by decide)) u86 86),Z399,Z399⟩,⟨Z1280,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),Z1280,Z1280⟩,⟨Z2044,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),Z2044,Z2044⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u92 Z608 92),(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1514,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1514,Z1514⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [9,17] [40] 1 0 (by decide)) u18 18) u82 82),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3271 64),(R (R (zp false [17,30,51] [] 0 0 (by decide)) u18 18) u82 82),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨Z172,(m.conC 5 (by decide)),Z172,Z172⟩,⟨Z996,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z996,Z996⟩,⟨Z1731,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u124 124),Z1731,Z1731⟩,⟨(R Z2482 u128 128),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z332,(zb 54 2 (by decide)),Z332,Z332⟩,⟨Z1181,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86),Z1181,Z1181⟩,⟨bk109.1.1.2.1.2,(R (R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R (R Z2679 u120 120) u124 124),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z455,(zp true [26,47] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1360,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),Z1360,Z1360⟩,⟨Z2076,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z2076,Z2076⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,21,47] [] 0 0 (by decide)) u86 86),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(zp true [19,22,28] [] 0 0 (by decide)),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [17,23] [46] 0 1 (by decide)) u18 18) u82 82),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3357,(zp false [18,24,30] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 11 4 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z772,(zp true [7,28,31] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1592,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1592,Z1592⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.1,(zb 37 2 (by decide)),bk1.2.2.1.2.2.1,bk1.2.2.1.2.2.1⟩,⟨Z1083,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1083,Z1083⟩,⟨Z1807,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1807,Z1807⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [5,17,39] [] 0 0 (by decide)) u18 18) u82 82),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z360,(zb 62 3 (by decide)),Z360,Z360⟩,⟨Z1201,(R (R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u90 90) u120 120),Z1201,Z1201⟩,⟨Z1981,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1981,Z1981⟩,⟨(R (R Z2755 u56 56) u62 62),(zp false [9,23,51] [] 0 0 (by decide)),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (zp true [31,55] [32] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u92 Z1456 92),(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [17,20,30] [] 0 0 (by decide)) u18 18) u82 82),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 18 2 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R Z825 u78 78),(zp true [7,41,62] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1614,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u86 86) u90 90),Z1614,Z1614⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [3,17,39] [] 0 0 (by decide)) u18 18) u82 82),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z256,(zb 42 1 (by decide)),Z256,Z256⟩,⟨(R Z1116 u18 18),(zp true [11,41,62] [] 0 0 (by decide)),(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1853,(zp true [22,35,37] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.1.1,(zp false [5,29,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z387,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z387,Z387⟩,⟨Z1244,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1244,Z1244⟩,⟨Z2003,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z2003,Z2003⟩,⟨Z2829,(R (R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u18 18) u82 82),Z2829,Z2829⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R (zp true [55,59] [16] 0 0 (by decide)) u56 56) u120 120) u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1495,(zp true [14,28,47] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R (zp false [17,24,30] [] 0 0 (by decide)) u18 18) u82 82),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨Z139,(zb 25 5 (by decide)),Z139,Z139⟩,⟨Z962,(zp true [11,14,31] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R u92 Z1657 92),(R (zp true [21,28,37] [] 0 0 (by decide)) u86 86),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,29,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z304,(zb 47 5 (by decide)),Z304,Z304⟩,⟨Z1163,(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1163,Z1163⟩,⟨Z1884,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1884,Z1884⟩,⟨Z2628,(zp false [6,23,29] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z403,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),Z403,Z403⟩,⟨(R Z1301 u90 90),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2049,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2049,Z2049⟩,⟨Z2949,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z2949,Z2949⟩⟩,⟨⟨Z613,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z613,Z613⟩,⟨Z1519,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1519,Z1519⟩,⟨bk107.1.2.2.1.1,(R (R (R (zp false [15,17] [40] 1 0 (by decide)) u16 16) u18 18) u82 82),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3321,(R (R (zp false [17,39,53] [] 0 0 (by decide)) u18 18) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z178,(zb 31 3 (by decide)),Z178,Z178⟩,⟨Z1021,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1021,Z1021⟩,⟨Z1754,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z1754,Z1754⟩,⟨(R Z2486 u128 128),(zp false [5,9,33] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z336,(m.conC 9 (by decide)),Z336,Z336⟩,⟨Z1185,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u90 90),Z1185,Z1185⟩,⟨Z1943,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),Z1943,Z1943⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z472,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z472,Z472⟩,⟨(R Z1383 u28 28),(zp true [14,19,38] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2082,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z2082,Z2082⟩,⟨bk107.2.2.2.1.1,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z695 u16 16),(zp true [7,22,31] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1575,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1575,Z1575⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [17,30] [46] 0 1 (by decide)) u18 18) u82 82),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3385,(zp false [18,29,51] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 13 2 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z776,(zp true [7,31,37] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1601,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1601,Z1601⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,9,23] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 38 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1093 u86 86),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2522,(R (R (zp false [5,17,57] [] 0 0 (by decide)) u18 18) u82 82),Z2522,Z2522⟩⟩,⟨⟨Z369,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),Z369,Z369⟩,⟨Z1206,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1206,Z1206⟩,⟨Z1986,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1986,Z1986⟩,⟨Z2787,(zp false [9,29,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [37,55] [16] 1 0 (by decide)) u56 56) u120 120),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R u92 Z1464 92) u124 124),(R (R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨Z2176,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2176,Z2176⟩,⟨(R u126 Z3189 126),(R (R (zp false [17,20,54] [] 0 0 (by decide)) u18 18) u82 82),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 20 2 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨(R Z829 u78 78),(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1618,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u86 86) u90 90),Z1618,Z1618⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z263,(zb 44 0 (by decide)),Z263,Z263⟩,⟨Z1151,(R (R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1151,Z1151⟩,⟨Z1862,(R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1862,Z1862⟩,⟨bk49.2.1.1.2.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨Z391,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),Z391,Z391⟩,⟨(R (R Z1251 u86 86) u120 120),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2020,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z2020,Z2020⟩,⟨(R Z2834 u120 120),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [55,62] [16] 0 0 (by decide)) u56 56) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1500,(zp true [14,31,35] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk43.1.2.2.1.2.1,(R (R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120) u124 124),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3237,(R (R (zp false [17,24,57] [] 0 0 (by decide)) u18 18) u82 82),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z152,(zb 26 4 (by decide)),Z152,Z152⟩,⟨Z980,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z980,Z980⟩,⟨Z1665,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u86 86) u124 124),Z1665,Z1665⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,29,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z314,(zb 51 0 (by decide)),Z314,Z314⟩,⟨Z1167,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z1888,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1888,Z1888⟩,⟨(R Z2650 u56 56),(zp false [6,29,39] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1306,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1306,Z1306⟩,⟨Z2054,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z2054,Z2054⟩,⟨Z2966,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z2966,Z2966⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1524,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1524,Z1524⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3327,(R (R (zp false [17,53,57] [] 0 0 (by decide)) u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z184,(zb 33 0 (by decide)),Z184,Z184⟩,⟨(R u92 Z1032 92),(R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1770,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u86 86) u124 124),Z1770,Z1770⟩,⟨bk49.1.1.2.1.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨Z346,(zb 59 0 (by decide)),Z346,Z346⟩,⟨Z1189,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1189,Z1189⟩,⟨Z1964,(R (R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1964,Z1964⟩,⟨bk49.2.1.2.2.1,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u18 18) u82 82),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z483,(zp true [28,31] [16] 1 0 (by decide)),Z483,Z483⟩,⟨(R u92 Z1388 92),(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2090,(R (R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z2090,Z2090⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z741,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z741,Z741⟩,⟨Z1580,(zp true [19,26,28] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [17,57] [46] 0 1 (by decide)) u18 18) u82 82),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3393,(zp false [20,24,30] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 9 0 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z750,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z750,Z750⟩,⟨Z1585,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1585,Z1585⟩,⟨bk45.1.2.2.2.2.1,(zp false [29,57] [46] 0 1 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩⟩,⟨⟨Z189,(zb 34 4 (by decide)),Z189,Z189⟩,⟨Z1042,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1042,Z1042⟩,⟨Z1778,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1778,Z1778⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z351,(zb 59 4 (by decide)),Z351,Z351⟩,⟨Z1194,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u78 78) u90 90),Z1194,Z1194⟩,⟨Z1970,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z1970,Z1970⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [9,17,53] [] 0 0 (by decide)) u18 18) u82 82),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1394 92),(R (R (zp true [14,21,59] [] 0 0 (by decide)) u86 86) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R Z2100 u120 120),(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3105,(R (R (zp false [17,18,29] [] 0 0 (by decide)) u18 18) u82 82),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 14 1 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z812,(zp true [7,35,41] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1607,(R (R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1607,Z1607⟩,⟨bk109.2.1.1.2.1,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 41 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1103,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1103,Z1103⟩,⟨Z1838,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1838,Z1838⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,23,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1215,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1215,Z1215⟩,⟨Z1991,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1991,Z1991⟩,⟨Z2807,(R (R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u18 18) u82 82),Z2807,Z2807⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1471,(zp true [14,26,41] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨Z2197,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2197,Z2197⟩,⟨(R u126 Z3203 126),(R (R (zp false [17,23,33] [] 0 0 (by decide)) u18 18) u82 82),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 23 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u64 Z1629 64),(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk45.2.1.2.1.1,(zp false [3,23,29] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(m.conC 4 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1156,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨Z1876,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1876,Z1876⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [6,17,23] [] 0 0 (by decide)) u18 18) u82 82),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z396,(R (R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u86 86) u120 120),Z396,Z396⟩,⟨Z1266,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1266,Z1266⟩,⟨Z2038,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z2038,Z2038⟩,⟨Z2893,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u92 Z603 92),(zp true [7,11,35] [] 0 0 (by decide)),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1509,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1509,Z1509⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,29] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3262 u128 128),(R (R (zp false [17,29,53] [] 0 0 (by decide)) u18 18) u82 82),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z163,(zb 28 4 (by decide)),Z163,Z163⟩,⟨Z988,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z988,Z988⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [21,35,59] [] 0 0 (by decide)) u86 86) u124 124),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2457 u16 16),(zp false [5,6,23] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z329,(zb 53 1 (by decide)),Z329,Z329⟩,⟨Z1178,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u86 86),Z1178,Z1178⟩,⟨bk45.1.2.1.1.1,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(R (R (zp true [25,59] [16] 1 0 (by decide)) u90 90) u124 124),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨(R (R Z1328 u18 18) u28 28),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R (R Z1328 u18 18) u28 28),(R (R Z1328 u18 18) u28 28)⟩,⟨Z2064,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z2064,Z2064⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1533,(R (R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1533,Z1533⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [17,20] [40] 1 0 (by decide)) u18 18) u82 82),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3351,(zp false [18,23,24] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 11 1 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z761,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z761,Z761⟩,⟨Z1589,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1589,Z1589⟩,⟨bk45.2.1.1.1.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩⟩,⟨⟨Z193,(zb 35 3 (by decide)),Z193,Z193⟩,⟨Z1065,(zp true [11,28,41] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1782,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1782,Z1782⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u18 18) u82 82),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z356,(m.conC 7 (by decide)),Z356,Z356⟩,⟨Z1198,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u78 78) u90 90),Z1198,Z1198⟩,⟨Z1976,(zp true [26,28,35] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,23,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z512,(zp true [31,47] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R u92 Z1444 92),(zp true [14,22,31] [] 0 0 (by decide)),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (R (zp false [17,20,23] [] 0 0 (by decide)) u18 18) u82 82),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 14 5 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z822,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z822,Z822⟩,⟨Z1611,(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1611,Z1611⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u18 18) u82 82),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z247,(zb 41 4 (by decide)),Z247,Z247⟩,⟨Z1110,(zp true [11,41,47] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1847,(zp true [22,31,47] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z382,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z382,Z382⟩,⟨Z1232,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1232,Z1232⟩,⟨Z1995,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1995,Z1995⟩,⟨(R Z2812 u56 56),(R (R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u18 18) u82 82),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z565,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z565,Z565⟩,⟨Z1489,(zp true [14,26,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨Z2204,(zp true [41,47,62] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R (R u126 Z3207 126) u128 128),(R (R (zp false [17,23,54] [] 0 0 (by decide)) u18 18) u82 82),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 25 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z954,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z954,Z954⟩,⟨Z1653,(R (R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1653,Z1653⟩,⟨bk109.2.1.2.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zb 47 3 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1160,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z1880,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1880,Z1880⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,20,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z400,(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),Z400,Z400⟩,⟨Z1292,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1292,Z1292⟩,⟨Z2046,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2046,Z2046⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z609,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z609,Z609⟩,⟨Z1515,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1515,Z1515⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [9,17] [46] 0 1 (by decide)) u18 18) u82 82),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3274 64),(R (R (zp false [17,30,53] [] 0 0 (by decide)) u18 18) u82 82),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z173,(zb 31 0 (by decide)),Z173,Z173⟩,⟨Z999,(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),Z999,Z999⟩,⟨Z1742,(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),Z1742,Z1742⟩,⟨Z2483,(R (R (zp false [5,9,17] [] 0 0 (by decide)) u18 18) u82 82),Z2483,Z2483⟩⟩,⟨⟨Z333,(zb 54 3 (by decide)),Z333,Z333⟩,⟨Z1182,(R (R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78) u86 86) u120 120),Z1182,Z1182⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R Z2680 u120 120) u124 124),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z459,(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),Z459,Z459⟩,⟨Z1371,(zp true [14,19,22] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2077,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2077,Z2077⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1572,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1572,Z1572⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [17,24] [40] 1 0 (by decide)) u18 18) u82 82),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3359,(zp false [18,24,51] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 11 5 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z773,(zp true [7,28,37] [] 0 0 (by decide)),Z773,Z773⟩,⟨Z1597,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1597,Z1597⟩,⟨bk45.1.2.1.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 37 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1089 u86 86),(zp true [11,28,62] [] 0 0 (by decide)),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [5,17,51] [] 0 0 (by decide)) u18 18) u82 82),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z363,(zb 62 4 (by decide)),Z363,Z363⟩,⟨Z1202,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u90 90) u124 124),Z1202,Z1202⟩,⟨Z1982,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1982,Z1982⟩,⟨(R u126 Z2768 126),(zp false [9,23,57] [] 0 0 (by decide)),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),(zp true [14,22,62] [] 0 0 (by decide)),(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk109.2.2.2.2.1,(R (R (zp false [17,20,39] [] 0 0 (by decide)) u18 18) u82 82),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 18 5 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R Z826 u78 78),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1615,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u86 86) u90 90),Z1615,Z1615⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [3,17,51] [] 0 0 (by decide)) u18 18) u82 82),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z258,(zb 42 2 (by decide)),Z258,Z258⟩,⟨Z1148,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1148,Z1148⟩,⟨Z1856,(R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1856,Z1856⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z388,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),Z388,Z388⟩,⟨(R Z1248 u86 86),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z2006,(zp true [26,47,62] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2830,(R (R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u18 18) u82 82),Z2830,Z2830⟩⟩,⟨⟨(R Z589 u28 28),(R (R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120) u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1496,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1496,Z1496⟩,⟨bk43.1.2.2.2.1.2,(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3211,(R (R (zp false [17,24,39] [] 0 0 (by decide)) u18 18) u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,(zb 26 0 (by decide)),Z141,Z141⟩,⟨Z967,(zp true [11,14,41] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1659,(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),Z1659,Z1659⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,29,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z308,(zb 48 0 (by decide)),Z308,Z308⟩,⟨Z1164,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),Z1164,Z1164⟩,⟨Z1885,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1885,Z1885⟩,⟨Z2642,(zp false [6,23,39] [] 0 0 (by decide)),Z2642,Z2642⟩⟩,⟨⟨Z404,(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),Z404,Z404⟩,⟨(R Z1302 u90 90),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2050,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z2050,Z2050⟩,⟨Z2956,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z2956,Z2956⟩⟩,⟨⟨Z618,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨Z1520,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1520,Z1520⟩,⟨bk107.2.1.1.1.2.2,(R (R (R (zp false [15,17] [46] 0 0 (by decide)) u16 16) u18 18) u82 82),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3322,(R (R (zp false [17,39,57] [] 0 0 (by decide)) u18 18) u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z179,(zb 31 4 (by decide)),Z179,Z179⟩,⟨Z1022,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1022,Z1022⟩,⟨Z1755,(R (R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1755,Z1755⟩,⟨bk49.1.1.1.1.2.1,(zp false [5,9,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z340,(zb 57 0 (by decide)),Z340,Z340⟩,⟨Z1186,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨Z1949,(R (R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1949,Z1949⟩,⟨bk49.2.2.1.2.2.2,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.2,bk49.2.2.1.2.2.2⟩⟩,⟨⟨Z475,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),Z475,Z475⟩,⟨(R Z1384 u28 28),(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2084,(zp true [31,41,62] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z696,(zp true [7,22,37] [] 0 0 (by decide)),Z696,Z696⟩,⟨Z1576,(R (R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1576,Z1576⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [17,51] [46] 0 1 (by decide)) u18 18) u82 82),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3388,(zp false [18,29,54] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 13 3 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z808,(zp true [7,31,38] [] 0 0 (by decide)),Z808,Z808⟩,⟨Z1602,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1602,Z1602⟩,⟨bk109.1.2.2.2.2.1,(R (R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u18 18) u82 82),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 38 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1094,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1094,Z1094⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z372,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z372,Z372⟩,⟨Z1207,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨Z1987,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1987,Z1987⟩,⟨Z2801,(zp false [9,29,57] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨Z2177,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2177,Z2177⟩,⟨(R u126 Z3191 126),(R (R (zp false [17,20,57] [] 0 0 (by decide)) u18 18) u82 82),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 20 4 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1619,(R (R (R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u86 86) u90 90) u120 120),Z1619,Z1619⟩,⟨bk45.2.2.1.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z264,(zb 44 1 (by decide)),Z264,Z264⟩,⟨Z1152,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1152,Z1152⟩,⟨Z1863,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1863,Z1863⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z392,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),Z392,Z392⟩,⟨(R Z1252 u120 120),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2021,(zp true [28,31,47] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2835 u120 120),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z596,(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),Z596,Z596⟩,⟨Z1501,(zp true [14,31,37] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [3,17] [46] 0 1 (by decide)) u18 18) u82 82),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3255,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u18 18) u82 82),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z158,(zb 26 5 (by decide)),Z158,Z158⟩,⟨Z983,(zp true [11,14,62] [] 0 0 (by decide)),Z983,Z983⟩,⟨(R u92 Z1668 92),(R (zp true [21,28,62] [] 0 0 (by decide)) u86 86),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,30,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z320,(zb 51 1 (by decide)),Z320,Z320⟩,⟨Z1168,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1168,Z1168⟩,⟨Z1889,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1889,Z1889⟩,⟨(R Z2651 u56 56),(zp false [6,29,51] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z429,(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),Z429,Z429⟩,⟨Z1313,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z1313,Z1313⟩,⟨Z2056,(zp true [28,47,62] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R Z2968 u62 62),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,14,31] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1525,(zp true [14,47,62] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3335,(zp false [18,20,23] [] 0 0 (by decide)),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z185,(zb 33 1 (by decide)),Z185,Z185⟩,⟨(R u92 Z1033 92),(R (R (zp true [11,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1771,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z1771,Z1771⟩,⟨(R u49 Z2505 49),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z347,(zb 59 1 (by decide)),Z347,Z347⟩,⟨Z1190,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z1965,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),Z1965,Z1965⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [9,17,24] [] 0 0 (by decide)) u18 18) u82 82),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z484,(zp true [28,31] [32] 0 1 (by decide)),Z484,Z484⟩,⟨(R u92 Z1389 92),(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2093,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2093,Z2093⟩,⟨(R Z3047 u124 124),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1581,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1581,Z1581⟩,⟨bk107.2.1.2.2.2.1,(zp false [23,29] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3394,(zp false [20,24,51] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
