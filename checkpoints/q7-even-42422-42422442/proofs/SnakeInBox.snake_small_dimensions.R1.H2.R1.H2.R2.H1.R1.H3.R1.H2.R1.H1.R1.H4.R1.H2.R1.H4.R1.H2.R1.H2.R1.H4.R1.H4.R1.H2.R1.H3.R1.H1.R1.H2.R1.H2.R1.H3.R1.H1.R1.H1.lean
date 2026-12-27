import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s19281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116976278525132824) (lf 57349) (lf 57349)) (node (lf 97318390276241) (lf 134149546344456) (lf 97318390276241) (lf 97318390276241)) (node (lf 581655) (lf 7010564485504485965872) (lf 581655) (lf 581655)) (lf 3440913)) (node (node (lf 25840603766799) (lf 1117024657037197342) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 1062946276330831884) (lf 3825541145) (lf 3825541145)) (node (lf 1892515) (lf 1071961172301299772) (lf 1892515) (lf 1892515)) (lf 3318163)) (node (node (lf 1466531) (lf 136347495383086) (lf 1466531) (lf 1466531)) (node (lf 140750441922744) (lf 129754184122416) (lf 140750441922744) (lf 140750441922744)) (lf 62129722712141) (lf 1597470)) (node (node (lf 11544125602) (lf 7600959383852160712768) (lf 11544125602) (lf 11544125602)) (node (lf 131405666967695) (lf 801730897652367396) (lf 131405666967695) (lf 131405666967695)) (lf 16712114405) (lf 819734300642754576))) (node (node (node (lf 11074084997) (lf 8265096191712208519192) (lf 11074084997) (lf 11074084997)) (node (lf 133053122240674) (lf 1153012773199069192) (lf 133053122240674) (lf 133053122240674)) (node (lf 8120967257) (lf 8707718983484380266544) (lf 8120967257) (lf 8120967257)) (lf 3162407)) (node (node (lf 44533509398543) (lf 1080956277062320168) (lf 44533509398543) (lf 44533509398543)) (node (lf 136901614182553) (lf 9529950222) (lf 136901614182553) (lf 136901614182553)) (node (lf 15638241445) (lf 8560226103384309628990) (lf 15638241445) (lf 15638241445)) (lf 3309933)) (node (node (lf 100616656707719) (lf 1080987063388209198) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 134152767569976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8855504637150434525356) (lf 105564055535674)) (node (node (lf 59926672416805) (lf 9150593972437638709312) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388905489) (lf 8560145024297365651492) (lf 44535388905489) (lf 44535388905489)) (lf 13872496543863466164280) (lf 9664151568))) (node (node (node (lf 13356032135) (lf 11274616862) (lf 13356032135) (lf 13356032135)) (node (lf 34638307680295) (lf 1153035862943596552) (lf 34638307680295) (lf 34638307680295)) (node (lf 778333) (lf 7674701316454277955634) (lf 778333) (lf 778333)) (lf 3522871)) (node (node (lf 1745049) (lf 112161460944936) (lf 1745049) (lf 1745049)) (node (lf 1564735) (lf 96768029491236) (lf 1564735) (lf 1564735)) (lf 15503777959) (lf 3539321)) (node (node (lf 26940786647049) (lf 113261912113206) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877828) (lf 129755526299716) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129722695729) (lf 12886237248)) (node (node (lf 129754184655012) (lf 123158993305676) (lf 129754184655012) (lf 129754184655012)) (node (lf 123709085573265) (lf 1153022670817132582) (lf 123709085573265) (lf 123709085573265)) (lf 9445854497302812360920) (lf 9150666003643397701648))) (node (node (node (lf 110510650499205) (lf 927847081589604382) (lf 110510650499205) (lf 110510650499205)) (node (lf 9076626847213796245654) (lf 16375513100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457315920) (lf 7674701319752812838968) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490125)) (node (node (lf 1261056277933662216) (lf 105564659515436) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 1581121) (lf 17181229094) (lf 1581121) (lf 1581121)) (lf 128108474212521) (lf 107212584730648)) (node (node (lf 128104447402121) (lf 1117002666804314170) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 7010510435711887654948) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057660081) (lf 14228676692)) (node (node (lf 62125695688749) (lf 74770817318920) (lf 62125695688749) (lf 62125695688749)) (node (lf 696403) (lf 8707664936990316838954) (lf 696403) (lf 696403)) (lf 17248821441) (lf 9150341748868272947224)))) (node (node (node (node (lf 1106053) (lf 105563317338136) (lf 1106053) (lf 1106053)) (node (lf 132503030833297) (lf 6789140484234552836104) (lf 132503030833297) (lf 132503030833297)) (node (lf 2023641) (lf 7674674293757002055728) (lf 2023641) (lf 2023641)) (lf 3424537)) (node (node (lf 113809185431687) (lf 1008898681950552104) (lf 113809185431687) (lf 113809185431687)) (node (lf 66524816023593) (lf 107756703416332) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990851) (lf 1044942872669356092) (lf 1990851) (lf 1990851)) (lf 3473761)) (node (node (lf 95119098552453) (lf 954868679756480558) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 101167015591986) (lf 1614019) (lf 1614019)) (lf 110016382146554406048989228) (lf 1008900885470511148)) (node (node (lf 26941055131685) (lf 7600977398250670227520) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 828752495416639524) (lf 1712209) (lf 1712209)) (lf 2023543) (lf 1116971880478392336))) (node (node (node (lf 13221798021) (lf 9150593950447406153752) (lf 13221798021) (lf 13221798021)) (node (lf 7852204083) (lf 8560117987306438590472) (lf 7852204083) (lf 7852204083)) (node (lf 8120901657) (lf 9003074054247129382960) (lf 8120901657) (lf 8120901657)) (lf 3424553)) (node (node (lf 44533509398537) (lf 7822284270745919422504) (lf 44533509398537) (lf 44533509398537)) (node (lf 1116994424628641944) (lf 130851414065166) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16443547845) (lf 1153055657777070142) (lf 16443547845) (lf 16443547845)) (lf 3342703)) (node (node (lf 1035920284480454790) (lf 864791188308705334) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15503794375) (lf 13959299132) (lf 15503794375) (lf 15503794375)) (lf 13503521126143666995246) (lf 116559171977274)) (node (node (lf 33538124849165) (lf 136352327729216) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192777) (lf 8560226089090658467876) (lf 62128917192777) (lf 62128917192777)) (lf 13872496542763149099064) (lf 9150485859658302554128))) (node (node (node (lf 40133852274697) (lf 136347495284766) (lf 40133852274697) (lf 40133852274697)) (node (lf 135802102669491) (lf 78069352218636) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696389844770111562) (lf 1153035865762168882) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3440961)) (node (node (lf 2080579607) (lf 9150539916047970631720) (lf 2080579607) (lf 2080579607)) (node (lf 35738356211759) (lf 104464611000356) (lf 35738356211759) (lf 35738356211759)) (lf 66527500738633) (lf 3383707)) (node (node (lf 57727112224777) (lf 131953610063926) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 130855843250256) (lf 114912455614661) (lf 114912455614661)) (lf 13577312604388730732592) (lf 13423370312)) (node (node (lf 61026184060967) (lf 123159127523406) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724066449) (lf 140748628918310) (lf 114912724066449) (lf 114912724066449)) (lf 9445854497302006923448) (lf 83565970964504))) (node (node (node (lf 110512261243017) (lf 1117002666804314142) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362543159) (lf 90163980304396) (lf 4362543159) (lf 4362543159)) (node (lf 17181712600) (lf 8560226100085774745656) (lf 17181712600) (lf 17181712600)) (lf 3490127)) (node (node (lf 14564139161) (lf 113261241024556) (lf 14564139161) (lf 14564139161)) (node (lf 35738222010417) (lf 104465013653546) (lf 35738222010417) (lf 35738222010417)) (lf 136904835670185) (lf 10200834072)) (node (node (lf 101716168319113) (lf 13690830906) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551661581) (lf 6494019616045590200356) (lf 59928551661581) (lf 59928551661581)) (lf 141303419117745) (lf 15033983072)) (node (node (lf 62126769446959) (lf 91268592222216) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262711230546) (lf 1153022671085568042) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1157561459784024256) (lf 864774695634190360)))) (node (node (node (node (lf 106663500628100) (lf 109961363914776) (lf 106663500628100) (lf 106663500628100)) (node (lf 132504104607889) (lf 8781388844198808289288) (lf 132504104607889) (lf 132504104607889)) (node (lf 2023575) (lf 855780690384879664) (lf 2023575) (lf 2023575)) (lf 3359007)) (node (node (lf 13825605775) (lf 7822239234749645635624) (lf 13825605775) (lf 13825605775)) (node (lf 106115288719513) (lf 130849266171916) (lf 106115288719513) (lf 106115288719513)) (node (lf 7047258181) (lf 140751447654460) (lf 7047258181) (lf 7047258181)) (lf 3195235)) (node (node (lf 8412490009117514285188) (lf 1080973869248479278) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 134152364916786) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175177963) (lf 13087637548)) (node (node (lf 33538124898341) (lf 7822347334334842257472) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523155985) (lf 9002839860469435924516) (lf 44535523155985) (lf 44535523155985)) (lf 16712130803) (lf 8855193839290336739344))) (node (node (node (lf 9597689991) (lf 92362869375006) (lf 9597689991) (lf 9597689991)) (node (lf 4094107685) (lf 936823494652952584) (lf 4094107685) (lf 4094107685)) (node (lf 14564368537) (lf 828760191998033970) (lf 14564368537) (lf 14564368537)) (lf 3506479)) (node (node (lf 114910844559497) (lf 105564391079976) (lf 114910844559497) (lf 114910844559497)) (node (lf 67624193466427) (lf 765690006005432334) (lf 67624193466427) (lf 67624193466427)) (node (lf 7449944167) (lf 9003056057440805912656) (lf 7449944167) (lf 7449944167)) (lf 3506545)) (node (node (lf 22542605918217) (lf 7822284278442500816950) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 2097212) (lf 1646665) (lf 1646665)) (lf 1080995317913796814) (lf 136352529055802)) (node (node (lf 90673421238059478307602444) (lf 116561655005256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858317001) (lf 9003074047650059616292) (lf 114912858317001) (lf 114912858317001)) (lf 136905775456441) (lf 9150503874056812068880))) (node (node (node (lf 84122371432583) (lf 1008906378532012062) (lf 84122371432583) (lf 84122371432583)) (node (lf 101717107859607) (lf 11811553292) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 882806686598266936) (lf 794719) (lf 794719)) (lf 3547567)) (node (node (lf 12282175639) (lf 123156577386536) (lf 12282175639) (lf 12282175639)) (node (lf 34638576148511) (lf 134151425392676) (lf 34638576148511) (lf 34638576148511)) (lf 66527500509225) (lf 878301992559493136)) (node (node (lf 57728185999369) (lf 927847081589604410) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 130857453863016) (lf 128107132035269) (lf 128107132035269)) (lf 141303419363537) (lf 13691805772)) (node (node (lf 61026049810471) (lf 131955623329876) (lf 61026049810471) (lf 61026049810471)) (node (lf 132506252353737) (lf 1153052357631524902) (lf 132506252353737) (lf 132506252353737)) (lf 2097388) (lf 1116976278524903448))) (node (node (node (lf 7379454317793767399556) (lf 1117004865827602462) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737953558553) (lf 91263491948556) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 9003056044246666379320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473749)) (node (node (lf 1288081174635470862) (lf 131952938975276) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1441187619047702576) (lf 17181261866) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 9150666052579047833768) (lf 107213926793246)) (node (node (lf 128105521160329) (lf 1117009263874179130) (lf 128105521160329) (lf 128105521160329)) (node (lf 13960323268) (lf 1153014974101405732) (lf 13960323268) (lf 13960323268)) (lf 16577896691) (lf 16644333688)) (node (node (lf 62126769446957) (lf 101164197019656) (lf 62126769446957) (lf 62126769446957)) (node (lf 134154915848388) (lf 1098971775351881770) (lf 134154915848388) (lf 134154915848388)) (lf 3514795) (lf 1080947480969199640)))) (node (node (node (node (lf 4630585349) (lf 112160387203096) (lf 4630585349) (lf 4630585349)) (node (lf 1080969475564863632) (lf 747672308961034248) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5973385289) (lf 1062946276330930224) (lf 5973385289) (lf 5973385289)) (lf 3522847)) (node (node (lf 26939175854093) (lf 864783491727310888) (lf 26939175854093) (lf 26939175854093)) (node (lf 136901614297241) (lf 140753058463756) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315693605) (lf 1099008059235991612) (lf 7315693605) (lf 7315693605)) (lf 3342697)) (node (node (lf 88858040197222780681601030) (lf 13690830894) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 114361557975096) (lf 117111747289221) (lf 117111747289221)) (lf 16175177901) (lf 1008906383028650038)) (node (node (lf 59927477723179) (lf 8265096213702441074752) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192783) (lf 1062939679261163556) (lf 62128917192783) (lf 62128917192783)) (lf 16577781943) (lf 918813493921431568))) (node (node (node (lf 10134610055) (lf 954855485616750622) (lf 10134610055) (lf 10134610055)) (node (lf 1387172460931514418) (lf 8560145008904202862600) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 16711885001) (lf 855781789896507442) (lf 16711885001) (lf 16711885001)) (lf 3391797)) (node (node (lf 114361021636750) (lf 8855337967672552390696) (lf 114361021636750) (lf 114361021636750)) (node (lf 4362575931) (lf 1153025967741452302) (lf 4362575931) (lf 4362575931)) (node (lf 16577798375) (lf 1153052362329145452) (lf 16577798375) (lf 16577798375)) (lf 3424633)) (node (node (lf 31338833174537) (lf 105565330604086) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 129755123646526) (lf 57729796874309) (lf 57729796874309)) (lf 1974385) (lf 900827140743299136)) (node (node (lf 130304007577765) (lf 113263388508236) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573321) (lf 8560081975002093977638) (lf 123709085573321) (lf 123709085573321)) (lf 141303956185305) (lf 8855391997673941401616))) (node (node (node (lf 110511187370119) (lf 116553870163998) (lf 110511187370119) (lf 110511187370119)) (node (lf 135802505322675) (lf 13959299084) (lf 135802505322675) (lf 135802505322675)) (node (lf 12986944728738600517712) (lf 1071957873766400056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375433)) (node (node (lf 1261056275853262856) (lf 11543101484) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12886466742) (lf 11140562982) (lf 12886466742) (lf 12886466742)) (lf 136904835915945) (lf 10939924496)) (node (node (lf 128104447402149) (lf 1116998268757737530) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 17181818990) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507057856721) (lf 1008922875703066708)) (node (node (lf 91277957943850287122169870) (lf 136354475212896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8855446076609906966728) (lf 8707655929791062081578) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17249018081) (lf 7084306412609045069848))) (node (node (node (lf 9887797121270329483274) (lf 1080980466318344222) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 66524279136281) (lf 1044928579017981964) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 882809985133166652) (lf 1876163) (lf 1876163)) (lf 3424599)) (node (node (lf 352291) (lf 105557411708974) (lf 352291) (lf 352291)) (node (lf 141300197744825) (lf 104465416306736) (lf 141300197744825) (lf 141300197744825)) (lf 16040960235) (lf 112163272884254)) (node (node (lf 8560118009301034123400) (lf 15033172026) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 61028197556295) (lf 8560081973902582349860) (lf 61028197556295) (lf 61028197556295)) (lf 2007157) (lf 8855121781696298680336)) (node (node (lf 62126769446929) (lf 114358336749576) (lf 62126769446929) (lf 62126769446929)) (node (lf 729111) (lf 1153025969620500522) (lf 729111) (lf 729111)) (lf 3326217) (lf 9150404799263056248856))))) (node (node (node (node (node (lf 90117) (lf 10201022488) (lf 90117) (lf 90117)) (node (lf 132503030833321) (lf 17180983304) (lf 132503030833321) (lf 132503030833321)) (node (lf 974871) (lf 9002812845468741419056) (lf 974871) (lf 974871)) (lf 3522833)) (node (node (lf 43432789811215) (lf 16107044894) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639529) (lf 140749299908620) (lf 8120639529) (lf 8120639529)) (node (lf 1990891) (lf 1098982770468175932) (lf 1990891) (lf 1990891)) (lf 3375457)) (node (node (lf 1351717) (lf 475182) (lf 1351717) (lf 1351717)) (node (lf 140750441922736) (lf 130853695766576) (lf 140750441922736) (lf 140750441922736)) (lf 62129722662989) (lf 864783498371137576)) (node (node (lf 128654404575394) (lf 7822320312737077985344) (lf 128654404575394) (lf 128654404575394)) (node (lf 130855844044998) (lf 7010564478907416199204) (lf 130855844044998) (lf 130855844044998)) (lf 16712114389) (lf 900799095143383056))) (node (node (node (lf 13221568645) (lf 8855392002071987912728) (lf 13221568645) (lf 13221568645)) (node (lf 16241811618) (lf 6789194527430081380360) (lf 16241811618) (lf 16241811618)) (node (lf 6510288921) (lf 9002866888664269963312) (lf 6510288921) (lf 6510288921)) (lf 3211559)) (node (node (lf 26939175837705) (lf 1116985074618155048) (lf 26939175837705) (lf 26939175837705)) (node (lf 864792845495894168) (lf 104463134605326) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16443613413) (lf 9003056047545201262654) (lf 16443613413) (lf 16443613413)) (lf 3342701)) (node (node (lf 127005875314855) (lf 15033172014) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 17181376568) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1957999) (lf 107215269134394)) (node (node (lf 33538393350157) (lf 123158187999296) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192781) (lf 8707718976887310499876) (lf 62128917192781) (lf 62128917192781)) (lf 13872496543863466033208) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 11543085086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407855638) (lf 8781695088973470040072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 8707718984583891894322) (lf 761931) (lf 761931)) (lf 3359035)) (node (node (lf 1745029) (lf 113260972589096) (lf 1745029) (lf 1745029)) (node (lf 35738356244535) (lf 97867541135396) (lf 35738356244535) (lf 35738356244535)) (lf 9076870068535266164902) (lf 3187075)) (node (node (lf 57727649128485) (lf 116560447045686) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135164195684672269221896) (lf 17181474884) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129722499121) (lf 13087801408)) (node (node (lf 26941189349415) (lf 131955086458956) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178595473) (lf 855775192826740774) (lf 132505178595473) (lf 132505178595473)) (lf 9445854497302812360888) (lf 131951059927056))) (node (node (node (lf 92919001391241) (lf 1008911876090232862) (lf 92919001391241) (lf 92919001391241)) (node (lf 9076653869361651826838) (lf 2097164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345441489) (lf 8560145035292481929272) (lf 141302345441489) (lf 141302345441489)) (lf 3359055)) (node (node (lf 12416393367) (lf 8855337969871575646252) (lf 12416393367) (lf 12416393367)) (node (lf 35738356260921) (lf 96768432144426) (lf 35738356260921) (lf 35738356260921)) (lf 136905372803273) (lf 900827138058944536)) (node (node (lf 101716705222821) (lf 13422362682) (lf 101716705222821) (lf 101716705222821)) (node (lf 5302231115) (lf 8560036937906308562980) (lf 5302231115) (lf 5302231115)) (lf 141303419314385) (lf 1080987068958376032)) (node (node (lf 35737416622121) (lf 140746615259144) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 1153019372550635562) (lf 1744981) (lf 1744981)) (lf 141303956250849) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 8265042148516679974936) (lf 1335429) (lf 1335429)) (node (lf 106114751733905) (lf 738665109706276872) (lf 106114751733905) (lf 106114751733905)) (node (lf 1777815) (lf 8560118009296671146032) (lf 1777815) (lf 1777815)) (lf 3473689)) (node (node (lf 9664848006) (lf 11274666024) (lf 9664848006) (lf 9664848006)) (node (lf 66524816023577) (lf 114354578489356) (lf 66524816023577) (lf 66524816023577)) (node (lf 1597603) (lf 1071964470836232252) (lf 1597603) (lf 1597603)) (lf 3490145)) (node (node (lf 125905692598437) (lf 1008911876090232878) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 11945869362) (lf 1630403) (lf 1630403)) (lf 13429734148749316948012) (lf 1008913530458210348)) (node (node (lf 33538393350187) (lf 8265060184905422045248) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535523156041) (lf 7010591500505180471332) (lf 44535523156041) (lf 44535523156041)) (lf 8121147507) (lf 9663922192))) (node (node (node (lf 1006706695) (lf 123155503644696) (lf 1006706695) (lf 1006706695)) (node (lf 4094058533) (lf 1153022668803866632) (lf 4094058533) (lf 4094058533)) (node (lf 15101272277) (lf 1153051258790969392) (lf 15101272277) (lf 15101272277)) (lf 3195179)) (node (node (lf 10035389090457605750792) (lf 8265006128515753967656) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1116998273120665752) (lf 17181032462) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 16443547813) (lf 1153035866970128452) (lf 16443547813) (lf 16443547813)) (lf 3408241)) (node (node (lf 1384489) (lf 954863182198292534) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 15570108476) (lf 13490512007) (lf 13490512007)) (lf 13503516619794991923246) (lf 123158389325882)) (node (node (lf 59927477723173) (lf 8855355999663247949896) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750363153) (lf 8707908128071660404772) (lf 53331750363153) (lf 53331750363153)) (lf 141303956300021) (lf 109960827043856))) (node (node (node (lf 40134926016521) (lf 376862) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015777091751) (lf 11006148620) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 1153051258925187122) (lf 6510321749) (lf 6510321749)) (lf 3473729)) (node (node (lf 3691192343) (lf 116559507521576) (lf 3691192343) (lf 3691192343)) (node (lf 35738356211743) (lf 114360215797796) (lf 35738356211743) (lf 35738356211743)) (lf 66528037642313) (lf 878285499884830736)) (node (node (lf 31339370061833) (lf 136351656640566) (lf 31339370061833) (lf 31339370061833)) (node (lf 110514274869385) (lf 134154378182736) (lf 110514274869385) (lf 110514274869385)) (lf 132507192107217) (lf 954875284275494988)) (node (node (lf 61027123601455) (lf 136353267253326) (lf 61027123601455) (lf 61027123601455)) (node (lf 132506252353741) (lf 8560145025396877279270) (lf 132506252353741) (lf 132506252353741)) (lf 9445854496202495295672) (lf 900803493189894168))) (node (node (node (lf 6198790635083801870468) (lf 13422362654) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3825655849) (lf 1044925280483049484) (lf 3825655849) (lf 3825655849)) (node (lf 17181712592) (lf 8781587028970692018232) (lf 17181712592) (lf 17181712592)) (lf 3539279)) (node (node (lf 972878684850667656) (lf 8855392013067104190508) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11806208975238779568176) (lf 114360618450986) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9150666052579048063176) (lf 10939990040)) (node (node (lf 128105521160357) (lf 954876376337989690) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114897932) (lf 765702100633337892) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9445818464107210014896) (lf 1117024662070427760)) (node (node (lf 62125695688721) (lf 93467615510536) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544308436063486623812) (lf 1044928579018129450) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3187075) (lf 927825091356901400)))) (node (node (node (node (lf 1089541) (lf 7600977376260437671960) (lf 1089541) (lf 1089541)) (node (lf 864788446778294416) (lf 1153011673687425032) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 135254427353238) (lf 882802288551755824) (lf 135254427353238) (lf 135254427353238)) (lf 3440927)) (node (node (lf 13825597574) (lf 8264961092519480180776) (lf 13825597574) (lf 13825597574)) (node (lf 136902151184567) (lf 17180360716) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047258149) (lf 1062977062656868412) (lf 7047258149) (lf 7047258149)) (lf 3228003)) (node (node (lf 1026913085091496068) (lf 13422362670) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115943859833552900) (lf 17181327410) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906726061) (lf 123158389325870)) (node (node (lf 24741897609229) (lf 8855365002464456196160) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 1153022670682914852) (lf 53331750412361) (lf 53331750412361)) (lf 16712130791) (lf 9150341744470226436112))) (node (node (node (lf 10134560903) (lf 864783491727163422) (lf 10134560903) (lf 10134560903)) (node (lf 7852236857) (lf 1044909887320457224) (lf 7852236857) (lf 7852236857)) (node (lf 15101272265) (lf 7010591508201761865778) (lf 15101272265) (lf 15101272265)) (lf 3178801)) (node (node (lf 96766755192968) (lf 7527172394363048755240) (lf 96766755192968) (lf 96766755192968)) (node (lf 33539064487979) (lf 882783596854083598) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274535) (lf 1153055658985029712) (lf 7047274535) (lf 7047274535)) (lf 3252619)) (node (node (lf 57727112241189) (lf 8265006136212335362102) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 107764890763326) (lf 57729259987013) (lf 57729259987013)) (lf 131957436268750) (lf 1335354)) (node (node (lf 97318390292645) (lf 123158724870216) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 1153051257985663012) (lf 123709085573325) (lf 123709085573325)) (lf 141303956283625) (lf 112159850332176))) (node (node (node (lf 92918464454791) (lf 12214255646) (lf 92918464454791) (lf 92918464454791)) (node (lf 135802102669479) (lf 12348489740) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 936849882932019256) (lf 778319) (lf 778319)) (lf 3195205)) (node (node (lf 12282159239) (lf 131952670539816) (lf 12282159239) (lf 12282159239)) (node (lf 34638576082975) (lf 17181212708) (lf 34638576082975) (lf 34638576082975)) (lf 108807456308923179341512744) (lf 918841536031588368)) (node (node (lf 89464347826477860678582280) (lf 954868679756480570) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455598217) (lf 17181769832) (lf 114912455598217) (lf 114912455598217)) (lf 141303419363505) (lf 1008919579315667022)) (node (node (lf 61027123585067) (lf 136353669906516) (lf 61027123585067) (lf 61027123585067)) (node (lf 123709085524113) (lf 792726996932493354) (lf 123709085524113) (lf 123709085524113)) (lf 1999084) (lf 10200793112))) (node (node (node (lf 2885787659) (lf 13690830878) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023607) (lf 792726996127137804) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 1153049060304551992) (lf 1892581) (lf 1892581)) (lf 3490133)) (node (node (lf 10551960982613777367054) (lf 136350985551916) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047669808) (lf 97868346441776) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 9150666052578913616040) (lf 100066497314846)) (node (node (lf 6789194545579406164104) (lf 14227767354) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15839396045) (lf 6789194542823244169252) (lf 15839396045) (lf 15839396045)) (lf 16443662515) (lf 16644595832)) (node (node (lf 35737416572945) (lf 9127297032) (lf 35737416572945) (lf 35737416572945)) (node (lf 778329) (lf 140748897353770) (lf 778329) (lf 778329)) (lf 3547567) (lf 10200924184)))) (node (node (node (node (lf 2483134469) (lf 8265069170114444247064) (lf 2483134469) (lf 2483134469)) (node (lf 1080969475564830864) (lf 7010510420318724866056) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8120901717) (lf 1098975073886765104) (lf 8120901717) (lf 8120901717)) (lf 3178789)) (node (node (lf 44531361898509) (lf 900812289283145768) (lf 44531361898509) (lf 44531361898509)) (node (lf 106115288604825) (lf 140753326931980) (lf 106115288604825) (lf 106115288604825)) (node (lf 7852564549) (lf 140753326932028) (lf 7852564549) (lf 7852564549)) (lf 3178861)) (node (node (lf 88859811120685952419553314) (lf 13825065006) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670172896167502018) (lf 127555697705016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132507057627309) (lf 1008913531129298998)) (node (node (lf 59926403964941) (lf 8855392024062220468288) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412305) (lf 1098968476816998436) (lf 53331750412305) (lf 53331750412305)) (lf 2039929) (lf 1116971880478523408))) (node (node (node (lf 11208351879) (lf 1008898681950502942) (lf 11208351879) (lf 11208351879)) (node (lf 1387172460663029796) (lf 1153025967338799112) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 14564270233) (lf 1062947375842558002) (lf 14564270233) (lf 14564270233)) (lf 3359031)) (node (node (lf 936845489248256136) (lf 109962437656616) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 35738222026797) (lf 1153049057485979662) (lf 35738222026797) (lf 35738222026797)) (lf 15638257863) (lf 3449251)) (node (node (lf 57728185999399) (lf 109963377180726) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 130854635290686) (lf 44535120437257) (lf 44535120437257)) (lf 62129856946281) (lf 954868685058244672)) (node (node (lf 96768634470564) (lf 8855392030659290234956) (lf 96768634470564) (lf 96768634470564)) (node (lf 132505178595529) (lf 7010564480006927826982) (lf 132505178595529) (lf 132505178595529)) (lf 141303956185273) (lf 116557896908816))) (node (node (node (lf 110512261111943) (lf 123151745237022) (lf 110512261111943) (lf 110512261111943)) (node (lf 7010591510958326464662) (lf 15570108428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944728738600517712) (lf 1098979471933276216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408201)) (node (node (lf 1261056277933662230) (lf 100067101294636) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 1573055) (lf 104464745218086) (lf 1573055) (lf 1573055)) (lf 128108608430249) (lf 13087408144)) (node (node (lf 97318121824393) (lf 12885426234) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560226109437932765320) (lf 6494001601647080685604) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507057856689) (lf 1008922877850550356)) (node (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 9002803834970951778346) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 17249018049) (lf 7379454317788934766616))) (node (node (node (lf 9887797121270128132100) (lf 14227767326) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362543145) (lf 1062942977795899404) (lf 4362543145) (lf 4362543145)) (node (lf 1925351) (lf 936853181466918972) (lf 1925351) (lf 1925351)) (lf 3473751)) (node (node (lf 1351843) (lf 109955995090990) (lf 1351843) (lf 1351843)) (node (lf 141300197744817) (lf 107763951239216) (lf 141300197744817) (lf 141300197744817)) (lf 15906726059) (lf 123158389325854)) (node (node (lf 8560118009301034107016) (lf 1117024657037197370) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100948774286038799349235726) (lf 8707655926492527198244) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8121131093) (lf 9150269686876188377104)) (node (node (lf 91882494649641645491191848) (lf 127552476479496) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 680007) (lf 1153029268155433002) (lf 680007) (lf 680007)) (lf 3195149) (lf 100065759117336))))) (node (node (node (node (node (lf 90119) (lf 8265006119719660945432) (lf 90119) (lf 90119)) (node (lf 106114751766673) (lf 6125057697579801018376) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038938879508502) (lf 1153019372953288752) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3375385)) (node (node (lf 43433863553039) (lf 16643981342) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639513) (lf 855785088431357964) (lf 8120639513) (lf 8120639513)) (node (lf 1925315) (lf 140750239547452) (lf 1925315) (lf 1925315)) (lf 3408225)) (node (node (lf 3020234789) (lf 918839882200645678) (lf 3020234789) (lf 3020234789)) (node (lf 140750441873584) (lf 134152230699056) (lf 140750441873584) (lf 140750441873584)) (lf 62129722466349) (lf 1008913530189774888)) (node (node (lf 15704875170) (lf 8855337980866691924032) (lf 15704875170) (lf 15704875170)) (node (lf 114363102445710) (lf 9002812838871671652388) (lf 114363102445710) (lf 114363102445710)) (lf 16443547861) (lf 918813493921300496))) (node (node (node (lf 1351813) (lf 116558433779736) (lf 1351813) (lf 1351813)) (node (lf 4094107699) (lf 792708305234821128) (lf 4094107699) (lf 4094107699)) (node (lf 8120901705) (lf 8560226095687728234544) (lf 8120901705) (lf 8120901705)) (lf 3227943)) (node (node (lf 44531361882121) (lf 11274764328) (lf 44531361882121) (lf 44531361882121)) (node (lf 1116998273120780456) (lf 114358739402766) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15906676933) (lf 9003074061943710777406) (lf 15906676933) (lf 15906676933)) (lf 3162479)) (node (node (lf 819747502366670982) (lf 16107044910) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302198343) (lf 12751192124) (lf 5302198343) (lf 5302198343)) (lf 62129856700463) (lf 109964249595962)) (node (node (lf 59927477755949) (lf 9150666030031676768320) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750395921) (lf 9002866882067200196644) (lf 53331750395921) (lf 53331750395921)) (lf 113643491687329514818043960) (lf 8265042144118633463824))) (node (node (node (lf 1122313) (lf 105557411610654) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 1153049057083326472) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007709) (lf 9002866889763781591090) (lf 1007709) (lf 1007709)) (lf 3350935)) (node (node (lf 14228324484) (lf 8265096200508301541416) (lf 14228324484) (lf 14228324484)) (node (lf 35738356244527) (lf 101166076067876) (lf 35738356244527) (lf 35738356244527)) (lf 1908841) (lf 3219847)) (node (node (lf 31338833158153) (lf 9150593966940080570422) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877768) (lf 127557308317776) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13577312605488510795824) (lf 954873085252239432)) (node (node (lf 34637904994347) (lf 136353133035596) (lf 34637904994347) (lf 34637904994347)) (node (lf 123709085556937) (lf 882796790993616934) (lf 123709085556937) (lf 123709085556937)) (lf 9445854497302812229816) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 12885426206) (lf 110511187435657) (lf 110511187435657)) (node (lf 9076653868811560468630) (lf 765702099425329164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589619408) (lf 8707718987882426777656) (lf 140752589619408) (lf 140752589619408)) (lf 3440975)) (node (node (lf 12416393353) (lf 109962706092076) (lf 12416393353) (lf 12416393353)) (node (lf 35738356260913) (lf 97867943788586) (lf 35738356260913) (lf 35738356260913)) (lf 136905372803241) (lf 1080971123154092056)) (node (node (lf 97318121808009) (lf 1008918473160097850) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 8781397866791225835556) (lf 1679437) (lf 1679437)) (lf 141303419314353) (lf 1117015865977405536)) (node (node (lf 62125695688745) (lf 78074452492296) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400632900) (lf 828755793951522858) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303956119745) (lf 8855211858086892765208)))) (node (node (node (node (lf 1597573) (lf 8855337958876459368472) (lf 1597573) (lf 1597573)) (node (lf 132504104607913) (lf 7010501413119470108680) (lf 132504104607913) (lf 132504104607913)) (node (lf 2023623) (lf 8707691961886615994416) (lf 2023623) (lf 2023623)) (lf 3490073)) (node (node (lf 113259362508934) (lf 819747495050919976) (lf 113259362508934) (lf 113259362508934)) (node (lf 66524279021593) (lf 127550328635404) (lf 66524279021593) (lf 66524279021593)) (node (lf 8929278100447367282850) (lf 140750642249788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795)) (node (node (lf 774711505958748292) (lf 1116998268757737518) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 114361155321906) (lf 1613893) (lf 1613893)) (lf 13429720636300764741676) (lf 1116999921515298860)) (node (node (lf 26941055131661) (lf 8855355995265201438784) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 8560118002699601379364) (lf 53331750412365) (lf 53331750412365)) (lf 8121147495) (lf 7379454313390888255504))) (node (node (node (lf 2617319431) (lf 131951596797976) (lf 2617319431) (lf 2617319431)) (node (lf 7852236851) (lf 855758700152324104) (lf 7852236851) (lf 7852236851)) (node (lf 14564368585) (lf 9003083061446384140336) (lf 14564368585) (lf 14564368585)) (lf 3244331)) (node (node (lf 114908697059465) (lf 8855301938875533361192) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638710399027) (lf 1153011674090078222) (lf 34638710399027) (lf 34638710399027)) (node (lf 15369543845) (lf 1153049061109858372) (lf 15369543845) (lf 15369543845)) (lf 3457393)) (node (node (lf 26940786663461) (lf 12214288438) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165191) (lf 15838576700) (lf 13893165191) (lf 13893165191)) (lf 1080995317913796814) (lf 131954482479162)) (node (node (lf 59926403915789) (lf 112163608428616) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843385361) (lf 8781695104366632828964) (lf 62127843385361) (lf 62127843385361)) (lf 141303956300009) (lf 8265060158517142978576))) (node (node (node (lf 40134926082057) (lf 100059450884126) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015777091735) (lf 11140382732) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321741) (lf 1153055656971763762) (lf 6510321741) (lf 6510321741)) (lf 3506497)) (node (node (lf 3691241495) (lf 8855446054063609479208) (lf 3691241495) (lf 3691241495)) (node (lf 35738356146207) (lf 127554355527716) (lf 35738356146207) (lf 35738356146207)) (lf 66528037642281) (lf 107212047630352)) (node (node (lf 57728186064937) (lf 900825483422728250) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035271) (lf 17181573200) (lf 128107132035271) (lf 128107132035271)) (lf 141303419363561) (lf 1008918477656555596)) (node (node (lf 61026184060943) (lf 8855446078252865290324) (lf 61026184060943) (lf 61026184060943)) (node (lf 123709085556881) (lf 8781695105466144456742) (lf 123709085556881) (lf 123709085556881)) (lf 17248985325) (lf 927825091356770328))) (node (node (node (lf 7379454317793297612932) (lf 1008918473160097822) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825655833) (lf 1062939679260966924) (lf 3825655833) (lf 3825655833)) (node (lf 140752589619408) (lf 9002947957855609290808) (lf 140752589619408) (lf 140752589619408)) (lf 3375445)) (node (node (lf 1288081172555022350) (lf 116559775957036) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 11806208975238779568176) (lf 127554758180906) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9150666052579048063144) (lf 10201096216)) (node (node (lf 128104447385737) (lf 13825065018) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323589) (lf 8560054952304818077732) (lf 130306155323589) (lf 130306155323589)) (lf 9445818463007429755056) (lf 16107462768)) (node (node (lf 35737416605737) (lf 96766150443016) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443449557) (lf 1062942977796046890) (lf 16443449557) (lf 16443449557)) (lf 3252619) (lf 954846689523777560)))) (node (node (node (node (lf 872488965) (lf 8265060162915189489688) (lf 872488965) (lf 872488965)) (node (lf 1080969475564863656) (lf 6494001586253917896712) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1777753) (lf 936845484885508144) (lf 1777753) (lf 1777753)) (lf 3473695)) (node (node (lf 1187857) (lf 9150404808059149271080) (lf 1187857) (lf 1187857)) (node (lf 101717107875993) (lf 140750239547404) (lf 101717107875993) (lf 101717107875993)) (node (lf 7852630117) (lf 1071984262045827132) (lf 7852630117) (lf 7852630117)) (lf 3211625)) (node (node (lf 1026915284114751620) (lf 927853678659469358) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 12348522552) (lf 117111747322053) (lf 117111747322053)) (lf 16175177957) (lf 1597486)) (node (node (lf 59926403964965) (lf 9150512907644345892928) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434569) (lf 855774093315112996) (lf 62127843434569) (lf 62127843434569)) (lf 16712130743) (lf 92368640737296))) (node (node (node (lf 11208302727) (lf 900812289282998302) (lf 11208302727) (lf 11208302727)) (node (lf 7852204069) (lf 1071931485487333384) (lf 7852204069) (lf 7852204069)) (node (lf 16711950553) (lf 9002839868166017318962) (lf 16711950553) (lf 16711950553)) (lf 3211569)) (node (node (lf 114358941237384) (lf 7822320299542938452008) (lf 114358941237384) (lf 114358941237384)) (node (lf 34638576115755) (lf 1044913185855340558) (lf 34638576115755) (lf 34638576115755)) (node (lf 7449927719) (lf 1153051262549065832) (lf 7449927719) (lf 7449927719)) (lf 3375481)) (node (node (lf 26940786663433) (lf 8855301946572114755638) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 114361960628286) (lf 40136939708425) (lf 40136939708425)) (lf 131957436235982) (lf 1597498)) (node (node (lf 130304007577771) (lf 131954818023496) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178595533) (lf 1153055656032239652) (lf 132505178595533) (lf 132505178595533)) (lf 141303956283609) (lf 8265069165716397735952))) (node (node (node (lf 110510650499207) (lf 105557411708958) (lf 110510650499207) (lf 110510650499207)) (node (lf 105015642841255) (lf 491532) (lf 105015642841255) (lf 105015642841255)) (node (lf 778271) (lf 1044936275599523896) (lf 778271) (lf 778271)) (lf 3227973)) (node (node (lf 1253401) (lf 136350717116456) (lf 1253401) (lf 1253401)) (node (lf 34638307647519) (lf 96768163708966) (lf 34638307647519) (lf 34638307647519)) (lf 136905372803303) (lf 1008913528579162128)) (node (node (lf 97318121824421) (lf 1008911876090232890) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668971721) (lf 130857722298476) (lf 128107668971721) (lf 128107668971721)) (lf 132507191877809) (lf 13825761358)) (node (node (lf 61027123585063) (lf 9150666047623862812768) (lf 61027123585063) (lf 61027123585063)) (node (lf 132505178546321) (lf 7010555475006696325162) (lf 132505178546321) (lf 132505178546321)) (lf 17181868268) (lf 6715371531134182948888))) (node (node (node (lf 42334217707533) (lf 13825064990) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772715033) (lf 828755793682972684) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925349) (lf 9003074058645175894072) (lf 1925349) (lf 1925349)) (lf 3539285)) (node (node (lf 303139) (lf 864791188308672558) (lf 303139) (lf 303139)) (node (lf 1441187618913452080) (lf 101166881374256) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7449976939) (lf 107214597963806)) (node (node (lf 8560081976655523119240) (lf 1080987063388209210) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15839371460) (lf 792723698397610020) (lf 15839371460) (lf 15839371460)) (lf 16577880243) (lf 7526956208386795044880)) (node (node (lf 62126769446953) (lf 104462731952136) (lf 62126769446953) (lf 62126769446953)) (node (lf 729159) (lf 8707718980185845383210) (lf 729159) (lf 729159)) (lf 3178761) (lf 7084369463003828371480)))) (node (node (node (node (lf 4630618117) (lf 9150512885654113337368) (lf 4630618117) (lf 4630618117)) (node (lf 3959873587) (lf 8560036922513145774088) (lf 3959873587) (lf 3959873587)) (node (lf 5973385241) (lf 140749300006960) (lf 5973385241) (lf 5973385241)) (lf 3227941)) (node (node (lf 26939175854089) (lf 954855485616898088) (lf 26939175854089) (lf 26939175854089)) (node (lf 136902151184553) (lf 96766553096206) (lf 136902151184553) (lf 136902151184553)) (node (lf 15906709733) (lf 140753461166140) (lf 15906709733) (lf 15906709733)) (lf 3195245)) (node (node (lf 88859811084653856798556166) (lf 1080980466318344238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 129754720993336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906676909) (lf 12215148598)) (node (node (lf 33538393350181) (lf 116561118134336) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750395977) (lf 140748494700580) (lf 53331750395977) (lf 53331750395977)) (lf 66528306077753) (lf 9664053264))) (node (node (node (lf 13355835527) (lf 1080956277062172702) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 8560172030501967134728) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 1098976173398392882) (lf 16711884953) (lf 16711884953)) (lf 3408183)) (node (node (lf 114361021636744) (lf 8265060171711282511912) (lf 114361021636744) (lf 114361021636744)) (node (lf 4094124077) (lf 91270471270436) (lf 4094124077) (lf 4094124077)) (lf 15638257831) (lf 3473785)) (node (node (lf 57727112241161) (lf 8265060179407863906358) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 17181425726) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946225) (lf 954870336271843392)) (node (node (lf 129754184655018) (lf 116561923440716) (lf 129754184655018) (lf 129754184655018)) (node (lf 114912858284177) (lf 828753594928267302) (lf 114912858284177) (lf 114912858284177)) (lf 141303956054201) (lf 9150593946049359642640))) (node (node (node (lf 84122371432581) (lf 136347495383070) (lf 84122371432581) (lf 84122371432581)) (node (lf 9076653869361651925158) (lf 15838576652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348696) (lf 140749836877880) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424585)) (node (node (lf 10330573028832560988168) (lf 1008900880973905964) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12886466742) (lf 114360350015526) (lf 12886466742) (lf 12886466742)) (lf 136905372803301) (lf 878296495538143256)) (node (node (lf 128104984289447) (lf 918844280247222330) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262138234951729288) (lf 6789149506826970382372) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 141303419347153) (lf 1080980471888609364)) (node (node (lf 26941189365801) (lf 2097235) (lf 26941189365801) (lf 26941189365801)) (node (lf 8855446076609906966672) (lf 1153018273038991402) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 17248952545) (lf 8264898033328603856920))) (node (node (node (lf 9887797121270329483268) (lf 1080987063388209182) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4362543129) (lf 140748897206284) (lf 4362543129) (lf 4362543129)) (node (lf 1990887) (lf 1044939574134423612) (lf 1990887) (lf 1990887)) (lf 3539287)) (node (node (lf 1368227) (lf 116553870164014) (lf 1368227) (lf 1368227)) (node (lf 141300197695665) (lf 114361021104176) (lf 141300197695665) (lf 141300197695665)) (lf 16040943787) (lf 136352529055774)) (node (node (lf 32438747504683) (lf 16107044922) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929465358) (lf 1153018272636338212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16712114419) (lf 83572547584016)) (node (node (lf 91882494582086001678942224) (lf 129751499767816) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 778311) (lf 9003083058147849257002) (lf 778311) (lf 778311)) (lf 3293453) (lf 1008889885857628184))))) (node (node (node (node (node (lf 548871) (lf 9150449835259330035736) (lf 548871) (lf 548871)) (node (lf 132504104607917) (lf 6493992579054663139336) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777863) (lf 828759092486406192) (lf 1777863) (lf 1777863)) (lf 3408153)) (node (node (lf 43433863667727) (lf 94569274638376) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737953443865) (lf 104457765879820) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925283) (lf 936856480001851452) (lf 1925283) (lf 1925283)) (lf 3440993)) (node (node (lf 88255274378863047984037892) (lf 927847081589604398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 17181311024) (lf 565315) (lf 565315)) (lf 13429734148749317144620) (lf 13087604776)) (node (node (lf 1417261) (lf 109964048269376) (lf 1417261) (lf 1417261)) (node (lf 130855776862350) (lf 1153019372147982372) (lf 130855776862350) (lf 130855776862350)) (lf 1117027414004498644) (lf 1008885487810887696))) (node (node (node (lf 1613957) (lf 8855446045267516456984) (lf 1613957) (lf 1613957)) (node (lf 3825623077) (lf 8560081958509419560968) (lf 3825623077) (lf 3825623077)) (node (lf 5973286937) (lf 1153049059767681072) (lf 5973286937) (lf 5973286937)) (lf 3326247)) (node (node (lf 44533509398541) (lf 7379562412976084877352) (lf 44533509398541) (lf 44533509398541)) (node (lf 1116998273120780440) (lf 127552879132686) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15906676901) (lf 9003083069142965534782) (lf 15906676901) (lf 15906676901)) (lf 3211631)) (node (node (lf 1035927981128999074) (lf 16643981358) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13893181639) (lf 13153894460) (lf 13893181639) (lf 13893181639)) (lf 13503521126143666995278) (lf 112163272884282)) (node (node (lf 59926672416781) (lf 131954281152576) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843418129) (lf 1153025969217847332) (lf 62127843418129) (lf 62127843418129)) (lf 13872496543862660726840) (lf 8855337954478412857360))) (node (node (node (lf 22541666230281) (lf 116553870065694) (lf 22541666230281) (lf 22541666230281)) (node (lf 101717107957911) (lf 9529573388) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007691) (lf 1153025970157371442) (lf 1007691) (lf 1007691)) (lf 3375425)) (node (node (lf 1237015) (lf 8855392010868080934952) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 11006345252) (lf 35738356244511) (lf 35738356244511)) (lf 66527500755017) (lf 3416479)) (node (node (lf 57728185999397) (lf 123157516910646) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485861384) (lf 129756331606096) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13577312605488242360368) (lf 1008916280780783688)) (node (node (lf 61026184060971) (lf 116562057658446) (lf 61026184060971) (lf 61026184060971)) (node (lf 132505178579145) (lf 1044926379994873894) (lf 132505178579145) (lf 132505178579145)) (lf 9187586568371679461560) (lf 756688302966554648))) (node (node (node (lf 110512261177481) (lf 1080973869248479262) (lf 110512261177481) (lf 110512261177481)) (node (lf 1515577) (lf 792723697592205324) (lf 1515577) (lf 1515577)) (node (lf 15101264080) (lf 9002866893062316474424) (lf 15101264080) (lf 15101264080)) (lf 3457359)) (node (node (lf 14563877001) (lf 112161729380396) (lf 14563877001) (lf 14563877001)) (node (lf 35738356228145) (lf 11408998442) (lf 35738356228145) (lf 35738356228145)) (lf 132506789159081) (lf 1116999920173121560)) (node (node (lf 128104984289445) (lf 1080976068271767610) (lf 128104984289445) (lf 128104984289445)) (node (lf 42336231399437) (lf 1153012775078117412) (lf 42336231399437) (lf 42336231399437)) (lf 132506789224625) (lf 15033720928)) (node (node (lf 35737416622097) (lf 90169080578056) (lf 35737416622097) (lf 35737416622097)) (node (lf 12544200349672429731908) (lf 7010591503803715354666) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 141303419248833) (lf 94568200896536)))) (node (node (node (node (lf 1597575) (lf 9150485864056349065240) (lf 1597575) (lf 1597575)) (node (lf 132503030800529) (lf 8560027915313891016712) (lf 132503030800529) (lf 132503030800529)) (node (lf 1630359) (lf 9002839867066505691184) (lf 1630359) (lf 1630359)) (lf 3522841)) (node (node (lf 113259362508934) (lf 7084369471799921393704) (lf 113259362508934) (lf 113259362508934)) (node (lf 106115288719529) (lf 129749620326412) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315726437) (lf 1044949469739221052) (lf 7315726437) (lf 7315726437)) (lf 3539297)) (node (node (lf 1026915284316102818) (lf 12885426222) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 46734412161093) (lf 127555295051826) (lf 46734412161093) (lf 46734412161093)) (lf 13429734148748914294828) (lf 11544059948)) (node (node (lf 59926672416811) (lf 112163071557696) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843434573) (lf 8707691955289546227748) (lf 62127843434573) (lf 62127843434573)) (lf 8121147447) (lf 7527028265980833103888))) (node (node (node (lf 2617368583) (lf 136349643374616) (lf 2617368583) (lf 2617368583)) (node (lf 7852154917) (lf 882780298319200264) (lf 7852154917) (lf 7852154917)) (node (lf 16711885013) (lf 1153052358302613552) (lf 16711885013) (lf 16711885013)) (lf 3391789)) (node (node (lf 114910844559503) (lf 9150449844055423057960) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638710399019) (lf 747675607495917582) (lf 34638710399019) (lf 34638710399019)) (node (lf 1892455) (lf 8707908152260916215888) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 31338833174565) (lf 7600923349557583544374) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503777927) (lf 16375513148) (lf 15503777927) (lf 15503777927)) (lf 131957436268774) (lf 136350381572154)) (node (node (lf 59927477723149) (lf 113263120072776) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192721) (lf 1153049058962374692) (lf 62128917192721) (lf 62128917192721)) (lf 141303956299961) (lf 8855355968876922372112))) (node (node (node (lf 79791760605864921497911300) (lf 864791188308672542) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802505339063) (lf 11408850956) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241820749) (lf 855785088431390776) (lf 6241820749) (lf 6241820749)) (lf 3522881)) (node (node (lf 10268893319) (lf 9150593959243499175976) (lf 10268893319) (lf 10268893319)) (node (lf 34638576148527) (lf 129753378816036) (lf 34638576148527) (lf 34638576148527)) (lf 62129453998121) (lf 107212047761424)) (node (node (lf 57727649128457) (lf 918839882200645690) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311039013061) (lf 129757942218856) (lf 119311039013061) (lf 119311039013061)) (lf 132507192074449) (lf 1117004870861127756)) (node (node (lf 25841409253391) (lf 123159530176596) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178579089) (lf 1153049059096592422) (lf 132505178579089) (lf 132505178579089)) (lf 2097396) (lf 1008889885857398808))) (node (node (node (lf 7379454317793767399558) (lf 1080976068271767582) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8120639543) (lf 140748494503948) (lf 8120639543) (lf 8120639543)) (node (lf 876645) (lf 1153035866164822072) (lf 876645) (lf 876645)) (lf 3391829)) (node (node (lf 1288081174635470870) (lf 123156845821996) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1441187619047702584) (lf 129753781469226) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 9150634525732254580904) (lf 13087473688)) (node (node (lf 128105521225897) (lf 1080980466318344250) (lf 128105521225897) (lf 128105521225897)) (node (lf 129756332400836) (lf 8707628904894762926116) (lf 129756332400836) (lf 129756332400836)) (lf 1990771) (lf 16107724912)) (node (node (lf 62125695672361) (lf 97865662087176) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443416773) (lf 1071950177185005610) (lf 16443416773) (lf 16443416773)) (lf 3350935) (lf 1008889885857529880)))) (node (node (node (node (lf 2483101701) (lf 8855355973274968883224) (lf 2483101701) (lf 2483101701)) (node (lf 1080961228892078224) (lf 6789149491433807593480) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6510288981) (lf 1044931877553012784) (lf 6510288981) (lf 6510288981)) (lf 3490079)) (node (node (lf 9346855575561) (lf 100066832859176) (lf 9346855575561) (lf 9346855575561)) (node (lf 136901614297257) (lf 1062977062656868364) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315693637) (lf 140753058463804) (lf 7315693637) (lf 7315693637)) (lf 3309929)) (node (node (lf 30239724216359) (lf 1008918473160097838) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 104465953177656) (lf 125908377215173) (lf 125908377215173)) (lf 16175177933) (lf 878307492667850806)) (node (node (lf 33538124898317) (lf 113262583201856) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523123217) (lf 1044925280483246116) (lf 44535523123217) (lf 44535523123217)) (lf 16577880247) (lf 94567664025616))) (node (node (node (lf 13355786375) (lf 918826688060915742) (lf 13355786375) (lf 13355786375)) (node (lf 7852236837) (lf 140746615652360) (lf 7852236837) (lf 7852236837)) (node (lf 15101272217) (lf 1153022671622438962) (lf 15101272217) (lf 15101272217)) (lf 3244337)) (node (node (lf 936845489248256136) (lf 8265042157312772997160) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11585104751533025091634) (lf 1071934784022216718) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16040927463) (lf 1153052362060709992) (lf 16040927463) (lf 16040927463)) (lf 3408249)) (node (node (lf 57727649128487) (lf 9150449851752004452406) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 127556100358206) (lf 57729259986953) (lf 57729259986953)) (lf 131407344877774) (lf 900825489529700416)) (node (node (lf 130303739125925) (lf 136352864600136) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858316945) (lf 792724797909237798) (lf 114912858316945) (lf 114912858316945)) (lf 141303956283577) (lf 113259361976336))) (node (node (node (lf 92919001325703) (lf 112155286781982) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015642841239) (lf 12751192076) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 1062950674377441336) (lf 1843297) (lf 1843297)) (lf 3342661)) (node (node (lf 1261038683667218440) (lf 1008900880973807660) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12886466742) (lf 101166210285606) (lf 12886466742) (lf 12886466742)) (lf 136904835915977) (lf 1116999919636250640)) (node (node (lf 101716168335525) (lf 1080969471201902650) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769540) (lf 17181802604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 141303419347177) (lf 13826023502)) (node (node (lf 61026049777679) (lf 131956428636256) (lf 61026049777679) (lf 61026049777679)) (node (lf 132506252353681) (lf 8560081977201117233194) (lf 132506252353681) (lf 132506252353681)) (lf 17249018097) (lf 756688304174596120))) (node (node (node (lf 81000834017446539126980612) (lf 1008922871206674462) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524279136297) (lf 93462515236876) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990885) (lf 1153055657374416952) (lf 1990885) (lf 1990885)) (lf 3359063)) (node (node (lf 319523) (lf 12214255662) (lf 319523) (lf 319523)) (node (lf 106115691389105) (lf 11811651632) (lf 106115691389105) (lf 106115691389105)) (lf 7449960491) (lf 13086703646)) (node (node (lf 8560118005452542083208) (lf 1117015860944044090) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 129756332400836) (lf 7010555471708161441828) (lf 129756332400836) (lf 129756332400836)) (lf 135256306770098) (lf 8264825971336519286800)) (node (node (lf 62125695639569) (lf 107761266884616) (lf 62125695639569) (lf 62125695639569)) (node (lf 974937) (lf 9002866885365735079978) (lf 974937) (lf 974937)) (lf 3293449) (lf 8264961083723387158552)))) (node (node (node (node (lf 1122437) (lf 113259898847256) (lf 1122437) (lf 1122437)) (node (lf 12215279778) (lf 8781397851398063046664) (lf 12215279778) (lf 12215279778)) (node (lf 6510288969) (lf 7674701315354766327856) (lf 6510288969) (lf 6510288969)) (lf 3326245)) (node (node (lf 44531361898505) (lf 1008898681950650408) (lf 44531361898505) (lf 44531361898505)) (node (lf 136902151184537) (lf 97866064740366) (lf 136902151184537) (lf 136902151184537)) (node (lf 15638241477) (lf 140753863868476) (lf 15638241477) (lf 15638241477)) (lf 3244397)) (node (node (lf 88859811120682653817520134) (lf 14227767342) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 130854232637496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906480301) (lf 13087719478)) (node (node (lf 26941055082509) (lf 8855446067257749012544) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 7674701308757696561188) (lf 62127843418185) (lf 62127843418185)) (lf 13872496543863466164312) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 1116985074618007582) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 1153029265873731592) (lf 31339772796967) (lf 31339772796967)) (node (lf 9150593986187708924056) (lf 140749434224690) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3506487)) (node (node (lf 1253509) (lf 8855355982071061905448) (lf 1253509) (lf 1253509)) (node (lf 4362575917) (lf 93469494558756) (lf 4362575917) (lf 4362575917)) (lf 16577781927) (lf 3506553)) (node (node (lf 31339370061861) (lf 112162400469046) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874249) (lf 114362363281476) (lf 57729796874249) (lf 57729796874249)) (lf 62129856913457) (lf 1080969474624847936)) (node (node (lf 129753983303844) (lf 9150593979034708475980) (lf 129753983303844) (lf 129753983303844)) (node (lf 132506252353743) (lf 8560118003799113007142) (lf 132506252353743) (lf 132506252353743)) (lf 136904835801273) (lf 123154966773776))) (node (node (node (lf 92918464454789) (lf 475166) (lf 92918464454789) (lf 92918464454789)) (node (lf 9076653869361651925142) (lf 15972810764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348688) (lf 7231979461982978293816) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457353)) (node (node (lf 10330573028832560988168) (lf 11543199788) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564854) (lf 127554489745446) (lf 1564854) (lf 1564854)) (lf 136904835899561) (lf 89620398686232)) (node (node (lf 128105521160359) (lf 1080973869248479290) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 747687702123823140) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 141303419347121) (lf 14228414548)) (node (node (lf 35737416622125) (lf 9126903816) (lf 35737416622125) (lf 35737416622125)) (node (lf 8855446076609772716176) (lf 801734196187250730) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 17248952513) (lf 8855193843688383250456))) (node (node (node (lf 1171471) (lf 15033171998) (lf 1171471) (lf 1171471)) (node (lf 8120705081) (lf 96761050169356) (lf 8120705081) (lf 8120705081)) (node (lf 1892547) (lf 1062953972912341052) (lf 1892547) (lf 1892547)) (lf 3391835)) (node (node (lf 1400995) (lf 123151745237038) (lf 1400995) (lf 1400995)) (node (lf 106115624272048) (lf 127555160834096) (lf 106115624272048) (lf 106115624272048)) (lf 1941613) (lf 1335326)) (node (node (lf 90068884478223274941366282) (lf 16643981370) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929432590) (lf 6789203550022498926628) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443662549) (lf 756683904920043536)) (node (node (lf 106114751766697) (lf 130851011411976) (lf 106114751766697) (lf 106114751766697)) (node (lf 974919) (lf 801737494722134064) (lf 974919) (lf 974919)) (lf 3375377) (lf 1080947480969297944))))))
set_option maxRecDepth 524288 in
private def p19281 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x108c22dc45108b5355e2168d56888311542204da1887a368231ac0fd0c6921a607f886899d312ac674453581fe14d218dc30906350c861848320822303ec088418181fe0602094c0fd0251049e07e8126824b03f4092431d86120c7218fc309063d061607f8184830703fc0c1421f8202087a110c1010441332e0688cca8d6710cc3594cfd836633f26dcc3d70bba11aa6dbc02306e136d619484129b670c9c1de835e9b63007c0624daf819632ee211845101be358465d460f8c1e1a3a6adc0c91ab50dde2e68376862f161418b46b3878a119a346c1f70a8d195635986548cc31a34330465b8cb60d0222ec45108b936b6207835e9b5710a4146804d09a2037c68b85a69b530ecc1b74da788aa03240774d3587f2184232ec6bb0cb9185e6b080d68a23145428842eb8c2e34d417545118a2212326d2c5dd08d1368e68e85a69b43165414c85c89b3f09dc2c785a687cf0f841f346078af6181a6c2c4551b09184622a82f30c8e192436486bb0c221ae40778d9d8806169a6cdc30f1959366618783409b2f032406d4d95859a23626c9c04701bd287e0a88a128d7b197c30546af8d5e1af2339c68d0ce519462788b528c07194430146018c121802508ca43142204cc50f46638d92198a67dc4b70a59038607f8cfa81af03841fc80d688cb17742324d918c1219226c7c68f0c9e0bd2357c5470d5b1abc3564317862e0fc26c6c63b0d05346e22a8d1a9b170b1c0648d2985de34646944d5188aa079c0408d5105e10976214825c9b1335fc2d1468b88421a2a12ec0db1a2e168a12dc25b082209726c3c0c90c0d36160778d839a320bca6c0c06519a935be2f38d6e9aff19a435b4d7d8bbe0844182463b8d9218ea695c3e1089624dc2bd8d2a9a07168c681863a8cef1b2433b84049a6f34dc179446587a210cc2324d7b84562b126bcc44b0af6349a327c6510c9d1a2e49b868b0d1a1afc6bbc57b0b4535d60f382f28ccf1abc3334d738a2e0f3c1b94d718092037a661c58f04de330a6b7c3d708d535b62f0846888b3107c1d484589ad7007c02880109a8f191c32686c90d1a18443458d4701dd186632886189ad32c545978235158d359e1e684669acb08dc5c34d6381b6358634386098d76182268dcd1b01dd34f632386c91a79357e06582d11ab53576228845b0d061b2406482d31a7934fe69f86109ab7108c2288d4b01dd356630b8d3505e1355e18a83f09aab0edc1b84d53819a34a26a8c64d1a4203c26a7cb1705d22be26a6c68d0d15352e66680da80e30324694406f80de00240384d498a46151a6a3c3f908b9351626282670b91350e0f482f29a83087461c4d3f8d921a0a69ec61101dd181e20e83e10c0d190632886409a7724dc69cc2ef1a6f1a2c69ac68d0c99179621a85e49a670b3c6234d31817e0042697c32706bd34b620e8d2587c2112c6924d2b99a60fa2694c455058e03ba11cc21d047117962f284688cdf0d1c32dc66f0d8e196a693c3e1082e34961f48d2399a624da303c3e901b619bc36386069a3f10d468f45818afa16042464d218d1a185a68fc5d908d13476345868d0d7d346e1778d198c221b243234d0f851610a406f4621809e188436185f48983130425f841299b713f4297448781fa121c12984130982343a243c0fd024e0a942c98cda8447120c24382229a2f1afc306c68d0c19345624e84ec99eb040467a4d1389f206fa688c0390825343e020812886270c1c1b483128c3718cc30d4d0d88ee1482685c32906bd341e29d8d069a130cac0084d0789ea141a682c42d0825336e26084128b97009c66d45c38b8610242e54d038d921ad2359c6b30d3d041e07d81068c1f037c2f9c5f30c1d044e07d84a1022534062538cff81f6044a191c309064518d601d81288bf717ec36286348d4712ac087c0fb021d17be2f786a28c671b0c310462581f600a425681128bd718842f5869b0a0d17b62f6862483f707ec31086c30c6518ae31981fc8c47188c362862a99fb055407d8cfd022211d40c14cfd801204a423d818299f713ec0c1411581f6045267cc309005212b418f4cf7861200a425683208d4303ec250810e8a1b143403dc07b0bfb1a8434085fc99eb15cc111410d81f60432679c0fb005212b40884cf18d3e1876359861c8d2717b4349847099df10ac2334ced8bfe33ae364861099d315cc2c34ce78202088a657c39f099632ba672c02d09660472671c101002122060bc8173094213aa434c4fb0309219e179883f8d721aec32444f389e620d443484cd10cd197e357865e907b10cc1e9846689e713cc41f84cb107913ce26784d1110113c6279847309e133862b4821a99bf04dc0968a0e99bb10d42f184688a630ecc1c2436189fa14c21adc361080e0d6a66dc30907de12a41914cd981f612b408a4cd781021f2404287cc99ab10ec0754cd38d0a19a6363866e8be317c433449ef864e0ec41c2423f93e227a411f89ee8a6b13f40c245338a6a11ec2994cd188aa10a4064828b01e6333e06f8ccd8c221b243024ccb8532332621e80ea998f09fc15c82ee998b144c28e848c998708741214cc180d20d72220c2cb19810fce1f083f308820fa249bc451082e112c22e47f98ff209f413689368ff3201c13487f8998303340774cbf88a20ebc2118460997b113422883a51977108c22c4107804a045207ac0f5020d) (ReplayFast.packedGroup 6 0x17442e784a30b0e327e241852095cb348431f49019c6603ca424c18107e519d60dd88690381196e27383d506b5190628c81c087e70fcc32d864117a606a4539465b8312067c0ce8a768c8306440c98a7e87e70fcc5ba8a67032e2da21f9c3f314ca068c5b545318322065460c43f3831a062c5344335804a08ee255811484730a6c147829d04ce327c11c85e11ada11ac1818407082a10cc0ff820b041a0314004808b0b9e17442bc84a30b0e120c29085310c820cd411d8641066a392c1f943358c720cd2320c65b0c8118e64a585a512020b4442445a585aa0b3c42f423b928637bc3fd423984720a6c0ff818104ce0a3c14e823b02c60a3c10f85a512f2248c477817d15c908e614d829d051e099c11c823b93b2252c4e984170c7208ec6af880084730a6c147826704721696147829b04ce108433a85a51cd6250c429844b1b0d1696210858f1cd216926afce3901b519d6133857b0b4b250c4b9887b1abe209211cc239066f15ec4e7423992f2251c11c82d110fd0cce1f083330cda19d433486770be61adc06e83370b49396e0648d4b9a96369a661c21d057a2c2a33ec027064519061fb882f139626dc442863d0f890cd64a58639110a25fc4e989cb136e115410e83e1064a0cd412143f3904a1fec1f0882d10221f4c40f857b09961154066832519850cd6320867c86670f841f983eb066a037430285f30cee1b041994335866a0cf46614def87c2252449d894110a615ec19284cb08a60324661c6770d6a169232dc38907fe163c72e8e5b1282214c4a4893b0996196c49f83cd0f3e18f60248dee8c73033406587d0847722146af882e847339cc43f89cf12f2033410e8cc30c7a18e43348239047639c44778103138239d628f81c09ce7106c21488209ce3113c1f4434d86aa0d3420944bb897612e42094e6f88960fa211cc2bd0471394e2828cae9ca312ac2c34d7f889e35966bf83e895cb2b94573822b157d327e14782de989b06440ce8bdc976b2ed46268d65187d3136116822f17392ed65da8c4d193d39367298e4d045a3942736c58f0f3d39ae72d88251cd3112c6f84e678196330a729cb2f1ca62c42732c41b1cc715ec730c44f1be1397e20d844f0af6163c6f843e7861e0f9a72ec58f1285347668e845a9cb7163c3fd4e598b1e251a72bc4290d0218242d3840301b539562ba82209ca708ac5684e51846e2b0a726ce4d1615393e1df846a9c9b08bc5634c4d84563132725c0cb04b939261e5846a9c8f10cc2344e45867a2d0a4f2ca4713ca028c54e4e43875e117a720c2cb019a11441774e3f80d20a540688cd49c0b145c7024e3d9a7e38a271dc51706dd38e63048687126d138e21c84e306ad38de1378df09c6b07ac0554e339bd20dfa718c26d01b5364e1468d9286670ccc2d24e2f809602aa716c30d06e138ae3478603015538a6225845a9c4f34fc49b4e25810202aa711c2d10d0633ac6de4153851a13340fb804702a5388616980f089c3136c270848c9c3f011c70f828d0d7e183406f4e1f851a13342d44e1d81061a6270dc111001204a2363c0470d8d3846252831e8cf3020c6ee40c78d02197433c85a7068a031c1338e109bff37fc34c4e198c321b0270bcd4d08b9145628b8515063d385613785a29c2710341af4e11808a03aa707c0d101d5380e2668e029c1b12a41904e0b8896105c1ce830f1b9d382604480109c0f355419084a506e538161da836e9a9301fc04e8d49070d12b6256832295bb2d1456e81331595380e14185a89c0310440754dff88020dea6fec2d11b7937ee06780109bf30c9c1ee4df785a2330a6e0c4171b8137d627c85209be70c342bc83f08cdf0c3c227866f07cd37c66c483e89bdf032404180d901db18240764ded864a020c076865d068937ae06484290106352c34c44df89d2137c18f4de98cce18526f3c4231b81379614280db1bc7100c2d14de1885611b26efc6910d2903b630980ec9bbb0c941bd4ddb81a600426ecc4350bc611b21bbcd57062a0dda6ebcceb0d0611726eac20f017a374e029805f0021334e66983e49ba3333434c4dc1889637026e7c3e70cd21a1422d465b889e0c3c32d83e68be317c43584dcd88460c426e5cd7f07c93726292837e9b8f10d42334dc586c60dea6e1c49301e9370622d86850cd233926dfc45b19a60fa26d7c07f06f5357624f831e9a8f351c2cf4d279a4e037a66cc02919b1349e3048d269a8f0ffc1a04d3d899616a2693c6870621341e6758683062133962bd83e899bf160c1f846c98b2a171a363c2751b5d1b1606986c3806e104a076c45301d911462288d3c8d7711446a346b988463572354c44b1a4d1a962478d068627125c189469d826a337a230c13d19c903c622a80f0823303dc08c431188a2118208ec0f70239046e07b811a82ff03e40bf4307860e0c421f5c3e107d50dee229837a87d30f841f443e587c20f9222fc45108bd1a6622a80ec81e71154079437f88a60dfa1bec45306f911c636284708ca71b1432946918d8a1a7233cc6bb0cf118a635d86288d031aec35c44498d8e112231cc6c70c7118be363862e8c871b2432146458c8a1aa233fc6450d31195e32286568bef1a042fb467b8d861a92238c69108e1112633f8448880b19ec202467d8cfa101233cc6790809047e07b811e88b3114422c4dbd819a03be22a80ee9b77)) (q (ReplayFast.packedGroup 6 0x846254313803a0c4a5b1c4170896373a3b5c4371ad90c5e21683168e633564078470d809238d2385c3631d651c1610281bc8de3353c17182e515e901b6245800d018a01b4370c5e10ef101b6184800d0916031466f8d7d08f201b439883710a3e0e241e481150e022ee42e6830506021b8410582c10e0a10566d384231a0d01b6184800d091603146be848508f201b429082051dd60bfc2e682c107e21c0420a86ef1b4e03243098ceb0c121a0c06c8045017a0e24188876880db0c24006848b018a337c6be84850ba60fb403686dd840a2eb2036c00d090a11e40c181150e1a01b410582ff07e60b0436e86f10e1501b623c800d022a12140c1847f09da1c14036876b05fe0fcc16086dd0de31bc41428d5a8ed70c24242830b08fe02c4057852f06ba0e1c1ec406d801a1214185847f001e1dac03680b50a5e0e0c049476b86120c2c23f8479085a1daa245c0c1090a1224245847f08f22d8c2c385db0602368416f4bb1976232641198237171d36a610281c09933315c64c823517312f362048260976331d45d88231193113be23f847909de28542764b6388f200345b18187022a2ee62448ce71c992d8e3888bb9090a0614060800d08f208140dd8cff00c602f41c485e10bb61da45b18772977312140c2800d08f22ee4102830503760a6c67f4bb98912339c0068479022a2ed25d6c18503792d961848da8942310ac1f8476b86ae0d6403384ec8ec71d8c508813d02922d92398c30906e91c3623c800d022a1224673876b0e621d3c3868505057a30ec5cc822718ad2d8e6e087608dcf0f241b846e58a5e0e1a371c16502211b8623c800d022a11fc275800f1daa1b9437086dd0dc60af47538bae8dc71b9c26586e294871dbc50ec5250e291d8e5218bcd02622eb23a3c7470ec528561ea8ec08d3b28545dc869d16c6050450e4eed86120c2c21d835c881f103c66a4eeb840a0c1265dc04719753ba61e78e3a8e27040c53b81ab0ec91c163958705001a003c3858ed5057a04143898b6a97ff2ffc5c04cc188760c2418584e719813b961da8e3b861238ea760c3090616019421d8358977328545138b7902622ee2271c3090616138a6d0c43d053e165477280d11b42332c67a826102c23b02773c43d0616165406884129dcb0a4c2e24e3d9c7a03ba54fc083153d3b8e0da85208e2705f43894753822a07fc67f46fb8e261bec185800f0daa022c0408387155214943a94ee18ea21d2418787609dbf0a2c06d4edd96f2302c1188c169db70fbc1904ed98f420b443cf4e1b8012024a230c4bd02aa128470d40f781ee118276bc45105e53b5607f8183090a00426c7cd8f126d3b4e16388029da312f40934ecf88f61482653c5cf194e174a766c2c70f413b2e01d81248a1313d42844ec9806a04a2763c03502493b1601a84bd02513b0e42082d5112d3b06094800f09193afe16d825e9d7b00b4714411f805a047a75dc09501213ae625884d2805f00bc0eb8e289d6f00d40084e29896a0472653c5190bd131c6259811c985b15442994bfd882e38a25fbc03b01252f6e21b846883a710f42e441c5838a308c5ed81d31859050e5c88c710286303a0e5c1cb028e051451c41cb9742054450641c7974208d465141c5838a329c0e38bf6838b07140e58bfc9447050c0a48a2299e313ec0da81828bf7126400d8cf10a11006e00d80f480ef07f42fd80769d6b10dc6b34eb3864a0e4c1bd4cdf885e337a758c41f06212dd61fa840108b634fc0774b5594fe2dd40d68c18916f133426588b696a32d54581854116a13abe141826f050a1f52756c26f050a1fda755c2070a5d3a8e0c281ba977f2efc5c68b630272283a5dfcbbf025e051450e4bbf945204c45df4c2184220c0a5f5c33109d52d6e25284a90ba9285650a8143026e053c5024a1596b605240998a1495072fac5418c1c96b72d6c5034a8396fa06a45414beb97d62e740cf8a9297d706740d18a6e97af2f5c5f58b970312305a5ebcbd7031606745b64bd796f206445eb4bd597aa2dc453e81a917e52f565ea8197032229ba5eacea7173929de5ea8c2114ee06545344c2183363a8a5eaca8f1732064c5f647658eca065c0d48b6e8ecb29ec0c88a6c8e8f1d94265874696ef2f545bb819118212e8e6108eab174606945ca4eab833a068463f4c2196ee30840d58c1097f30acc5fc4dbf882e36fa71ec4171c793aa61d9846c9d4f2a4c0c98bf29d4b293c0c88a4a9d4706b45b54ea184720aa274fc17d15e1347668e85a696b704f45ad4c4b82ca0432602cc05170e06846254e9d894e041a74dc4a7021d1de621584688eeb1dd41d283af102d1dd63bc83a30ee93a66221845a9d2f017c05e4e95889a116a749c44d0746116a748c56d070215aa35ec60901b50d1e21484cb0092037c35e834681b710a406d4e8f998a1742746c9ed067a2bea6e9cdd301653a2e0338e89879202f2743c42308b93a1603380ba881f102c207835c9c4f389c6de4e83865a02241c24e8184160c0a73fc4830b0d196e033865a9cfb0f5405e4bff83122ffa73dc2d1019a357c31f8d2101e539e628f85d09cef147c1ba4e738fee08743fe4e7189a639ae02785f70d2d392e1c083dc86fb0d8c1be4e398a321742572cd5f15ca37f2719c525123d37de34085a69bdf0f342354d89861e2d0a6c3cd8907c9357e0668df68947) (q (ReplayFast.packedGroup 6 0x6f40c284850022376c09082610b120974415425791de141412b8c75055230a212bc335109107be182836503ba050c0f7851d01861734382825716420a147908c03044a306a12bc53906ca166c673825904ae11f42448ce30fee31b479a84eb07be132c1cf8cb08fef0cac68247059e22308c63382a9850a3c820f7c3050a7207bc67380c31a96173472641ef88ee327a0a1c0c3028607bc17e82f7041608140868f11174e32146548cf50456311a0f7c14304ce07742cd81ef1e8a087c72c82a90e0a2e2c6d48169016601fc79187fd1cf61fda5c5cb8b05f2175419a88ef0a0a30146fc8c9a97173d145d1833502d63294611854119451c162cd82a91cb23d14783826705f217343828c4502d239cc79e80b28e0b0be42e68c45190608ac5d241ef8286030c0ee828f17161c1408681ee97170a3c0618d011a1a0a3c36ec8ef0b3f030c68080e107e5050e06181dd06ca050c2e8859f1d5a3d1410f86dd0416081417d810d1716313c1158c328dbb0d940ee81430ba23c3c2cfcf1106ca07740a180c30b3e3c9c38286dd05f63cec63247059b523c742e946dd9e4e0434477850518ae30340ce8b8e8b3f3c441b281dd028601b4061820b1e8e1c1436e80ff044600446ed80530242098405981790b1201fc262882b0852032470c859e9e8f174c0618335181e004407f83f30e11303e029812102e5050e0618539181e17340a18ead1e8a0b7c6334ea381f603fc0dd4b9184562e420a1cf110285303e29c859b060a3bac1058d151d3633c47938c7317262fa462e84cd0322221a0a1c59b0b9a30647938d0118b6319c5c882fb181e06740a18d0d8a263a8a0a1cd150286221a60cc06d041605ec2898185037603ec0088053024202f40598179011235741ec88dd885a0fc20bdc8dd1e260fc4252831f022a019c0bd8d5d017923761118d0d19cd07be60c88dd113e141408281ef16f5306647788d10a0a0af460c4ba39e8a2e8c4774f4592f20b444a34e1f9056032421487bf1c3e2342740c2df1d013d0e3fe8ae50fed3d067888b169e7f0a144154f3d80fe3c8a79dc50511dd3ce602389fa9e6f133445a4d5d86a235726fcc22b176531b629c836507be31b20adc15b02ba37e279ac285101531b63d28c6c9e67081c1824f13881610241308edb1e253cc641287e3195a204212ec0c904b93cbe041837a9e5b209418788109e57163c44b4f2982f2048416f4f27850a0a0c3ee47a5873e1e92792c0c91c393c8e21480c90b46386670c80f29e431ddc0f587ee8f4b0e9c3d24c1983de3062780c28516393bd62bc8d0683bb3bcc0ee8f011de93c7e1c68e949e0308f4780821f100608742ef8e39187e0af43f34f01819a3bc413c8d6101b53bd641581dd199b09e406689791bfa333406d4d4b894e04520eecd4b1e021fec77981dd1a9502ee04480ba83bb3c0478f828f0842113440187e31dea177c1088e390fce0af40ee87f29e3f11342108d7d1de93c062108f009a97352c4154f1d895633fa6a5cf11019210a41428d4a9843177c6104f119e2225e25eecbf317ba06745b84f1b8c12364a78cc3a11e2f0c9434c4f158c0e273a6e5c4d1089e0c3c6e54f1382420042788c2d312453c3e16f82fe83bb077460e4f05884211347824f0d85a6369a77acdd710063bd416987f29e133c243d04f0b8582369a784cda705a61e7277ac77d1dea1fca783c2df06053c162bd8cd29bcb108422e86870d0218246f24f038b1e25226fcc35d1bf20d6a780cef11dff1a1c3048ef69dfb129433e4e158b1e3852669c39d061e334c22d4ef7850a365a45cc791009222e2303c2850c0d3bce77b8ef29df70e9474a4d0384de340a77cc26f1cc93bde06089d7089a108422e86850cd233944e84ef5810203c2779c883105a275c778868319d625f46d382d312493bc62268e869d0b3584743464b83d20b1429282ed0a8e1ab43254e6392e6258c6dfc57b1cc51e3626584cd0f19360e16582c7125934d66df885e9a5f02040f482cd05e6191c63fcceb01e1181e74284030c0d310e292837c987710cc1dc8d2e97eb02041668d8301e52f661638d350cc11a661b180830d3237a41bd46b18572362a330c2c71b09181e22786068a07030c00844718a061404238436b874e01d4282836b0a921984358453196f614c45ec4bed8b1e24e25f0cbe117ea310c1598c7e97c330ec5f682ad17c130ee15a82af18753bbe18584129b97106c6e54d159a2a12747674eed865a0f62771c0cf008532b618784d119593b6e08080fd04c12f360688bcd01d513be03284ef1dd936fe1638dbe9d830d7c1ac849f893e0c8a3acc0c10eb21d6c6984d77883635da3dac3a707460e3c3da45a186fa17c42a343f78b420fdc2d4466f873e132c3374e63889e106c73146af8af6106c0fa84cd0d5e380a731c4cb061e372e6e585a89a07163c6818d5e9b0f26d44a489d10b1e361a69ec57b089e106c1f48e630cd2163c35b8d3d12753ace06880630deb0a5407546f38de61bd40084d87884a113c187857b1b0d39fe23a8e7e9d4f10cc1dc84669d0b10a47314e35880e119a6e7c3d51d090f9e22783e68fb7133426587da9b7f0b0c4294da18a32174a2fdc1ad0bf5364e2148d928cdf10643374d51883e34f26a7c2cd1aa113ee27d8ee29447051c5114d07889636fa298c1890a6132662548eda9897) (ReplayFast.packedGroup 6 0xb3416388fe8b2f2554169890a8b13376c3fb412384fe0a144024037806e1dac09144eb88f211fc276436b88f211fc2754263897613aa12ac0d11db63bbc3628d30839711fc18584850dc9048e01b80c10246098a0e3c2df0601048e0918037052203440e381cb1de609542ce8cd484ab166c45b84f118e60a0c46841cb806e048c0e38291017e0c14103810d11a20a0c62e8b93046e08ac63b8cf5186d071e1b28291060a08341058e3f1de60f7c3d28c9118de08cc1128cb319ea3122091c03702460a440608262824700dc0e385971cb2048c17d85df1de6087c4688f45039616741b541cb9de6133405f859b09e21624631820504aa04340e54597838e048c17d80370bbe3bcc1058f45043e1624034836b86d633522c4c36507be1e9463d8c61044a31020e3c03702460bec068825d0bbe3bcc2cb81c719aa00d42c441c781a209740e3825f081212fc76480ea838f166c27888b7017e33d4673847719fe3c440e38c628b2f0d941058e3f02aa3c441ef87a518c22e7c1188c7a84ab122c02882548247167c09180370bbe3bcc2cb859d80b216262c487590836113c1f486690d6e380c4684597806e167c09180bf0bbe3bcc2cd88b709e216742458d6b01f603fc0dd85968b3b0d942ce459f85fe167c16f459d87be1e942ce8c8f18d23c741188ba88b3f048c01b80bf06ca177c779859b01a2335407588b709e2102476d85970b3e167478e85cd0381167e24580bd0166056c008459d86ca0f7c3d28c8f196208cc6344597821a06045eb88ee86d73964067876904a9048e17f812305bd095605f80110b121d6438c841b089e38da091c037017e177c779859b1c7e0dac71f80d105fe0d940758255179a3c4c091847909161b543a384eb07be0e9c5a245898af61d6212acce704aa11f4440436b808a015c3ac866f13650c6e20d8df084c739644e78ef9128d0976131825b0b2e339a0a1c0651cf900de01b8143063609742f08d6d086614e42cd858906d61f6c328436b8bc235b42198239095a0aa40ed881109961df4412844f061e0dac3f3458986ca17846b68433062e14e42cd850509e23cc2282c23904160aa2256c23903fe0c1223dc04b1479097618d825d1ada178421984ad047201bc23d859d0a0911ee2cd853909e2141423d87aa895b14e46b684330bc2166c15484ad09e22d4c26584cd0c0e22d2256c365062e07fc0c08af1095a36244b188e502fa244a256c973123e05f447644a3805212b212ec31b0a720d942cd825d040a1784251425d907a10a418d853906ca166c2f082a909c208e4278859f0b12097445d459f8b3614e427889b10996309c46581e5123d16262658d9a89c3009c18e43d9850a36fa18dc3650b360c6c2708d6d0bc210cc18b859f1046203418783d903fe1f943f881810b121ffa2cfc5e10df5138618d83651ada178421983170b3e1b7403786fb09c2167445c8a0289c31ee43d384e10f211bee23585610ba11b762f083650b36084410284a28b3f0d9418b820d03fe06042cf895f11c63a7c488459f96862bc4187896f123a05f4475458982fa2fea18dc31b0b1235b42f082a9086608e41b2831700de1f8c3be8f2d1022012c51f458986ca166c6b7883d104620342f082a9062e08e41ecc7df09e232b218dc365055208e41ec8d6d0bc210cc0378317047211ac1c4831b1c9e14142c484e10f5616760238a028b1303243dd89c71e2e26c2282c7951176012450144e1861e013451f447b89a2013452243ed80de280a1ecc2a904720d946b7883d0bc20c5c18dc59b09e2234c4da8cad13a10c5e5ad831a85531784182425d8af609666bf8e0284af11d423d84ec83bb009467f414390563c5401bc6e1006e050c2bc81dd0baa0bf417d825883bb00dc0a1857904ae077417e85ce83bb00dc0a1857903ba3cfc3b380c30a72166c12e81ff03723c445dc801102f6376c2e787f705f622dc2788c6284bb00dc79f80c311de352c12c82fb19e22e4c5f4819118b9096679f8f40806f00dc0a185790ba500de01b82579e8633344a34037818600dc1478d011a1a1b720bdc5990b2e331201bc1430af2174c17f82df04ba0d940a1857903ba05ec0618d0104ae144c28e87670a72166c12c850302420aa40bc803700b616741428f3507be3c841cf8c248553376c15484e10b2e1fda154ccf909d60fc423e8ce71e2500de29c836502f2016c018803707be0e143da8533181231a429f8c6a84bb050c2bc85d30186343412b42598a7211fc29786fa84af07740bd88ef0a0a0d9429c8257022a352c18b84a11e020f7c657880a84af2124477417b86ca050c2bc80c305fe077429c817b0ba614742898185037633fc60c82de82f7030c03682ff02f603ec08681150022014c2508f2882f70bfc16f8365028615e403681dd02f6174c29c859b1a2a167c44388d7099a079476e417b818614e41b2817b181e004438485051761050e370814283df0494093803f0981056e04483d8828707740a1825702b60a3c70f415d85ee2cf20adc14304ae030c0ee81ef1e7e2c8479f83650b960fb467a858502b61d4c61b8c5d04562e4a0adc53906ca173417d825b04b23c9c0ff815d02b623bc1ef8e531e69096658e850511de07fc70f42579d5a396412e8f4281bb10a406480dc83df07bc2e981dd028607bc12b80c319ea070407d8f1d1e7e)))) (q (q (ReplayFast.packedGroup 6 0x235c6b9871891af03246c2471983b63a2c38c4821826a3af2330c5790af6355c410465b8d622592171c2e305ce2bda228c8ad08a2166c40182c705b6198459e80f10bd201fc32d82ab04fe2c5a330cceb0c8e1402121c27f08420b2c7208661045a090a32dc20f1b9d11b63788b2488a322b414586b1051603242cd84510bd21f943f544518fca0b6c4818451162e11b417982ab11be076c32d80671b423a242e548b9804a3c7245ac6b112b922ce1668d42915b09fc40886b112c5229e16688fa86870c941c5834286ff0c94043852506fd1ffe1ca8325010e1ffa44dc171111305bc05e4881806e26321bec38d010e0df2433c4cb09a222b2405c063101519ce6a6867308b60f941c48e2c9017083c05e48059b6e00423ffc2d30a4a24023f8c3251b910c66008831906e100f601e8d108fdb0b2c0668d848fd70b6c59e47db876e0dca3dbc64f05e11d66145804d09a21fc2398cd5901dd1b5618a842d0b5201541ac46c18d8226ac26888be8d83133426588b28d5f0a2c6c54679876638d41c1466f83f2020c398463f83ce38922c4c3b308cd110606185890a05090e2c780cd048618fc69084408cc31d6435a8ceb088117c62bd864a8a8f15ec1fb437f8a8e17c41bf465f859a07a46c2460787f2378a2d0c4031bed16761fc86068a030b1c663439f851207cc1794259871a371201bc39f018200da048c2830d8100de01b82590122267212cc39f0182024412c894315ca25ca12cc27f073e1b5421b825901821fac04885011d6627444d884cb0b421eea280c39f04b203043f5809113a2140446581f50b3916860fc859d97b225ca280c4cb1e6d09661cf87eb0daa20f47538e3f01820e7c36a8091086e119c1c488cb0f76271c4e881f3099a020c71985a0812300dc04882590a0209bc49c4501806e024412c8bed1cc90966048839f0daa10dc233803701a2140413380eb008a09641e98eb307ae1674337865e84b3024401b82590f45197e14188ac8b3b0a0c453450181220e7c36a843708ce00dc2bd82590f460f4c75983d7130e36fc33c42598af600dc048841b073e1b5421b8467071214044d3865f130e38fc12c88b08a030f441df8987132e0c3c1d0859d0fb5024613f839f0daa10dc233850107ae0f4c04883e31a7a361a280c57b01220e7c36a843708ce0e243308da50d5e197c280893a8d5f0f8c6c346618d5e0244227841b0cc239b46f8466183f21404330892c8d5f1b542328091089e106c7818df0812315ec1cf86d5086e119c04883d707a63acc1e083890f6e197c4d788bb0d5e149448947b7936a372c46940918af602443f6839f0daa10dc23383890cbe1eac04887ed073e1b5421b8467071238fc75387b70f2a1abc292879c812315ec3f6839f0daa10dc23383890cbe34bc489839f0daa3a9c71f87ed03f234bc01b87eb0436024448d808315391fb63f5857b0c9625f23f5c39f0daa17745ed4679930a372c456465f889e0c3c265865e8a57226c266895e8a0309cc33c44718a0211c4353852a8fb7106c22783e48cf3163c20d8e608cc319e41fc86608cf30b1c33c46d5873e0cdc36a864b12f119e633084030cf10cde06083368b3316646da465f884a197a3dcc63b0fb5050e10481428f4f0c9c1de8ec08df716a41ae460b85b22cf21cfc0370df6182c1cf467181021e9a305c60b0ce20d1c3dc47db8d6a35da3dcc8030572192c6a7857b0fd91e9e04187ea8c9709fc16382b90c960fe468d460b868e182c40884650f4d17ce1b180830be51e9e1a387a70ce1182e1a3860b0ce1192e163827f0572331c68d86070c91182e3258803058e331c323860b103d192e32587a7905a09fc69787f28c9717741df8de0873f00dc37d87b9068e1e9c3be883d068e20441a3827f0fb60e7c2658803103e0ae432587f28f4f0d1c3d3877c8fbf0e7c6cc47a784fe0d1c3ed883d10221e9c6df88248fb736e441647b9806e1bec338c3471011197e1f286710cd2197c35b8d468d8313341fb467990ce168a305c6630741181e3408de28be70e441bd43a187420d8c33c4247848e104a2d4c30b1a1107c60f882bf05e911b616681df05e50f666dc89a6868f0f642368347107a1f6a1a3c6070b520a2c06487a1074e258c1a38e628b53181c064828b0852258c73184cb073e33bc1e0896d1dbe0c9430585f30cbe1b041a087b90b51181e30387db851603243ef87a08c0f36e44be446d8ffe0f664ad82850192166c1ec87a30c0e2674215846d134e0e9c1a389871bd6265c1dc87db121e0b4c0f582db18c2307c650816f05551f6e21484c5019230ec02280df0c0a33ac3ed446d88ca17744c3846d1e320efc4cb43d9885220f46dc89a707b210ac67783890782265c4c38325099620143328705121d0f664c383d913392016340865d0b5237cc1a047ff85161ac23f8c5a91a2e343a3f2c2cd12051f7e38489028fb7369c3dac2d3121d0d1e1a387b50f730c342bc8a108f6b10a402484cb01be345c1fb47a7878233ba3d2c18917391d662c782730b451d1e0fa84cd17b1188607b802d0c411c6638c892103ea222238cc1e303d2233236ec6dd00211c260f38bf48df725e437d86d48e0b0e3c0438c428df700dc09186e58d6220aa36ecddb0242014c044832d00851b5601b89a28d8b17442e7857f1989167e10081ba8b3b199c33845978b2e) (ReplayFast.packedGroup 6 0x238403f83ff089613246e0857b07320fa433486b71c2a24a447a892f05a605f40ec44c9926a39ec4ab43ff926239ec4a943f781ba0ccc0af81ed00ca38fc1e48e8907b3169c10a43cd8e761c0c048873e83db35cc0afc05f131e00dc02f898f08ae057c02f83771e0a26720afc05f02be0ccc02f898f06ee0374032843b00be02fc3d3899d03da265a1bbc0c101b90cce02f898681231084225857b1aca02420f6c38d1b8105be2048e00825b13346cf40dd87b2017c1bb81ed1012017c22a80c9085204b441e83cd19de261c2658285133a15ec1fb83330d6a1adc35f83ff0cc619a430683e907d60374221830d067601146aa80b51b5e265a096c05f025a268c02f8319133904b602f89a3050a04b41e4806702de3a220f6c05f1012017c214898f1dfe07b21bbc37700be35cc4d3437787b2017c1bb851510121324033820f1cf9132602f815f131e261c226839d12b61ae4487437780be141a0ecc44b064e0e0c33985230c6207620b7c31506ee0d6c0b78b2283c307841bf412d850a10a42648319050a017c096898309960ea45a2889b16310c66225857b1bc904b6142805f025a23842a682bd16520ea41cc87390e6e260474183188a9b1c844a6872309960ea418c8b451632014c44444c98712132418845298726264a293c4a506451456779898c87b30f6402f851508ae20f401b898f079a33bc45885390b3613c4266880903c6166c1558987009a36c4514451580be078c2cd82ab0a721ff2283c4571b722202280c05f133e35cc0af43d980be0f642cd82ab00be078c404859b164617a46b9805f02be10844c78ef109931a1c3048d9683c70a1414187d882bf00dc4c5412d89920f242d3412395a604b4570411982be2c8a02fc27f0a2a00dc0f1811900be048c2cd85010a0e3ad42f4859716462cf414a82d88a0f132c21285a112d1140601b85071d6a140228ac1e30232017c2cd84570bd22c8c14a87dc8a0f03044e6857b0c9625d2280c9670c9615ec06089ba8993147c2e98375098f009c64c44958242010a0f8c5e9166107b67788036823309fc02f8123084a0464769882d09961f6c4014119824607b42658495006e04643588969079a169c46f81f11cae192224ac1ed099610940e682e99cae1a1a0f6c6b112f907361d4831080bf09fc02f415f960e0ba4598405f83c6017c091815f05b2360c03189f50662030405f81cd067a0cfc5998b35079e0c720e6cb3d166e158c405415f80be078c14a84510a0d017e02f859b1b060b641538b1680bf36e402f81198dca25e202fc11908a2141c09184c70992078c107853905b62cf457c805f166a3ac41e785510aba1a0c3478b3b167233ac331864f09ea0bbc15f86a50d3619ec2948527039a1c2c07980c91031017e1078af90a7204ac1988339067e0e7459989f500be05a428a8ac916720684287869f0c3a006c52b41199b72048c21281190b2e00dc0af83cf0b4e23bc15f849482bf196c40a411983c604645918b1b0ac6141c16387330e6a375208cc23d03c6083c08c8aff02be0b6c59b415f85ca2caa08cc1e302e2057c08c84510fd504660f185390256048c21285630a9a155c228861105b62b6c4fa8b3516722cec25a81c9005a04641c984f50a4e191431341e384fe1d1c0f681e302461094198850110363ad401b88c09037233444f88b70b430b1c3ed450190363ac4343868f0d02193c2808d510b420b1c060857b1139140628088a08b43109426585a090370ea445080c10be2231a3a3c1ed024636e446887471d621a3c327850111491d1e6b9839d11811686341868719d61a046ce80ee892b168417741ed82460cc42cd81ed09e2078c09184d10b362d4c2f484571d6a00dc14489690e8e270a0f6c12303c6125414484d1084a07b430847599c2e19320f6c1db03da1d623edc2b9198e168668d85a10c911d66060875911be17c447647599b4214640e080bf1e3912560f18db90512048c26882c70b2e03044b98937092a1a1a353c51f0fb51a46012810c8a8f147c05f85d319320dd224ac6810a8d078e24a87e30b36048c19881e31b7213c41448690892b1a9c14584948d4f0a2c09183310b36078c6dc84f10d2313441558b1a83c7048c198859b03c617a42788b530996134446941e384fe166c0f182ab1da6141e16d8b1683c7048c2cd82ab03c6125635888a483c72c8c0648539084a13446d58759163616342b2854d0aae2bd458f8b1d03da078c27a84950a52141c34886a6866f0edc7034123866e048c41e8eb508ae00dc4d647fd8bd22c8a3f7c0cd059603ca3dcc58f0f72357a38cc0b3017a01fc1c4837a8cc3106c2bd8d028b4f147c1b943378246169c4bc83370c95169e091866104fe1c64163859b0b4e0b6459e8b170bd20a941ea880a8b4f1c64060843b00ca034471f8d81058e108416d89f5090e2b6c15c864b0a02346c2bd86490806232c34085a68fcb078c17947dd85b2360c59e47198182108469589728b4f04f42d346618246258c060864b0af626c2176c2c7114d048e091883d1022048c41e82ed08a30b1c3f242ed8516115c01b88b5079a235c0ed80b9017a01fc0228cd08247114445687190ffa1fbc2cb8037102a048c15c86610fba0bb4323864919d61a0430380f300fe021c4f7881a8fbb076c0f18e8900ce1f7238cc4510b2e22b414580370cb6)) (q (ReplayFast.packedGroup 6 0x163c1d54469886e179c23444e5886a178c27248f99a3e23ca38cc8e511f210cc38c883d1c8e3a9c23388e911c21e5c0fc85390dcb236461682190dca2c0a47cc46511e11c6647284331ad91b9629288f086870d0c022871887f709f46cb40ed8106032407686e481e7032404083fb01e523d621380491bd923ae2ca841291c709840b08ec48b932b7c0a38abc83c3020c0f080f089ab164c26a85c891af2c246bd8b14918f339c12f43fb99da0fea339c0190ce5045e08b88c684eb108c0658274919b160c2e748c7843a0b3c5dd48b7861e28f2363c3a50d8d1a8e74d86a30ba922d61618d40915b13fc0cc419b830e33620ccc19b14aa293c0cc8a5c8dc7008437145c180463842206c40d0b8122ae4558abf03522b9a455c19703262b1a454cb4f067a2d02453caed032e2caa0cdc19b15de065c596419b835e066c57348a19142229c0d3819b15c5229e577818d160122865288a5d031e293a357c6af057225a2357c87312d21abc40c80c10be226f213cc0cb04f1226e060831c9113177c71c4719864a0d8c38c42f183ce0bc2303c28b0c0e3b7a440cd9101ad219e2f0846a903707cc055480b87123bd23fecbd305f62fca3f5cdfb01d51f961c085328fbb229416988408ce71244339436f862a0dba0efc2c503bd1f6e30b845c8d1b1334346479b83d207e43cd47b794a2025c4f647a7899e1ea23b2c0cf0d851d660cd8b688e8f23e442282d111e91cfe2ee8e488e7b10dc759473b808e10746678da68c3708dc5bf4499845a1af208fc11f045208d45c0411f971208bc61840f582ce1a8200bc017023e186c07a4487890e07ba00dc499035a006a39cc2930b2a097a22fc3a308bd1cde2f38e488e631d641784723808204a2390c2b91a511c3621b84668de334c4236c0cf00b23352175c26905d636f2171c46d0de20b8c58a434d8ace0d34278448784a2121a04dc09b14a11bee53b8765035e066453245bf8b7e0d5427846e5884e35c2030c0bd00c2015400846d58792030c36a850287db025402483ec8d7f0d941f1830f09c227da33ec5dd1c9d13be2ad84f089db28dc19e8c8c893b14fc2a08cb88287050c03280c1047233543868239019e01b46984143817e13bc38680c100ca0814744843b028612742938d0906b912763868065087636a42d486be8287050c250849d1b51120622686e48287019421d80c1040a3a2433e8143065212041ae414380ca0814744843b018219f4386814309da1bea386c2051d451c0e07d80fd053605ca372c4211a3902ee1de80ba8d7f189467f84a106b9165e0158015012e013a200c675004a340467f81bd08ea06120cec19d0b2d0fe61fc840106891af635e8b85187a08c461a46bd8d7a2e6c1138c5a8d7b08945c844bb819a38f2240c48108fe34c406784ba8b471084188442988520a2c2d144dd8b261644246858109b91ade21e85c4833b1adc35e819d033e2a3a35ec6b7150206a45aa46b7835606b40d08a7e8b2f1adc2cb8a67035e2d522cbc1a50b2d1ade5bd8a6d03462e6235ac2e104fe1fe2358c44d074a117a34fcf2d10310fee1d6870c86f30fec1bc84488cf70a446c04673867a0c1a0e9c29f03a50eae13783aa8cb703442ca82991db519160f98e2e87eb132434183f48c633a8415345c384fa1ac21c7c38f188510966c18d348667105c19943e788320f9a063c425018d09e613c86bc813f027c6a443ab883639a20f0c41f0756020c0f044438106246a1fac0830736170c188844307ea03c46f48f2e8c4f105c1198d248c3b1edc34741e1864a0782308c51b06e918361d58eb08c0b09ec17a45c38736117c26486828b63358c18844e589ca17222d3c2970b8d16860de8d010375165e0d38a688aaf164c2e4454d801a0312083c4a1020d151e6b080d88a530cd474e85d287cb021c1f245238af21aa228ac5b10825141e3028ceb1b4d09d60238274872b105c1ca427584ea037a280c00f0616022c1c244dd89ba170a264cceb010603c2223c0c901e50cde210833687ff0a1413787f487ef025c51d43e988423bda1f2c2cd01e50a26166828887b30b4c494428985121f921e6c44d1bae057a15dc0c90e61077e15d81df05e10ede1d78310872b15e4737437f81a20a5475f437b8a2e0f1c1b743778a3e174a19bc44b19c90cce22583e48507198c67584471bfd07b61d580491a4d0796206804283c3185467586670d063a641bd41d98736113422d868319d6198c1b180831bfd05f63418dba82bf0204710405d81ba076402f815f02fa017403181e11d6a0394455828309a20cc42cd85470a0223840868539020a13c45c641e186ee03740ec817d02be017c6b98063079a0cc4028805d066e07941998d3083b3076406e815f1d6a017c4d141d986ee07840f6817d0662057c06e805f0a8e02fc1bf88e1066e07621bfc389075202d403f84c883c3078406e81ed02fa0cc4759843102be017c2a380bf11c20cdc0f281d983b2132c6e0899a83b307946e0899b1322076448441e5875214a20f0c0dd0182017c0f0838903ca370445441e582be07841db838900be05f40f688671b82266c484899103ca0dfa199cdc10e7907860f6815f07b202f20ecc39503c105f606e815f1d6a017c1bb83f702fa24cc4cc826f0f7225520bec42107ee057c19983c901ba01940f6837700be3a242d381db016a) (q (ReplayFast.packedGroup 6 0x52c2f282fd05ee052c0ff8207040a2f6c3bc86311ada101c204840b086611ac2e785d10a3e144c28e83db0b0e11f42b98eab04ca18d41c3415d8fba222a0a5c15d03fe0754148814a83ab057417e8205040e07fc298826702960a4c46988410fc623443ca88d5010203241d78319155607b446581d5117618d4128842d0b3114c60ff888a83ab2b845a681d50c09057617e815c82973b0c4454141828205140a58b788283302c0a08b8c884b10dc6b6842500ba212a212c4570dc90ff634186b087b3063c29842e598aa302c1728c62859f10941fe83d9059e0b5442a43d987b2213a379c2c70d760bba284c53b0a110c1e24b801d060d1b5e57e89f9014629620bfc4f703a205fa36ac4731d9d15de2be85768c43005431046d3885e104a126c24d082507860f08a588da3321461f82b517e51af635e8a188d9f087469946cd84f21a1a06dc28501b519ee068867a8d7b1af45e346cb8b6e2cc2363cac7044e2c2a35ec14916bd1a661c08c2c822705ac08945278046149a33bc493026612cc2694655866201ba0d0c1c91041067e0728db0831f063c0cf81a7031a2dba0c7c18f14da062453d418f831e068453244998932263a30dc00f0115126635789c4823f126408f86bc8933126430d463d8a5e336c6894017896a005a311c4f703a201cc75e862302fd18461df8dd88397003c04581ca8bff123c25886a51bbe134a1fec4250e8d0de61fe837883db109c0f6452d8bae2332280c4270c7913ae22686c68177015405d44bb8dce1b52245c44d0de5113e226844e8397072c02f4021804219da234cb6500bd114e772805e883f140402f41cd883e07321e5c4231b2d078e13f81e2873f31fc2ff431389220da418985410caa143a1bfc02701890dee5c6813d16b90dae515813117250d0e3ba8777104e0e9c40a41e1968e0da459f41df96a2077c29e853f169d077e580853b15fd05360a68147140d076621c835c80bf017c39a40cd808e206a02fc05f03bd023616884ba80e3032439d405f80e2017c2ef8889090a12240c18ce70da101c63b7808d0eae0d0c1cc8701084201c42d186870c121bbc02f806d04ce365a046c0cd0eae0d0c1cc870103b201c4007808d07ba2a94041836b0d9503363ab83430e020784038805f06fe0334377836b8732168c3418ceb1e4a1b3a066c6e7019a1b9c1b5848900da0be45958b3719ce0ab4587434383b21da20f0c1d900e21c0402f837f0eae0d0c3b7876903c22d4c09584ea86870764038870100be1d5c3b784cd0ed207861cc85a30d0633ac6fe81e10582369c37741e186021c1c147871e83b3017c2f0837f1c8e0dac5a9876f019b132c3a4407180be01c4245829104ce030438087610f721c7a038c0710e021d5c242847f001e023429686db0106290c55440718e02017c3ab8071019a0a4424586da819b076421080c108a61d8438f86db0b1e03347748a1504221d441a1874883b311a43b4407180be11a43b4800f0e020254046853901821d5c21081d900e2020c2448ce7153e0ab455040718eae0e6c264868317fa07843a5405f80e2077c02f87430e021da435980370d5d01c622b807106fe1dbc3ab848508fe14b42f48a1d16b101c60ef805f0e861d5c1e5807106f61b6c660842107360c4434787070c9e0e7c163870086f71bbc3ab874300be077c1e5807105161084184837b0db61abc78f868f0c9e1c541628d7480e3285477484210dde1abc78f868319d601c438043cb80be11943b443938586389a0efc37f0ee5017e02f876f06fe1dcc380805f06fe0dac3a4805d0eae003c04684cb154e020c36d405f8e86017c3a48db90bba0f2c0ef8bdb0ddd077e1bf875703be0a2c308838b0725184636980ed0df10e4e22b8393006e1b321c9c3250d321c020efc3250e9e1b5c37e838b0d31017e3a4874306fe077c3b9805f0e01077e3b481df0eae1b6c20f8f1f0d06198c38580850e29077e3a1837f03be1abc3a741df8ed21d5c1c9841f0e86184438883110d1e193c0ef87148c230c24308469981921a62379c41719a50dfe1bf8309001a337c06246cf9e1a1b3a373c3090dcd113e22787128da32cc457882b31625186e35e86d10c36047a368c6bd0466047a1bfc37f0da20a7c11e82df0bb60c021bfc37f0e851b461bf86d11dce1c5a368c7451a3e1bcc77382c10eae003400786d10e351bce38f829f091203442ca88c68da31b441fa86f28e8b0dfc47c874286ff347c3b487010e8a0b1c22b82e1061212243ad8cdf11f61654673837f05721c1c13d8d3a8e8b240437741e18eae003c04a839b010607840468bfd154a1d141e3875c89c70f5427149119c8a2d4a480c5c30e0123ee3b487611c4e1c7a3adc30919be1d82389c30919be1d6a1e5c3cb1c751bee38986fa91f30a7c2454525932e149448748f5858e25f2453c0c911e91cde2ca85e88e33335421d8dac8cef05a478e4659914e296a202c09913bd0d0e19283e1061e19dc20286590cce0d0a372c9271a3e248a079c28b0e11037647c845711b2037447085e10ed61f9c4218719006e237c47382d31bde1cdc3cb80f311e1037647c884305c2236437287e705161c2406e87968dcb115c01b88e705c2236402f870d17b61e5c1e583b303ce1b94474470981921c223f2c24f082513962ca829709c918163f28b588bcf07cc30243ab8af6) (ReplayFast.packedGroup 6 0xa4444a47d791460a7c3eb452b825614aa3efcbf9188d1f7621084cd1b460eda3edc50f14051ede3db882e8fb30db40e047d581921e36226878c8f4f3a141e5478d874a32ea275c87309d61e2a2cec59d0d0d1d1e3a3878a8a8f108c06485471d0d14ae268852a8e73200c0af87f2885310a462e45df8bbe3cca35ac78d0f4d15265018b070146298a0d0c04703ee152209ac135034109860958260883310643ef43ff8d6a0ffa37ec48f0df91256069849484bf1ce412f4473827a11ca1ecc5d707b112f625e8ed087db03541f64621827a1882353c2b91169005e098801687330e641d1881f0d4e20623e8c187109109ce161827305dd1f3e4568b568f9700dc40e47c7826628823dcc595127d0e5e0768d45072d01e676d8eb700f109b613689388f6f1f4c01b88188f5b10dc70743ff87fe1fe23d2c8af00ba20ca2a7c54f13511dee57c8a57014627d22eac9f10baa294a1f2c8b31a320f92162c2c51095093e2e187a0849b093c12646f580fe111a361c9ed15f60cf457f46bf81a21bd22a7c865006e263a287c50f008e012c407450f8f5201343bd450b8d7e22ea19cc3390a15094e0db80e084a30944129450b991e28c419e8c868017002c06244b7915629520d6c1ad152511be36189f286c3153c1b044118a1611bc28741e588220792259c4b3000a04721efc33107bd0d8625b83608d87295404b8aa0834314f40d0403380661b0a284c02d0f490cfe4f98a55014a2ca219dc10f08ea060a03dc07b0a110ce619c8c89067e28ba19cc339067628ca35ecb97141605445c4426183c60844140880680fb1af403e8133027a282a03ecb97146604c45e340799bb60982001c079000601f23d2c015009d1e4605389f88eef2f6c723806e83f717b43ba41a1834207240fd4775839238a218fc331063d1dbe04a808a8ec30d4467c475d8a9637d2129c25308251d6e2f581a08dfb14ec75c46e3894e06e4371441d84fe1bf21fdc41d07f50d861c083608c5718cc31544ed89da325a2c3c5870f96012c3e34587808e161a3acc9c1006e27623abc93d006e25123a7c30f108d1d2e01b87ac8e8f00dc3d94745910623d44d3473b931e0b1c4b44723902a1f3c01b88288e3f22b459646f9965a1be4563471b830e0862221c0810885199e6d985328c2b0bf45984085810a0d8a214c2f905f6301a06dc28b05de10a432484030c12036a0c6c18d14a911a63fb8eed082510ae333861487e310ac184805f08d20fc42e68ea888530bbc41f84288d7f012402587e28bff14ec2ff40e781ca039a108c2e10421081e2ef82068a13123c28445058dc21412183c369060d15de2c88576880b0cc435f43ed86620fb21a3c41d1cb5095606a834681cf039c12a4313834e0c4a1cbc397114d02764f287b7013a1012385cd951085199e333836386c61c2a2c0c30b0b011a860fc86a08e2f09f41e54713808e27c2385c38b1bb9037e023828701bd1c1e69c86b084bf1654217825f04ca0a5c24346fd84fa1f4237cc1ad14a91b96067805101d51ade20984c10e451a860f4879c87670ecc1b9463587322d8a120cc31177a090462742eb85960baa055c049072e02aa318c0cf01d517162a08b44871f01fc1c741d381a20a4421e8ccb0b2a176c0e985c519ea238a30ece23076d0bc616282f08c0b0a642ca86b68adb15b472145d581462bd2103c2070605128625084ab0b8d16061c3805e8adb07e430e45378a6e15b45cb81af14d515b60d581ad151914de54b8bab0352324a26ec133142d0e161c2827d04d21f521c2c88f04da1f62108c1e304fa09ec3f0413788461f6a010c0211afa0a6c1c285190a6e08442ef829109ba04da29bc3850a3200846be829b0422177c74d8a8289bb3b2c76380b28477352c11d85d488e700b42598e70881b101c20484c283172f740c587a51839062e626818b16f90e0e185838300bd008601082df18410e162ef85d08497101c206412381c21742056c30b070a017a049cf1110fd008604980ad0422177c18286050a32175401080b2815b02b410885df060a0a3c610888909b902b610885df060a0a3c610824b0582061c3028211030e06042ef830504ce36e4091888b11a202b46ad8e9f0fad02b674f8830812716040c38093030208441f940938422177c302847301260f0c0568e97022902b625084a71d21024e70d81151a961284239856d015a05e4090809288e73a6c350810f0ad63a4423984750a6d181614786a28b03308410885df111235f4125828f026d13764438ad3160e048c09f824b164504de4438b0715c2048c09b86a116a5048e0918b06870b0f0c1c243d9887a13542c084dd0d6d063e0c783d888b7108422d43d987b218140d687588c0b299c0ca8a728b930874623453182960bfa25ec4bd1d9214c218cc2d3063116662cc85c915ad16662cc8b1b025e2b322ccc13302762b122c3c049106915261d78e2b197d14c60688ccb19aa13c2289c3af0a91052e0a5823583fe08a6114823519ea11f211ac2350453144c1148b0b046208cc56188b9162108a61138229044a2cbc45c8ac68a272c5458488d7045a22e4590447d9ad211f411b8233158911f6590823115a111de23b879107461e3a23bc3af074a22fa11ac02519ce11dc67f41d5989e2e540ea823519ea320a18cc08101e234fc2d141d5989e2e541138c388297))))) (q (q (q (ReplayFast.packedGroup 6 0x178472381ff02961024205834d00de133423b41eb813e054c43f41a18ed621fa0a9c09f110a08d404f80710bbe220c1d781cb109607ac16887d302a6052c1428af482a732fc34486ad0d0e18a41d7868d0342075c0a942d18dfe01c4060887b018e2ff443986850cd20f9c378886a84f30ec41b742358f16027e04f812d8bb608d204fc09f025a01c42ef89db124e25fc13c89d905521dac2f08e4703fe20bc1f689b684f30ebc0af8ceb0d061ac45fe89c504ef0c5c4e9412d813e1f12063c51f018e03be2e98e7f0309031e05f851f06ea06f40df85d309521d4a04fc09f006e01c42ef81cb018e03bc2f082771cf2270a077c9c10a3e0c5c1bf8374818f01c43b580bf018227043b3851f06ea174c008846d1c19027e13c842100e2177c06383b7013e1a0c3438ceb0c1210140648d931e160d0a063c4571de625f449289c30632147c168409f825a030413c842108aa0ebc1db86830d0e1a24675865d0d5a0b4c48f83e108960ba41a1888b058238fc1fa8b7501de03c4489891b0806132c0638345080e027a174c071025608a2169c421076e1a0c67583af02be37044b942d187120dca13cc42100e2177c3e182790efa3c2467586831d2624dc3d983170f7509e6038879d0f420b4c2ef87c30842072c06a80c1068e1eec3d5844b126e0ea4265868716ea197420c83410f660c3473b427780e2177c2f086e11c8e0ba425683ca825b01c409685e1038d04b613b812d13b109de096894b04ee04b44bf82d11bfa0c5c67583fd138904b603885df025a115c154876b0bc2391c01b81ff1cf213c43608eaf18e504b613b827904ee01c42ef812d12921e1c496412d80e2177c0968ef313ae270c28f83170ba60dcc40589d0825b09dc09682798eb2147c18b85d306e60dd44e78f450af20c34263841b07d60ec433684c9139104b61d784210b461a0c3438ceb0d0204b41a182c11b7909de3e2879f00e209e416f827706850a36146871288f710dc1478d30880b1df439c87d28797133432843478efa1b64378427784ee2c5a1a1c0710a6108d6038823506090ba6038814b060905165e08a21028a2d9a16ac21f023d0a7626c855685270c2c1848356851f015c31842798f3e1e2c16a879c825f04bc5094207975e31cc0a28a4480e301c41028207053a1002103c07104f20a3c7408279051e01c411c83170a0a0a6c102826704ea0a4c2e682071b510a4e2e9827504ce21a40dd820782d202cc05e838900fe0a4c1038423110a214c425885f10e616947338d8d1d29081e0648206852701fc41787d30ff639ec401427980e2081413c85cf0ba222e4686427980e209e42e688b91b5109e603882050ba614740ee8d0c84eb1d6443f42079ba20f2a049c571082501c64448070811b113422589bc80e3024c13c8293053a1794103807110fe214c3e984eb108101c613c829d040e176c2f282930126099c038858319be189410f8bb480e30ba40468f451056234403889ce811b0d1c04680c904ea225c3c6893e84eb108c6fe861319d6182434182751df62302046c343104a02343fd4347914a206c49642e98f763b641a3877c84f3024c1748239051e0c5c3708279110a21fc21088530fa6220c36687a884f309e43e289d912fe20bc4e2880f129509e620282790ff22b943ab427984f22524238cae512f909e621083b70d0e182413c861d07d21fea13cc80304f224b2202c7a115ca1e7a18bc51f06ea0fbc2e942e98126081c17484050dc235b443385e1086616fc3bb831709e611c423bc587148911c63bf87890f0a1eec6568782880b0ba443f820705d21e2c049884104ce22142028ef310dd10163fb87d285d3081c04982e908e21b846b688670bc210cc2df8777080a142c5014405862e1f6c23b804b008e26d44e1840513a1012e40b8823101a012c26888b688ef133479c869f08f62042238c09305d2081c2408759040e099c238847711aa099c23885a30d0e1f8c30483ca88e311c441787d5138911c62388ef3138511c621083af03ee13343ee83b70632100c2c6858b0d061a243078ceb0d5a1bb437488191c3a1a3423885128903099c3fc88a5090225ec403880089031ec43ee84030c1e200a174c09305d2115c3708d6d10ce178410384330b7e1ddc18b87950e8e1f0428786b485d3024c13382070b921f142408795099a1df43d982e91de117263a587bc89033bcc3d742078a3e39e417e882081270a441038291043e1dac14d829f09020bdc17e8e79105218e43ab80930b9118e6367863916791b3e36789490f3e214c3c3c3af063223da367cae50d9e212a240c827053e0a6c148876b1052087c13384810eae0874060878713aa1ef446781f715e51e1e72c875910da399443b47578eae21423a5c74b0f0d120614f829b05221dac4148267018212044a4894b0f3e0ebc6e088911cba1f72240c481110a0b461688e2713a51206419858f07562b9443c8839137a0ebc266848090670eac3dd48298ff203044bf87b110522234048892a90530eac4b948278536147c410c5d31172070240ecc39172a08bc641481b90061e844b480cb0f19203e7118cbc8ff325dc3fc885a900f0324307c423008e183c65f47f9806e25923fbccbf0fba1a1c2018f1a8f633bcc4b347a9997e3a4c3c240618792018235ac7bb0f621ea435a88b6840f0b7c10347e1853e) (ReplayFast.packedGroup 6 0x175c083800f0016196c305410781b6175c2c18106822b1dc4325857b0ebe030437540db8e66033c00784570572036c07d81011c9a2c5436581f0820f03ec0808bb481b703ec08086c6819f033c38e800f0e8204040ad8732819f003c0678767015a1bfc399874103b60ae415d86eb086e1c345ed865b0ad21dc43b6803700ba1abc36c85890cde1d52067c00f0e821ccc16386fe815b03fc07d8ea307e60372007c0ad01fe03ec08080db03b60bec17b80cf001e08c41128b8681b7012c06e80ff01f6063c0c580fb02020be408340cf8096037407f80fb02022e7461f8bf30316089c0c482f7085102b6399804b01ba03fc07d8101057a02b406780db170206545f086d105fa041e2e6811e81b7033c02580dd057a03ec15a81d505fa3212067c04b01ba0af407f80fb02022f7c5b5822717ca0bf436840ad8096037415e80ff01f604040c780ad17be2dac1178bf10b9a0c0a056c0ff01f602b415a8b7703122e52056c0fb02022ffa04fc0cf0b5616dc3b280ea811733d42e9406d801a10ec03287ea80d70034698405f82f2041c0b9400f809603745c9842903222fa2006c00d001e017c0258ed500d6114c01080ac80d711e4006805f009604540078ed501ba12140e5809f0a421bea02fc743011601b402f806b0e560fc439380370ded01ae48081bc80bf0b84045805f00ba1c0202fc6db05c2022c02f8309012a05f42bc81bd0516077403587251bca11343938e05056e0ec4396821903f20aa2035c30900da05f42bc81bd01160a2c0ee8749085a02542448ce701820034185800f0572054c0f685a3197e0e241ac829300d605c406d816109ce0b0412d894883db022c0de86870d02182430341dd811618342ce81ec837b01b406086ee82fb01b406086ef00da0c2446e808b05161d2430680490c2d022e045877280db017c036817d037a0efc20f41bd80da072a0bec70100da022c3b987690e6a1b6c0be8389083d02b6025848508f206f40568520837b012c006847904e609dc106811080db00342428479013e06f4025802100da148411c8284837b022c380805d0ee505f618c8714815b017c18582788117022c056848508fe14ba045c17d01160e0c057858082fb06f4146808b015a027c24284790a420c2466f817d030a06ec16d81dd05c50a360be8742837b0a340de84850309077623c81dd054215320bec0ad0116027c242847900961484006817d04160a16088827682fb02b4045809f090a11e40258521050902b602f8611015a022c0108742815b022c271874905c2022c38a84e3061202b437787011dce027c06082cd05ba3b8459940ad81161c54056807f0ed21c0404f82cd088e1d44675844f073a05f215bc3091ced0aa61d78afc851b00340078ed504e509e620f861b070e152c2aa8278850b060c13cc04b01ba003423c8115031d083610681ca8117017c242830b08fe003c045841f030a0e1c29785550a9609ca13bc485030606fa139c8a1037a037211acac903222ba20c6cae7031a2bda0dfc1bf0df6037210ec90310be0b344ad41a1858e0b120a5c2c3043a052c177415388420b0c139821d0297191c32686431a9a054c22e40dd83421e5c06e8843046a237c06088ed126e1a0c3428ceb0cd237f446d814b066e23ca0a5c7110e1e052a11ac2350fcd068642182350fce09dc342866901ba09e4476833711e6037413c88ed089608d43f380bf0d52068447088df05720b1c598856d0bae23c213cc23501821f9a13bc0dd126e0304476423584ee238406e84230e1e237c42182350f2e23647868ceb0d06008449b8ef1062223c447688e7075212ec472423591be03742118279126e3bc411a427990861a0c6758f0d11b108d647388ed062232fc306839b11e2239411a88e884ef09f446f870b10860324390425d8d0e18240658e30846b145c13c4205882e112c22e868f0c9e07e42b6862705e507fe20b844b08ba1a1c30483fa83d70e545da41a1853e15e42ed81d304760b5206ec0dd11dd056e16b86a682a7111415b414b9ad6332a0a1ca4502622f3a096c9e314de052454c40c7818e06ac0d48a5c818f292c0d78ace8177299453a814714f101c6291847c80ab22ac75284b68097012c010805480c3034412e4055809601c405d80c700aa012c102806104e9031e02580710bc23baa05dc5db1dd5015622b80c70096081403882ff05823a8c18285db00da0b7c0a9842302862214441884b00c221cc22683a31d26379c341887b0cc6030c2818055080204b46e9405580aa02ec059838f10e9018675180610a3e0c5c1ba8cf71ce9050e283814b02860fa4225827682a73a8c3e9882f105a1fcc21083991b822094061831710323a4c34186630e0a207c36e84008287141c0a583e9089a2712063c04b040a3a8c03883050bb601b40608d31028635ac06380b302b602f20a5c4230a0e3a1c06480d90d06011467586f5016504b603f884b0e02220c4358e090752116443a86830cc61fc2030c6e700c1027e1848d5500bd01be23889da809704b404f80710bbe054c02581a113b20aa46b688670bc2391c0ff814b0812102c1a6806f0a1e13cc52241a18ed62762025c153046a027c03885df034221f41548d6d10ce1dac2f086e11c8e07fc0a5840908160d3473c806f09c20a3402541a182a608d404f8071034207ac1548d6d10ce)) (q (ReplayFast.packedGroup 6 0x369438d400d801601ac21b800b001a08345ed870d051e3382006cbdb001a173421b806b032a0a3c45c40e783ea07dc3d1400d801a087c0e380e70f59003608f80bf0ba60034680413383a604ca098c13103010976209825b865a16a41ed4217852e1b220c1c475030504ce1978ee2826304cc5e58131147104ce0a4813283032e845b0813d141904de225813682a32ebc5b3813d142504ee09d8151140901d619e86950d2e194c2fb867300ea1422019c033002105360b381ba80ab05440a6404b8096085c0c0805484af01ac21e828e83030604025411581c2045211dc01f002108e62538025022108c63c780370efd058602a80e1018d04be14c843d0bae058426a8483025d08be1388d36844f113422f422591020bca10cc5d90b9d01be00c806e842f05f4025420387e60642100c2491ca903661fc80d883e3012c10141dd861e07c20cec42b088d04be09785d0832b06740ca41338266286a050c27303ba0fca04dccd70ce21f2204cc0990136291c0538a9c8137028404d414b8572052a0f8c38b19550516130814483532ca452c81a9159503a624380e90555074e07180e9098104fe09f8a26829f05040a7814916e5071e2ba8ce6835b09746dd418d88961e9a0a7c14f0281026657e8a5901322a9208ac19b06e901e606087ba80df124419e847280c3348c199405f83120eca010c1c7110600840378948804301e40608115038e017c025802100c20af40c0818c80c325ec6bc896e80430bec14880bf00c20084005804b035a0484008411580f2012c0e9829106020c140918115009602fc10041d380f2017c0e389490096030459882bd12f60eac4b741c780f2176c14f81d3038d01e64d3888300f2347c060874512fa07c415c872105de100c324868113b635dc4e842158b22164c038c0710ba501e610c80790bd2030444189d70e8a0854133876d13a225f410b844b0f861aec1788924842f10f4106c6e500d507c613f89da80f32f6c106807903e1083603c820d042e086615c897c842f263477989a4841b083415f89a6842b34ec4e84079934e275c03c80c1129227444be8393110501e62ca829901a2181466580bf19ea01e2109c5d9119903762cf80dc84232eb406e417382e60372106ce7901b9082e33a80dc84131f6406e404b809603720c3c1870675081e0c3875c8407329c06e4201830e08ea091c187024507b631e80dc81c3061c07041eb830e1a8a07ac18701e9078e2d080dc83bb061c74e410d821a03720eac18708c1072e32080dc8383061c679407180e203720dcc1b901b9042608480dc836f06dc06e41b3836603720dac1b501b904460c38110837b061c10941bb830e08520d6c187042d06060c381808357082406e41a5840603720cbc51b01b9060e0c38182832b070406e41938a3a0372085c10b01b906460dd80dc831f080406e418b86ee03720c4c51f01b905be0b780dc80bf017c4eb417d830e14a20bdca51034a2972006c00d08f505ce00686c482df00347474079801a01e20b0c00d07b104be0068510825b00343f5410f801a1102086c00d02f5041e0068f12820b00346fd40cf801a376a05dc00d0a0501c60068cc480db00342464011801a004202fc04b01ba17842e785d1066a038402a402180be008414d820b1e1d017e010829b0416018c025805f0e0604840354021801a002c010843d053e1b946984021809602fc086876b0182008405d88c9119e01c401080bb01aa012c06e82910fc21f5c10f8cc28043033c00580c101761dac05f80210cf601b4448889304ce15ec2258f2b0635008606080bb119602ec01088d3017622ec3b580bb11a20ea46e040cf8ed6041405d80cf1075041605d80c1019e1dac4628661113d033e137858f0d16030446580bb809605cc05d829f087a04ac0b780cf0042176c09740cf8942043a05dc1610176185405d8173004204ac02580dd0d2204bc0be81050d7902ee0c580bb02e60584010804b01ba041c06782fd025a0af42958961099e25ea096c173081e1c641e485cb08f9041e095804b0d21033e09680cf020e06a40c4418b82c2012c06e80f502fa033c0838105031333c45b8417d804204ac12b8161009603d406e817d03061bea0bec16105fa012c07a85cd08f902ee0b0812b009603740be82fd0d2214dc05d8197035233c45b6417d8096037454c81af035232d474d8bae82e703940b080210256012c0c486e302e6062c36a817c831700340b080b1031205cc37180510b3203f44024173831205cc03281610256176c27740bb951a29ac0c88cf10175062602580dd018e05840258c4a82e7058402580dd02e6312c063417d9d9216620b9c1610dc60c0402580e1022904be095812f097a05c61038171028e05245154171943e2e4a0b0c12b00961a44025884901b9056e1c2826b04f60a043fa41538f6a21920a2c1e3042222ba09cc43d0b8d04be0a2836b027204ba08ac2fb009603740678114820f041c5ce8a6f035e2eca083c107035a326a083c1ab020d045617d81db0096037453e8b7103521ff2083c1a91535031e06386f882030cf431040db8a320372007c00f0e81002e007800b0e81033e569819314c5002e399800b0b861bfa005c6ff0016033c06086de819f002c06780db02021ca46bc872e8203175c07d81010e5224dc342866903d5002e06d82c7022a) (q (ReplayFast.packedGroup 6 0x644645402b83ee07b404a80af077a00ac18386570bf2059c55a8aaf027a14220b3c3070cae17e42cb812b037500ae00c8a49151a29c4015813d038a0644548407582c202e417680e70aaa15a4596815513e60bfc11c8c8d192e2a4c5e48c9d00ea1bf205cc0e70172059c073415581ce33f438f80e702aa05840dd81d50ac20bb20b3c16703750bde0f680e683a70d740fb41c195ee028c52a40a7878e07da03bc9f316560cf4593401d814e157459685510ad214e40ca82fd003a01e40e089f300ee2bda07bc4f5091e17ac07b407781462a34548806f891e13d43ad401d8a7202541e783d519f207dc17b82fb00de28944f08a2f03a6007403b406f805a0c0c60b806f18250c0e0e4862b0ee90c06544806f15190bf6053855d0ad204ea0e0ca19176e028c53840a7838202f40e08079014e0bf460a80a514fd0bf605480a31515029e5128a31014e27820e0c1c105f90bfe64b8a37027a2f2217ec33f00f108e60b084ec8383083c0d582ed0382060e2af80c682232ad419e8ab28173159459840998172026403c40b38166009445c8d010ba502ce088820a813b02cc04e807882231f4401282390222060c13942fb946a322c19e8c9485ef28645e2833d178d0bb61ad833903ed093e1ea81f6826733bc099412f9546025c52b40798f16093c3d087bf05da3b3417b877d025e1f1415c827f1a7601e2097c24f0f420bdc3be82fb0f3e0bb476687bf0db2030409787bb0f86112c20b82b90d421cc217dc2ed0f7e354c3098ceb0c121a0c49b87bb01821c5c3be424f85da00343be824f0f150be60c4819485ef170c17642f19a6e3732177c0c9050e3b5a141c32703ed096621981f6812709c404940878cc60e34043837d04b20a0c1bc414d88ca07da025c04b02990bb602587a2828b012c0a241538096054a10ec04b043909b6025826c85d3012c1ff42e380961492170c04b0a9d0b76025873a859f012c16742db80963afa16cc04b09310b5e025873684ab012c12a41bd809606f210dc04b04350b56025893885a7012c4c742d180962622163c04b13150b1602589948587012c4cb42bf8096241a15ec04b12a10aee0258860856f012c4ce42b58096254a155c04b12610aa602588b0854f012c40442a580962562151c04b11310a7e0258928853b012c4a7429b80960aaa149c04b0bd10a4602582da851b012c48242858096242213cc04b121509de02587e884df012c431426b80962152131c04b10890986025886484bb012c4d4425b80962682118c04b121d08be02589a6845b012c4d142198096256a108c04b054d066e07e81ef019e1ada0b0c19b02c1083606d82098bae1742032c06503ed01a603481f68403012c48641f792c607dc15c804b10d607dc16d82ed164907f61178dcc83f713fc2e941f78096261a0f6c04b0e35074e517836913c106ee02581ba82b7012c0ad41c780960a8a0e2ce6b0df906b62eb8e7e834f02fc082419f80960b5a0c9c43909ae342a0c8c5530a65053e19884c680ef072403b81fd000a07ec31b40e981d20642071c14f01c506465df819109ba28220c8c14906f505ee0bd8cb7196a14f461341818896105c0d6417b893a30ac29d8541185d05360a681b88083176414b804082971024709400d80960032036c57f0b0a01b209dc13b165a2c040d18a5c827704ec0d7817a82772bdc0d38a548267128c3598cf6826310bc2d3411f884616c2074cbbf028e04ea071ca291446282206ec59519be10bc2d386248127108c0a54003882217f4001407d8446061202ec01d092e0da42864041886a0a7410c857d02dd005e020803f11d607ba006cd1f0126030407780bf001a174c73f818504e606fc0c78f1c801b21a404980ef107a003407184371a3e36940c9826317b6173405f84571ace1c341e08021002e06e408f8d010e7a0b742998425043e071402e81e90a9d0176608822d1801005e04980ef001601ac00680e5086e369438683c10042347c0c880dd015e0a9409982db03da03a411e807d0f4a057400b82b9106201744514017972a28b45e18c8118fa124c00b407d85b604c403e8763043a0ae429240ef82fa0582049c09301de039e0be87d0812703bc00684371b4a1c3404980e7017e038c005801104b61f9416c40e78d6606241ba85d3032a0fbc67b409381de1c3404980e7041206241ba40e781ce0b3c068800b086e3694386818101de024c0608d1f0116393473f82108127039c00580c1086e36943868025038e01ac12d8093023f00940068d01052a0b3a049c437001a03040718d1f0126174a073c00d086e369468f870d023e03ec01280c101c601ac0cf81c704b6039c049c0931ca1071e359818919ee0dd2073c00d018203bc13384371b4a008468f845701ce0a5410f81d3038d039e01280ef086e36940108d1f08ae3404073808b038f3044600822d1845067e077800d0182067c3bd87a281cf039c0e3411f81de047c0ca41d383f207a43dd81d30f3600dc3cc41d38f0a1e0472f8788838f07e41188792823f002c21b8da50e1a062408f80d10303043405f825d00d5047e5ed85cd043e0602077c00d086e36945ed870d01de1734005811f031206e403580bf01c6096c2098201021a0b641678181903a06045d2822d1705060611b822b188903be5ed870d19c2003406081631a3e03bc0df411f886e) (ReplayFast.packedGroup 6 0x354073873f00420a2c02f896d07ca240a09cc05712fe217c14584511ab5008e0118160810f09640e240579006015c006897880af200c043800b00ad021e4018087027235e44bf4139818225ca072c5690355021e401818b01ca03042ca8299010e086403a802103f225cc03a80210d621a2435686a90af204e426281fb0a25062e40184570432024c0c58ccb1099062e4018219010e030403a802101ca034414c859503160b7410289bc831705a40c1c08b05b5039622b80750042030410c8093010e0b3c102892a80af01ac0728057045103c64348202813f115c049884d0a0e1c5a048c4350332119a044c1a10041021e00689790182021c13588590126213404480ef199621746e0838900f200540c78021012220c2043c087011303940de4087817e002c0608011010e05a40c1816f06ea05042548162810f03040068979011a0224049809f125626f466589710842117434186850d1e33ac32788fd059a021c14480f112d6227403f832d0929027e00689790d5215e40c580ef0016332c0c8821f0166174c0dc8e4c811302fc00580c1001a25e415a81d701de022414e8e0b020a01ac0278115021e054c1c48dc116c60a94186851503a502260eb80c1056a00344bc806b01120e246e082a502e6027c0b7408986e602d41b8819701120c3401086350579075e028806a8127217c0eb81d912f201d404941d992f2090c4bf41d792f203040eb81d90596090c713897083b325e442c83ab10b9075e42f800b04d206443f681db0165075603a80208127024c401415582a20a0c0aa41d1834a00820e7c297087a018c70741cb83f209c43f641c581ea119a0abc0210126217c16582710196197c72d87ed084e076c059806700f203d447f40938042024c13880cb02ae071442b81830712047a0e2c0cb0746047a0abc2710596356a0a9c157093e054a0dec0630451025604a83de837702541ee408f812a023a0d8c0950ca906ae04a821a817b02540de4079817a01e205ac0b500f105060a08078827f04fc03c41a1849e01e2033c06700f101960328078833b0f0c03c4199878201e2057c0af00f1064e1eb8078816302c403c418f831e01e2029c05300f10226044807880a3014403c4015802a01e20c8c2a104ad04c62ca8130831703bc0f8418981de0be2020c0ef0081017e077805e830f03bc0e5418382d20dca0bec6af05a505ce0b485d082df03bc0c5416981de062206dc0ef01b5059e198843e82c70cc4190416186620c720abc35f03ed05561ab81f682a70d640fb4151877607da0a5c35103ed05261a981f682870c540fb4141879207da09fc3bd03ed04f61a481f68267139c0fb406780ce07da097c4d703ed04b61aa81f682470d3c0fb405980b207da08cc42d03ed045619581f682270ca40fb4111887207da06cc42701b1027e2da809e821f002c096410d81de0852081c0ef02dd00861178883004220b42e1897c803b04ac5988b1502d2055c0b5801c820305440a181490f8d03ee27481f681eb07dc1e980788083002c02040e387a207da031c06300f103761e281f680e30ae4379405b952a0fdc55c403980b603bc07d8029094633e401c86250226038c2c1821501ba087c2bb807102ae044c19484c3032614b41098163085a199c725809c80e303bc03840e181c22c0a071c03901de038c10884a319f203ec2e585d3021a043a073c45705b21edc42f825512fd00e601c8761005233e425180fb01de189426f84e709b605cc0998292807300e42e585ce8073172c07d84a319f210b407a80e701c6016c01c814b0ba603ec07780db021a0a4c1e9807905d2175201cc05b0052128c67c8039085a03ec2d4835e816f02dc03c4039894600a407d8cf906923414080803900210406073805b013903d60778583042a171a073c0ef0372035a071c0c1094503864ff80a314bd016e02d802311360164005801080b7016c06b40df8492091a02dc5c10696008c29380df0b9611f400580ef00b604340678d0480b7002c0e3805b0021037e01180ef094633e406b81b9036e078c02d80fb0175035e2e585d2814b27b436b80a514a1033609789f4818f0ee40fb40b98c12035a055c083074203b40ce866b05ce180c05540778232044c2b540758412036c2eb817d01c22f5202ac0df0c020332027c43b03ed012e4888a02805f038c02a8141027e283a00ac1ab002a157c0cc81ab041e061c0d58183002b00b40d58123002a0a4410781eb046900b601681530439005600a87cf0dc62f52016c1a1043900ae0ec81f6804b03ec0128010803310bc01e80ba802b00640708a55002a22aa00cc0c7002b05840738015003215842ad82ec8033058407382f7003203d417640198712039c0ed8103002a13fc01581b10c5e1aac4f9815514e200b40b08a89003202540578a4900ea2a34180833d027a013c2fa8633005e1512015c0e713e6055400a802b0096058407382ed00ee0bdc057811080ef129c0fb81ed012a02bc1e48ab3156a2abc27d820702022ac40e88ab6805727cc00a84a702aa058404b8079005602e4176807703ee0f241038ad9022a075c0e78bee822b025c310865880ef058403b40b9802a01d602580e68057005425380e7022a13ea00ac9f302aa058405c80e7165a0bb403a8b3100ee00ac5448bc5191207b409e802d002a07dc04a83bd038a)))) (q (q (ReplayFast.packedGroup 6 0x12940334077829e174a03aca991576025c5224073833e0b3c066405380a601e2037c151004101b60368be6802b0054010406d80320acc1578c3280d715a40104039805200e202ec00b0205016e071802080af00643ef82af055a2f8a014c16906e6016c02b802900ba01ac0a180c480d7015c0a7816e80bb05bc02d84ab00ae00a402e804f0862058a02ec00b00b6015c312800d02de053c03580a702e60174147405b82d20dd40b783ef004e03140b7818900b6053c09181730292037407781a50016069c075805d8b6e0a4a02dc16f029e050405381aa80af05a41ba404d97ee0272019c67d004100962ee80e6800b00b4148805a80030174026803301660004002805700e60384012806d160204ec084810b013a15242b18aff0bfe3a3418f83b51d7501b6059813b021214e40518a5d149a04d40e480770ac603dc52d405d804a0264026402580e6038402b80050166000401080750a920094129806f0146295402e8292804b01d42a4829300e6008400281df0a9201b404e85ad007a009203acd1f00e9017603980e100ae0014059800100de028c02e816b0b6617541198a6080eb02cc00085490382008403980e100ae001407780750b9a06dc03780a300ba29840b582330ba901d600280b301de042c010806d00e60384000804d013a077c03a8a51160201ec01c8afb06d20b6203dc67901ba2fac25c803d011d01d6051853d14b901be050803300e901b6026807d00e601ec036802103be15242dc829280db0014059807b02760424085807301c2015c000804d0a7215242b1806d009e10c40b188a90d86028c526806f14b501b614880b3009a01cc03d80050276042404f854900ae158c0bc85bd04221034056840b0812099405281670ba6088c03640a5823233a42e9409f88c61de421b80c480f7013403d80998aba152203dc04d00f601f6231854880f701340598001000a015c03980e100f605a404a407b804200cc09680ef00ba06dc03acae315aa188c5284073809a027434c854880cf0db418f405d814614fc52d400782f615ac0104005800a2b040ca854915ee08dc2e68b04800b02cc0ca8001014629545258549046e1734530400180ce000403a89df13da27cc0d18001036e27ac03980f902120134019816b02b227a40e1800501c212d427b817f0c5a17b408e811b000e08f411f805d13ee08842b785730d26126c500405d86da3572002c559013a0e0427c8cfa8003280c4fe827313da013404e800106c2158c070853d004100064fe89ed13e6277c0d181090216013401989fb0a8200842a8805701c227a402e83e3039227cc0d185ff0d4a0c4c34d89f70c660c7c63883650002001403d405d89ea07244f981a30bfe1a940b1869b13ee18cc259805c80eb27ec4f6804d140602742ae80210a7e1a640704067832a279c2a489f3046e17345004057816a0272026c01b00ae01340548078806b008403a82d88063019c03c401b80362bac5948031055e0062018c2911669006e00d803115962ca4115807d161900c607781b3036e2bf40528b47016605b404f401b94b2008400d8aa50132005404b89f9006206cc0b280bc8063296400d8aa50042026400a809713f206a40da8b4d168e00840d481a514b22b2c59485650aa62d145a484f5046e2d2c01885fb15ba051c1158035024a2c641228b0c80630d942e581e08037008452c8b2900622bf46788015168e06bc0d98acb01622d245a68565168a030c00d861f0bde1a92061cadd016b00ec3b740b18aa62d32018c1db01fe029404c80310475029636b8078813f150c2e240938266008202fc25908cd015e4ef89ed0f2201e2026c0a500f101060ce8020806704ac059401980be00cc68f8018806703c41408056803325e400c8057006609ac0c682b4806725e4078812b0166076c00c803310b224dc347864f005a0bca019c05701e20a1c09580b303b6006417787a7059a112c47e401980be006410989788033017c2178041006603c409580b3001602ec00b8019015e07941c480150042030c02b818b019e37343698687022a1974304804d099e036200cc04100be00cc0058dc7016a25e400c8595031500ce02f800b085e03c409580410126015c00f80b3016200cc6e38595013e25e2078c0ef02ba03c408481390016033c090805f02ba04e414b859503050486078805f00ea05a401c8cdf032e05740ab812112f200840e6868f0c9e1a1c30486850cd2015c13e816110b222cc47e416180ae0fec0b0419782ba055c4bc8121053a382c15a40f1808203bc0ae818f01e206520b0c85907ce215a090c0410242021c4bc412180be03ec088812102c215e410b809300ae0a7c0ff884c8243010403380ef031e017c07d805703160a5c0bc8121032e216447e82b5019209f41668ed703d208340104197801602ea0c5c09300ae027e14f82cf013d0586696805682bb017c0ae8d1f12f1057602b82a304fa20c402b815d1ab5010602b804102c2011c45241618082229402b8219050e07cc016822482af347c02f40418432055c010804112f20ebc0fc805704fa00b4178415780ea017a09cc0931259010602f8093008224b2049c2190272017c66e80928273017c09c8d1f012504e613580570272055c10c41398042015c0e5821880bf017c10c40e7832611aa02fc057027225e44bf885f0192) (q (ReplayFast.packedGroup 6 0xc014801f052e03ec36485791a0e00ea014c287008e04dc01a40259a3e00f2000c029004a000202dc02902a5015e113800080ab0814000405380520b82026c02905b9012e3ff8000809307e4000404583ea0002021c029127d01060148814807f00a44df403b8052270201cc029137900d6014886c806700a449e403180521d32017c3a30001009e01488bc803f00a441b401d803e000200ac029122d004e0148872800f000c00d40058afa04bc0814003800200a41d383af075a0e2402f89c08003000c0ea800504ba00c40008027089a15e46f240058002075406a8005053608a2002c00104fa001400c82b90039001607781d100d9000e014803480030004013801500060ae400c400383aa00cc00a803901822214001803d0d621a3c3278007074a019c59680ef002609fc62e870718a60bd4160803b005e01ac00281e705ca3164628874f0bfd00f601482d880730304019887b04ce07540198003002a105c49b8d8f0d0e07cc34088850af638544298295108100de01489188067030400a8029011a00c42bc800303aa11441fa803300e20062019c02905b209fc13d89cb13a623542458061009e024c186807c8063019c2e9402783aa00a40098274802b004c00a81d5013d005600a8098804700a41694015846200a4130800308420304046845d0d0633ac0af801880030a9c0148013012e000c00083a50041000600a87d300061fcc0f38001160d005600181db00420e9400d801500de03bc035803d0006074400481b1009500860148818802b000c75d809b153a01ac5554001859a000c040801b073e01ac31f80450001004e014800d0026013422b87b70052004c026800308ae008400a82d905c202ac03b40218052004c026802102fa21c2010c077002600540018391009200fc0148de1148221ec01181dc802b00cc43a8013009a00cc4e58029002a00cc22b8003006e008416840158052004c026800d0066115c3e687cb1025004e0068033002a207c00a803310ea004c00180150066009c0188057128209c4384891a8063004c00a80c900b6109c1c480330006230c2218054804f005422b8027006e00cc4e540278052005401989b8804303cc48a4015805200544398015001a1f4c03980150026003420e805b0006012400a80b90cca0214425401580b60c940098389001a115c0018083002a17cc01b80ab0cd6186430187ef0c8a00843fd80570fc50086006882e802b00a416c80290026016c0068003008610d440c80ed072e09c43dc401380520b4c019801308ae0aec01b8d1f0589004e02d800d04c20a9c2808002800f179c001c015000603bc0338195003200e415c802d011d000e00a806d01de001c009803900ce075416782df04220ba45428c5f00063192003c0150166018c03c8007004e00ec2e84007802a03040338273000e061403a85d2800f00541398535000d004e00a80ad0042098c059803104ee010403d803300a6004c008404180520a3400a8279089a3bc42a38683008a198c03c809d0082022403f8363057d00c6014828d0182003403186bf050a09e4705804e804300a41698021002a022401880b28043008404c859b0116027c226839d04c20a9c35c8018813f0254137408b802a02cc06880bf052a018c07580670116041a04cc1d504b902560148095058d025e0ea8722812b00dc12d408f80ce2cb41488a8718f2000e1b48002804b14e404a4021804a008200ec01d004101f60aa802080f7064c0104077829a008203ac1ad004101ce66e802080db061c010406781b6008202bc4e5004101366ec80208087178c010403f8bba008201ec567004100ee2b18020805f154401040278ab2008200fc5390525004e70d801f016d0026002806701c6008406380090a660b8c148802d16750026033800501ea031c0a480191d760ae4237400580ce00240a1800501ad002600285d3005e00e400284a9037e004c0138067027a13f401481bb06460e1c004876e805f00e40028185037d004e0338151014e14e4002802f004e052c0a480390646065400480130aaa06942b4808f00ea00ec6e1861f0cfe19dc01e849309a612c465c403d891e134c37e84af02522f4201dcaad1426025c537400580860db40028067007e0544013814b0292048c01c8efd0076030403b876f035600f40bb82d70b5e0842021c067007e05441b68027027a052404e8efd0356002c05d849500e500161b68efd0086009c03381490009010e0218067007e054401381ab036a0524598814b027a048c01c803b02ee0a443b78057007a15d406f8220807700ec07e80ba808700e4105403f804e0db406d81ba805f009c033814b029200e40958043004e019c0a5813d0292048c01c803f0072019c0a4814b005e04ac09e812300d9010e34e80e5020100fe09581ab0ad201b40b8402780ce04fc0a081a1029604f40a48123004e172c021803f031e013201fc06d007e383c364814516460b5c0cd403f824a049c01f84bf021e11a4062406d84a207ba021c03900ce05240a58077031e009c0a0813d0246010c074806d1dfa030400581c70536037c067824d04bd01b6033814101ad010e03381410b96174c01c80670292052c03b80af031e009c0a0813d036a3bf4060800b0022010c069821f059e225c0ad81c7033e01b4120407782ea02ca033c02700ee) (ReplayFast.packedGroup 4 0x2ff4342866900360e5400a401b800200bc001829705420b540c082a6802b000c07d8111021a171a004cd1f0005001e68f822c800700640298457003a000412e8053005e108474a868504c21134077800308aa0a9c20a801b16622774158800908922d0c1b38a628007000400a825d04c2003404a8421003e001c00180c1079a0a12003c0c10002001c00fc00104ba09840068095005e370200ac00104c2003404a80138182382c15b400784c2003404a802f04ba113422d86830c76357c155400381a202fc027806501d6000c00580c1002202cc08a825100b602bc7714005800209e41428b631b82382c1868201009e016408a8cc9000a16ec01540018046004c0008007002a010400f803f018200642f88038803f00040038015008200c400c8191004e08a415c804505320bac0194015801a0082000c0130002001e2e180188003001c0008021008600f414c81cf0451001e00c8013072600840608038800b001c00285ce800f074c12581130afa0172001c04f00d21afa000c001002a01240018037059207f40038020802b009401d40018002005400f80250081007e006803a800f0304003401580020084060803900aa0134009400780aa00e2000c007007a009400080ef0012337c01c8043003e07fc13e87090029007e66f80390222))) (q (ReplayFast.packedGroup 2 0x8c413086b9054d001600080bf00160304116802f020a0044002812b017e000c21e800b0032004400b805119960b7c10f811705a9001e0018007000208c4059800f002a004c1534015800200bc22680190d720982007c001005e000c07d800f056e03042c182a7026209b408f80cb05a9003e000802f001e) (q (ReplayFast.packedGroup 1 0x8c2002c009001608b2001c019000600140068091010e098415382c30192012c1184005800e0014077818f05510016116800500170004017844d0032) (ReplayFast.packedGroup 0 0xa4400c802d164a0ae40008005001a000c00c822d04c2015c3418ceb02be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19281 : (runProg 6 (evenMask 217) (s19281,get4 s19281 0) p19281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h63 h64 h70 h78 h80 h87 h90 h94 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s19281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5009 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1239,(R (R Z6777 u16 16) u80 80),Z1239,Z1239⟩,⟨(R u43 Z2223 43),Z7635,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3394⟩,⟨⟨Z308,(R Z5307 u79 79),Z308,Z308⟩,⟨(R u26 Z1427 26),(R Z6978 u70 70),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u113 Z2514 113),(R Z7773 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5539 u87 87) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z7339 u16 16) u80 80),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,Z2737,(R (R (R Z4252 u63 63) u79 79) u127 127)⟩,⟨⟨(R (R (R Z1089 u69 69) u87 87) u93 93),Z5754,(R (R (R Z1089 u69 69) u87 87) u93 93),(R (R (R Z1089 u69 69) u87 87) u93 93)⟩,⟨Z2032,(R Z7435 u94 94),Z2032,Z2032⟩,(R u126 Z2983 126),(R Z4772 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5042,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1304 u73 73) u90 90),(R Z6805 u64 64),(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,⟨(R u43 Z2248 43),Z7663,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3498⟩,⟨⟨Z363,(R Z5369 u93 93),Z363,Z363⟩,⟨Z1459,(R (R (R Z7059 u16 16) u80 80) u94 94),Z1459,Z1459⟩,⟨(R u113 Z2552 113),Z7803,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3816⟩,⟨⟨Z970,(R Z5577 u87 87),Z970,Z970⟩,⟨Z1781,(R (R Z7360 u16 16) u80 80),Z1781,Z1781⟩,Z2783,(R Z4514 u93 93)⟩,⟨⟨Z1108,Z5780,Z1108,Z1108⟩,⟨Z2062,Z7463,Z2062,Z2062⟩,(R Z3074 u64 64),(R (R (R Z4858 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5207 u63 63) u79 79) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1371,(R Z6873 u64 64),Z1371,Z1371⟩,⟨(R u45 Z2297 45),Z7706,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3579⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R (R Z5396 u63 63) u127 127),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨Z1572,(R (R Z7295 u16 16) u80 80),Z1572,Z1572⟩,(R u113 Z2617 113),Z3864⟩,⟨⟨Z1001,(R (R Z5692 u63 63) u127 127),Z1001,Z1001⟩,⟨Z1858,(R (R Z7379 u16 16) u80 80),Z1858,Z1858⟩,Z2853,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R (R Z1147 u70 70) u94 94),(R (R Z5831 u63 63) u127 127),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2084,(R Z7530 u64 64),Z2084,Z2084⟩,Z3099,Z4898⟩⟩,⟨⟨⟨Z180,(R Z5270 u79 79),Z180,Z180⟩,⟨Z1410,(R (R (R Z6930 u16 16) u70 70) u80 80),Z1410,Z1410⟩,⟨(R (R Z2460 u16 16) u64 64),Z7742,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3677⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z5472 u63 63) u127 127),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1625,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1625,Z1625⟩,Z2670,(R Z4080 u93 93)⟩,⟨⟨Z1025,(R Z5722 u93 93),Z1025,Z1025⟩,⟨Z1889,Z7403,Z1889,Z1889⟩,Z2882,(R (R Z4692 u63 63) u127 127)⟩,⟨⟨Z1205,(R (R Z6722 u70 70) u94 94),Z1205,Z1205⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7584,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 Z3306 126),Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5020 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1243,Z6783,Z1243,Z1243⟩,⟨(R u107 Z2229 107),Z7646,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3434⟩,⟨⟨Z333,(R Z5335 u87 87),Z333,Z333⟩,⟨Z1431,(R (R Z7002 u70 70) u94 94),Z1431,Z1431⟩,⟨(R u113 Z2518 113),(R Z7777 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3761⟩,⟨⟨Z921,(R Z5545 u87 87),Z921,Z921⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7343 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2757,Z4350⟩,⟨⟨Z1096,Z5761,Z1096,Z1096⟩,⟨Z2049,(R Z7444 u94 94),Z2049,Z2049⟩,Z2999,(R Z4781 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5048,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1311 26),Z6843,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2252 43),Z7683,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3510⟩,⟨⟨Z372,Z5376,Z372,Z372⟩,⟨(R Z1463 u90 90),(R (R Z7065 u16 16) u80 80),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u113 Z2556 113),(R Z7817 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3825⟩,⟨⟨(R Z985 u87 87),(R Z5653 u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1818 107),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2809 u63 63),(R Z4530 u93 93)⟩,⟨⟨Z1112,(R (R Z5787 u63 63) u127 127),Z1112,Z1112⟩,⟨Z2066,Z7474,Z2066,Z2066⟩,(R Z3078 u64 64),Z4873⟩⟩,⟨⟨⟨Z159,(R (R Z5232 u79 79) u87 87),Z159,Z159⟩,⟨Z1390,(R (R Z6892 u70 70) u94 94),Z1390,Z1390⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7722 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3616⟩,⟨⟨(R u43 Z519 43),Z5405,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1577,(R (R Z7299 u16 16) u80 80),Z1577,Z1577⟩,Z2642,Z3881⟩,⟨⟨Z1005,(R (R Z5704 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1864,(R (R Z7385 u16 16) u80 80),Z1864,Z1864⟩,(R Z2866 u64 64),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨Z1155,(R (R Z5846 u63 63) u127 127),Z1155,Z1155⟩,⟨Z2088,(R (R Z7538 u64 64) u94 94),Z2088,Z2088⟩,Z3103,(R (R Z4923 u79 79) u87 87)⟩⟩,⟨⟨⟨Z187,(R Z5282 u79 79),Z187,Z187⟩,⟨(R u26 Z1414 26),(R (R Z6937 u70 70) u94 94),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),Z7754,(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩,Z3686⟩,⟨⟨(R u74 Z607 74),(R (R Z5493 u63 63) u127 127),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1636,(R (R Z7324 u16 16) u80 80),Z1636,Z1636⟩,Z2674,(R (R Z4117 u63 63) u127 127)⟩,⟨⟨Z1029,(R (R (R Z5731 u63 63) u93 93) u127 127),Z1029,Z1029⟩,⟨Z1962,Z7411,Z1962,Z1962⟩,Z2886,(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z1210,(R (R Z6765 u16 16) u80 80),Z1210,Z1210⟩,⟨(R Z2178 u10 10),(R Z7596 u64 64),(R Z2178 u10 10),(R Z2178 u10 10)⟩,(R Z3315 u127 127),(R Z4969 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(R (R Z5028 u63 63) u127 127),(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨Z1247,Z6790,Z1247,Z1247⟩,⟨(R u107 Z2240 107),(R Z7652 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3460⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),Z5357,(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,⟨Z1445,(R (R Z7006 u70 70) u94 94),Z1445,Z1445⟩,⟨(R u49 Z2525 49),(R (R Z7786 u64 64) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3767⟩,⟨⟨Z932,(R Z5555 u87 87),Z932,Z932⟩,⟨Z1754,(R (R Z7351 u16 16) u80 80),Z1754,Z1754⟩,(R u126 Z2762 126),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨Z1100,Z5768,Z1100,Z1100⟩,⟨Z2053,Z7451,Z2053,Z2053⟩,(R u107 Z3028 107),Z4795⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5197 u79 79) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1318 26),(R Z6850 u94 94),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2272 107),(R Z7688 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3542⟩,⟨⟨Z398,(R (R Z5381 u63 63) u127 127),Z398,Z398⟩,⟨Z1470,(R Z7098 u94 94),Z1470,Z1470⟩,⟨(R u49 Z2576 49),Z7835,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3831⟩,⟨⟨Z992,Z5666,Z992,Z992⟩,⟨Z1837,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z1837,Z1837⟩,(R Z2836 u87 87),(R Z4544 u93 93)⟩,⟨⟨Z1121,(R (R Z5806 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2076,Z7484,Z2076,Z2076⟩,Z3087,Z4880⟩⟩,⟨⟨⟨Z172,(R Z5253 u79 79),Z172,Z172⟩,⟨Z1394,(R (R (R Z6920 u16 16) u70 70) u80 80),Z1394,Z1394⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7734 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3620⟩,⟨⟨(R u107 Z548 107),(R (R Z5411 u63 63) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1584,(R (R Z7305 u16 16) u80 80),Z1584,Z1584⟩,Z2648,Z4004⟩,⟨⟨Z1009,(R Z5710 u93 93),Z1009,Z1009⟩,⟨Z1875,(R (R Z7389 u16 16) u80 80),Z1875,Z1875⟩,Z2874,(R (R Z4648 u63 63) u127 127)⟩,⟨⟨Z1161,(R (R Z5859 u63 63) u127 127),Z1161,Z1161⟩,⟨Z2092,(R Z7565 u64 64),Z2092,Z2092⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R Z4934 u79 79)⟩⟩,⟨⟨⟨Z193,(R Z5289 u79 79),Z193,Z193⟩,⟨Z1419,(R (R Z6950 u70 70) u94 94),Z1419,Z1419⟩,⟨(R u49 Z2505 49),Z7761,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3712⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5505 u63 63) u127 127),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z7331 u16 16) u64 64) u80 80),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2679,(R Z4196 u79 79)⟩,⟨⟨Z1035,(R Z5740 u93 93),Z1035,Z1035⟩,⟨(R (R (R Z1991 u70 70) u101 101) u110 110),(R Z7422 u64 64),(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (R Z1991 u70 70) u101 101) u110 110)⟩,(R u113 Z2921 113),(R (R Z4726 u63 63) u127 127)⟩,⟨⟨Z1216,(R (R Z6769 u16 16) u80 80),Z1216,Z1216⟩,⟨(R (R Z2202 u105 105) u110 110),(R Z7603 u94 94),(R (R Z2202 u105 105) u110 110),(R (R Z2202 u105 105) u110 110)⟩,Z3337,(R Z4975 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5035 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1251 u87 87),(R Z6797 u94 94),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2244 43),(R Z7656 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3467⟩,⟨⟨Z356,(R Z5363 u93 93),Z356,Z356⟩,⟨Z1449,(R (R Z7030 u64 64) u70 70),Z1449,Z1449⟩,⟨(R u49 Z2529 49),(R Z7792 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3800⟩,⟨⟨Z957,(R (R (R Z5565 u63 63) u87 87) u127 127),Z957,Z957⟩,⟨Z1775,(R (R Z7356 u16 16) u80 80),Z1775,Z1775⟩,(R u126 Z2775 126),Z4494⟩,⟨⟨Z1104,Z5774,Z1104,Z1104⟩,⟨Z2057,(R Z7457 u94 94),Z2057,Z2057⟩,(R u107 Z3045 107),(R Z4818 u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5202 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 (R Z1330 u10 10) 26),Z6858,(R u26 (R Z1330 u10 10) 26),(R u26 (R Z1330 u10 10) 26)⟩,⟨(R u107 Z2276 107),(R Z7697 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3564⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z5386,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u26 Z1520 26),(R Z7151 u64 64),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2603 113),(R Z7850 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3860⟩,⟨⟨Z997,(R (R Z5671 u63 63) u127 127),Z997,Z997⟩,⟨Z1849,(R (R Z7373 u16 16) u80 80),Z1849,Z1849⟩,Z2840,Z4556⟩,⟨⟨Z1134,(R (R Z5822 u63 63) u127 127),Z1134,Z1134⟩,⟨Z2080,Z7507,Z2080,Z2080⟩,Z3095,Z4890⟩⟩,⟨⟨⟨Z176,(R (R Z5262 u79 79) u93 93),Z176,Z176⟩,⟨Z1399,(R (R (R Z6926 u16 16) u70 70) u80 80),Z1399,Z1399⟩,⟨(R Z2456 u64 64),(R Z7738 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3652⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R (R Z5430 u63 63) u87 87) u127 127),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R (R (R Z1621 u79 79) u93 93) u127 127),(R (R (R Z7311 u16 16) u80 80) u94 94),(R (R (R Z1621 u79 79) u93 93) u127 127),(R (R (R Z1621 u79 79) u93 93) u127 127)⟩,Z2663,(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z1019,(R Z5714 u93 93),Z1019,Z1019⟩,⟨Z1885,(R (R (R Z7396 u16 16) u64 64) u80 80),Z1885,Z1885⟩,Z2878,Z4674⟩,⟨⟨Z1172,(R (R Z5867 u63 63) u127 127),Z1172,Z1172⟩,⟨Z2096,Z7574,Z2096,Z2096⟩,(R u126 Z3302 126),Z4942⟩⟩,⟨⟨⟨(R Z271 u14 14),(R Z5299 u79 79),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1423,(R Z6966 u70 70),Z1423,Z1423⟩,⟨(R u113 Z2509 113),(R Z7769 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5532 u87 87) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1658,(R (R Z7335 u16 16) u80 80),Z1658,Z1658⟩,(R u113 Z2708 113),(R Z4224 u79 79)⟩,⟨⟨Z1040,(R (R (R Z5746 u63 63) u93 93) u127 127),Z1040,Z1040⟩,⟨Z2008,Z7429,Z2008,Z2008⟩,Z2946,Z4747⟩,⟨⟨Z1221,(R (R Z6773 u16 16) u80 80),Z1221,Z1221⟩,⟨(R u43 Z2214 43),(R Z7611 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3359,Z4999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5011 u63 63) u93 93) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1240,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1240,Z1240⟩,⟨(R u43 Z2224 43),Z7641,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3399⟩,⟨⟨Z309,(R (R (R Z5309 u63 63) u79 79) u127 127),Z309,Z309⟩,⟨(R u26 Z1428 26),(R (R Z6981 u64 64) u70 70),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u113 Z2515 113),(R Z7774 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩,⟨⟨Z883,(R (R (R (R Z5541 u63 63) u87 87) u93 93) u127 127),Z883,Z883⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R Z7340 u16 16) u80 80),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,Z2746,Z4274⟩,⟨⟨(R (R Z1091 u69 69) u87 87),Z5755,(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,⟨(R (R Z2043 u101 101) u111 111),Z7436,(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,(R u126 Z2984 126),(R Z4775 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5043,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1305 u73 73) u90 90) u93 93),Z6819,(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93)⟩,⟨(R u43 Z2249 43),Z7665,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3500⟩,⟨⟨Z365,(R Z5370 u93 93),Z365,Z365⟩,⟨(R Z1460 u90 90),(R (R Z7060 u16 16) u80 80),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u113 Z2553 113),Z7810,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3817⟩,⟨⟨Z971,(R (R (R Z5580 u63 63) u87 87) u127 127),Z971,Z971⟩,⟨Z1782,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1782,Z1782⟩,Z2787,(R Z4516 u93 93)⟩,⟨⟨Z1109,(R (R Z5782 u63 63) u127 127),Z1109,Z1109⟩,⟨Z2063,Z7464,Z2063,Z2063⟩,(R Z3075 u64 64),(R (R Z4867 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5221 u63 63) u79 79) u127 127),Z139,Z139⟩,⟨Z1383,Z6875,Z1383,Z1383⟩,⟨(R u45 Z2299 45),Z7708,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3589⟩,⟨⟨(R u78 (R u74 Z503 74) 78),(R (R Z5402 u63 63) u127 127),(R u78 (R u74 Z503 74) 78),(R u78 (R u74 Z503 74) 78)⟩,⟨Z1573,(R (R Z7296 u16 16) u80 80),Z1573,Z1573⟩,Z2626,Z3866⟩,⟨⟨Z1002,(R (R Z5697 u63 63) u127 127),Z1002,Z1002⟩,⟨Z1859,(R (R (R Z7382 u16 16) u64 64) u80 80),Z1859,Z1859⟩,Z2856,(R (R Z4588 u63 63) u127 127)⟩,⟨⟨Z1149,(R (R Z5834 u63 63) u127 127),Z1149,Z1149⟩,⟨Z2085,(R Z7531 u94 94),Z2085,Z2085⟩,Z3100,(R (R Z4900 u63 63) u127 127)⟩⟩,⟨⟨⟨Z184,(R Z5272 u79 79),Z184,Z184⟩,⟨Z1411,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z1411,Z1411⟩,⟨Z2478,Z7743,Z2478,Z2478⟩,Z3680⟩,⟨⟨(R u74 Z594 74),Z5477,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1626,(R (R Z7320 u16 16) u80 80),Z1626,Z1626⟩,Z2671,Z4088⟩,⟨⟨Z1026,(R (R (R Z5724 u63 63) u93 93) u127 127),Z1026,Z1026⟩,⟨(R u45 Z1892 45),Z7406,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2883,Z4696⟩,⟨⟨Z1206,(R (R Z6730 u64 64) u70 70),Z1206,Z1206⟩,⟨Z2155,(R Z7587 u64 64),Z2155,Z2155⟩,Z3307,(R (R Z4951 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5024,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1244,(R Z6784 u94 94),Z1244,Z1244⟩,⟨(R u107 Z2230 107),Z7647,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3436⟩,⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z5339 u63 63) u87 87) u127 127),(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,⟨Z1432,(R (R Z7003 u70 70) u94 94),Z1432,Z1432⟩,⟨(R u113 Z2520 113),(R Z7779 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3762⟩,⟨⟨Z922,(R Z5546 u87 87),Z922,Z922⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2758 u62 62),Z4352⟩,⟨⟨Z1097,Z5763,Z1097,Z1097⟩,⟨Z2050,Z7445,Z2050,Z2050⟩,(R u43 Z3002 43),(R (R (R Z4783 u63 63) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5050 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1312 26),(R Z6847 u64 64),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2269 107),(R Z7684 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3519⟩,⟨⟨(R Z378 u16 16),Z5377,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1465 u90 90),(R (R (R Z7067 u16 16) u64 64) u80 80),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u113 Z2557 113),(R Z7822 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3827⟩,⟨⟨Z989,(R Z5657 u93 93),Z989,Z989⟩,⟨(R u107 Z1819 107),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2813 u63 63),(R Z4536 u93 93)⟩,⟨⟨Z1113,Z5792,Z1113,Z1113⟩,⟨Z2067,Z7479,Z2067,Z2067⟩,Z3079,(R (R Z4875 u63 63) u127 127)⟩⟩,⟨⟨⟨Z160,(R (R (R (R Z5234 u63 63) u79 79) u87 87) u127 127),Z160,Z160⟩,⟨Z1391,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1391,Z1391⟩,⟨(R u45 Z2330 45),(R Z7729 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3617⟩,⟨⟨(R u43 Z522 43),(R (R Z5407 u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1578,(R (R Z7301 u16 16) u80 80),Z1578,Z1578⟩,Z2645,Z3976⟩,⟨⟨Z1006,(R (R Z5706 u63 63) u127 127),Z1006,Z1006⟩,⟨Z1867,(R (R Z7386 u16 16) u80 80),Z1867,Z1867⟩,Z2869,Z4628⟩,⟨⟨Z1157,(R (R Z5851 u63 63) u127 127),Z1157,Z1157⟩,⟨Z2089,Z7541,Z2089,Z2089⟩,Z3104,(R Z4928 u79 79)⟩⟩,⟨⟨⟨Z188,(R (R (R Z5284 u63 63) u79 79) u127 127),Z188,Z188⟩,⟨(R u26 Z1415 26),(R Z6941 u70 70),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),Z7756,(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩,Z3688⟩,⟨⟨(R Z616 u80 80),Z5495,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1646 u16 16),(R (R Z7326 u16 16) u80 80),(R Z1646 u16 16),(R Z1646 u16 16)⟩,Z2675,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z1030,(R Z5732 u93 93),Z1030,Z1030⟩,⟨Z1969,(R Z7414 u94 94),Z1969,Z1969⟩,Z2888,Z4712⟩,⟨⟨Z1211,(R (R Z6766 u16 16) u80 80),Z1211,Z1211⟩,⟨(R Z2179 u10 10),(R Z7600 u94 94),(R Z2179 u10 10),(R Z2179 u10 10)⟩,Z3318,(R Z4972 u87 87)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5029,Z35,Z35⟩,⟨(R Z1248 u87 87),(R Z6792 u64 64),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z7653 u94 94),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3463⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),Z5358,(R (R (R Z352 u69 69) u79 79) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨Z1446,(R (R (R Z7008 u64 64) u70 70) u94 94),Z1446,Z1446⟩,⟨(R u49 Z2526 49),(R Z7787 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3769⟩,⟨⟨(R Z933 u90 90),(R (R (R Z5558 u63 63) u87 87) u127 127),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1756,(R (R (R Z7352 u16 16) u64 64) u80 80),Z1756,Z1756⟩,(R u126 Z2769 126),(R Z4404 u87 87)⟩,⟨⟨Z1101,Z5770,Z1101,Z1101⟩,⟨Z2054,(R Z7452 u64 64),Z2054,Z2054⟩,(R u107 Z3033 107),Z4796⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5198 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1320 26),(R Z6851 u94 94),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2273 107),Z7689,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3545⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z5382,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1471,(R Z7138 u94 94),Z1471,Z1471⟩,⟨(R u49 Z2579 49),(R Z7842 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3854⟩,⟨⟨Z993,Z5667,Z993,Z993⟩,⟨Z1840,(R (R Z7370 u16 16) u80 80),Z1840,Z1840⟩,(R (R Z2837 u87 87) u127 127),(R (R (R Z4550 u63 63) u93 93) u127 127)⟩,⟨⟨Z1122,(R (R Z5810 u63 63) u127 127),Z1122,Z1122⟩,⟨Z2077,(R Z7485 u64 64),Z2077,Z2077⟩,Z3089,(R (R Z4882 u63 63) u127 127)⟩⟩,⟨⟨⟨Z173,(R (R (R Z5257 u63 63) u79 79) u127 127),Z173,Z173⟩,⟨Z1395,(R (R (R Z6922 u16 16) u70 70) u80 80),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7735 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3633⟩,⟨⟨(R u107 Z558 107),(R (R Z5414 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1586,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1586,Z1586⟩,Z2651,Z4020⟩,⟨⟨Z1014,(R Z5711 u93 93),Z1014,Z1014⟩,⟨Z1876,(R (R (R Z7391 u16 16) u64 64) u80 80),Z1876,Z1876⟩,Z2875,Z4656⟩,⟨⟨Z1163,(R (R Z5861 u63 63) u127 127),Z1163,Z1163⟩,⟨Z2093,(R Z7569 u94 94),Z2093,Z2093⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (R (R Z4936 u63 63) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5291 u63 63) u79 79) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1420,(R Z6959 u70 70),Z1420,Z1420⟩,⟨(R u113 Z2506 113),(R Z7762 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3713⟩,⟨⟨(R Z749 u16 16),(R (R Z5507 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7332 u16 16) u80 80),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2680,(R Z4206 u79 79)⟩,⟨⟨Z1036,(R (R (R Z5742 u63 63) u93 93) u127 127),Z1036,Z1036⟩,⟨(R (R (R Z1993 u70 70) u101 101) u110 110),Z7424,(R (R (R Z1993 u70 70) u101 101) u110 110),(R (R (R Z1993 u70 70) u101 101) u110 110)⟩,(R u113 Z2928 113),(R (R Z4728 u63 63) u127 127)⟩,⟨⟨Z1218,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1218,Z1218⟩,⟨(R u43 Z2211 43),(R (R Z7604 u64 64) u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3339,(R (R (R Z4978 u63 63) u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5037,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1252 u87 87),Z6798,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2245 43),(R Z7658 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3488⟩,⟨⟨Z357,(R Z5364 u93 93),Z357,Z357⟩,⟨Z1456,(R (R Z7033 u64 64) u70 70),Z1456,Z1456⟩,⟨(R u49 Z2530 49),(R (R Z7793 u64 64) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3810⟩,⟨⟨Z958,(R (R (R Z5571 u63 63) u87 87) u127 127),Z958,Z958⟩,⟨Z1778,(R (R Z7357 u16 16) u80 80),Z1778,Z1778⟩,Z2776,Z4496⟩,⟨⟨Z1105,Z5775,Z1105,Z1105⟩,⟨Z2058,(R Z7459 u94 94),Z2058,Z2058⟩,Z3052,(R Z4823 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5203 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 (R Z1331 u10 10) 26),(R Z6862 u64 64),(R u26 (R Z1331 u10 10) 26),(R u26 (R Z1331 u10 10) 26)⟩,⟨(R u107 Z2277 107),(R Z7701 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3572⟩,⟨⟨(R Z404 u80 80),(R (R Z5389 u63 63) u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1521,(R Z7166 u64 64),Z1521,Z1521⟩,(R u113 Z2604 113),Z3861⟩,⟨⟨Z998,(R (R Z5679 u63 63) u127 127),Z998,Z998⟩,⟨Z1850,(R (R Z7374 u16 16) u80 80),Z1850,Z1850⟩,Z2841,Z4566⟩,⟨⟨(R (R Z1142 u70 70) u94 94),Z5824,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2081,Z7514,Z2081,Z2081⟩,Z3096,(R (R Z4893 u63 63) u127 127)⟩⟩,⟨⟨⟨Z177,(R (R Z5263 u79 79) u93 93),Z177,Z177⟩,⟨Z1407,(R (R (R Z6927 u16 16) u70 70) u80 80),Z1407,Z1407⟩,⟨(R Z2457 u16 16),(R Z7739 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3653⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z5453 u63 63) u127 127),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),(R (R Z7312 u16 16) u80 80),(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127)⟩,Z2664,(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z1021,(R (R (R Z5716 u63 63) u93 93) u127 127),Z1021,Z1021⟩,⟨Z1886,Z7399,Z1886,Z1886⟩,Z2879,Z4676⟩,⟨⟨Z1201,(R (R Z5870 u63 63) u127 127),Z1201,Z1201⟩,⟨Z2098,Z7576,Z2098,Z2098⟩,(R u126 Z3303 126),Z4943⟩⟩,⟨⟨⟨(R Z272 u14 14),(R (R (R Z5302 u63 63) u79 79) u127 127),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1424 26),(R Z6967 u70 70),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u113 Z2511 113),(R Z7770 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3721⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5533 u87 87) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1660,(R (R Z7336 u16 16) u80 80),Z1660,Z1660⟩,(R u113 Z2714 113),(R Z4236 u79 79)⟩,⟨⟨Z1041,(R Z5747 u93 93),Z1041,Z1041⟩,⟨Z2018,Z7430,Z2018,Z2018⟩,(R u26 Z2962 26),Z4748⟩,⟨⟨Z1223,(R (R Z6774 u16 16) u80 80),Z1223,Z1223⟩,⟨(R u43 Z2216 43),(R Z7617 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3373,(R (R Z5001 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5016,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1241,Z6779,Z1241,Z1241⟩,⟨(R u43 Z2225 43),(R Z7642 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3432⟩,⟨⟨Z310,(R (R (R Z5311 u63 63) u79 79) u127 127),Z310,Z310⟩,⟨(R u26 Z1429 26),(R Z6993 u70 70),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u113 Z2516 113),(R (R Z7775 u64 64) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3759⟩,⟨⟨(R u26 Z894 26),(R Z5543 u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R Z7341 u16 16) u80 80),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,Z2750,Z4296⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),Z5757,(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,⟨(R (R Z2044 u101 101) u111 111),Z7442,(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,(R u126 Z2989 126),(R Z4776 u79 79)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z5046 u63 63) u127 127),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u26 Z1308 26),(R Z6820 u94 94),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2250 43),Z7673,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3501⟩,⟨⟨Z366,(R (R (R Z5372 u63 63) u93 93) u127 127),Z366,Z366⟩,⟨(R Z1461 u90 90),(R (R Z7062 u16 16) u80 80),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u113 Z2554 113),Z7813,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3818⟩,⟨⟨(R Z983 u87 87),(R (R (R Z5583 u63 63) u87 87) u127 127),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u43 Z1789 43),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2797,(R Z4520 u93 93)⟩,⟨⟨Z1110,Z5783,Z1110,Z1110⟩,⟨Z2064,Z7466,Z2064,Z2064⟩,Z3076,Z4871⟩⟩,⟨⟨⟨Z141,(R (R Z5225 u79 79) u87 87),Z141,Z141⟩,⟨Z1388,(R Z6877 u64 64),Z1388,Z1388⟩,⟨(R u45 Z2300 45),Z7710,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3613⟩,⟨⟨(R (R u74 (R Z509 u73 73) 74) u90 90),Z5403,(R (R u74 (R Z509 u73 73) 74) u90 90),(R (R u74 (R Z509 u73 73) 74) u90 90)⟩,⟨Z1574,(R (R Z7297 u16 16) u80 80),Z1574,Z1574⟩,Z2628,Z3868⟩,⟨⟨Z1003,Z5699,Z1003,Z1003⟩,⟨Z1862,(R (R Z7383 u16 16) u80 80),Z1862,Z1862⟩,(R Z2864 u64 64),Z4600⟩,⟨⟨Z1150,(R (R Z5836 u63 63) u127 127),Z1150,Z1150⟩,⟨Z2086,(R Z7532 u94 94),Z2086,Z2086⟩,Z3101,(R (R Z4902 u63 63) u127 127)⟩⟩,⟨⟨⟨Z185,(R (R (R Z5276 u63 63) u79 79) u127 127),Z185,Z185⟩,⟨Z1412,(R Z6933 u70 70),Z1412,Z1412⟩,⟨(R (R Z2482 u110 110) u111 111),Z7744,(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,Z3683⟩,⟨⟨(R u74 Z605 74),(R (R Z5480 u63 63) u127 127),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1627,(R (R Z7321 u16 16) u80 80),Z1627,Z1627⟩,Z2672,Z4108⟩,⟨⟨Z1027,(R Z5727 u93 93),Z1027,Z1027⟩,⟨Z1943,Z7408,Z1943,Z1943⟩,Z2884,Z4700⟩,⟨⟨Z1208,(R (R Z6732 u16 16) u80 80),Z1208,Z1208⟩,⟨Z2176,(R Z7588 u94 94),Z2176,Z2176⟩,Z3309,Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5025,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1245,Z6785,Z1245,Z1245⟩,⟨(R u107 Z2238 107),Z7648,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3437⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R Z5352 u93 93),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,⟨Z1433,(R (R Z7004 u70 70) u94 94),Z1433,Z1433⟩,⟨(R u113 Z2521 113),(R (R Z7781 u64 64) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3763⟩,⟨⟨(R Z930 u90 90),(R Z5548 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1731,(R (R Z7347 u16 16) u80 80),Z1731,Z1731⟩,(R Z2759 u62 62),Z4360⟩,⟨⟨Z1098,Z5764,Z1098,Z1098⟩,⟨Z2051,Z7448,Z2051,Z2051⟩,(R u43 Z3007 43),Z4790⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5053 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1314 26),(R Z6848 u94 94),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2270 107),Z7685,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3521⟩,⟨⟨Z386,Z5378,Z386,Z386⟩,⟨Z1467,(R Z7081 u64 64),Z1467,Z1467⟩,⟨(R u113 Z2558 113),(R Z7826 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3829⟩,⟨⟨Z990,(R (R (R Z5662 u63 63) u93 93) u127 127),Z990,Z990⟩,⟨(R u107 Z1828 107),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2834 u127 127),(R Z4540 u93 93)⟩,⟨⟨Z1114,(R (R Z5795 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2068,Z7480,Z2068,Z2068⟩,Z3083,Z4878⟩⟩,⟨⟨⟨Z161,(R (R Z5247 u79 79) u93 93),Z161,Z161⟩,⟨Z1392,(R (R (R Z6918 u16 16) u70 70) u80 80),Z1392,Z1392⟩,⟨(R u45 Z2331 45),(R Z7732 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3618⟩,⟨⟨(R u43 Z531 43),Z5408,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1580,(R (R Z7302 u16 16) u80 80),Z1580,Z1580⟩,Z2646,(R Z3984 u79 79)⟩,⟨⟨Z1007,(R Z5708 u93 93),Z1007,Z1007⟩,⟨Z1869,(R (R (R Z7387 u16 16) u64 64) u80 80),Z1869,Z1869⟩,Z2871,Z4630⟩,⟨⟨Z1158,Z5853,Z1158,Z1158⟩,⟨Z2090,Z7558,Z2090,Z2090⟩,(R u126 Z3195 126),(R Z4930 u79 79)⟩⟩,⟨⟨⟨Z191,(R Z5287 u79 79),Z191,Z191⟩,⟨(R u26 Z1416 26),(R Z6942 u70 70),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R (R Z2486 u80 80) u111 111),Z7757,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3707⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5498 u63 63) u127 127),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1647 u64 64),(R (R Z7327 u16 16) u80 80),(R Z1647 u64 64),(R Z1647 u64 64)⟩,Z2676,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z1031,(R (R (R Z5737 u63 63) u93 93) u127 127),Z1031,Z1031⟩,⟨Z1981,Z7418,Z1981,Z1981⟩,Z2892,(R (R Z4718 u63 63) u127 127)⟩,⟨⟨Z1212,(R (R Z6767 u16 16) u80 80),Z1212,Z1212⟩,⟨(R u74 Z2197 74),(R Z7601 u94 94),(R u74 Z2197 74),(R u74 Z2197 74)⟩,Z3322,(R Z4973 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5031,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1249 u87 87),Z6794,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2242,(R Z7654 u94 94),Z2242,Z2242⟩,Z3464⟩,⟨⟨Z353,Z5360,Z353,Z353⟩,⟨Z1447,(R (R Z7015 u64 64) u70 70),Z1447,Z1447⟩,⟨(R u49 Z2527 49),(R Z7788 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3794⟩,⟨⟨(R Z934 u90 90),(R Z5559 u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1768,(R (R (R Z7353 u16 16) u80 80) u94 94),Z1768,Z1768⟩,(R u126 Z2771 126),(R (R (R Z4420 u63 63) u87 87) u127 127)⟩,⟨⟨Z1102,Z5771,Z1102,Z1102⟩,⟨Z2055,(R Z7453 u94 94),Z2055,Z2055⟩,(R u107 Z3035 107),(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5199 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1322 26),(R Z6853 u94 94),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2274 107),Z7695,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3546⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z5384,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1477,(R Z7140 u94 94),Z1477,Z1477⟩,⟨(R u49 Z2588 49),(R Z7845 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3858⟩,⟨⟨Z995,Z5668,Z995,Z995⟩,⟨Z1841,(R (R Z7371 u16 16) u80 80),Z1841,Z1841⟩,(R (R Z2838 u87 87) u127 127),(R (R (R Z4552 u63 63) u93 93) u127 127)⟩,⟨⟨Z1125,(R (R Z5813 u63 63) u127 127),Z1125,Z1125⟩,⟨Z2078,(R Z7488 u64 64),Z2078,Z2078⟩,Z3090,Z4884⟩⟩,⟨⟨⟨Z174,(R (R Z5258 u79 79) u93 93),Z174,Z174⟩,⟨Z1397,(R (R (R (R Z6923 u16 16) u70 70) u80 80) u94 94),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7736 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3635⟩,⟨⟨Z565,(R (R Z5416 u63 63) u127 127),Z565,Z565⟩,⟨Z1589,(R (R Z7308 u16 16) u80 80),Z1589,Z1589⟩,Z2659,Z4032⟩,⟨⟨Z1016,(R Z5712 u93 93),Z1016,Z1016⟩,⟨Z1880,(R (R Z7392 u16 16) u80 80),Z1880,Z1880⟩,Z2876,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨Z1166,Z5863,Z1166,Z1166⟩,⟨Z2094,Z7570,Z2094,Z2094⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z4940⟩⟩,⟨⟨⟨Z263,(R (R (R Z5297 u63 63) u79 79) u127 127),Z263,Z263⟩,⟨Z1421,(R Z6961 u70 70),Z1421,Z1421⟩,⟨(R u113 Z2507 113),Z7764,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3715⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5522 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z7333 u16 16) u80 80),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u49 Z2682 49),(R Z4208 u79 79)⟩,⟨⟨Z1038,(R Z5743 u93 93),Z1038,Z1038⟩,⟨(R (R (R Z1994 u70 70) u101 101) u110 110),(R Z7425 u94 94),(R (R (R Z1994 u70 70) u101 101) u110 110),(R (R (R Z1994 u70 70) u101 101) u110 110)⟩,(R u113 Z2934 113),Z4743⟩,⟨⟨Z1219,(R (R Z6771 u16 16) u80 80),Z1219,Z1219⟩,⟨(R u43 Z2212 43),Z7608,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3351,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5039,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1255 26),Z6801,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2246 43),(R (R Z7659 u64 64) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3491⟩,⟨⟨Z359,(R Z5367 u93 93),Z359,Z359⟩,⟨Z1457,(R (R Z7056 u16 16) u80 80),Z1457,Z1457⟩,⟨(R u113 Z2549 113),(R (R Z7795 u64 64) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3811⟩,⟨⟨Z959,(R Z5573 u87 87),Z959,Z959⟩,⟨Z1779,(R (R Z7358 u16 16) u80 80),Z1779,Z1779⟩,(R u126 Z2778 126),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z1106,(R (R Z5778 u63 63) u127 127),Z1106,Z1106⟩,⟨Z2060,(R (R Z7460 u64 64) u94 94),Z2060,Z2060⟩,Z3067,(R (R (R Z4825 u63 63) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5204 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1360,Z6864,Z1360,Z1360⟩,⟨(R u107 Z2278 107),(R Z7703 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3574⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z5392,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u26 Z1524 26),(R (R Z7293 u16 16) u80 80),(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u113 Z2605 113),Z3862⟩,⟨⟨Z999,Z5682,Z999,Z999⟩,⟨Z1853,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1853,Z1853⟩,Z2844,Z4568⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R (R Z5827 u63 63) u127 127),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2082,(R Z7522 u94 94),Z2082,Z2082⟩,Z3097,Z4895⟩⟩,⟨⟨⟨Z178,(R (R Z5265 u79 79) u93 93),Z178,Z178⟩,⟨Z1408,(R (R (R Z6928 u16 16) u70 70) u80 80),Z1408,Z1408⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7740 u64 64) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3654⟩,⟨⟨(R Z589 u10 10),(R Z5459 u93 93),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R Z7314 u16 16) u80 80),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,Z2665,Z4064⟩,⟨⟨Z1022,(R Z5717 u93 93),Z1022,Z1022⟩,⟨Z1887,Z7401,Z1887,Z1887⟩,Z2880,Z4680⟩,⟨⟨Z1202,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1202,Z1202⟩,⟨Z2099,(R Z7577 u64 64),Z2099,Z2099⟩,(R u126 Z3304 126),Z4947⟩⟩,⟨⟨⟨(R Z273 u14 14),(R Z5303 u79 79),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u26 Z1425 26),(R (R Z6970 u64 64) u70 70),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u113 Z2512 113),(R Z7771 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3724⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5536 u87 87) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1669,(R (R Z7337 u16 16) u80 80),Z1669,Z1669⟩,(R u113 Z2720 113),(R Z4244 u79 79)⟩,⟨⟨Z1044,(R (R (R Z5749 u63 63) u93 93) u127 127),Z1044,Z1044⟩,⟨Z2020,(R Z7433 u64 64),Z2020,Z2020⟩,(R u126 Z2973 126),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z1224,(R (R Z6775 u16 16) u80 80),Z1224,Z1224⟩,⟨(R u43 Z2219 43),Z7630,(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z3378,(R Z5007 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5018,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1242,Z6781,Z1242,Z1242⟩,⟨(R u107 Z2228 107),(R Z7643 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3433⟩,⟨⟨Z320,(R (R Z5326 u63 63) u127 127),Z320,Z320⟩,⟨Z1430,(R (R Z7001 u70 70) u94 94),Z1430,Z1430⟩,⟨(R u113 Z2517 113),(R Z7776 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3760⟩,⟨⟨Z906,(R Z5544 u87 87),Z906,Z906⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2756 u62 62),(R (R Z4312 u63 63) u127 127)⟩,⟨⟨Z1095,(R (R Z5760 u63 63) u127 127),Z1095,Z1095⟩,⟨(R (R Z2048 u101 101) u111 111),(R Z7443 u64 64),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,(R Z2996 u90 90),(R Z4779 u79 79)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5047,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u26 Z1309 26),Z6824,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2251 43),(R Z7681 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3506⟩,⟨⟨Z369,Z5373,Z369,Z369⟩,⟨(R Z1462 u90 90),(R (R Z7063 u16 16) u80 80),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u113 Z2555 113),Z7815,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3820⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5585 u63 63) u87 87) u127 127),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1815 107),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2808 u63 63),(R Z4524 u93 93)⟩,⟨⟨Z1111,(R (R Z5785 u63 63) u127 127),Z1111,Z1111⟩,⟨Z2065,(R Z7467 u64 64),Z2065,Z2065⟩,(R Z3077 u64 64),Z4872⟩⟩,⟨⟨⟨Z158,(R (R Z5229 u79 79) u87 87),Z158,Z158⟩,⟨Z1389,(R (R (R Z6885 u16 16) u70 70) u80 80),Z1389,Z1389⟩,⟨(R u45 Z2309 45),(R Z7711 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3614⟩,⟨⟨Z512,Z5404,Z512,Z512⟩,⟨Z1575,(R (R (R Z7298 u16 16) u80 80) u94 94),Z1575,Z1575⟩,Z2636,Z3875⟩,⟨⟨Z1004,(R (R Z5701 u63 63) u127 127),Z1004,Z1004⟩,⟨Z1863,(R (R Z7384 u16 16) u80 80),Z1863,Z1863⟩,(R Z2865 u64 64),Z4604⟩,⟨⟨Z1152,(R (R Z5842 u63 63) u127 127),Z1152,Z1152⟩,⟨Z2087,(R Z7534 u94 94),Z2087,Z2087⟩,Z3102,(R Z4921 u79 79)⟩⟩,⟨⟨⟨Z186,(R Z5281 u79 79),Z186,Z186⟩,⟨Z1413,(R Z6934 u70 70),Z1413,Z1413⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),Z7746,(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,Z3684⟩,⟨⟨(R u74 Z606 74),(R (R Z5487 u63 63) u127 127),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1630,(R (R (R Z7323 u16 16) u80 80) u94 94),Z1630,Z1630⟩,Z2673,Z4112⟩,⟨⟨Z1028,(R Z5728 u93 93),Z1028,Z1028⟩,⟨Z1950,(R Z7410 u64 64),Z1950,Z1950⟩,Z2885,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z1209,(R (R Z6764 u16 16) u80 80),Z1209,Z1209⟩,⟨(R Z2177 u10 10),Z7589,(R Z2177 u10 10),(R Z2177 u10 10)⟩,Z3310,(R (R Z4965 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5026,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1246,Z6788,Z1246,Z1246⟩,⟨(R u107 Z2239 107),Z7650,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3439⟩,⟨⟨(R (R Z349 u69 69) u87 87),Z5353,(R (R Z349 u69 69) u87 87),(R (R Z349 u69 69) u87 87)⟩,⟨Z1444,(R (R Z7005 u70 70) u94 94),Z1444,Z1444⟩,⟨(R u49 Z2523 49),(R Z7782 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3764⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5550 u63 63) u87 87) u127 127),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1742,(R (R Z7348 u16 16) u80 80),Z1742,Z1742⟩,(R Z2760 u62 62),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z1099,(R (R Z5767 u63 63) u127 127),Z1099,Z1099⟩,⟨Z2052,Z7449,Z2052,Z2052⟩,(R u43 Z3009 43),Z4791⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5055 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1316 26),(R Z6849 u94 94),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2271 107),(R Z7686 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3528⟩,⟨⟨Z389,Z5379,Z389,Z389⟩,⟨Z1468,(R Z7086 u94 94),Z1468,Z1468⟩,⟨Z2575,Z7833,Z2575,Z2575⟩,Z3830⟩,⟨⟨Z991,Z5665,Z991,Z991⟩,⟨(R u107 Z1830 107),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R (R Z2835 u87 87) u127 127),(R Z4542 u93 93)⟩,⟨⟨Z1115,(R (R Z5801 u63 63) u127 127),Z1115,Z1115⟩,⟨Z2069,(R Z7482 u64 64),Z2069,Z2069⟩,Z3085,Z4879⟩⟩,⟨⟨⟨Z164,(R Z5248 u79 79),Z164,Z164⟩,⟨Z1393,(R (R (R Z6919 u16 16) u70 70) u80 80),Z1393,Z1393⟩,⟨(R u45 Z2334 45),(R Z7733 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3619⟩,⟨⟨(R u107 Z547 107),Z5409,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1583,(R (R Z7303 u16 16) u80 80),Z1583,Z1583⟩,Z2647,(R Z3996 u87 87)⟩,⟨⟨Z1008,(R Z5709 u93 93),Z1008,Z1008⟩,⟨Z1874,(R (R Z7388 u16 16) u80 80),Z1874,Z1874⟩,Z2872,Z4640⟩,⟨⟨Z1160,(R (R Z5856 u63 63) u127 127),Z1160,Z1160⟩,⟨Z2091,(R Z7560 u64 64),Z2091,Z2091⟩,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R Z4932 u79 79)⟩⟩,⟨⟨⟨Z192,(R Z5288 u79 79),Z192,Z192⟩,⟨(R u26 Z1417 26),(R (R Z6945 u64 64) u70 70),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u49 Z2491 49),(R Z7758 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3708⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5502 u63 63) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z7328 u16 16) u80 80),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2678,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z1033,(R Z5739 u93 93),Z1033,Z1033⟩,⟨(R (R Z1990 u101 101) u110 110),Z7419,(R (R Z1990 u101 101) u110 110),(R (R Z1990 u101 101) u110 110)⟩,Z2893,(R (R Z4720 u63 63) u127 127)⟩,⟨⟨Z1214,(R (R Z6768 u16 16) u80 80),Z1214,Z1214⟩,⟨(R u74 Z2201 74),(R Z7602 u94 94),(R u74 Z2201 74),(R u74 Z2201 74)⟩,Z3328,(R Z4974 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5032,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1250 u87 87),Z6796,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2243 43),(R Z7655 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3465⟩,⟨⟨Z354,(R (R Z5362 u63 63) u127 127),Z354,Z354⟩,⟨Z1448,(R Z7027 u70 70),Z1448,Z1448⟩,⟨(R u49 Z2528 49),(R (R Z7790 u64 64) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3799⟩,⟨⟨Z941,(R Z5561 u87 87),Z941,Z941⟩,⟨Z1771,(R (R Z7354 u16 16) u80 80),Z1771,Z1771⟩,(R u126 Z2774 126),Z4476⟩,⟨⟨Z1103,(R (R Z5773 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2056,(R Z7456 u94 94),Z2056,Z2056⟩,(R u107 Z3041 107),(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5200 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1325 26),(R (R Z6855 u64 64) u94 94),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2275 107),(R Z7696 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3547⟩,⟨⟨(R Z402 u70 70),Z5385,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R Z1489 u13 13),(R Z7142 u94 94),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u113 Z2602 113),(R Z7847 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3859⟩,⟨⟨Z996,Z5669,Z996,Z996⟩,⟨Z1847,(R (R Z7372 u16 16) u80 80),Z1847,Z1847⟩,(R (R Z2839 u87 87) u127 127),Z4554⟩,⟨⟨Z1128,(R (R Z5815 u63 63) u127 127),Z1128,Z1128⟩,⟨Z2079,(R Z7503 u94 94),Z2079,Z2079⟩,Z3091,(R (R Z4888 u63 63) u127 127)⟩⟩,⟨⟨⟨Z175,(R (R Z5260 u79 79) u93 93),Z175,Z175⟩,⟨Z1398,(R (R (R Z6924 u16 16) u70 70) u80 80),Z1398,Z1398⟩,⟨Z2435,(R Z7737 u94 94),Z2435,Z2435⟩,Z3641⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R Z5426 u87 87),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R Z7310 u16 16) u80 80),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,Z2662,Z4040⟩,⟨⟨Z1017,(R Z5713 u93 93),Z1017,Z1017⟩,⟨Z1884,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1884,Z1884⟩,Z2877,(R (R Z4672 u63 63) u127 127)⟩,⟨⟨Z1167,(R (R Z5865 u63 63) u127 127),Z1167,Z1167⟩,⟨Z2095,Z7573,Z2095,Z2095⟩,(R u126 Z3301 126),(R Z4941 u93 93)⟩⟩,⟨⟨⟨Z270,(R Z5298 u79 79),Z270,Z270⟩,⟨Z1422,(R (R Z6962 u70 70) u94 94),Z1422,Z1422⟩,⟨(R u113 Z2508 113),(R Z7768 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5531 u63 63) u87 87) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1656,(R (R (R Z7334 u16 16) u80 80) u94 94),Z1656,Z1656⟩,(R u49 Z2694 49),(R (R Z4212 u79 79) u93 93)⟩,⟨⟨Z1039,(R Z5744 u93 93),Z1039,Z1039⟩,⟨(R (R Z1995 u70 70) u110 110),Z7426,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,(R (R Z2942 u105 105) u125 125),Z4746⟩,⟨⟨Z1220,(R (R Z6772 u16 16) u80 80),Z1220,Z1220⟩,⟨(R u43 Z2213 43),Z7610,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3357,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5041 u63 63) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R (R Z1301 u73 73) u90 90) u93 93),Z6803,(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R (R Z1301 u73 73) u90 90) u93 93)⟩,⟨(R u43 Z2247 43),Z7661,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3496⟩,⟨⟨Z360,(R Z5368 u93 93),Z360,Z360⟩,⟨Z1458,(R (R Z7057 u16 16) u80 80),Z1458,Z1458⟩,⟨(R u113 Z2551 113),(R (R Z7796 u64 64) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3813⟩,⟨⟨Z960,(R (R (R Z5576 u63 63) u87 87) u127 127),Z960,Z960⟩,⟨Z1780,(R (R Z7359 u16 16) u80 80),Z1780,Z1780⟩,(R u126 Z2780 126),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z1107,Z5779,Z1107,Z1107⟩,⟨Z2061,Z7462,Z2061,Z2061⟩,(R Z3073 u64 64),(R (R Z4848 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5205 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1362,(R Z6868 u64 64),Z1362,Z1362⟩,⟨Z2294,(R (R Z7704 u64 64) u94 94),Z2294,Z2294⟩,Z3578⟩,⟨⟨(R u78 (R u74 Z496 74) 78),Z5393,(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨(R u26 Z1530 26),(R (R Z7294 u16 16) u80 80),(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u113 Z2616 113),Z3863⟩,⟨⟨Z1000,(R (R Z5686 u63 63) u127 127),Z1000,Z1000⟩,⟨Z1856,(R (R Z7377 u16 16) u80 80),Z1856,Z1856⟩,Z2847,Z4574⟩,⟨⟨(R (R Z1146 u70 70) u94 94),Z5829,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2083,Z7526,Z2083,Z2083⟩,Z3098,(R (R Z4897 u63 63) u127 127)⟩⟩,⟨⟨⟨Z179,(R (R (R (R Z5267 u63 63) u79 79) u93 93) u127 127),Z179,Z179⟩,⟨Z1409,(R (R (R Z6929 u16 16) u70 70) u80 80),Z1409,Z1409⟩,⟨(R (R Z2459 u16 16) u64 64),Z7741,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3656⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5463 u63 63) u93 93) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),(R (R Z7315 u16 16) u80 80),(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127)⟩,Z2669,(R Z4078 u93 93)⟩,⟨⟨Z1024,(R Z5721 u93 93),Z1024,Z1024⟩,⟨Z1888,(R Z7402 u94 94),Z1888,Z1888⟩,Z2881,(R (R Z4690 u63 63) u127 127)⟩,⟨⟨Z1203,(R (R (R Z6715 u16 16) u70 70) u80 80),Z1203,Z1203⟩,⟨Z2101,(R Z7579 u94 94),Z2101,Z2101⟩,(R u126 Z3305 126),Z4948⟩⟩,⟨⟨⟨Z300,(R (R (R Z5306 u63 63) u79 79) u127 127),Z300,Z300⟩,⟨(R u26 Z1426 26),(R (R Z6973 u70 70) u94 94),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u113 Z2513 113),(R Z7772 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5537 u87 87) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z7338 u16 16) u80 80),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,Z2734,(R (R (R Z4250 u63 63) u79 79) u127 127)⟩,⟨⟨Z1065,(R (R (R Z5751 u63 63) u93 93) u127 127),Z1065,Z1065⟩,⟨Z2021,Z7434,Z2021,Z2021⟩,(R u126 Z2978 126),(R Z4768 u79 79)⟩,⟨⟨Z1238,(R (R Z6776 u16 16) u80 80),Z1238,Z1238⟩,⟨(R u43 Z2222 43),(R Z7634 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3392,(R Z5008 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19281 ok19281)
