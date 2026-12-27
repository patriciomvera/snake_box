import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s22564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756694357796782104) (lf 57349) (lf 57349)) (node (lf 417827) (lf 8265060189303468556360) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 882802294725836848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911015)) (node (node (lf 110510650499207) (lf 83572547584016) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044931881915941000) (lf 1099000916571226162) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100948774286038799349235726) (lf 1071946878650138660) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7852679219)) (node (node (lf 44531361898505) (lf 819741997224149020) (lf 44531361898505) (lf 44531361898505)) (node (lf 532529) (lf 1071944681640542220) (lf 532529) (lf 532529)) (lf 974937) (lf 3326211)) (node (node (lf 12282224791) (lf 98967723868206) (lf 12282224791) (lf 12282224791)) (node (lf 31339772715033) (lf 6567779561946705330196) (lf 31339772715033) (lf 31339772715033)) (lf 15101305037) (lf 3260741))) (node (node (node (lf 1597587) (lf 10940039198) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 139651802185806) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 134151156957240) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040960235)) (node (node (lf 7379454317793767399556) (lf 7084387473004291375120) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7315218445) (lf 765699906710355976) (lf 7315218445) (lf 7315218445)) (node (lf 44535523155985) (lf 792726996664057898) (lf 44535523155985) (lf 44535523155985)) (lf 1103514964915290292)) (node (node (lf 97316510998665) (lf 954868679756480540) (lf 97316510998665) (lf 97316510998665)) (node (lf 92487031301390908245950482) (lf 765688906225369100) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1630359) (lf 3424537)) (node (node (lf 972861642219094152) (lf 7527091336166825705524) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12550758555) (lf 8560081965106489327636) (lf 12550758555) (lf 12550758555)) (lf 8302034753247350751392) (lf 3457359))) (node (node (node (lf 10000375941) (lf 12483584058) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 122606285127700) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 747687701855387684) (lf 5302231115) (lf 5302231115)) (lf 1957999)) (node (node (lf 5167521805) (lf 113259361976336) (lf 5167521805) (lf 5167521805)) (node (lf 61027123585067) (lf 1062924286098341896) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858316945) (lf 801737494453698608) (lf 114912858316945) (lf 114912858316945)) (lf 16510779608)) (node (node (lf 7748434236364146507923) (lf 95668115193886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 9002812825677532119052) (lf 64325255864357) (lf 64325255864357)) (lf 1777865) (lf 3309861)) (node (node (lf 1279072873654468620) (lf 109963377180726) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 69823350956063) (lf 8781713109969049321492) (lf 69823350956063) (lf 69823350956063)) (lf 1925315) (lf 3408225))) (node (node (node (lf 13355835527) (lf 13691805772) (lf 13355835527) (lf 13355835527)) (node (lf 57728186064937) (lf 1004417077119418404) (lf 57728186064937) (lf 57728186064937)) (node (lf 112713566560397) (lf 8560081973902582349860) (lf 112713566560397) (lf 112713566560397)) (lf 909421)) (node (node (lf 113809185431691) (lf 7822230218754297856024) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403384971407) (lf 666609714825691148) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728659) (lf 1098976173398360114) (lf 1728659) (lf 1728659)) (lf 115457101795695841518534718)) (node (node (lf 810731505810817156) (lf 113260301500446) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930803) (lf 6125057700878335901710) (lf 34638441930803) (lf 34638441930803)) (lf 1827019) (lf 3178809)) (node (node (lf 106113677910169) (lf 113262180548666) (lf 106113677910169) (lf 106113677910169)) (node (lf 565315) (lf 91270202982438) (lf 565315) (lf 565315)) (lf 16443580645) (lf 3342709)))) (node (node (node (node (lf 1138821) (lf 900827138058944536) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 116561655005256) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 1098975076840013872) (lf 13893181639) (lf 13893181639)) (lf 7047028777)) (node (node (lf 84122371432581) (lf 864770297587531792) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884532267569981440010) (lf 720652915320127496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131405666967751) (lf 8781695104366632828964) (lf 131405666967751) (lf 131405666967751)) (lf 16846315699)) (node (node (lf 10035389090457605750792) (lf 11274616860) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318524493969) (lf 6493992581253686394892) (lf 97318524493969) (lf 97318524493969)) (lf 974871) (lf 3293449)) (node (node (lf 31337759285257) (lf 8264979110216524578862) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953443865) (lf 8707601874500905631764) (lf 35737953443865) (lf 35737953443865)) (lf 778319) (lf 3424585))) (node (node (node (lf 1409359877) (lf 810743601377476654) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 139653010145376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 1071964474192019524) (lf 114912455598217) (lf 114912455598217)) (lf 16846282987)) (node (node (lf 9597722763) (lf 9371783738148436525072) (lf 9597722763) (lf 9597722763)) (node (lf 7315169293) (lf 1062937482117349384) (lf 7315169293) (lf 7315169293)) (node (lf 53331750412305) (lf 9002803834970951778346) (lf 53331750412305) (lf 53331750412305)) (lf 2089207)) (node (node (lf 114910844559501) (lf 13422362652) (lf 114910844559501) (lf 114910844559501)) (node (lf 133603213631667) (lf 8781415867995595816972) (lf 133603213631667) (lf 133603213631667)) (lf 5973385289) (lf 3440925)) (node (node (lf 2080612379) (lf 112162266251316) (lf 2080612379) (lf 2080612379)) (node (lf 12886425780) (lf 801722101290909716) (lf 12886425780) (lf 12886425780)) (lf 942183) (lf 3424597))) (node (node (node (lf 13221666949) (lf 954868685058244672) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 122606956314666) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 6494019616045590200356) (lf 13893197963) (lf 13893197963)) (lf 69826438094895)) (node (node (lf 79174300680324) (lf 864774695634042904) (lf 79174300680324) (lf 79174300680324)) (node (lf 61026049777679) (lf 8707800026287440527368) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556937) (lf 9002812845468741419056) (lf 123709085556937) (lf 123709085556937)) (lf 2056315)) (node (node (lf 46731190542357) (lf 100066161770526) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170917) (lf 1098955282677432332) (lf 12148170917) (lf 12148170917)) (lf 1007709) (lf 3162411)) (node (node (lf 10551960965571011592206) (lf 116560447045686) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638576082975) (lf 792723705108496420) (lf 34638576082975) (lf 34638576082975)) (lf 1597603) (lf 3539297))) (node (node (node (lf 22541666230281) (lf 14228676692) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402149) (lf 1099000915631702052) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510062301325) (lf 801730897786585124) (lf 121510062301325) (lf 121510062301325)) (lf 7449944113)) (node (node (lf 96217938911371) (lf 7822284261949826400280) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071953480082866318) (lf 9002677717688710758412) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 102762089264516544363790356) (lf 8781713126461723738162) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140204243271902)) (node (node (lf 954862087250813060) (lf 139648580960286) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638307680295) (lf 1062927584633225230) (lf 34638307680295) (lf 34638307680295)) (lf 2056395) (lf 3391803)) (node (node (lf 123708011454623) (lf 139650460008506) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 792727003643379754) (lf 1613893) (lf 1613893)) (lf 15906676933) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 13087473688) (lf 1138823) (lf 1138823)) (node (lf 99517145063557) (lf 8265069198701746569292) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 1062947379332612146) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241481)) (node (node (lf 92919001391241) (lf 92368640737296) (lf 92919001391241) (lf 92919001391241)) (node (lf 1053937981793255562) (lf 7674476113383164837896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092566125297862) (lf 792724797640802342) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13724904574675183108148)) (node (node (lf 97316511015053) (lf 1144009971319816220) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318457376912) (lf 7674584201973245181964) (lf 97318457376912) (lf 97318457376912)) (lf 1777863) (lf 3440913)) (node (node (lf 10330573028832560988168) (lf 112161863598126) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11511025036863824265240) (lf 6494019607249497178132) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1827023) (lf 3391821))) (node (node (node (lf 4630618117) (lf 12080930868) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 950349690724188172) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906121) (lf 1098992669026058320) (lf 128107668906121) (lf 128107668906121)) (lf 1941613)) (node (node (lf 10403045515) (lf 7527172381168909221904) (lf 10403045515) (lf 10403045515)) (node (lf 61026184060971) (lf 8781388844198808289288) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510223437) (lf 1062942977796014122) (lf 6510223437) (lf 6510223437)) (lf 16577880247)) (node (node (lf 6493974569610265067656) (lf 13825064988) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1482805) (lf 792710504392294412) (lf 1482805) (lf 1482805)) (lf 5973286937) (lf 3359007)) (node (node (lf 10671579275) (lf 139650057355316) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244535) (lf 81368021663764) (lf 35738356244535) (lf 35738356244535)) (lf 1990885) (lf 3424599))) (node (node (node (lf 2617319431) (lf 13087801408) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 129757338665068) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 8707628904894762926116) (lf 59928551661581) (lf 59928551661581)) (lf 140203773452463)) (node (node (lf 112159649513604) (lf 86871619387416) (lf 112159649513604) (lf 112159649513604)) (node (lf 97318524510375) (lf 8781713103371979554824) (lf 97318524510375) (lf 97318524510375)) (node (lf 941365585509941392) (lf 1062946276330897456) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114816699)) (node (node (lf 83418980840616371454885892) (lf 102265185058846) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322573477) (lf 8707745985290935238668) (lf 134702322573477) (lf 134702322573477)) (lf 1007691) (lf 3359023)) (node (node (lf 86441664369572064459407374) (lf 7379562422871689527354) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672799) (lf 882795697656070180) (lf 69823216672799) (lf 69823216672799)) (lf 7852597349) (lf 3309929))) (node (node (node (lf 79790579942186610048679940) (lf 1144037463741677664) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 1071979318270083114) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306960629901) (lf 8781451909986754379812) (lf 130306960629901) (lf 130306960629901)) (lf 893033)) (node (node (lf 113811198828687) (lf 7600959361861928157208) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288719377) (lf 792721504743063564) (lf 3288719377) (lf 3288719377)) (node (lf 134705007206549) (lf 1062957271447273528) (lf 134705007206549) (lf 134705007206549)) (lf 794689)) (node (node (lf 3691241495) (lf 8264979106917989695528) (lf 3691241495) (lf 3691241495)) (node (lf 135252212596886) (lf 801728704534691860) (lf 135252212596886) (lf 135252212596886)) (lf 1810525) (lf 3350935)) (node (node (lf 123708011454609) (lf 109964048269376) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115943859833552900) (lf 882798996190953514) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15369543845) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 1335324) (lf 1204363) (lf 1204363)) (node (lf 1026913085091496068) (lf 139651667968076) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259970569) (lf 114359947362360) (lf 57729259970569) (lf 57729259970569)) (lf 1925227)) (node (node (lf 6198790635083801870468) (lf 6863008529720864587792) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288686605) (lf 666607515399782408) (lf 3288686605) (lf 3288686605)) (node (lf 1712209) (lf 1044926379994841126) (lf 1712209) (lf 1712209)) (lf 16443662517)) (node (node (lf 97317584773263) (lf 918836583665713180) (lf 97317584773263) (lf 97317584773263)) (node (lf 30240126951443) (lf 7674593209172499939340) (lf 30240126951443) (lf 30240126951443)) (lf 1728663) (lf 3277077)) (node (node (lf 88520954912905) (lf 9371900848231422787630) (lf 88520954912905) (lf 88520954912905)) (node (lf 11585104751532957843482) (lf 9002776801278559600660) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 12986944728738600517712) (lf 3539277))) (node (node (node (lf 9463472261) (lf 12215148598) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 1004396184921784334) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8560262138234951729288) (lf 1099008062188847212) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 130307833233612)) (node (node (lf 1155085) (lf 8265060158517142978576) (lf 1155085) (lf 1155085)) (node (lf 34637770743847) (lf 7674611221371986198536) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436416017) (lf 8707746001783609655338) (lf 5436416017) (lf 5436416017)) (lf 16577896681)) (node (node (lf 10134659219) (lf 17046683676) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 9002803818478277361676) (lf 29140480991253) (lf 29140480991253)) (lf 14564368537) (lf 3490079)) (node (node (lf 837756402512576650) (lf 9371783759039157452854) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356211759) (lf 1098959680723992596) (lf 35738356211759) (lf 35738356211759)) (lf 1990887) (lf 3391835))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 1004399484933111844) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947084) (lf 792723698129174564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1076488969238724782)) (node (node (lf 43432789811215) (lf 6641611576436974796824) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403519221927) (lf 6272559594774731063308) (lf 131403519221927) (lf 131403519221927)) (node (lf 696403) (lf 8707746005082144538672) (lf 696403) (lf 696403)) (lf 2089087)) (node (node (lf 99516071190661) (lf 105563719991326) (lf 99516071190661) (lf 99516071190661)) (node (lf 16443154581) (lf 8781316789903305113614) (lf 16443154581) (lf 16443154581)) (lf 1810643) (lf 3326259)) (node (node (lf 999887088878043278) (lf 109963645616186) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 35738356228145) (lf 1071946882005975076) (lf 35738356228145) (lf 35738356228145)) (lf 7315693605) (lf 3178869))) (node (node (node (lf 79791760605869320014209030) (lf 6862873421732043227152) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 792726454291169416) (lf 1071979318672736304) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854109071898132620) (lf 1044925280483213348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 892977)) (node (node (lf 7600842271574514024582) (lf 113259898847256) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3288719377) (lf 882793497290637324) (lf 3288719377) (lf 3288719377)) (node (lf 9003002018649834406036) (lf 1099008059235991608) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3219847)) (node (node (lf 12282175639) (lf 112161460944936) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813353) (lf 1062937482922655764) (lf 31339772813353) (lf 31339772813353)) (lf 6241820749) (lf 3506497)) (node (node (lf 1008911880453030032) (lf 116561118134336) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125908377247941) (lf 1071950180540858410) (lf 125908377247941) (lf 125908377247941)) (lf 16577798375) (lf 900827137522073616))))) (node (node (node (node (node (lf 155655) (lf 878301993096364056) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 112163608428616) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 936845490254381104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781927)) (node (node (lf 92919001325703) (lf 9371630615761105649680) (lf 92919001325703) (lf 92919001325703)) (node (lf 3959808043) (lf 129757338239032) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465358) (lf 7674728330355460833316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846332147)) (node (node (lf 44533509398543) (lf 10603446300) (lf 44533509398543) (lf 44533509398543)) (node (lf 401425) (lf 1098966279404814348) (lf 401425) (lf 401425)) (lf 729111) (lf 3350935)) (node (node (lf 12282159239) (lf 6863008546213539004462) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542185) (lf 738671706507608084) (lf 35737953542185) (lf 35737953542185)) (lf 14832804045) (lf 3293509))) (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 123159530176596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 114359947362366) (lf 110514274869385) (lf 110514274869385)) (lf 16846266603)) (node (node (lf 1138699) (lf 7527109330774125920272) (lf 1138699) (lf 1138699)) (node (lf 3288637453) (lf 792721504474628104) (lf 3288637453) (lf 3288637453)) (node (lf 5436465225) (lf 792726997066711082) (lf 5436465225) (lf 5436465225)) (lf 2023543)) (node (node (lf 114908697043081) (lf 1008911876090232860) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816619602099) (lf 765688906628022284) (lf 102816619602099) (lf 102816619602099)) (lf 2023575) (lf 3473689)) (node (node (lf 972865490711134344) (lf 100067638165556) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16845856939) (lf 8707655917696434176020) (lf 16845856939) (lf 16845856939)) (lf 1013431976714764448) (lf 3539279))) (node (node (node (lf 11074117765) (lf 13087752250) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 1062972117538930708) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 7674593222366639472676) (lf 13893214411) (lf 13893214411)) (lf 8523735119)) (node (node (lf 5167620109) (lf 116557896908816) (lf 5167620109) (lf 5167620109)) (node (lf 61026049810447) (lf 936823494652968968) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085573321) (lf 8560090987698906873904) (lf 123709085573321) (lf 123709085573321)) (lf 135256306680024)) (node (node (lf 1220629) (lf 98966650126366) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 936825693676175372) (lf 64325255864341) (lf 64325255864341)) (lf 14564270233) (lf 3162407)) (node (node (lf 10478164980977407000588) (lf 112162400469046) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 34638576148527) (lf 9003074038853966594068) (lf 34638576148527) (lf 34638576148527)) (lf 1925283) (lf 3440993))) (node (node (node (lf 11208417415) (lf 13825761358) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 1062965521542905892) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871693) (lf 8707655926492527198244) (lf 130305886871693) (lf 130305886871693)) (lf 7449976913)) (node (node (lf 96217938927759) (lf 98966247473176) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 7231790286609372577804) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 1071954575231533106) (lf 1744981) (lf 1744981)) (lf 1148555360443678942)) (node (node (lf 954846693886673028) (lf 116558836432926) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772796967) (lf 6272631653468280750094) (lf 31339772796967) (lf 31339772796967)) (lf 2056415) (lf 3211577)) (node (node (lf 123705863954585) (lf 8265096210403906191418) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 936839992696242214) (lf 1614019) (lf 1614019)) (lf 15638241477) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 954870333587488792) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 9371900862525073948744) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 97867272749106) (lf 15503794375) (lf 15503794375)) (lf 13282128667113555558440)) (node (node (lf 92918464454789) (lf 9663905808) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167055019) (lf 6051162634893771505672) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912858267791) (lf 8781713118765142343716) (lf 114912858267791) (lf 114912858267791)) (lf 9224480056519836713138)) (node (node (lf 10035389090457605734408) (lf 1144006672784883740) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751783057) (lf 6567779557548658819084) (lf 106114751783057) (lf 106114751783057)) (lf 103367511432038938879508502) (lf 3326217)) (node (node (lf 10330428896601853558792) (lf 102266258800686) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94298575369917379513745432) (lf 8781388850795878055956) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 1040479) (lf 3457353))) (node (node (node (lf 2483101701) (lf 878300895061114926) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 950373879711924232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 1044949473497514064) (lf 128106595131529) (lf 128106595131529)) (lf 16040943787)) (node (node (lf 10403029131) (lf 7379562399781945344016) (lf 10403029131) (lf 10403029131)) (node (lf 1351139265060618252) (lf 1071944681372106760) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 5436465169) (lf 801734195918815274) (lf 5436465169) (lf 5436465169)) (lf 2023655)) (node (node (lf 114909770817673) (lf 1144024264971190300) (lf 114909770817673) (lf 114909770817673)) (node (lf 8929061901273753084066) (lf 9002776796880513089548) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 5973385241) (lf 3473693)) (node (node (lf 3959660571) (lf 113261777895476) (lf 3959660571) (lf 3959660571)) (node (lf 1573050) (lf 7674647256766074994708) (lf 1573050) (lf 1573050)) (lf 106994141370981130044981282) (lf 3473749))) (node (node (node (lf 13221798021) (lf 1008911880586788928) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061863) (lf 122607493185586) (lf 31339370061863) (lf 31339370061863)) (node (lf 1679437) (lf 6567806592340562624548) (lf 1679437) (lf 1679437)) (lf 140203773485263)) (node (node (lf 918813498284261508) (lf 10200776728) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61027123585039) (lf 8781587002582412951560) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912724066449) (lf 882802288551723056) (lf 114912724066449) (lf 114912724066449)) (lf 8523833403)) (node (node (lf 46732801155093) (lf 9371765731446508404766) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170901) (lf 882782497342472204) (lf 12148170901) (lf 12148170901)) (lf 761883) (lf 3195179)) (node (node (lf 10551960982613777399830) (lf 9371900852629469298742) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216705567) (lf 801730904363253796) (lf 69823216705567) (lf 69823216705567)) (lf 8929278100447367282850) (lf 3162467))) (node (node (node (lf 40133852274697) (lf 1144030866671910996) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824393) (lf 1004396186532397094) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323533) (lf 7231925407792333471780) (lf 130306155323533) (lf 130306155323533)) (lf 909393)) (node (node (lf 113811198697611) (lf 8265006119719660945432) (lf 113811198697611) (lf 113811198697611)) (node (lf 1071953480082833550) (lf 738678309214519308) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 102762974726248130400632852) (lf 9003074055346641010738) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1148555360443678942)) (node (node (lf 1237015) (lf 98967321215016) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 738678309751390228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1663131) (lf 3506491)) (node (node (lf 106113677861009) (lf 7527172407557188288576) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 801734202898137130) (lf 46734412161093) (lf 46734412161093)) (lf 15906676901) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 105564055535644) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 113263388508236) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 1098976176351641650) (lf 1646665) (lf 1646665)) (lf 15638241449)) (node (node (lf 110511187435657) (lf 8264925050528321617936) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944578863022218) (lf 8707493781512778776584) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8191291231262545068174) (lf 7674638259462424887334) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13724904574675183108148)) (node (node (lf 114908697059469) (lf 12080021532) (lf 114908697059469) (lf 114908697059469)) (node (lf 105564995960976) (lf 8707601870102859120652) (lf 105564995960976) (lf 105564995960976)) (lf 2023641) (lf 3457297)) (node (node (lf 10330573028832560971784) (lf 7822347324439237607470) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1531963) (lf 6567806583544469602324) (lf 1531963) (lf 1531963)) (lf 2089183) (lf 3440973))) (node (node (node (lf 2483200005) (lf 13087703092) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 1004392886252634124) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262142083443769540) (lf 1062977066146562152) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 893005)) (node (node (lf 11476787339) (lf 8265042144118633463824) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060967) (lf 7674593206973476683784) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448785) (lf 1098971775351849002) (lf 5436448785) (lf 5436448785)) (lf 17114783975)) (node (node (lf 7674638247921714299016) (lf 1144027563506122780) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339638579237) (lf 7231916387398939181068) (lf 31339638579237) (lf 31339638579237)) (lf 15101272277) (lf 3408159)) (node (node (lf 12550660251) (lf 7527109351664846848054) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244527) (lf 936830091722686484) (lf 35738356244527) (lf 35738356244527)) (lf 1876163) (lf 3473751))) (node (node (node (lf 2617368583) (lf 918844288233209928) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 130852622024787) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947140) (lf 8781415881189735350308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203773255855)) (node (node (lf 112159850864772) (lf 6641584554839210524696) (lf 112159850864772) (lf 112159850864772)) (node (lf 97318524510351) (lf 8707502790911056789516) (lf 97318524510351) (lf 97318524510351)) (node (lf 1008921229322190992) (lf 1071953475719856176) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16846315707)) (node (node (lf 99516071190675) (lf 9371783745845017919518) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573461) (lf 8707800028486463782924) (lf 134702322573461) (lf 134702322573461)) (lf 614427) (lf 3522863)) (node (node (lf 88521357582479) (lf 8265006138411358617658) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216607263) (lf 936838893184614436) (lf 69823216607263) (lf 69823216607263)) (lf 7047258181) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 17046986878) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289445) (lf 1004400585250062384) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854109071898132676) (lf 9002812838871671652388) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7315726417)) (node (node (lf 6420178585566483398790) (lf 109961363914776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 401455) (lf 801728703997820940) (lf 401455) (lf 401455)) (node (lf 134704470204565) (lf 1062977062656868408) (lf 134704470204565) (lf 134704470204565)) (lf 3162371)) (node (node (lf 10268893331) (lf 102265856147496) (lf 10268893331) (lf 10268893331)) (node (lf 1107986125593821334) (lf 87970862792724) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6510321749) (lf 3375425)) (node (node (lf 864779649745617040) (lf 112163071557696) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747322053) (lf 936842191719497770) (lf 117111747322053) (lf 117111747322053)) (lf 7449944167) (lf 3473791)))) (node (node (node (node (lf 1335435) (lf 1597468) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 116562057658446) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527527676485877828) (lf 127554087092280) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449976939)) (node (node (lf 7379382255801213173892) (lf 7379517363785671557136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315267627) (lf 7674512142180183867400) (lf 7315267627) (lf 7315267627)) (node (lf 44535523156041) (lf 1062940778772758566) (lf 44535523156041) (lf 44535523156041)) (lf 16443547861)) (node (node (lf 114909770817679) (lf 12482723868) (lf 114909770817679) (lf 114909770817679)) (node (lf 63225610018867) (lf 8707610877302113878028) (lf 63225610018867) (lf 63225610018867)) (lf 2023647) (lf 3293461)) (node (node (lf 119307817394325) (lf 123156980039726) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824107) (lf 6567833605142233874452) (lf 12550824107) (lf 12550824107)) (lf 123709890896033) (lf 3359055))) (node (node (node (lf 10000343173) (lf 13087719478) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 1004399483456716814) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8560262142083443769480) (lf 6272640672762163413028) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906717900)) (node (node (lf 42332338626571) (lf 112159850332176) (lf 42332338626571) (lf 42332338626571)) (node (lf 25841409253391) (lf 7674638242969750470664) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223377) (lf 8707908131370195288106) (lf 6510223377) (lf 6510223377)) (lf 16443580633)) (node (node (lf 10403094675) (lf 92369580261406) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412517) (lf 801717703244398604) (lf 64324987412517) (lf 64324987412517)) (lf 15101272265) (lf 3522847)) (node (node (lf 1279038238836817932) (lf 7379562420672666271798) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356211743) (lf 8707800032884510294036) (lf 35738356211743) (lf 35738356211743)) (lf 1892547) (lf 3539291))) (node (node (node (lf 13355786375) (lf 1144024269602144328) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999397) (lf 950357388916310052) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114897932) (lf 792723698531827748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1144045712696787118)) (node (node (lf 43433863553039) (lf 8264925054926368129048) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403519221903) (lf 6493920523659648335884) (lf 131403519221903) (lf 131403519221903)) (node (lf 1745107) (lf 9003074054247129382960) (lf 1745107) (lf 1745107)) (lf 8523833455)) (node (node (lf 117108257235077) (lf 109961766567966) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 738678309348737038) (lf 134702322458773) (lf 134702322458773)) (lf 1810635) (lf 3506485)) (node (node (lf 999887088878010510) (lf 112162668904506) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1441187619047669808) (lf 1098968479770247204) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7852564549) (lf 3195253))) (node (node (node (lf 79791760605869320014209028) (lf 7379382255796850196496) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044931881915957412) (lf 116010422566962) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854107422429315212) (lf 1062939679261130788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 860209)) (node (node (lf 1187857) (lf 116558433779736) (lf 1187857) (lf 1187857)) (node (lf 3288670225) (lf 936836692819181580) (lf 3288670225) (lf 3288670225)) (node (lf 9002984002601856041108) (lf 1062963868517138494) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3285391)) (node (node (lf 10671546515) (lf 113260972589096) (lf 10671546515) (lf 10671546515)) (node (lf 31339772813337) (lf 1098966279941685268) (lf 31339772813337) (lf 31339772813337)) (lf 6241820701) (lf 3547567)) (node (node (lf 303139) (lf 123158187999296) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 1098971778305130538) (lf 117111747289221) (lf 117111747289221)) (lf 15638257863) (lf 918841536031588368))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864780748853870616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 7822347338732888768584) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 1044931881311469616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959)) (node (node (lf 110511187370119) (lf 783705503086903312) (lf 110511187370119) (lf 110511187370119)) (node (lf 7181033515) (lf 134154579509304) (lf 7181033515) (lf 7181033515)) (node (lf 100949364644900102929432590) (lf 8707745998485074772004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443662515)) (node (node (lf 26939175837705) (lf 819747494782369820) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477585) (lf 6125057699778824273932) (lf 4362477585) (lf 4362477585)) (lf 680007) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 7527109347266800336942) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 738671706910261268) (lf 35737953542169) (lf 35737953542169)) (lf 123160135106764) (lf 3342661))) (node (node (node (lf 1089541) (lf 11275624488) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 9371954912317672259668) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035271) (lf 129753110380606) (lf 128107132035271) (lf 128107132035271)) (lf 15906726091)) (node (node (lf 2885787659) (lf 8264979093723850162192) (lf 2885787659) (lf 2885787659)) (node (lf 7315267621) (lf 936836692550746120) (lf 7315267621) (lf 7315267621)) (node (lf 44535523123217) (lf 7231916403891613597738) (lf 44535523123217) (lf 44535523123217)) (lf 8523800631)) (node (node (lf 97317584773261) (lf 12885426204) (lf 97317584773261) (lf 97317584773261)) (node (lf 100617462112403) (lf 7231889365801174908940) (lf 100617462112403) (lf 100617462112403)) (lf 9076798002143725928598) (lf 3375389)) (node (node (lf 972865490711117960) (lf 105565196386356) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1126002723126591642) (lf 8781442893991406600212) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1013431976714698912) (lf 3375445))) (node (node (node (lf 13221601413) (lf 900827140743299136) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 122606553661476) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 8560036937906308562980) (lf 15772262603) (lf 15772262603)) (lf 8523735087)) (node (node (lf 112709673787531) (lf 123154966773776) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637770711055) (lf 7674728314962298044424) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858284177) (lf 8707664940288851722288) (lf 114912858284177) (lf 114912858284177)) (lf 16510681304)) (node (node (lf 46732801122323) (lf 6863008537417445982238) (lf 46732801122323) (lf 46732801122323)) (node (lf 64324987297813) (lf 1044912086343680012) (lf 64324987297813) (lf 64324987297813)) (lf 1777817) (lf 3211559)) (node (node (lf 1279072873654419468) (lf 9371864823832450269238) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 34638576148511) (lf 747687708834709540) (lf 34638576148511) (lf 34638576148511)) (lf 1990851) (lf 3473761))) (node (node (node (lf 13356032135) (lf 13826023502) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 1062972118612672548) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724033677) (lf 9002803831672416895012) (lf 114912724033677) (lf 114912724033677)) (lf 7449976881)) (node (node (lf 113810124972175) (lf 100065759117336) (lf 113810124972175) (lf 113810124972175)) (node (lf 792729753094504590) (lf 8707529812508821061644) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 64327135043605) (lf 8707908135768241799218) (lf 64327135043605) (lf 64327135043605)) (lf 140204511772894)) (node (node (lf 954862087250813074) (lf 9371900839435329765406) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 65424767508531) (lf 6567779558648170446862) (lf 65424767508531) (lf 65424767508531)) (lf 2056403) (lf 3277113)) (node (node (lf 106113677910161) (lf 116560715481146) (lf 106113677910161) (lf 106113677910161)) (node (lf 1630403) (lf 1044926383753330726) (lf 1630403) (lf 1630403)) (lf 15638241445) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 1008895936929988632) (lf 1335429) (lf 1335429)) (node (lf 3557105701) (lf 123158724870216) (lf 3557105701) (lf 3557105701)) (node (lf 13490512007) (lf 936846589766008882) (lf 13490512007) (lf 13490512007)) (lf 15638257865)) (node (node (lf 92919001325701) (lf 7379409277394614468624) (lf 92919001325701) (lf 92919001325701)) (node (lf 837765199679471754) (lf 6493884492663606050824) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405666967695) (lf 9003074047650059616292) (lf 131405666967695) (lf 131405666967695)) (lf 2007157)) (node (node (lf 79724190736521) (lf 864786790262095900) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751733905) (lf 738667308461096972) (lf 106114751733905) (lf 106114751733905)) (lf 1777875) (lf 3375377)) (node (node (lf 10330573011789929414664) (lf 105564793733166) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11511056563710617616424) (lf 9002749779680795328532) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 778271) (lf 3539273))) (node (node (node (lf 4630585349) (lf 11678277678) (lf 4630585349) (lf 4630585349)) (node (lf 100617059377319) (lf 1004417075240370184) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668971721) (lf 1062963872007028816) (lf 128107668971721) (lf 128107668971721)) (lf 16846250155)) (node (node (lf 11476770955) (lf 7527136352371890192400) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 6567779555349635563528) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 8707664936990316838954) (lf 5436448841) (lf 5436448841)) (lf 2023607)) (node (node (lf 114910844559497) (lf 13690830876) (lf 114910844559497) (lf 114910844559497)) (node (lf 8929043885775664726162) (lf 6567833600744187363340) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510288969) (lf 3490077)) (node (node (lf 3959676955) (lf 116560312827956) (lf 3959676955) (lf 3959676955)) (node (lf 1523892) (lf 8707664924895688933396) (lf 1523892) (lf 1523892)) (lf 1892581) (lf 3539285))) (node (node (node (lf 7231862348606289805445) (lf 1008913531800387648) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128487) (lf 14966587448) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162629) (lf 765702100364902436) (lf 59928820162629) (lf 59928820162629)) (lf 140203773485231)) (node (node (lf 918813498284261508) (lf 1143997876691763224) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 9002947931467330224136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085556881) (lf 936845484885475376) (lf 123709085556881) (lf 123709085556881)) (lf 17114816755)) (node (node (lf 46732801187861) (lf 7822257243650597011486) (lf 46732801187861) (lf 46732801187861)) (node (lf 16443154611) (lf 936825693676224524) (lf 16443154611) (lf 16443154611)) (lf 680011) (lf 3375405)) (node (node (lf 10551960982613777399822) (lf 123157516910646) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638307647519) (lf 90170691354660) (lf 34638307647519) (lf 34638307647519)) (lf 1876069) (lf 3309923))) (node (node (node (lf 40134926016521) (lf 15033720928) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289447) (lf 1004399485335765034) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793800333) (lf 7674647265562168016932) (lf 121509793800333) (lf 121509793800333)) (lf 909361)) (node (node (lf 96217938911367) (lf 105563317338136) (lf 96217938911367) (lf 96217938911367)) (node (lf 1450033) (lf 747685508469276684) (lf 1450033) (lf 1450033)) (node (lf 134704738771141) (lf 130849266188344) (lf 134704738771141) (lf 134704738771141)) (lf 1040481)) (node (node (lf 2080579607) (lf 7527091329569755938856) (lf 2080579607) (lf 2080579607)) (node (lf 100617260679318) (lf 765699907515662356) (lf 100617260679318) (lf 100617260679318)) (lf 2056347) (lf 3522875)) (node (node (lf 123705863905425) (lf 7600959383852160712768) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681079912863791333380) (lf 93469226237994) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547845) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 116561319460892) (lf 1335431) (lf 1335431)) (node (lf 810740302977712260) (lf 116561923440716) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 57729796874309) (lf 10737926200) (lf 57729796874309) (lf 57729796874309)) (lf 15638012073)) (node (node (lf 110512261177481) (lf 95667175669776) (lf 110512261177481) (lf 110512261177481)) (node (lf 8633913991695749628042) (lf 8781280757807751200776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297806) (lf 8560081975002093977638) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1675403389523623988)) (node (node (lf 97316511015049) (lf 864791188308672540) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466419) (lf 8781388846397831544844) (lf 1466419) (lf 1466419)) (lf 1777815) (lf 3522833)) (node (node (lf 88520954929301) (lf 113261375242286) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576115755) (lf 765693304271880212) (lf 34638576115755) (lf 34638576115755)) (lf 1826975) (lf 3457357))) (node (node (node (lf 4630683653) (lf 878304194132918326) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298439) (lf 1004396184787566604) (lf 127005875298439) (lf 127005875298439)) (node (lf 7969930299079227113608) (lf 1099005863165591656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 130307833233612)) (node (node (lf 11476885643) (lf 109960827043856) (lf 11476885643) (lf 11476885643)) (node (lf 61027123601455) (lf 8781397851398063046664) (lf 61027123601455) (lf 61027123601455)) (node (lf 6510223433) (lf 1062942977796063274) (lf 6510223433) (lf 6510223433)) (lf 17114783927)) (node (node (lf 1204243) (lf 14227767324) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 8560081960708442816524) (lf 31339638579221) (lf 31339638579221)) (lf 14564368585) (lf 3440927)) (node (node (lf 12550627475) (lf 7822257256844736544822) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244511) (lf 1062930883168108564) (lf 35738356244511) (lf 35738356244511)) (lf 1876131) (lf 3539287))) (node (node (node (lf 9597689991) (lf 954873085252239432) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061861) (lf 1004396186398179364) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344237589254090412032012) (lf 9002776810074652622884) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1144045712696983758)) (node (node (lf 1171471) (lf 7379454317788934766616) (lf 1171471) (lf 1171471)) (node (lf 131403519221931) (lf 720657313635139596) (lf 131403519221931) (lf 131403519221931)) (node (lf 1008921229322158224) (lf 1098975073886732336) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16846250171)) (node (node (lf 117108257235091) (lf 7379562407478526738462) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148056213) (lf 8781713105571002810380) (lf 12148056213) (lf 12148056213)) (lf 1007643) (lf 3162419)) (node (node (lf 8191075032088930599054) (lf 105565599039546) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96114251527134608856891438) (lf 1044925284241702948) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 7852630117) (lf 3441009))) (node (node (node (lf 79791760605864921497911300) (lf 17047249022) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 122607358115888) (lf 128104447385737) (lf 128104447385737)) (node (lf 8117504253868195217548) (lf 90164114685988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7315726385)) (node (node (lf 7600770206283894702214) (lf 112160387203096) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416622121) (lf 87970325921804) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834406084) (lf 1071984262045827128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3187075)) (node (node (lf 10671562903) (lf 105564391079976) (lf 10671562903) (lf 10671562903)) (node (lf 135252212498582) (lf 936836693356052500) (lf 135252212498582) (lf 135252212498582)) (lf 6510321741) (lf 3408193)) (node (node (lf 1008894837821472912) (lf 113262583201856) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112713432342661) (lf 1044928582776586282) (lf 112713432342661) (lf 112713432342661)) (lf 7047274535) (lf 3506559)))) (node (node (node (node (lf 1597579) (lf 139651063988252) (lf 1597579) (lf 1597579)) (node (lf 1026919682161262724) (lf 9371900865823608832078) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135164195684672269221896) (lf 129753110380600) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7315742763)) (node (node (lf 7379454313395251101828) (lf 100065222246416) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2885984269) (lf 8707529810309797806088) (lf 2885984269) (lf 2885984269)) (node (lf 53331750412365) (lf 8781695105466144456742) (lf 53331750412365) (lf 53331750412365)) (lf 16443547829)) (node (node (lf 114910844559503) (lf 900825483422728220) (lf 114910844559503) (lf 114910844559503)) (node (lf 92484965266054652776169490) (lf 6494019602851450667020) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1826967) (lf 3375385)) (node (node (lf 720660063086346376) (lf 139649654702126) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824091) (lf 792714902036152340) (lf 12550824091) (lf 12550824091)) (lf 123709622460577) (lf 3408207))) (node (node (node (lf 11074084997) (lf 1144021519950659638) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 122605076463630) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262142083443753096) (lf 6494001601647080685604) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 130307833233612)) (node (node (lf 1946296333) (lf 9371864802941729341456) (lf 1946296333) (lf 1946296333)) (node (lf 61026049810471) (lf 7674647250169005228040) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858317001) (lf 8781713122063677227050) (lf 114912858317001) (lf 114912858317001)) (lf 135256306680024)) (node (node (lf 12013707411) (lf 6715398556030482104350) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 8560090967907697573900) (lf 64324987412501) (lf 64324987412501)) (lf 1843417) (lf 3178789)) (node (node (lf 10478164980977407000588) (lf 7527136373262611120182) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956087) (lf 8707908119275567382548) (lf 69823350956087) (lf 69823350956087)) (lf 1892515) (lf 3318163))) (node (node (node (lf 10134610055) (lf 954875284275494988) (lf 10134610055) (lf 10134610055)) (node (lf 57727112224777) (lf 1004400584444756004) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323595) (lf 7231916400593078714404) (lf 130306155323595) (lf 130306155323595)) (lf 1144045712428351662)) (node (node (lf 43433863667727) (lf 95667712540696) (lf 43433863667727) (lf 43433863667727)) (node (lf 96218744414351) (lf 6567707499954620760076) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 936846584397103154) (lf 1728707) (lf 1728707)) (lf 8523833407)) (node (node (lf 117110136316053) (lf 112160789856286) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 765699907113009166) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 2056413) (lf 3359031)) (node (node (lf 999886538786652302) (lf 9371864826031473524794) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953460897) (lf 765703206855852070) (lf 12953460897) (lf 12953460897)) (lf 7852564517) (lf 3277173))) (node (node (node (lf 84122371432583) (lf 7526956208386795044880) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044928033423917192) (lf 1062972119552196658) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898083468) (lf 1098968476816965668) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 663601)) (node (node (lf 9346855575561) (lf 123155503644696) (lf 9346855575561) (lf 9346855575561)) (node (lf 401449) (lf 1044923083876270092) (lf 401449) (lf 401449)) (node (lf 9003002017000365523092) (lf 8707800059272789360708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293443)) (node (node (lf 12282159251) (lf 123156577386536) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558569) (lf 6272631656766815633428) (lf 35737953558569) (lf 35737953558569)) (lf 6241755165) (lf 3178821)) (node (node (lf 319523) (lf 139650862661696) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 801737501433020464) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638257831) (lf 10939924496))))) (node (node (node (node (node (lf 1106053) (lf 878307490654584856) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 113263120072776) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 1062946279820984368) (lf 5302198343) (lf 5302198343)) (lf 1908841)) (node (node (lf 110512261111943) (lf 837748699420655632) (lf 110512261111943) (lf 110512261111943)) (node (lf 3959775243) (lf 130856849883198) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644899552838074382) (lf 9002947946860493013028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16577880243)) (node (node (lf 10035389090457605750796) (lf 864783491727163420) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751783081) (lf 6272631652368769122316) (lf 106114751783081) (lf 106114751783081)) (lf 581655) (lf 3211529)) (node (node (lf 1253401) (lf 7822257252446690033710) (lf 1253401) (lf 1253401)) (node (lf 31339638497305) (lf 7674584206371291693076) (lf 31339638497305) (lf 31339638497305)) (lf 794719) (lf 3408201))) (node (node (node (lf 872488965) (lf 13087604776) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 139652204838996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 1062957274937262148) (lf 128107132035269) (lf 128107132035269)) (lf 15906726059)) (node (node (lf 2885804043) (lf 102264245534736) (lf 2885804043) (lf 2885804043)) (node (lf 7315267597) (lf 1044923083607834632) (lf 7315267597) (lf 7315267597)) (node (lf 6510223439) (lf 8707655929791062081578) (lf 6510223439) (lf 6510223439)) (lf 2023667)) (node (node (lf 114909770817677) (lf 1144019866924613660) (lf 114909770817677) (lf 114909770817677)) (node (lf 102816619585683) (lf 8707628891700623392780) (lf 102816619585683) (lf 102816619585683)) (lf 6510288981) (lf 3391773)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (node (lf 12953542837) (lf 9002803822876323872788) (lf 12953542837) (lf 12953542837)) (lf 1013431976446263456) (lf 3391829))) (node (node (node (lf 11074183301) (lf 918841539252813888) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 116009886548010) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 8781397866791225835556) (lf 13758980235) (lf 13758980235)) (lf 7449731119)) (node (node (lf 112709673787525) (lf 139647641436176) (lf 112709673787525) (lf 112709673787525)) (node (lf 61027123585063) (lf 8560226073697495678984) (lf 61027123585063) (lf 61027123585063)) (node (lf 123709085573265) (lf 8781451916583824146480) (lf 123709085573265) (lf 123709085573265)) (lf 16376463576)) (node (node (lf 29139004497941) (lf 7084369466302363254814) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716797751741530132) (lf 1062926485121597452) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 761931) (lf 3309863)) (node (node (lf 1302559) (lf 113261912113206) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 765702107344224292) (lf 69823216705591) (lf 69823216705591)) (lf 1990819) (lf 3514795))) (node (node (node (lf 1122313) (lf 14228414548) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 1098994318561935396) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306960662733) (lf 801730897383931940) (lf 130306960662733) (lf 130306960662733)) (lf 909417)) (node (node (lf 113811198713999) (lf 102264782405656) (lf 113811198713999) (lf 113811198713999)) (node (lf 1071953480082866342) (lf 8781316788803793485836) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 102762974726248130400632900) (lf 8781695112063214223410) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140204511707358)) (node (node (lf 954862087049461892) (lf 123155906297886) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638441930791) (lf 8781388847497343172622) (lf 34638441930791) (lf 34638441930791)) (lf 1728667) (lf 3359035)) (node (node (lf 123705863954577) (lf 123157785346106) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663171) (lf 1062940782262845478) (lf 1663171) (lf 1663171)) (lf 16443613413) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 10939990040) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 139651399532616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165191) (lf 1044932980823097394) (lf 13893165191) (lf 13893165191)) (lf 15638257833)) (node (node (lf 110512261111941) (lf 86871082516496) (lf 110512261111941) (lf 110512261111941)) (node (lf 1053944579064422562) (lf 630578718380752904) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405532684431) (lf 6494019617145101828134) (lf 131405532684431) (lf 131405532684431)) (lf 1675403390463279156)) (node (node (lf 88520417992845) (lf 11677319196) (lf 88520417992845) (lf 88520417992845)) (node (lf 105564995961000) (lf 738667308863750156) (lf 105564995961000) (lf 105564995961000)) (lf 1827033) (lf 3408145)) (node (node (lf 10330573028832560988180) (lf 109962840309806) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11511056563710617616408) (lf 6494001592850987663380) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 1843423) (lf 3375437))) (node (node (node (lf 1409392645) (lf 13087653934) (lf 1409392645) (lf 1409392645)) (node (lf 127005338443943) (lf 1004384090159480844) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035209) (lf 1071971071261786192) (lf 128107132035209) (lf 128107132035209)) (lf 15772246187)) (node (node (lf 13624254603) (lf 105562780467216) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349391) (lf 7674584199774221926408) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388905489) (lf 9002812842170206535722) (lf 44535388905489) (lf 44535388905489)) (lf 17114783987)) (node (node (lf 114910844690577) (lf 1144026463994478620) (lf 114910844690577) (lf 114910844690577)) (node (lf 8929061900174174208146) (lf 792710503989641228) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 6510288921) (lf 3522845)) (node (node (lf 10671579283) (lf 123157382692916) (lf 10671579283) (lf 10671579283)) (node (lf 1573044) (lf 9002812830075578630164) (lf 1573044) (lf 1573044)) (lf 1925349) (lf 3359063))) (node (node (node (lf 1006706695) (lf 12886237248) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174537) (lf 129756533358700) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 765702100767555620) (lf 44535388872717) (lf 44535388872717)) (lf 140203773452495)) (node (node (lf 112159850864778) (lf 7526983234382605828120) (lf 112159850864778) (lf 112159850864778)) (node (lf 91277957943850287122137102) (lf 8781695088973470040072) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085524113) (lf 1044931877552980016) (lf 123709085524113) (lf 123709085524113)) (lf 17114816747)) (node (node (lf 83418980840614172431630340) (lf 8264979101420431556638) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 1062926485121646604) (lf 99517816152213) (lf 99517816152213)) (lf 679963) (lf 3506477)) (node (node (lf 10551960982613777367054) (lf 139650191573046) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216672815) (lf 90170691403812) (lf 69823216672815) (lf 69823216672815)) (lf 7315726437) (lf 3211625))) (node (node (node (lf 40134926082057) (lf 15033983072) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 122606955511850) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 8707664933691781955620) (lf 130305886822541) (lf 130305886822541)) (lf 7449747505)) (node (node (lf 113811198697607) (lf 9371810764144247308312) (lf 113811198697607) (lf 113811198697607)) (node (lf 3288719401) (lf 765699906978791436) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206597) (lf 134148203724856) (lf 134705007206597) (lf 134705007206597)) (lf 1040449)) (node (node (lf 3691192343) (lf 100066832859176) (lf 3691192343) (lf 3691192343)) (node (lf 135252212596902) (lf 792721505279934484) (lf 135252212596902) (lf 135252212596902)) (lf 9224371956932425629850) (lf 3162431)) (node (node (lf 123708011454617) (lf 7822320312737077985344) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681115941660810297348) (lf 93469226287146) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547813) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 123156241842204) (lf 1597575) (lf 1597575)) (node (lf 1026919682362613922) (lf 123158993305676) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 44535120437257) (lf 107762877497400) (lf 44535120437257) (lf 44535120437257)) (lf 1049465172316979368)) (node (node (lf 110512261243017) (lf 98965710602256) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288686629) (lf 7674485120582419595272) (lf 3288686629) (lf 3288686629)) (node (lf 8781650092016033906830) (lf 936839987327336486) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662549)) (node (node (lf 114908697059465) (lf 12214255644) (lf 114908697059465) (lf 114908697059465)) (node (lf 32439284441139) (lf 9002749775282748817420) (lf 32439284441139) (lf 32439284441139)) (lf 2023635) (lf 3178773)) (node (node (lf 84122774184073) (lf 116559910174766) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104751532957909018) (lf 8707628896098669903892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1843297) (lf 3490125))) (node (node (node (lf 4630814725) (lf 864791194952532022) (lf 4630814725) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 1004392886386851854) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8560226109437932765320) (lf 1071986464424575084) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906717924)) (node (node (lf 13624500363) (lf 7600977371862391160848) (lf 13624500363) (lf 13624500363)) (node (lf 61026184060943) (lf 765686707202113544) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750363153) (lf 7674728333653995716650) (lf 53331750363153) (lf 53331750363153)) (lf 16577781943)) (node (node (lf 3422724115) (lf 15033171996) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 8707655913298387664908) (lf 64325255864371) (lf 64325255864371)) (lf 1777877) (lf 3473695)) (node (node (lf 12550627467) (lf 102266795671606) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956091) (lf 1098959680723943444) (lf 69823350956091) (lf 69823350956091)) (lf 1925351) (lf 3359067))) (node (node (node (lf 10134560903) (lf 13423108168) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128485) (lf 950356289404665892) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827885064449117683724) (lf 6567833613938326896676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1144045712696983726)) (node (node (lf 25840603766799) (lf 92369177608216) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524477583) (lf 6051198665889813790732) (lf 97318524477583) (lf 97318524477583)) (node (lf 1008921229187940496) (lf 1062946276330946608) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1144052310303654074)) (node (node (lf 117110136283283) (lf 7527136360068471586846) (lf 117110136283283) (lf 117110136283283)) (node (lf 16443154597) (lf 9003074034455920082956) (lf 16443154597) (lf 16443154597)) (lf 104576584825608356753915930) (lf 3195187)) (node (node (lf 999887088878043286) (lf 8265042167208377647162) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1581121) (lf 1062939682751217700) (lf 1581121) (lf 1581121)) (lf 7315693637) (lf 3482023))) (node (node (node (lf 79791760605869319544422404) (lf 5829855753602429288464) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104984289417) (lf 1062972119417978928) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707800064226900869260) (lf 936838887815708708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 893009)) (node (node (lf 7600842263877932630150) (lf 9371864807339775852568) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362477615) (lf 87970325970956) (lf 4362477615) (lf 4362477615)) (node (lf 8117540287063797563540) (lf 1071986461069115448) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3195139)) (node (node (lf 10268893319) (lf 109962437656616) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558581) (lf 1044923084413141012) (lf 35737953558581) (lf 35737953558581)) (lf 6510321693) (lf 3440961)) (node (node (lf 1008911880453079192) (lf 8265096213702441074752) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111478853765) (lf 1062942981286101034) (lf 117111478853765) (lf 117111478853765)) (lf 16040927463) (lf 878307490117713936)))) (node (node (node (node (lf 1335443) (lf 1008895937332641822) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 123159127523406) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 130852622024760) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7449960491)) (node (node (lf 7379454317793767399558) (lf 9371765723749927010320) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7315218469) (lf 738678308946083848) (lf 7315218469) (lf 7315218469)) (node (lf 5436465229) (lf 6567833617236861780010) (lf 5436465229) (lf 5436465229)) (lf 16443416757)) (node (node (lf 88520417976457) (lf 927847081589604380) (lf 88520417976457) (lf 88520417976457)) (node (lf 92487031319406406334308386) (lf 6567806579146423091212) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 2023623) (lf 3408153)) (node (node (lf 972865490711134356) (lf 7379517383576880857140) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 16845856947) (lf 792714902438805524) (lf 16845856947) (lf 16845856947)) (lf 1013431976714764496) (lf 3440975))) (node (node (node (lf 13221568645) (lf 864793393975787578) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1071979316391034894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 6567788577942053109796) (lf 1663051) (lf 1663051)) (lf 15906668748)) (node (node (lf 42333143965709) (lf 8265069165716397735952) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637770743823) (lf 936823494652919816) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085573325) (lf 9003074050948594499626) (lf 123709085573325) (lf 123709085573325)) (lf 16510779624)) (node (node (lf 12013756563) (lf 6862972508620426952734) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 8707664920497642422284) (lf 31339638464533) (lf 31339638464533)) (lf 15101272217) (lf 3260709)) (node (node (lf 1279072873654468628) (lf 105565330604086) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 35738356146207) (lf 8781695095570539806740) (lf 35738356146207) (lf 35738356146207)) (lf 1990891) (lf 3375457))) (node (node (node (lf 11208351879) (lf 13691543628) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061833) (lf 116009483042852) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912724082829) (lf 7674638258362913259556) (lf 114912724082829) (lf 114912724082829)) (lf 7449976937)) (node (node (lf 87420906365067) (lf 7084360455804573614104) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971431) (lf 666609714423037964) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990867) (lf 1062947375842525234) (lf 1990867) (lf 1990867)) (lf 8523735103)) (node (node (lf 117110136283269) (lf 9371864810638310735902) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 1071944681774759950) (lf 1499191) (lf 1499191)) (lf 1810587) (lf 3408183)) (node (node (lf 88521357598865) (lf 8265069188806141919290) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953452704) (lf 792724804620124198) (lf 12953452704) (lf 12953452704)) (lf 15906709733) (lf 3309941))) (node (node (node (lf 92918464454791) (lf 7600743184681767469072) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044931881915957384) (lf 1098994319501459506) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100949364644900102929465414) (lf 1062939679261179940) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13577299093589848621104)) (node (node (lf 26939175854089) (lf 139648178307096) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477585) (lf 1062937482385784844) (lf 4362477585) (lf 4362477585)) (node (lf 729159) (lf 8781713142954398154832) (lf 729159) (lf 729159)) (lf 3318163)) (node (node (lf 10671546503) (lf 139649252048936) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558553) (lf 6493992585651732906004) (lf 35737953558553) (lf 35737953558553)) (lf 15101305045) (lf 3195205)) (node (node (lf 352291) (lf 7600977402648716738632) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 96767761121328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911047) (lf 13087408144))))))
set_option maxRecDepth 524288 in
private def p22564 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d8a0a8c11901462aec1018d4f158a0f842e68219042e0094021804715222a6c14c82a715722b240a8862706ae2af4566863d0bb613943a545cd9a9e2b141f0811901462aec2e685eb0bde2b2456682a705362a4455c80430c3202b41aa834915362af406884e5006a1d2e22586b707e11d263f287548e8715a423c46ff8dfe1f7a030c0610a491c6e1f184048df7019429246f98bee185a37ac7d30fb91ade34087810df61f7434846198406010c10a45ff80be08ea247c7e50e850b161f28061091e17fc20841198662028c55d820302322a6c023821d0bca17ac6a28ac6846b0a6c1cd8ab8844f188c312856e844b05e41ba42138b96008c11a85cb00461adc0c183748233046455c82030662352a0a8c043152200240518abb04060a9c564839b061d049610185ef0d0a0874005832c82332afc1a18acd0662028c55d82030bde087402182991521028e1018abf044e2a6c0518331066a35241a18125157a2ae4566824104ce09cc34281ff0bde2acc563821d0bea002c021822b065a2a441c9835f15860b1411286190e8a1f9c3a540a3958604640a88267024a084c051415184ce049410181ff04022ae455e82d10dea08642d685af04720c8c0a846f5800e002411d85b70521084e133812504060e4c1098ab905a2054414685af00120862109c3950ead0546168828e824b353c5628203042e084c10a40a3844e2a6c08c82671a9e2b1437c8acd09ca176c10181250012004405182190b5a17ac11d8ac9055a0b4455c861d05121d2437a871a824b089c08c82671a9e2b1437c8acd02a2010c54d84e50bb600d41f086950fba1bec3c083f1154a112c09280ca82a32afc0a883610eaf0d2455e41519522089c08c82671a9e2b1437c834915362b3427285db006a0f8455e81370c761d5437a87170efa054406183f08df3046413382c7840617bc1ab82168233089c54d8abf04062acc0fe8119159a17bc561836706ae085c10e824104e600240058043158e2a442fa82c7058a08943a286f90e961d5c30c8ab90c76353455e463b826e0c7230cc0a50512186430e863715910b1615c82c515710b1e1c9822b157a0e5455c82930c4e18ac564865f15950b1615682c7058a18ea1c6c38d13431d543f287608ec72ae4313863682332acc55f811906ce2b0a23ec3e3009617c4200443d8b7e18da187c62705250466559847d157a089c54d820302321394562804b0be20d2410e411995660c3c1398ac70bea174412081fd13421bd43a18225087a0ab40298a9702321d8c37c87db0d29046655f838d07ae04645524d478a6e13ea4d0c5d10e371f6434a430f844e2a6c55f8d4f158a176c27289a1158e0c3c34a46ff8dfe1c6a187c2510bea07f43ec87db0dea1be43a18763044a0e3415683d7061d268623e8abd040617941a482168f971f943a4447d83fa089c54d8abf026e1a041b183210eaa1bd43ec847d1a9e2b142ed84e50d2111f655f836303fa1a041138a9b026e0c843ab86f90e8a1d5437a8761048209cc56385f5087a0e341128053154a0f5c1568a970233046418942278406011c1138ac90bd6086410e827306620d3c1ad8ac7157a2b342e8847c8c371f9c3ab422786aa089a2f9c361158511f634082010be62afa113c47d1522011c55f8203043a08542d885cd0bca17bc1338ac7159a2acc30d8ab9044e0cdc55e813d1a02059c0b081790a72068c1ee83ae844f2b3412082270192049455242278bea00640548a97044e1d0c37a87d902ce138c34a461b8406011c681821508fa2a440568291061234da23ec631008e080c05c82a115720d5410e82151a9216c42f285f10bde099c562847708a2351c55f8ab3157a0d8c23e89a08be70904133827315662b1c1b1868f0fb21bd43a18755087a000c190447d8d5a0dcc28a86c288ef11f42ad847684571a141974213808e2a6c0218a91004a002c00483e1040616bc2d885cd0bca17ac2f78213158e2b24566845109ca0fc43be86f50e861f2c11582a1157108ae14882ad05aa0b4c1688acb152e2acc30d85f300a607f42d5822b0d020d7c1968abc9a9f080c02585f104313536342839b065d35266a48a9b1a972afc19a8343157a2b341cd85ef0d0a0cbc005821c9a93011c10e85b10bde2afc5668337157a351e1cd813d065d351633a8ac88c772a5c56580b30c560a4215dc63b0b5e18fa113c1ff00a60aec1134d438e1a35063f687309a7f01442fa82268f171f5c3c54d3d8b1e14ec26785a09a77163c26d85330a4934e62c7853d0b4534de05680c89a6b1b5436985ca9a27344c0ee8d338362008a21ec5f5045110de21e8511086d34c62a181a29a5f1fa43d34d2d8af613a40de8d2b8f521f8c3944d298aee06f42cc8d278e4e1fa43e04d2588821152691c449092d348629d858f098634842ad859e897b16442048443097a124a690c4090b1e130c2494d1f8da21b9a68ec58f099216042cf465d8da21a2419742958c560a5232dc65d0b6e196a68dc7310fda1c7268cc54503451fd639c87c70fe9345e0d583969a2b18bc2b741a5816a0a4c1d1856e833b069428a819c816b0e8405a82929a2705ec0d781dc9a230b8c11f4d0f860a12cc05f81069a1b16340d48d089a1706cc0eb4d098776341e0b881ca9a0b2b2c5648665157502ae05580af0add340e2e185af008e0872680c13d0659) (ReplayFast.packedGroup 6 0x167e2c7859e8477081411d4239840a08e211bc205046d13f626d84fc89ef136c27b44fb89b613ea1ffc3e307fd10061f184008927164424945a78b1e169a208c3e508210a3e103828e8527081c1494291840e0a4224ac591092912462c88490892f164424b46e38b261b8a373c5930dcd00be0178aae865f0824197432d84120cb2195c209065534061048d009c2305e468c41db8b2a076a0eac59503a9075e2ca81d683b316540ec46e98b261ba2702c53b1c090c3e103830e8f0708143c14d1d8a7634720eec59503b9383e0e4855309012af620484c5087506460b7852f0b0e06446cf8abc9c1b00e404c412b8256027a6a5c6b31a95382e2c884090a4938266de87329c0f067c0d181551b7d35c62ca8d709c0b163c2c084c90b41380e35486c48f2f1f1c3cb4e018d1a06926ffc68d0d8137f63d3841a958f163c0f18ac69bf716340b681ca9bf315ec0a48d8c9b53080c6d44789898211ca3bcc7e30f1113a626c81491b1a34ac27447398e721de41ed47319bda0f6a397c77b0e5d062e2bd8149031636246c642f58e620bd43f6877307b5357e394872103151da66af87689bef1ab43624d178d960f1c68b4aa58b2a2a926fac0c7004537ce26c84e89be302fc0e04def8af605246ae4ded8e4e1dd26f5c407083d37a63cd870c86df15f41b74d3d83da34f26a9c57b1aa5379e2a286c09bcb1b142fd85249bc705346a94de18d521b026efc14d037d1bf600287bd0df937760b6818e9a0f16341e88d069567164c5594ddb812606726ecc58d079a341a6ebc7270e1d2ad63c587228e2b1dec38a471183161c843884ab1959e2ac41248ab48f371fb43cd4d6f807203220c9c2071add062e0c98503031536e62c781e31b713756390877689eb136c27a4dd3817e12840834abb89b62aea6e8c3b907b5373e28a85230d8136ce2958db281bf05d42ca81df03aa068c0cf80df02a636fa3a9c77b0ea537360a481be89f3136c27c4dcb9b12063a0abc15f02ae008a6e4c595030206cc0ee4dc78356051c0df436f817e06f21b6c36d0a460dba6e2c1790a72067a6b3c5951acd370e2c78db89b83024c6984dbf811201f4011475f8ebe36f63f487689b7713641f584e68ebb1fb43ae4db98a7e168a6dbc64d0d5d1ebe3f687af0a151abe35786b30b951fce3f987a18fae1e826dac06b032136ce0a4818e9b6302fc57f46e58b2a1b446d286e49a2f0c5c68b44f982ba13e225ec0e5097936be2fe86169b5b1ab43604dab80d606326d4c5e5042d342e2ca8d0a9b4f14b425b85989b4b146c2918d0a9b47039c25e475789b61d5a39dc77b0e7536862c084cd0b41367e3e187218fc61c826cec6ab0d4e172a6cdc59303ae15b43724d778b0e06b42cc87bf0fda05b41e48d769af335e43984d998d9e1b342e54d978082058400c80d09a8f136c6a346eb8b261b443754d9589b6160c27c4d9389b613e227ac3f309e936462ef86369b1f136c27a4d8d835606fa6c5c1bf1b131c9c38f4d87835205b456581ca9a37346c0c740a182da359204fc09f000e02826c2c5df0c2d360e32686510b95360634c869d0b9535fe0a48d5389b2354a6bec545033d35ee1bd836a9af31fb43df4d778e62072a6bac5950302075a6a4c5451a9135ce3e3872d037d35c60d880df03a9357629584d91ab91de63e387789adf189c14847eb8fda1faa6b6c0fd037935ae35681811ad30c8c1b84d678302342a6b2c58d076a06b40e54d6386160f7a6b0c4210f4f1e9c3f487869a9b15146a647a98fc61ea26afc7e90fdd3576275818f1ab71e9c3f4871e9ab31b446abc6a91aab164c3724d5389d635463d487e30e5206fa6a6c1e102ea067a6a5c5f70dc535260bc819e9a8b036408447278fd21c9a682c1790d6a0dc2566c1a91a1a2b2e0df8ac98e621fb43924ac782ea342a562c6a915871a7c55fc5370d812af629785989577160c1f984f68c0b18143018524957318ac32b4ab38da22a9635a86e4871b0814302838c952f01040684a918e921cf2516c5e70c6d28ae08880c881a70d340d240cf819e002406947e18b6e18da3eec545034110f62d8843c8ec708243b1478385ae17f413685fe8ec704f41a9822a8eaf15fc27c47558d5a1c0e2a086150d851bde1f0845107e111862b780ab08c20342379c7bd0f05118e23184710add1b1e09e86bf80820582187c0ad061d18fe20680228be70f8427283ee8b9b14d429244058bc2185a1ecc04909e6059a1c6c065047908d638187e0834b1afc28986c682a306dc0da802282331bcc00240a38dee0012017cabf01462aec01785eb15920a6c55c85af04060a9c54880ad05262b0c11a8abd072617bc5668151048204640d283d906c20e320d2c2010d0217cc18f402f81462aec31e8a9b080a0094017803515222b142e68ac90536069455c45cd88de18fa0d2c0a3040628ac51680ad01a211bc0d244058c7a2a6c0518abb0406101456482a705362a4455c8043015a08740688349157a0d5c56680ad0146080c5158a2d0eaa13942e6475588962b242ea80ad0232028c1018a2b145a1adc3a585cd958a06962368461034a18ac68244058c7a2a6c08c82030b9a2a44021821d06ae0d245668abd080a18fc225846f158a176c35b874a880b138c2728ac507c611bc202474b87c2176c27283f08c7b080c0238355043917360518abb0532)) (q (ReplayFast.packedGroup 6 0x1cd42c68e349de32ad42104e3581b2101c380854d09011a1e203870086570cac34486871aa934ce26a84d3157714d455d46af8082011427b46498c92101c2208e35090d142e3d0850a82ff05ec0ed81d902fe34ca045c6af0dd101fe045807f00453bbe0218ebe81ef02a407b4eed9b3e36ca775cd991b6f35546db86e69dd315a42394ee783660762772c5150a4210e2771c2a5189d05ee0d7817b03ad3b860bd8d0a9dbf0a8c1548ba29b97051c2bb8dcb1b8d38ce220820e9a2712b422084071a25388625684411c4238ca76ec0e303b13b3e2c08ece9db702fc56a4d1b829214ac0d48d1a920305bc0b689009db3287432389989daf038c0ed4e599cb2168c76ac5130a2a366a72cc55f0aba39646aa4ed38a76133c2d34e438b12101c7214ed1835237ea767c4cd0b493b3606e8ecb9d5e0742273c57907d6139a68dc1711a36385a146c28d05260b8436786e29d9315746aa4ec78a2a168a762c0471d8717bc10e47f182da346c6fd45fb8af211046fe86711c6510b632184070fe1109621684250a4917e62fd85f90a493b062568d609d7f17ac10e418f82de063a75ec9c912c60f44513475f87d637ca1b5c16f062e0f1c3528d170ebe0daa756c1471d5935e639381c08ed7362c0c6472d8e5a1daa0b4cd791d4d05960b4800b02c90ca619483230d413aee29e8dac9adb05b40d4852b029215ec70f84eb0f4a1eb46a0872f1ada072275cc727037d00163b880049d6f02cc0114eb585f20422759c48d09a93ac631582df05213abe72484829d5b0dec0c74eab815a0a42706c0591c193aa606e81c881b7101c06d84829d4f15cc2cc4ea58a221242751c6530dd13a866a08e629d3f1ab46f086c51aaa1ba434e8e9d8bee366274dc6a91aaa1ba46f086c50d9e1b342fb85e10b953a661e481cc9d2f010c10e4e6181b239841074e958c2a1b12749c0d9039139760d68e5c9d2301a40c84e8f8c9e192c2e547bb87d605343dd4e8d829a37f2683c1a91a0d38c60d481ca8823104429244e789ce38c422d4e8b8af2349471884e69d131c946a0879b1ccb39940e44e879ba6199422c4e858bda0ff2741c44708f53a060bb809c9cff02a40644e7d82f2068a73dc55108b139e60d481be9cef11043c24e758a46067a739c5ed080503b62038de281d303a407680228dc3017c3704e719af21662737c091033939b604881a28d170ca43454e6b8c26172a38dc5f10e3539a629181a29ccf05d40d14e658a0e1202731c3c5035a385a730c553039118e631086388fdb14cc3f64e5f8b0234e26cfcd9f1b4d35861f585791ac237ca72ec3cb1bf5396e02284009cb3148c0eb4e57880e036472b87da9c3f387c2754e578ef2107a72ac53b0b45394e2b4847a9ca31e543954e4f8136393600981609c971b446aa4e498f421cda723c46b0199391602080c89c87142c3c5841e9c8300640b047a788421e9c27347db8e6a1e7c3ed441d8a0e107271fc44708e938f601f83fe9c77179c3614e39888a15ba71bc53d0b3d2af60b681a90391025604a85410c2a2af271ac7f308fd38ce1f58df308a638c63ca87aa9bfb15e41f58dfd1be51fc638087f1090d38be30386c29c5b17b42004e2b8c8e120a714c53d0b4d34fe2a984808dfb15f40a48db307d634fa2d5c6fd0b55389e35a8d549c4b14ec2cf4e238bc61002710c65f08fd387e6ad818c9c3b08b41ba40d1815a034270dc57f0a66167a707c62b0525381e02585f10439378e220847e9b4f15dc70a4d9386460db26c3cd8f1b26057c2004d7f8a3e1b126bbc443092534fe6ad8df29a5b08b41b6445d88ba15ba694c5810b3d344e321847e886f185421b4d118bc60ff23f6c57f0b4506461c081908fd300ec01f84f68fcf0fe46c747e5808e13ea3f1c45308fe1e6c3c747db8b12383a3ebc5391c0d1f4e2bd8de28f9b16346c347c78af635fa35bc3370d6d1ef62ca8d128f77136469647b98b0e34a23dbc52f1aed1bde2c38da68c77175c37b4201840218ea3bdc2531a7d07362c681cc844707f411146e1840a3442190c20106410c7e100831e863b080418e428983fe0a221f6c3e107d90fbe1f083ee87e30f841f844818b121202275c4d909d5139e26c84e683a316340e841c98b1a07220e7c58d039d121e2c586e0890b162424344838b12121223fc58908fd083e2c4848283f707ec107476d8ef61db2396c7c70e59028e3f380a28f6b1f9c3ed477f8fce1dfa3cac7d70f291c4e3eb87128e031f8c38047b38fd21eca3c8c7e90f211e163f687b48ecf1fb43b347518fda1d423b8c7710f091c263de87088ecb1f4c3b247198fa61c6208cc7e502311dbe3f2876e8b571f342d545578f76155a3dac7b70aad1ece3dc85568a171ecc28547b18f6a142a380c7b10a15001638080049c3317d4114c1fd0451385e0b881cb8b1a072a70ac52f0b33161c2cc4e1380320cba27ac5350b0613d26fbc17503ad34262c68d089a97164c6a54da18b1e3682691c5451bed1d2e01a874a8bff08142ff422b841208aa092c3510249347e2c98d1e955f1644691465d8412197214ac20705290876101821c8437080c10d43fd87c60ff2201c3e308051a2e26f868a816b081c05a414189c2050210bc203042d08661018218842b080c10a423d840a08f211fc205047d0a36103828c8b4b163c2d245a38b1e168a2d0c58f0b41) (q (ReplayFast.packedGroup 6 0x5e462381a2876f0ed41db48bf80aa00e404e407b896612c424f88be80f313642bc87b2800301e4000807a9e6b05e47364aaf82f23872075c0eb155d3cbe410882300453b1e0ec81db0abe3b1a4a5c18103b5168626385a10a221454249856b03a91d7e2bc875e876f0ec41db894a9be315f46f8428d81660a32756c16f1d593b062948ec09ac314a46b04e798aee39e2644c59319113a6e2f68e9a9c1b09ac70644bf8b0212fa78cc1751e313c7e3158f1e9ae700f46b94ed783ca3b5a31dc53d1bc100c6018863a9b7f05d46df4ec58a663cd272cc1e91cb10d6e1ad8ec49e2f05e47974eb583de1fb26dfc1e11a15173626d85cc8fc711043f14d7180d63ad264ec1df02ea068c6b88dbe991313741f285450d521492623c51306e52ac6319886084bb14cc2bf8d8e81cf0f9c2e083e50b76131c0738492848f091c558825304ba311a5dbc5810b451b5e3548f388caf190c1e88eca89231b5c2b740e781ce195c2484b8d97022edc1998b8c959f09c410c4247959e32741238c889dcb3b946984dcb9a5e32c41528ca09a5f0a5c14f8cd09903164c26e83e50d6a372a3e9cb2f168e0a6c59040d38b96320437886ed01a61f4a54dc2731e9d1ede0d6816881a7214443a86a915861aa40078021002e21a469785150a8a15044088859096a034c4118d551b36206c0b186e90ada07940a481dd0ffe026c0358a9a81a715cc6ac88430d521edc753882d0f7e3504731883b06e20dd4116861701a534be4348d591086164c35484dd07ca14946f0868d1eb2208c78b8f570ae6149c764883b1cc61ccc6a08d2f0f7e13ac2cc8143096a12ec0ce885901261ffa78bc82310d2356442185931eb607ac76487ff107612ec78b4f5b9036208c0d688690f8e20427acc1751eaf204440d882783561f1a3e9cc810dda1bc42e588270fa53d5629b84f69d93151426e83e50d5a372e0bc85248fa71bb400784dd00420f9443a881b0d5235642c98577065e210c0d587d30a6e14946e5814302c206fc0bc81750e4a20ec75088229b971aa40108d59065e210c3e9853707c63b2427b47d3903606ac419800f0042059c4348527029a2dc43e9833716e5371e0ba8d7c904f172c4288875104e07840f5859309ba0f9435485450a4a1b040bc81951ab20f8c41187ff1036210c350883b035215dc27b8e630b061ccc43087271be1209e41381e50ffe20cc408881b1ab212ec2bb88431a4f369c6938dc6904f00846ac832f1046210c4198811103605b429781470aee1f346e583c9078a0e1c416883b1a5a209a0b4c16903953ace0c0837495373acc54d4f538a823a527a8c14d0af62b32671c5451bc1320643785ca889333b4640833319c5038607084490925388631c86350c461b8a6fec4070afa14c41f581491be637f43d2879b1c413cd62bf84f69d3713cc2014e6b8c1e39aa3e3c52b0f8d18a62fb86290b9529e629e8e9a947702cc3158f3480bf017c5368a79058628ea543c51b0a1e1b02454c5ef0d81227e45483c5113d20b6416882f0b9529de1618a8684fb08fc13e477b94b229dc14f8a6c83fb07f43bd4e0d824238327a7c5e5008608627a6ca75054e2a0a548ca9103f53d2e0d68dfa9e93179413a803d04313d161378f449e8f3cf44fd4f458bfa3d0e02c823c9e832674376899a9e7f180411c4a718c862652157c0590475017e02f82ae947f17f411d47f58fea121a51cca3f14720b2c5384a3f85820afc51f4f3d8dda27f22eec5dd14d71a0434743bd87820ef41db8944863f180411d42b7872a0d8418f42b38de21bbc51442b180a208a2157ca71055e28fa02fc5910b2a0ab415882b3056e29ac51c805f015203e214ac0b305293c8e34f8f229d4f149c7534f3b8c0217fa79cc5450d890b7605982dd05213cde214847c9e6b0b841484f3380ea1dc4385436b86f60daa798c53f03da3682797c53f03de067a76ec1e51db93cb60788dc89e571a141964cdd970e2ecc63b833919b9074e0e983de97570cfc19a8c56970f2e1c5d5833f18d92e1e1998335170d3ca6794833f066a31ba794cc7b0672337a4ffc4b1094e12d44ff403f8856178c01f84029e4715140ae8d951e4613ea273c52909cd3c9e2ef8e3a816304ec05880229de7017c7794f258c261b0a791c6ad02f23c8636181a1080300fc2f1842b08013c7e16a82909e3b003400d80c89d5718ac7554f1b822204a424947c98e2a1f2278cc1e103ad3c5e73181698a4e05a278ac0bf021512fe25f859e9e2717bc10b49199232030c05e88a29233221c06089189af335e43994f1185be3c1a787c0ab1c893c3638f872703753c2e69381c0991b3154646829b18c93c2658b8c8d054e3192783c62b051d3c16046808300453c0e14f8b789ae709c410a4c4b989635cc14f829d167d35ce63782a11615312e6568c4b05522c7a3adc16f0a5e372a1a3c3471ae61d6a5d7cbaf1e06331414b8c6e9e070a6c14f8c5699c300640b34baf995a327c1528c4a975302ac35780c897032ea45d78c7306862e025d7c341067e2eba5d4cce117520d146334f019e022c2c14b8b2c9e030a7414c8c569dff2c7c64f82a318953bf602081668dc315f406181c2838b180437041bb8376152c0e24efb8092008a77cc20f0a8e166277bc047009613da77ac5bb0b821962779c23f0d661804371454d8a9a11fa71ac7370f42) (ReplayFast.packedGroup 6 0x19442f08d9892a706ac4a94e179c72172a058c1e30a7e02c43a34d698d5a35a2032c0650475380e29e8e02816302c40eb408582ee021469847398a7a1aa435e437786ee1ce470b4e2d8afe1fa47164ffb8d3a3fe62ef81a49fef1aa43744c2d889a105c1f647598a7e169a347cb5b179e0afc5e3438d8252033a11ac1370d020c842ea8759046a1a3a11ec5fd00c70e3411e80630a4919ae616866b0cee30da616cc2f0cc230b27facad50dfe2bca7f9c011001202727f8c011001202627f7c137029d0c8634083209fdb0d8c2d44feb848a07ea7f4c56d03b9063e1bf818e9f6b079c7694e25899e389271fc1ed1b8536d62988db48c7f07bc6e145438f3635040d48fb4890b131c242404d8126150c2c183f31576132c026843502aa18fc0628e3e9d03067c740819c8dff04dc27286810d27053c37f869286a70d4c6804fe78406081413c4e518afa285a0e1c4591ca2070a6edc1eb1bb53f963e481069fc70a0413d8059047d16a62478749056216a41904d9b83c205d43548d9a9fc31514058c1a3033e015401d80b09fbf39bc048863d04f13ede27084db02cd13e629c84f88c5b18b41494e1d8d5a387263ccf550d41093662c8c79049a3102732cb83067a31f2705cbdb16d613945e844118c0a10426f4c62d051d374e0a387cc8b431e6c6a08e648b2337a46e945558276058226fc4db09bd1426705859109bf137c35044b7896e3eda242c0e50b42079c2ad855f092614840ea41cf839e073428385090aa6155424287f38fe6121a743c441094203642be80bf0352072410787330e6e1e443898e868e8f05d40f181da81770f843a287470efe028c38483ed017601d27eec00b00120e6c14985bf065d327601385cf08a206be20c83ec81bf037c0d78c9c8c5f18bc1484fdb82921fc232ec65d1aa93f6629e85a30aba355a7ebc18306e1103e0a487cc81df03bc2074f6382f21ab47ab4e618d6a3a8a5d4c37707b51836308860d1b3122fe3cd8d411f711f9e06c8d410f361ba43208e608d631a6c29b87e6877b127c7b143b7877a0eda2d0c1e70b411a2e358868a8ebf14a43af410d821a22fa32bc1710cad17ee26d8ba88947128c2fd4e35894a38d2324c49b0c913a362948e8c8f4f14a43d346fd8a561bf23ddc5290f75387e2958e1e9bfb127c6fe4f6f845a3dba7eac3511f531a143504d7f8a2235fa107c0d91f52083a205c60d081610ca7e9c6f113f13f461c2837b137d3f3e30086589f9b17bc3504fcb8d561b127e4c047043908be117827e9f8f18343624fc58bce1a821fccec307f20872193c32706e13f0e37689b09f831bb447f4fbf8dda2882207c443081d3be625380dd0c8e3be40e749ed896a27b2748c4bb1d21365629b8d94832301bc0c84d3f8f36350406c81cf039a141c69f40e1898a0382455c4b5097622aa27bc47b08ee110c26a43fb87f613da7dec0dd11813eee3bf87ce9f730364730ce610a0e120a6b8c0d71ae13a660d68e989f6f01ac0844fb58882399606c8e649df31cdc6a087a10f7e3be274cc0d71d3127b625389ec9cd3144c7344fb38c86247a7d8c14909d53ebe3908ddc93d712d425889ea9f5b00ac2ec81fa9d37012474d4f9587763e527d5c5f108050f060238214809b150c0ad804c877b0f041de4d659a8235927d4c7a30e7607227d3c4a3080e03747d34d77898235da502c4b5094e281205ac62701693e9e1e486471d953e9631887d305420a9c6504e2b880e38aa7d1c4cb07e611d27d0c16d02e223927cfc2c305113e7649a892907d624b27cdc8c3116a0fac45d4f9985ee0c1444a45478a8e07027cbc57d018607024cac99501b222527becf7d03993e561df898287f30fe427e4f938886130423c43f7817a0702026c3f70fd21abc77b804c91e30a441d240ed893603b229ac6b506e902061f985350c7e020421a487f90fe12ac25c88f090ff21ec251887e891312242924f8587d23e12744c0d908823a240e04f918e5e1e8a375c6b50dd51e6625980c10f323dfa7c7c63315fd3dde29d8f769f1b128469247578a661d5a31fc3e50c7d3e2e257810a8f33041c38a87989f131c340844f87845a364a7c2c1431d893e0e29986af1c593e0611682789eff12cc060863308b13df66a181069ef73a3c3714f798b1a110406c84a11cf6072428287b30e653dde261859e956b2ad40c64f75893e03747b14f73893e03740e88e491ec51246220879b0f0a14146f143e78b8a17041f384908a17344c203850a9c5b14cc3ab8e2d1d89388e319830301822cda22dc6270525115e22b854708b510e62138e22881b144c28a8370810f10340438438913f03642404899913e0f2c1e888989ee330745bc818915513dbe1b6837502fa0cba679ccd119e619a467b4f6d9e522ed45c48f6b86662eb22e6c6b50dd1143e287856e843717bc10d440f881e125a2c8c591081217327a5c3c91e953da606b82f1020d3d9e07281d881c310240704f65892a125c20484d69373035c0e6495385060e621dec3bb076a26e21dbc3bd076e254a7b1c6471c6539ee22080d90392392424045498a9239ea7b0c2930b5e08727afc3e509ba14927aec2d90dc532366468f5d054a0a5c65f4f5d99b60a7c6544f5b9672139456d4ca5994a0a9c14c8cb8994b33641508ca49ceb144c73a4f5995ca2b5c1528ada9eaf08241028372988f)))) (q (q (ReplayFast.packedGroup 6 0xaa457782a517d200ac5508121019e00e406484470c62082c554847309ca160c4d6438f9e06048401c8a49148e082c1c78a4f019e0324225846508d200640558aa909ca1d2c35b8beb073e1a221c7c12100723c0c19f80331492291c06780c908ca11a40558683075a31e41c9839f0bc22fbc5f5905306c2096c548820086430a9414f8be905522bbc0158aa1024200e452485d90c62291c10580cf0192112c00c816702c2138c2c1818701560c842328aa9006e0fc41d783ad0f020f5c1cf876517de2fac1b08333071d0c8614f82a915de00ac5508039054a2fa409086310192033c2238bf320223fcc13b82598ce6414a015c29f05522bbc1528be90bb218c4105806700560c84554870704b23ccc6138b6d00823eb45f98c2d082e1bcc64e8741019e03240fd8019088e0d040b3847309e22fea7d6c0410252033c064844b08d200640b3816109c614e41f881a31b1e1bcc0bc87411e5607ec1998bea9e67082c38382590c620c84554802b00ce0a7c1548aef054a2fa42ec83311f5a1cf43a086f3185a2fcc0948d3107da0fc40d7841309c62fd47998b6d00820d6406480192097058c7348de69e670cc43a58bfb0bc20d345f581371fda2f746d7c26d1b5d34c622580ce993b03ec088812916ba2fcc0278f3318590c86318829f20b232741908f0303122fb2190c631053e0aa45779059193a011401580670bb2082c82d81fb0e7a1cfc37a870706422fec1ac8d3086431d240c3905706962fac82584e302c604d4190836117dd415e0c3816502c2138c09e8beb20971a043484c9d853e0aa457780450056019c1528be90bb218c482b8b6d2096416c0fd87410e123274038505b866234c4527834117d934c602284f31d36059c0b281731a61415e14f82a915de0a945f485d920ae0cc46135057808a00ac82b81faa0b309645f650578e821c2464e8071209703ec02280cf1cfe11945ae810117e532760278b5d145702a45154c278416309a619c0770002013c07d8e7f16b9309e3838189067e050c033819d11c52aa682a8bd08e0f2f3414f8bec804b3c4c1ad85ef1d863a5c1208025009600f43839043155240241338c9d17ee2de4613904b18663dc45f381ff014a0f842fa805100ee1c142478119056204dc1af8125182132761508b6d17e22fd45f68bdd083232740c4805118731dc438580768e0f090456a904115fe2be4544900904ce175c57e8aed15ea1064028818900ee1c1c3bf863307d9293e5fd829f1871291e523829f149d4156613829f17e13c0e7818b6ca0a72fd414f8c32a0a3138c348504f96da2fac5f684e50d6e00c2554caa905422a82567c03d159d41362df86a09f772fdc5fa8bf117ba327420c85f51f75412e6198419184d41268248aef052e2baa824c2a305322f1a823c2bb208d13b631e8357208a1a8463c84ed1ded411e82180cf20811a26344832ea08b0d5c7615043a0860a9c1508be8a0872fdc14c8c06a0832bc457f829b15dd16860488d1885ff03640d480bd05fe041c2a3c70d0e1e16843938546a07f079c4a547bd81d21ef281ec1e71acd37566ea83da9d2b15043568e94a0770f7c3c181a4a06340c43af50399aea15b4552494b81c6252a68dc3bb06fe346a81bc57b02920ed43e650358d5a151469184050d8107460b886a507a20742819c407094a120a6f9c1491be540c63d2879b01d940be0f88d389f6315ec7d8502d82be40926afc1471abe06ea815c69f1b2906f62bd8149037910ee30a843aa05314f40f485a68e071aa438150279bae06ea812c43903493e362be80bf1f19408e2a280dea04307b43ac501f833a39d480ec42f1e7135860d28de70c0e358227cc69f09f10dbe0a1836ea03717842fc86169d1306a405f84a11d1140662a28ffca02f1a5c34d8d8293730efc4dc501581c63b9a7bdc5410d523784362869d0d3218347bd43f58a821b12063c5e30d7902060b98d7c809b031c2b5855f09962aec7d1804d02761554062808102ad031e2b5855f09960fd406384748877150421d40b182ea02c2809c209040a0db22c8c6ed12f906be2e981ae890311042c88480a023160c1f98472a01f03c437185690ada125c29081dc87230cdc1c8500d8d5a151469186c10bc23ea2717c0971a61054e0b981531af9358673a8e690286019c6b0494581fa063249fc33319d524f613b819c83a338d40e843b39c5e24fc4a283b3127924fe1d883b9127d3e563b8870b00e538be1da8f94872b0e545e44983854231223f0c5ad0fc10e565f4829d15e10ae61ca82b906d2260a70fc531031d1e2e3568ac28e47101c2c4853109b205242bd8e1f031a1a3438e87230f5e1e2c3518e2f1bd53cd629f81ed1e69402e5598de91e0e1b8a804c2731b51401e2a086168cbb1ad432e8d048f4f12bc1f587a69d97101c25280d91d95401679c85e119c535962818d650e49377e2bd8dde9b87151435481750b2a078c6e185590aba157c29286e7058a0752801c1e30eb126862a28e9487230e444d08320a00300a42e8841909ca0fbc7ddcfbb0c153ffe0f481d89fc31ab41b84ecd9a92384401d816686531ab40bc83710a8a36b469185e106513aee2038ecc9c130f247a58e0912a51d8e7f081da84df15140bc86ad0b1e3aec0f78f170c7e1d6479c8e110ec6156421285e10bf20dcc13786169ffb1ba46f08d550d8a) (q (ReplayFast.packedGroup 6 0x4d6340877d0e920adc5e74073808200b42eb80fb02522f4c20b8c2d0f021dc437a870b00e6061c8288162806f010451580050c3a059c27180330efa1f2c01b411981f604a4039841717a500de5ad80a7006e0eb2019c02d0bae30b401983f0822307fc053804f0231001601685d707c207fc00c8135019204440948b5b17a6029c02780051859014e01a802d00ce19c42eb802505420a6c10c8c0515fa306c0219045186a014c31e83550b621864120826717ca0894607833706c608d40b28d9702c2138c225813507e216a43be423597ca306c6078363186a0cdc03383e91dca311c4cf8417185604a406780c908d200641058166844b04f468081611cd20892029c043208a30d460d802d00ce0fa45bb819d03120d0c2728235181e0d2402942358bae1bfa10cc035005a175c01282a1053618c42f2863d0432410457a8ad520120624198835706923fd458142198bca18f401685d700863d3c74b904504e60cc41a48bff16de30245fe81890dfd00d6338802505420a6c10c803515462a2454d8aa6806b3d2401e8c0515fa306c8228d73024230d41aa834916ee00d4607421980562a7c015867117aa009414d8bc905422bac10c842f045319dc5e9421984ee0c82105c5391b1d065e73a8f38819b13f42c180ce80a7351c470403589ca00d42eb86b71a620fc201bc68f07260a22019c44b071a2f4a012cbed006e2fc42eb8033082600ac5e3863100a600945fd80cd042a085c023803d0bca2db45508ee517ea0d0c132818911a50096066802480a7090401b8bf10bae00cc209802b178e18c40668197004a40246b9826717f62fd45508bdd0bea3eec305900115de1f3c5b6804300a5065e0158bc7006e2fc42eb803308260334318904317d241040cb8e96833f00d42f940cd833e0d5401a8b6c806f00ac5e385f1006e2a847a48acf019900de5f6802b178e353c01b8bdd04ce09a4066c0cd17d100de0158bc7009617c410e83311a9e0904019841300a200dc5b68029031201dc382820106922faa100c1371fd900de0158bc70be218f2019c02b178e00cc550803704020904139826717ea2f745f685cf0bea082c5f885f10096100c10e84e3066208645fd8229069e2fac1b186950562123c3ec4229809617c410e82190806365423e42198662012c2f8840309c63a6c1a88b6d17d600a40c481371fde3fb438b420b806e00ac5e3820104e62fd41338bdd0bea00cc550805117da0904016841904160cc410c8bfb06b60d445b68beb031204dc03b8fed0e09086619884190b9e40043058b6d0f9e0d3c3da8a6b17d5082e318802b178e00dc1008273004a0692029c77f00a5067e1aa835716da2fec0cf85f2840300dc0158bc71a9e2fc42eb820117ea17948048f4f04322bbc023835708a22db45fd819f0e9508060198aa100562f1c6a78bf108322fb4132897683f701442fa82530451067e1ab8bfb09ca0d245f586b717d900de0198aa100562f1c318904317d2410402180371e9e353c10a8bf517e20d5420c826316da2fb40ce818911a900de0158bc717d200dc31e81978bca033633a8bf480a700b420c83ef035e138c225816700322a5a01bc02b178e18c48219041008641145fd85d500662a845b68029006e2fc423e8fab08da138c1fc833106922fac5f681370d0206243494037805209040158bc70c62410c8208043208a2fec2ea84e5006e1dc43858bed03121adc6198beb08320d245fa85e51d2d00de014802b178e18c48219041008641145fd85d50be610645fa85e5043a2fb4198834903121bfc5f5403380562f1c7a48bf5006619d45f4403380562f1c7a48bf50b9e00f46b98acf04e217bc2f88bfb17e200cc577834906aa413a019c121046900ae152829f17d20aa4577802b1542048401c8631006600dc82a80cf019211945f9825904ee10ac7f9403380660cc41058707054a0a7c5f482a915de00ac5508121007229242ec8631148e014c5b680c9002203345fa82771fe63fc4218842f0402065c2fc8bf30de61d047f58bdd04760b643318bf8819b18c4019829f00a62db41ac8a4f06962fac198820b0e0e176412d81fb0e7e1bd42ee405380660cc41058707053e00ac55082a915de0a945f485d90c62050c0cf873d0e82123c37980cd20a6096c0298413053e00ac55085d90c6218cc33983ed17e610a482a405380a60c821c7c0110191014e1358bdd024200e406480a916ba014c70c836717dd0c860908039046b3fcc06440cd8bb20a7c1528be905522bbc0158aa104161c1c0198331033e1d043798121007218c413b80cd040215147404201853e00ac55085d9041618c4209842b085e2aa45f9844d07d9033601c809f1fe2104c21580cd1552112c1f6403384161c1c152829f17d20aa4577802b1542048401c85d90c62291c1908f0300660cfc1c78bf3046a0804554844d033e1d0437983ed082610545fa86bb04ee3a0404f419f824200e40fd8feb0482096c5ee8bf51e8a01647068179013a10c40cf4201867e00cc10081fb1fd6096c5ee8bf51e8a38346e2803e84030cfc090803914921cf43a480cf01920eb423680ab07260e7c5f78beb06c2080211ac63104161c1c52786310bb20a7c1528be905522bbc0158aa106420e3c781833f024200e45248a47019e0324344846d01560eb41cf8bef17d60d8411a4689853e) (ReplayFast.packedGroup 6 0x36407a88610ce6201c0b684ab1d261cdc3d087131a3a0282339c5810a7a163c2e084dd004200742dd85b31a3a06e41f386a9044617343628ef50c2e0c1c116829305c915d6430853d0b0215d433987f68aeb160469c81f10ffd0bfe42381f10ff50286422840700d6120c3368108804b009440880a10cc2163c764883a8143219401280a1093a198440885750a7a206c4308f311a521ffc24c82fe8aeb1a5471f9021099e171440d855d10b2343437387370c8215d234ac17110363a1c3ff4673899a167a2e4c6cb10e9028601280a1102116860ef85a0814302842e2c6ef10e9127600b801d001e008479740a182ea3222012c5c50b9216cc2e085bb004a034c0c38225014221a429e86630d2902862cb816b02de19cc35486ef0db500960c38823004a089440d903710d100960508d410f7e0ed40b6886510de14bc0128861103640dc2bb81cb10d2374c0a1902b1065009624e80248db721c441e81810d111ade34987c68d2b20ec40d837f04ad1a4e346863a844b0f8c00780211d8a089412e469183521a3e6c58ddc8d131ab433944fb8d3e14e427d468197022e3419a833918f919ce2c7853d1ebd198e356859503023d7a330c5c50b9216cc2e085bb01a519262b285630a49187630e82a3053a328a30ecb31052e2c8a16ec62705b9186e5868b21053e2d1a2ffcfe50b3112de3e484b68be70aa462c45f18aee349a1a9c16d06a5177606180bd1179176609380ce85af0b5c2ff45d7844e36422e8c04706aa08520cfc5d10832067a2eac5ef1fa9173e1a4839b1ec111663c284588b531a346b04567965e2c3414b8b2088ab030c060888485d71e5422a41b19e522ed2031c1e50b2a038c80a8edd1dae0c2c17585670362145429180630b6e180414982e885d7079407190151dba0c2c17282eb0362383a2d0c1750b4115d63d080ec8a9f101c7464507848a333a100c6b5040114160ab8d32862f05bc18b8d7a89f7057427d44fd82ba40aa240c0d9060a3a1c283848088b31e3c22c42db85b60f7a23fc16d1d0d11f60678af888c31fac243444d8d4a0f3c324443183023872214c4870fd61c3220ac68d1d151046203864301b23abc749440f80d6036472b87db0c0e1b143518e350e02153c7494403870a052c6ee43ff8afa06a42c58441094239ec749820f0a0a1ccc36d87b287f314c46d540a3814638f40ce43f18b0218fa1c8c4a51cad0e360f883de8717131c81043639dee3b0a1a9c53100d6395a1a8c57b1b990d3e2be80bf035235e468443218df6104218fc1ef1fb108a60d480d704510c760d487c6839706a473c8ac903950bd635286cb1a2e0b163b48486856f34541d242b18d0a0d4a144cbe504b62f12143c287199a325c1218c76850f0a1c62f824b18850a1e1228255192506366c4818c84eb0dec3ad427383ca0f7a138c03b1c9d09960498dc1010a06740b98efa84c715dc0d48e711bb109661bf816f04af37e4129cd891b6506be01681ae846b07ac736422985f202fc7be42258d3e0582111c017004206147af42198c260462100c18b1aa9076629b86c4839b37546da418b8d52150430686c4829f326412b8c90826f140c2cc4135899611e208cc6a91fee3a746aa41118d524062066c2c503b9028e02483fe80ef01a40c54073835214ac7ed407183b60764291856d1aa9014e2bc87a680970bd40e6404583ca35d201bc57b081d00d62be8e888067116427f866108fd00be0358722805706a43f840258aea1662002c6211459000e0228460800300ac01282a100022bac0018bd105362f24002822880530b6418f400180060094150829b0002300457c8043208a2a6c0d24001804a0a8414d802b0be2012c6a7863d043a41141208331069200bc5788bff18122dbc5fe85d50d0204dc0008c030ce6301413a826915462f7c0c4802904020144382871700ee053c20984e31f55000602585f1043a0cc46a7824108ca11f438d8f37208e104c2718aa301f61a440c480010e121f7a017c04b0be208741a48d4f0482411431e82a1159e099c019802f000a2a2457a8b0315aa2bcc01a8aec805f30646068c31005e2dd45f1803586c6062409b83908067353c13382730be22b3c025821d06920cc4120863d0ce62ddc6078aa718362f940c48029040201443828071097201da002c12908ca033a001c03500ce19c401282a1053600ac0298bc915d61c1c5ea800516d606740c48003178a09b43c18b5b00662f4c094831105b219845ec4033809e00b42eb8417185a04047ca400380062dac0c482a115d60a6c5e4802d0bae0fa41f08051049e00cc5e98417187230b2019cb6b031204a40198bcb006e2f6c70580cd0686238201bc5e1019e1a142348c788067093c0c48137066a00cc3b0803680072dac0c482a115d60a6c5e4802d0bae0f841988003069a17845e5813700661d843be8c2d17a604a4067844b07da104c6d78bc5049e00de0ff805106c60e2c1eb8313055a088c3a2861b01460a1c18e403382222d6c3c18bc5049e3fb2001c2a115d60a6c5e483e91c1600cc1f48e0b06622dac0c482a115d60a6c5e4802d0f021dc438c870b029e000c47d81190199001601580530e0e00941508aeb05362f2401a803706960d645ed833105362f241508aeb008228ac5ad804f000a00b403385d717961a0403980cf089604d41f884e32095))) (q (ReplayFast.packedGroup 6 0x179413f444388861e223e2cf05033904de38687131a821f1409b81c8907b14f425f482b8da20e921b9c72318c6329c14e8b3686430c841b947318e620fda147c291016e0a3c0db856e9053148c289812f025a068a40ec81d1052313c1508b0e90530aa414f8b22903b2d3c63f829d1969205630d82a105523132405c80b102a33241998c64902b0d0419b8c569017335462c833b1981202673581a4900f078c6e348039a561d7a3fdc00115fe2fdc14e8bd68ff314dc29247f7802e196477586548bd717ac31e47f583ca3d9a045c6cd0d9e360c04540f79cfe001c07b47f1878a00da3f7c0071c991fae0a6814711d11f7e0048e408fb714dc32e869b0d791f6641f8a788a6b14d42e64191896a06423ebc14b12411e063c08dac8fa714543c08dce8cbb178c2f08d8e87c70f8c64481951ea914d629a865d1a0a0f7c09e8029805206723e4c4bb0b31124624887248def404c41c44b7896e1bda3dac6a91d451e9e1e482288f3307ac0bc8dc08f0b1b441d646f78aee1bda3c1c6a90a7a18ec3c0c5e10d891da634d875683af05d40f181d68ecb38940f945019022203c53c43179d5a140418b47618de227323adc6f1126d1d2e0c080e303b903fe2a28dac809f013c07f80748e9301047db450f8a1a143a3a0c29b0c7a2b6239fcfa50fa60a64658473d9f4a3342391c72305460a9c14c8c508e471c6c5898297164d1c6e14d82a5160d1c5e15182a714c51c1e1a0893e8d63179c26f468b8a5236ea344c689096612c44594689916212ec5004229896608a231fc0b301e509ae009801901e500a613580288c5f0c1417b88928bfb3d6c59945678ace17f462c8299189917f6151829d19410e56824839487fb265406b8fbc818f0ff474280c680430c0c01043ef88320fba24ec40709390bd61e382f48a6b05e429a45cf8a5637ca2e2c5331c59170635a900a8b771aa480245b98a86173a2d9c6211b21166e2958fb08a870d247ee45078aee3942073c0e7002d02de05b862e8947160c3584213a026084a250c3030f3112462c48490893b14a425144518b063e8a208c57f1f050d561aa804702c10fee5648df085c71aa480286d70a8a3fdc1718653002e20c47fe42e3905620a408c42618d5617f479c41d98b5a16e4355860f03b21a82050c5770141096e01c8e7e84ab1b4c345402980b200a2115c2e31e7504fe1a6839d027e08aa126c58307f5092e2688bb709a9090e63d82a71619053e0a78243049a092c1288c60829f09840a7825504b63252130cc41187a0984622424384860924283436986d2319a1ffc5af20990f965bf8ad7054e2e22170cadf15d20cdc56e4079867201e214ac2e105290ae66128c1117ee0ae45f342ff81ca3b9a11ac653201d07462a281e11ccd041e0b3802302ee1f5a012c1790a7208d2010c0bd020d005e00b87170939005e00b80251ab221d200bc5c50cc221942e085bb0db200842c081d105fe005c2cd86550b66170431a8643156233fa00bc661004216041f2801709a238a21f2c66103a200842c086d910ca17042dd85b303e2195431a86430e0d005e33081d1002e02660f88ed2802f198401085b30b82160431a86d90b7619540e8871710ca003c00e801701ea032c04c864307c62d7c61b8c291602036422887fa813314f41f1800f07ca005c0f7859b01310bfe29e83e3001e0f9400b84991c5207c40f782ff013310cc04c843485ff0ffc17f84a510a50ffe250849b0ff107462e288508043171442886610a7a2194817863f0b3e089424c8021102a230c40581a902da074468e841110a9074640a83ff10b9008640d8661205e1ffc0d4800f0cc218fc010822502c614f42cf8499002e1c5c00e902f01ea21940e888610a8602fc39281bd1021074643280d903521b6433085c10b76347432a871b1012104429481d102d61a24401471b81b205243218b58804b0094421471987a21a943fa8d068e2f1c5c2e2c0250b8a356442147178cc2214472c887510ca190c2d985c103d234e42c086350b76396432a8707956230da04cc61501311c162c18f548e0305240c746ff82da06a475446fb83663ffa37ac1f10fd91bce0f88ece8db715dc6e642ef85060bba34ac1eb07bd0bbe11082ef191d077e0ef81751b811a066f888608ce73b141ad825c8c3b06b47d345c9954a06047f44575835615dc6d380bd1e15137634f84f4890f1a045c08337067639921f3c1e5129506e630e8c5b189e0a6458740a19ce238c203cc33f18150096330802510a2028403c863f0b02218203cc0a10c7e157c78c858f1d9221942c4844103720c7c2e4881b035601e4399849d1cc620ea0dcceb510d1028611288690142003c010801d002e3cbc432802510a206e440d853d1cb2172433184410b1206ac03c87ef10ea20ec32183c70d4a121a0dcc02510a206e41c9801d002e21842c08d3903d203d433941b98a7a07c46d088608143009443280a110a2204434a84410b1e06e40b681ad038e14f42c786a90de6088c2ae85cd0b3e190424c820f0ffd06e600e8021038e0e4c0dc81ad09ba17241f385710aea1ffa34ac225038e07c48178ed30aba1bcc2e488110d2a1b6a379c53d0b1e1aa471382228db720744358dfd10b51a5622081ad0b123974399873700f21e8468988548aeb05b47bc40a1835a071c012839310ca007400b857501f6) (q (ReplayFast.packedGroup 6 0x28240b68e871436130c2de47b58986169a2dec045142a0aec067863316a504ae0228a150e5a230c2de812b16391ece3198db082571cb4461806b008a28542578413017e230c0228a150576033c41e863316a62a4c183812a8b7b16f44b1472d8d4207c43968ed314111cb635081f105e2011450a857d0f6a2c8c7148499098e286c32d858908821cb43218a5301da1e743d1873b12c606a46fd86dd0f651cb64b289990e5a392457e4b2383e2285472583df0a26169c15d812901863e3a3dac6a103e2358a226c1e901e23b1a178c6a10f6a279472c82f103d2011450a8d390abe1134590c8c3163b02fc589444d83d235d44e48e59144e12147698edd1436282422689968f6b1a8447d89e512c605b40228a150afa2c744618e870f4e286c4cb87b5144e3974399872704012c764b1816d03e23b4c7148a09098e286c30e8d63132d2c4e15d80cf1f1d2c3e3548f271c412c1e0d481ab12992be64b187a7132d1a863508ae995d2288a54dcf6509a520f615d80cf0c660c0c59b472d93321bfc50e46a1926a279447d8a23008a285420787270f8212c46d345358e5a254a207c1ab1f2d01162258045081e0fc45114029805214d2207ca9b1cbe103c54d8d1d1411199e0d286a70d41103e207883d1535103e54d81e912c62a6c2c08e37093214f40f888c3143623ec0b685310b1a101c2074353897214c403580d906a6199c20f4a9b88960114511441f8972101c819879f0f461de438a841f0cf60422502c69d023116f654d8996802b14f453c86a90f0600542de8205001a080c3628617013609e22bac1bb0887375c0854045926a01147e944358b2a3d8c7649022808b011421a8443142900a60bc86b506ea34142e683df069600a2221cadd0aee338c36b8d9b0b7629d44b185750e66350439387bf0886080446144438aee39e40a18ddb149e210c50486171ce614b42db8d4b0b3218dc2ae8443140929d62a28f6319022be242cc28314e915d64e48e6312c508060d583f6808b3f4c02284350b2e28542ba8add0d6a17346aa8ea30c9a19442ae85690f0a005c8098201011636047fd81a5045a178c16c847308f60f7c09384d48aeb2b7447d86a91aaa15b442c8edd118612ec2ba48599fee194c47d89c91436258c25383c510b101167e98b07008a10d2178c6cb144d011656e899711f61ad46aa856d0d9217345878181008a07741ba88c301aa08ac7a982f0961f23ec7048962960f10d47e989c9132e2b741e182830d520e4c1798d551bd22fbc1ee8ca296070f0c4a94afd81ba38aa57cc5451d3e211257acf1f0ff52bce806837095e30c2c34a4aed93920f344cb4ae99ab22b72178c99714120bc425b4add8dda289a56ac0c51be92a9e3548ff71aaa194432686cd154d0bfe0f282fe958308344384aa9817a06ea21ac6ed144e35644f2426584ca10d2553cd8110112a8e18180bd166d2a8605e8ad4953f036469f8f88864f0c9c7664a9b8972035c6b88d4315792a5e5388a210c8e2672538c64514e1232603583850e22042a3f5cec508ca386a3ebc7eb0fae2322548c2a1158120565ce8cd5067a330230dc8151962186c14e8c7a8e0f2a3454482a50e0d2a3619983371e112a265858c57054e31ba527c1eb1cdd291e7808efe9467159c4058333066e293a0c4cadb151a0624597468b8af21a2a129c1a902da094c0de48d994662dfa1faca4707e90b8e17188d89507004c003816694fb330463382a519bd26560008c1c82ff03a40bf43f587ea3162021c0410086121a17ec20d05fa3162435c86b13291c8e0008a750e46301a53ac00117ed1c8e14b8bd686e71c8c1b94a73807a3d2476181a494d70a9c64f4a6594ca2e54659833d195529965328b99066a32ba532c343066e2e4a531cb91054e2b6252dcca916560a9c65f498385362d5a39fc73f05320a845d1473f95b60a6c57242938526150c10e473d8e7e1cf21b1c3631b1d096e1e58036845b1ab46e78374823f08b413c825b023e00e469b437386e6296c154898294b72c2414f8b1c932b265462d425b84f20b9408f825a948f372c5234a4f962e0a6462a4a47989a0a6c63d4a3385120a6c5c442818502291c51941b1854a3ca47b581b094930a9459f8333168d291e52382a514fa0ccc5414a4794ea0ccc53942819e9a0a0453282a714b10a0619982a914f9025e04b8615050128063468dac90e3051c43849ad935a28045ce83391981280619f8333173526b662c8bab16fd267e00c800b019109461288b30932b335c14f8ca292970024670493f815a2a5a474c33714b5238601d816091ab0cfc51948d3817a0bec5844893848631621a2c345173a0a5c5ca42938b5e16c47098292910b33bc5d8834518e918f62f2863c90e30e1c5c1486b90d631fc14b8cb490d70a6c77148658bde3a5a430c2691b51217601e821490b70a7c5d143f59a5e3282144cb9717220a945be4251969e0a9458742498d520fd2122c24505122f82122c249183609145ea4249849209445e6485982da14bc050423984720db242acd930dd60c8c11cc6010471214e0b88f728ad715ac0da83d908f508e611c823b0d6a3f5a423cbd318320ccc60648458d521e146aa484383d602240ce47638b0614dc6c743fb87f6341a0f0c1e102ea1d8c6fb483f8b063a0a3c4c0411d560544415409183d602441868fdf04f2) (ReplayFast.packedGroup 6 0x1d7a193c1790d5a35a419345498e520e247d7449d890214f402981310b1a15240f6838b1da61bbc2718a191442283c24e83eb028639bc4bf837d0146305a2c6c6ef139d15262c68fb50dde286447f8549141d163637788ff1a3625a22a8c52b0e0115260b7837f0df914062678c2e8903014c15944038d5a05e457943b3817e409c68743978c123b021b2c529080e38d444f83650aa20e5a1b7cd0d0e661c9c1fb435d880636246ef4329877e00da108c1f9207105fe2bd8db31ab6173a0bdc6b51d6503c6078817b002e05fa078c23501e2148c0ed41638f821c9c6c6407f8412003400f820302c60d72029c07f0422014c4224323829a1272029c5450d52164c3c186c500a63d8c764811882d712642558d291425014e180863b0d323564191816b06521aa42a286c51fee17dc18287830766355436780530cb220b425f822910bd0ca618086a90a8a1b143c18821104604620b5c63b0d321aa43c183010af613141b783290dd1014e2a2855d0b3e126436785650d521b14303863b0d321a343c18593090220ec6cc8e6b031617e44b789c102d601b42948e5700a6271c25f89c2890306a42c685451a1a05c439987351a821c9c6de87730902005c25f868089031b3c36486a90a8a1b1431d86991cd6062c26c8df107b60df44bc897312ee12fc1cb852912f60d943434329835219043298329108220e443183b502e212ac2408ecb10be347442b436f898a0c1435485450d8a1e0c41089511292208c19481ab07621b9c3678e6b12760df439843298ca6005c6c1432386461aa42a286c50f061ffc3fe8118864707b47ec43018a8a1aa42c981751b86400c6dc85590a4a0b7e2128d7e84b3366437342578f0a2a92108c6f10422211212ac0ff0d1a03b2108c07f0a8a1aa436086c50d3a21b4437811881db06a42bd81bf1aca354a05cc6cf1cd501fe03f80ed0a020f5c05c81f31fb102e60be80b91ab23e64108852d136d08460a4852b02de0dfc0c782570e42262c3bb8dd082fb14f435481810cc63d5c53c40b99ab21aa426282350dd219443268017017220e453c40b98a7a1aa46aa855d0b3e15a400b86e9029214ac0b7837f031e37bc12b871f0d1a210439387390fee06ec2f1860d0bbe02e423d84d081db03b40be41839bbe37b45d440ed80fe1bc40c180ed04b22acc4b39037006e0efc4c441838de2356407681490d5215ec3748653042240dc0c14211929e22944ef81a902da2b2c74940ed87ae07e43548e4b20721bc4108407f8af601fc12a8d590a7a079c2428fb50262169c69c84990aba1b9c32082df11f223cc47a80ed080e14a41f5879f0fc61de4338841a85bf34e42ae86e70c82052429689e113b240c44ed425580fe1bc447e86f10d52095412c81810b9a2a942b686cf03ba0dd40728fce84b31aa4725821084ab1aa47258d55042215b43a5421193ce09644e641f781ca35da03fc32900fe14f409881f712ba14f409888f5206e346c6ac89b283ef14f409884c5156607dc2a488ce83ef14f409888f5206e00dc1df898480ff01fc0c1c6f112cd01fe03f817d8de223f203fc6f100fd04c62668d2880ff0f5c0fb813100fe346c4e6413187ae0eba03fc1490af601fc1df87cc80ff40dc4f381490d521bac6b483231b26404c28a817d0306180416f882f10aa09542d7864b0c5620ac0db8151063a01fc07c82110d1a0d74361878902621d546d742559b02095479285ca85bf1bac6c986011ad2145480986d10d52194c3268f5d05be005c6c083010d862dbc31e85b30e450ca619486f10a0223f2194c3290de2259c1b7854992a214b60d586b6898b1aa43748653002e404c53c436f86521bc44b38ab3029215ec4a4816f06fe1a4c6ae43299ab21bc40d4857b0a56052481b81bf0f8e1ca434687210f5237743af83890c7625c438189d685e336e42af81d6855701ac252810882b33c546eb8df082571d9472a40cd9eea392437f4045a072060435a84c90b3a2a942e6856d019a1922014c935008a165c5748028808b04ac0148dbf008a28546ac82ab02b2258c5118ebd139206a40b88b211c5212646ac8a27025636fc4b18ed3098e2bc45048a7114363aec4cb42ab82560ca4014426582ee068a0acc1ef15d104de0ac8842805304ac014886910ce0782014c045142a00a409b88c30dda02fc0958a2303de2c4a09bc9e512c600a4365812b03d6011450a83cb026e3b4c714826f098e286c50489c90c86344c35287f2826f1bb451140e1818618cc14182f305561d343a787670f2e1524581402985e22c1c0228a150afa04ac01488c3017e03844a68987096608a406b8f69079a1c3c09b89b50e4e278c1b78f1681c32be450a402993ca04ac0f582f1160e011450a802912ca26641e48add144a3b4c50584ad0eb209bc26389cb0b7a28740b88eba805304ac0f58b07008a285407087590052131c4b1899715da27244298a1a81c304ac0f58b07008a28540148a2312c607ac258886910ce265c57689c90a8a098c0b8852d1ee6282450d809308121314070826485e304ac43488670222289a095c935008a0bc409586a103d2230c58e8a1485e30bc4350812b008a06cc76e8e59090a196c2de81e91a16145437d8a150b4e044c15d80c30c662d52396c3d3045116f676c86430c8a264a095c8fb008a285439688c3096604ac05f86a112c6))))) (q (q (q (ReplayFast.packedGroup 6 0x267447f8a19019a2882108c69f108904ae37784c50d3e05f40d4857f07ae26c447f8147070a1fb470d812b03e613345078a190a6215f4347418f805e0b3c019818f0095078e2c78ec91ec629e20d9c34f02ba05420bec78b02f9063e356853d07ae1d5c12e80490fda386c35e81f3099a10e20afcd35056e172a025c2cf005e00cc0af81b30096063c2c641d782a20d3a025c04b077606a42bf84f903ae078c1bb86ef060a231a0f1c6ef1361075e2bf8e3e8097343439b87a1035215fc27c86a90f0a34e41f1863b0dc61f6c71f81d707760ddc02541d7860a3e643fe90168097190434b86a91062225c747901707fa012c4d590331342269a0d9c18f0dde25a20c7c57f09f221120afc2cf005e00cc0c7815f0afe21142c683d71a1a1cd439086ef025626c447f814711fe387c507418f82be00cc0bec6ef108a25a20afc02f059e00cc34f875702be097429e83d70fda386c0f98131204900be167802f10ce21a453c81b281e31a7c078404b9356268c4c0896b01ba0df4025415d82b60932078cdcf02b900ce078802f0066078c3f68301036500ce01782f701e200cc0be81d7031e0f5c3c583a883f31d9c68b417582ea361a0c7c18f0dde27a447f89cf03560c141bf816f07620f6c3b987750eee1d743938721062e37c46da89b114321374507418f83ae077a0bec02f05ee03c401988c311f6063c4e4817d03671bbc513418f860a27940d5853d0dde0dfc0b783b1144e0f6c35487750eee355439387210aba37c46da859f142a132450441758cba0692019c6ef1ab200cc0f187ed144d00ce6ac88ff02ea07e41128e1b0932356418281b3143215f405f82111362051c1d981bb1192035439287290e56283c6e48d210f361c843ca89cf1442063c22080328423386c34f8757205a09720d9c3051ab221cc70d84990afe136c0d98595094634741948a0f00d62b0c4d88147017a15d20fccd59118d05d66ac8a2682bb1a7c1ae40f186420aac15986f105ee03c40fc86a902ea05743c28aa50ec107e61eb8211139903c635483d701e205d41d4815d8a6e1a7c0ae836509f503c61b782f701e218bc4f388fd03560ec41bf816f07b61dcc3ba87770eba1c9c3908df105ca36d450b89af09ba2832078c2f707ae07e41b786a9046a005c4f3886d143e0ec407884ab000e0024611850507510dbe17b88c486cb13f479042ab805e0aaa1aec4fd02ba13ec3ee840103490d3e26d84a30b0634d470b43298d56367469a8e388643356415942f78dde0b3c0f387ed005e0b3c51381e71fb10b3e16782b285cb0ec418b42cf805e075c155c3d71fa6288a113ce070fc9075e562884483ab081410382e4838f132c20541a789ea185a0c1c2270c6d05de2bd859c82b302fc3dd410987d204220a9c643206104562c48e76821310fc23940ed8292039a074c0bf01cf200c0dd40db8d1a139a03ec535040101de221820080a705dc03e81a2805f045424080e700a601dc01786ef034e3e6429e857b118e036c084896881b7267474c87a701631cdc50c87a101b500be02981c70dde06ac29e88ff118e00bc3e38a01139d01de08a848101ce014c03b81df03ae1bbc0d583050a7a21cc43a80e9139e05e40588969076a03fc34680ed028606840338153096605620a9ca19097e28840b58a9e81d321d443981ab060a14f41d88183136203a44b48d0d02e20d3c39987371a8228646de87a10ee612fc68e83db144205ac1b28a0e81d314f40ba81e3100e36e473381530076157c07481d483af014c08a81a680ef014c0ef81c70dde23fc0179037139e25a4218897f071201da0e3c053034f1bbc4f4410983c605d43a381d701aa157c0d385a5093234646be8067028604246eb81be822b045424080e700a61bbc0e342558d5a2aba0e3c4e3038e26c456389691ea2100c4e741c783be2b1c0e38969035215ec1b789ce83bf1bbc46341c782f235a2032c5250c0a019208ac053022a1bbc47f411580a6039c24081150dde052429e88c706520c146e48d6b01aa26c41c283b31432347425f8a0f144201ac38882aa822b039c02986ef11fe273c46381490aa2043638f87271551036e4ce844b097e34745108a9702d6036c507402f8aa21c7c393816f029214f40dd80bf143212fc68e8a2102d600bc50740e780a6138c1ae82cf09023cc40f680e702f23cd46a48e11021a37040a180670a9209544ed8973072e2762073c1ed01ce1bbc1db857b12d2273c56681431cde25fc1be8c1481cf1bbc07381750b4212140e381ed1e622864510897f022a26c424f80e303aa157c69e8a0f0c12153a086c1ed0b1e077a073c1ed1e62039c086874683bf12140ba85450d5a10d46a48ecd03be138409e8320859f1bbc240853d06ba014c2bd89e911fe40dc6fc852b12d21ca4274848503ce1c845108da10aa228644e783eb093e40fc507865b152e1402110c6c1080a1b1208ac9cf12d228644ce84850e8e168417b83b914422a5c06a897f077a08843d18753059d04362d085452046077c73385b50406081c2e18115021a18d41b9435d80a6120429e849d06ba05e479881ed1e6a068c6a48dc100ce050c3778a1912fe0e5c507454992ba24ec1cb895a86bb014c240849d207a1bbc194c57b11fe25a40a4852b06ba26c42a48329133915260d48f8712fe15240df435d835214ac1ae459d9aa2) (q (ReplayFast.packedGroup 6 0x26e0588f80811734742c0853d0b4607a444588b50a62167c24c84bf074e223c0308899006e3b4401487350d3e1de40d2825d0c0e0fa420d8407118101866d6878b0d1a0c7401440578b0214f42d180451a3a12fc00b83dd002a07a42cf849900c2026c2988057011606241a9802b944226ac4e383d1028e0dec01541898a6225244b0840712d2250c32182f68117026c03585310b0214f42d181e90b3e126425f83a7011605b41bf80290d3e097418081a507d20fe43038ef0811725844b489511292190c35286cb078e10a40454057808a160429e85a3097e0f74030809b00d607a42cf86ad031a25841bf80290b02167c24c80bd060615d40a187eb00ae06220c6c06b0a7a1ab436286070a6212646f5878d0e2a022e05e808a8137160429e85a303d2167c24c84bf1a3a256c50380d9157a1cdc389802080c3160429e85a3008a347425f801707ba00540f48929126224e403585310c86018420f40458b0214f42d181f30136063402288050a7a12fc00b8a78808b35641d48ac5008a230c444852d0b3901166ac83a9158a14f425f8d1d0b1217a4035853d097e005c2f981ab008a05bc1a8884914f101162c0853d0b3e011425f8017106e29e22f9cd590fb117a600b881314f116261d4853d123a27440d58de1158a1a343e389ee831b00bc465818d005e222a0c6c09b0b0214f42cf85a303e6011468e8d59060a16242f4818d005e245a2f4c02f1235162601789288a9b37fc2cd42f78b12153204dc2f701360ea42c0853d0b4607cc2cf8499097e34742ef802f0bd203546e4802f13ea27f44f889bf134a162432184070a6215360b786a51d5a1c743cd854d0f5d17a64fa88af13fa27c4321853100d6107a04dc09b05ef232c017841d11dd026e2c0853d0b4607cc2ef802f0b0214f42cf8499097e347445789f513fa27c432184070a6201ac04d89f920561a7c3c58143158606944df82f70d46181c0b7879f0a9a390a04dc02f0136179e01786ad1ad61b044ea868d104d177e49285d78dde24e21d8c61d11290dfe0d4816d06a1022e181808a839b223c12d88a6831b0dfc0b783b10399026e47688af13e226fc035818c80af1fa455d805701350e6636583988b9f33442f98b2e8b970aa462d405b8576388a02bc05700b634ea0c6c16f017a14ac0a4818d03750d462958351029206322e2c4ab1a8916f6103837280ef02f403b45a58afe13e22cec8a1005e221a051c0a31f362d420a9c9fd13f227c44fa815313e514ce4d28fd111d908fe11f85328b2322a474b41838bae38ec0c1458d92b20f444df455782da06a42bd81491b1636ca2a8c1491e1a36ca084c1091b99153e061849f19fe04a45aa448b86960dc2211c48b084515265098e05140d0426394872f0f52042229dc1ab13a914d65478a91156d0a7e65b829f19f908fe11f829f053a2d52299ccbd16520aa4629423f99160a8458a409f855e180c02c8a3f047e027a0f1c02d03c514963298017040e00ca282cfc3135d140646386ed118902a60548e4684c3179c7fc423f9a46098411f438f800e0e3a27fc7dd0a463ce210dc03d043501d6028807489fb2b3c7a485ef034913ee24b84d489db15743a144e98aba394a270c7d711bd13763ad8924899b16444bf44c98d9e1b3406944a585b23fda04fc6c50a82027a24ec5e50df112067e088fc8887213c378886c887712e434444399afe10ea21acd1f1bd21b9a1fec3fd1281108e26d87f8883b1bbc47644118c662852205c697157d10160ec81a484f709ec3008fe280c30364481405d81ea01740304075804e01d208bc14b0051017602e80f480ab015408b44018976100208bc1170139100625884b511610fbe2f48e5a87cf3ecc49343e38a761ed21edc4ad11710efe488864712650ef649783eb12550eee44480d9123d0ed61da8a18877318cc49643b78c66285a1dac9db0796257215cc00105710ece05e80c311750e5e017857d13e50a2646c8289052e216a17bc25d07e60fa44f884b905ed0e260008b7885ef01ac29887790e420bda084c4d902fa04242ab404790ba0854023819c870b098481a438383ca359a1bec20d14890dde31988f486df0ccc5964365827a3bf21aec02f017a030c45643478d5a3402190cacb15790c5e6898f91037d04ae09581d6862b22bc07489f08603050c0a48d950051057e278815e85ef10741fc42e5829203a2167c8c7090a3ed45108dfd141d0b3627f87211d590ace14182cc8557332c2728cd484e3033c2c185fa846b15ec2be8a14846705240bb422984e21712065c5330afe1abc06587df08210896153871a821f043c73f42118d5a1e020f1c5d307dd06ce1598f46831f148c3e9417d8af6173a0aec029124104ae29c815c8177009c05d406387ce018a085c5ef09d903360e2827a8163381c339408b80d61294085404b8e661e747dc4033811636da017c2cf006600bc02580cd02561bbc0f1817d0afe14f40588e3f118d02c64ce83bf035208a405889b882571bbc167802f0096033409581e30d2e1a34791803302fa06a41eb83a91e4626c435681791a76163c7648f630afe14f4557837506e225fc1198231062a0e0c0c78a190afa0d1c0a18ec51b8a06840f687e9084602720c7c53d0b1e06ca095c04b01fe033601982cf005e012c0c786ef025605f41eb87ed1c3607cc26684c70422) (ReplayFast.packedGroup 6 0x77c045807d03da031c0f9889d112e22d4440814d0ebe36fc3d281f9114d031e01b81e90fda07b40c381650052077c0a4807d011634e42af8d750a7a005444e88971f360dac4538da5019e031c1d98ae283db01f404581df006e07a43f680292052126400a83a703da07cc45a88811ac20d646a641f3802a01f445d41ed83d21fb401488bb1f360954453407d83be005401b853d03d21fb469c855f1aea022c03e9029049611340f681f3017e0bc4014816511ba239447183cf029a033c57041f39322270c4d488f50c8a36fc17a89da83db077c03e803703d21fb40148015030e05240b280cf154101f600a8037019e07a404583a703be34e42af8d750ae240a429e824b057611343d9807c83cf239447380e111b901f600a89c313b6264436583c700f9022e01b81e90fda079c17881650116077c0148015112e22ec0a682bb019e18cc1d98ae483cf00dc0f48015019e0e9c04581df1a72157c6ba889d114e0ecc1e38af6811700dc0f487ed01160bc40b281df1a72157c6ba8029002a079c05f81ed11c6053415d80cf06ee2b920f6c149019e3b6a0f3c015138623d44d4816f06f602f42a8408b806e40a426181e903be34e42af8d750ae200541d380cf05761ecc50989c30116276a0efc015006e033c0f482bb077224b40e1caff0182222a0a9c20101cf2b2468340b98c66070a045c6430d960f1c10086a508c21c9201bc5df005e00dc4fe40458d3e09740ba4037802a177c1cb802f01ce02e44f989a5011600dc1b88e3f20420e2c2bf84cf076100de017853d083a051c01b89f91c36133c263802f008a27c44fa81a9062d00de1c8868d1b5a00da045c02f13e6077c0a981e709b6386c045802f008a0c1439681891319022e2c7808b0d5a348c0bc842483cf100c0454153805e27cc20e81f31c521fb44fc82cd098627d423f80448173177c073802f002a269405c84851f6a079c3f689f9029a054a05cc5df01ce0ea40ef8ac7002a00bc4f980bf0752163c20e80b9059a27e470d84d105be00bc4f8806b03d90b7e3568dc90302108a166c2f7062902e620e8015005e27cc05f82df06ba27e470d8499098602fc01789bf13ea269405c8643028e1e6c0dd8de3059a1ca21aec2f7077606ec34687290f52166a16fc41d002a00bc4f9858f0d5a06041ae89f909b6386c16f8d3a86bb02fc29e82f703761ca43d4854c83db00bc4d285331abd039e00a85df005e0e1407385a505e20d740f6838b1da627cc1d8c95913f200bc26c858b13e226fc4fa85290d4a05c4285435d8bbe0e1407382f1002a0ec4045c08b060b06a401788af07f626fa073c41d0bbe0d7401780e7060a27e40bac69f02e90c160178e250afe27e2073c5df070a0f9c00a839108361a3406183bb029200bc18280e707e22552182c02f128e0c144dd4037805e01142c68036883700bc4de895707e30f4401b43e78bbe00541ae84851f6a079c3f6841d005e27e4017814902a50ec601789f286bb107400a85df005e0d741f383b113f205d629e80150afe05d21d8c0150bbe0d741f38149062a0ec21aec02f0d1a1a7c1ae89f887cf177c01783e713f2097670d825d084e06921f3c3850bbe0ec41f383bb805e0eec0d2861507d325d41c089be87cf02fc0ef43bb805e15440b789be8763177c017801513e50d762cd87ad0e5e05241ae81ba862b00bc18a438580ae10742ef83850d5a14f4360868d0f1600bc4fc8391805e0c744ac43858a7a177c20e878b005e179c4fc43719c7e15640f68ed30a7a163c69180ff02f23cd480d41cf926224a47ce8643039d0d4e7428d110349077e0ef88ae84ab06ac12a4305835205da17bc4e3005e052427042c5858a254a08ac49b022a1e3c6924255829205f469586e0839f101c3f1418d957a0354690415d802a24b205cc0bf0e4a1e3c0dd8f851f1901b60358f8a80af03fc3568179069a0dc200ac06d005e160400a83f11c7e22bc00a853f097e0fc402b806d031a160400a853f0b3e1264010408b805e2562036c0150a7e12fc00b858107e238fc68e818d039e022c4448813123a247c3548d550d9a1b3c3c28a751c0613e448a86071cd605740b889070a5201b41c8408b802a160471f888b002a14fc25f89310b02005429f859f0932073c0c6830507e212fc00b82550d52022c68e83a91c0618ec34c8819125201b448480b91aa909566ac81cf831a160400a853f0b3e126425f83f11c7e34742eb891d123e0eec49383e7080e120c3d1873b039e0f441e98915031224320c6c581002a36e41f8804483131ab40bc825502630e141ba402181b206a405e85470041022e3f3870d0b89005600a853d0261015e498802f13e901164ac802f120500562c08d1d0a7a167c25f85a3008a07a41ee80571102005c00a84991196234447f88f90116036438680208163375c010408b917e1b7c69f40578b0214f42d180451a3a12fc00b83dd002a07a42cf849900ae222c45a808b111e02c429888c7112e00ac44e8643080e0bda058c88b0b0214f42d181e90116223c6d6868d063a00a429e8dad0d2e160435686c50c0e168c0f4888f02da347445a859f093212fc46388971182190c0a3818900ce01bc44880b11ede0ec445340b18a7a36b42c085a303b2225c463869720260f7425f80170b1e02c47c0834f0cb622541ce83d3089106262988ab51bd5))) (q (ReplayFast.packedGroup 6 0x1da431c407d806e07c40f78045004201540258969118e06a401a8df10e4a350447f8a0f031a2882030c04b006e0f740f881ef008a008402a853d002a0e9c06785dd057625a4711863311062d3c03088988097008403e404592720086025808b006e026c3f68029014600840d48e290932011406380b9098e0fac061863308ae1e3c3c9879b0f52344c3af814d1355036e20a8d608173225c0a681768043026c71480210096031c0458045006e1fb401480a3035222d42638499140e269c220814d0afa030c05c40a3806e026c3f680291c52012c022808b004201544ad80db098e250c19189608137012c06e81a9014600dc1ee81f103de0114045857d018e220444b853102da374c07681470d221dac1e883d300520e1c033889d112a026c44840dd806e07c406dc0c700aa223a051c03703e2031c01088b4808b022c063804b004200dc1d380450052136406e8e290932036c0d480e701da028c26383eb09b215f406180f511f203a447340a38096022c01b80450052036c00a8021018e0e9c26c80dd01ce03b406782bb11020ecc31980a281db06a411940e98d960452073c1a91c5212642be80c3116a131c2c58a0713b218cc22086cb08b1036e06e8e29093200dc02280290042022c063804b00aa256c07388d11ac218cc06180da81cf0fac0be87a50f36223c2638d1312c1037601b8045005200540108353074e022c063804b00aa14f40f781f1019e030c06e81a91f2e1c946a08d0701ce0fac1198b4b079621e2073c87b00c2226a06ec88d01da21da045c0c7009600dc29e801501d204340d4808b117607c437a802901ce1bd40f88e29098e126447a8a130806101c4e1865715e203744c840e787e20c741bf868d00de0f7c6d6830d12d9022e025810d01d2031c02a80370a7a00541d3804500521364294808b1c52039c47a826f0b1622ec1da89c313b6131c35281710d9610b450940e780c2096c1f889b2811707bc0f8808b10f9031e0258037026e031c05f84af02ba06a46f887290f5205ac07387ed00520b9434585a90f76238a0b5c04b018e05740d48df10e561e5409b84af017e03ec0108037002a011401483eb05ca038422b81ef06ed057609b80c7095e012c05f8055006e039c3f6802905ca234407acd610d1a18cc27340e7818e00dc1ee80f4818f04dc0258037002a031c3f6802900b604340ae81a911ea26a420180e71bbd0576025810d026e00dc06387ed0052016c00a8235074e23d44ed826f0402039e07389c2821b015400a895c818f04dc025802100aa00dc00a81ef018e00a40ba88f512ba05b44d48147021a0fe209bc04b004200dc29e81370fda00a4074815d03520fec4e08dad0d1a35b44798d4906b2100a0aec02100aa256a09bc03707ba03a407ac0fb026d03a60108015140503863f6801506a611f2063c03703de012c00a88f500b7015400a806b06fe2572025c0150042012c02d892d1a7215c43f68e290932222c26380c680b7012c01b81f11115012e0ae804b01f6005406782bb01d1012e01b83dd01f6005402d892c804303d43f68e2901c2012c01080370132015429e801511762204447816b080622741e882bb019e18cc1d98b4e81eb012c0108037013207bc44040e1809600dc04c888a809703840108055006e00540dd87ed07c6012c07a81a9006a0fec47c89c7064e09ba07ac05503760f8c0708015006e008402580bf0fda38a404c853d11a22584042901f0c8605ac4a5840301ea252415d80cf00b618cc5a38b4f15a62d541b383cf07fa0b6458d404b8fda08d4714849907c6104c4ae88f50a9206a480f864302863ae402541bb804200dc04c801503de0f7402d88f482d7407c1ac81a50d8210bc73440e18042015400a892d01c238a469c83e3093215c44818931088203643218e330f3a1e447bf40e1806e07bc4654021804205ac1f181ba804300dc0b5802101c2026400a8b1c82d70084070857d006e026402a816b03863ddc690857f01aa00a40a480df111d070e0b581bb806e038401080990afa0154460888f093e190c0d481bb112e374c0a386dd092206fa0ddc055006e0e9c02281cd005105ae010803707ba026409bc01500b7033c02d40e98772070a070c0370042061c04c80551206222c0b684b301c224c47bb84c30afe00a407481651226052c5d9837b070e245c74a890881d300dc02a8903002a0e9c48d82bb07720f2c67d40e18966110406c8643041e152c250402182ba015401b801500423ddc69085710afe0354014814912ba037e0d483208117096c4514021806e057404c80550a7a005445d8a1312ba05ac01040558116015417888fe8117015401b808b03d234e42af8d750ae21fb40148939139e0b3c0b781490a5602fc07481bb0aa2283c39483810f5225fc27586151c01022e02a807d802a286202ac055075a01f401b81e920521bec685811d03a5015603e8485006e07a469c855f1dba02646ba87ed005215c481484990a7a00541d3808b00aa037c0f388ca81bf121400b80de80ab0264814813703a21d1c2d0805481bf217c06f88f481171364295808b039e052406180e107d61d7c11987ab0aa60baa070c9c1131e03844ec41cf8fda031e1dc81ce811724b42c58a131322270c50189db080e0f3c14186a502de06ac3d8876d073101f601b81e91a72157c6ba87ed0052) (q (ReplayFast.packedGroup 6 0x37840d28dcf0a8216cc37c849d03ba0dcc2f1848d0199016e04d8ff70d523554367856d006a2b1401483a7000a005475180c71dba0384328801707ba02fc110851503ba0a3403f868d1b02209c40b403581362b140148005006a022c2e68e27014616cc2fb86410ad21b3c02280550cb20d346f0822d0a22087c1158493093215cc29385990f7e1d4402d88dd11a20bcc1e482b280b715cc29385990f821c9c3df8d4100f9011680985cd01162b1401486a9074e00547518033002e084434e818f0c22178c2f2840d045a122c1928231094a3c441ef81f505120dcc646812715aa13944ff829f190500d601a804501362b140148527000a016c46e880f1022239446888cb0786098c0b88ef9096a23e47bd88f280b72b1401486a90b26036c06e80610a8209246f082230c221a340658118806b011404d86a9074e00146aa8de91fee3cfc07483dd00b6237401a88e480b7026c0228ac5000a03a407381e51fee1aa46aa856d0d921574014857301da209c3468de11b9e15040ee848d00b503b648b89091d22222a02dcff70ae6161c0d5882700b61a3439381a50f8216cc6d38109080103a67fb86a91aaa1b3c2b68ed507be1b1418885f70fea1962073cff7074e1aa46aa8de90d9e15b432c85f70fc2069436283570a2a3b540ee81e507ba03dc1b9404581362b1401486a91d46011407088e511f223441e28171094e1eda070c09b0d5235542b68ff70c9a19447518017074e001400a8063018e0f7405f822110fe135428a81dd038a0a3403f83571b020a1c400404581361aa46aa8ea3002e2b14014800501a6036c0b681ad01ba01840c5883910320e0402240618ae6018448b8191125101860d6816d00c201bc1a840dd92121fc44b740db929224ec481816f070206ac02240d381361aa46aa856d1fee19343288ea3002e0e9c0028063018e0f7405f82210a2a07740e2828d00fe0d5c6c086bb029e209205fc56d0aca157435485930a82062c0c18203040e02fa03fc0150d523a8c26a83dd1aaa15a42ae80171fee2b140d2807f023216cc24e85e306e6033623980ce818f0b6c038409b813602e455989d481730e4c1d540a3814605ea032c4db0a6e0192051c5cd0456172204dc01513f623b4354800507d226fc492816f158a27e40228e4b0a7501b61c08556800b0014036808b8d6a0694362834d081901b600286b51aaa404c00a860f0c261322019c0331cc2005a002c0150116026c56280290146069434683570172001440f8817063a2032002c06d014606941ab834d0d3a0e9c35481a5002a3fdc783827b07ba00146aa84c90c020ae2051c0150c26183c3548d5510da132204dc0150116026c35481a50d1a2b144fb8e4b002a274c47588271245026e0458015109a212c10c408b81162b1401483a70136028c0d2868d06ae02e4473891b063a254205cc6a90d8a14546aa8ed50ada3fdc0ee83dd0199028e04d83a7002a184c30786a91aaa2104264409b8d523d4c56280290172034c03680c7034a1a3404d88271202243c48b892912060f0c05140d381722b14014807f0d1a203c065c821063a206204dc8d1119623cc4728fa103520f1404d40c7802a183c30986a90992355205cc6a91aaa1b3c7fb80b9034a1b1434e8357145a3b5406383dd04f502e63548d550d9e1b345628029002a183c30980b90d1a032c40780d28197005406988271031031e7fb86a91aaa15b4183806d0a4a3b7405fcf1d06e502e63548d550d9e1b34562801500fe034a045c08b0d52392c4ea40a3835a026e25a81688117022c4768ac5002a026c56280150e0626fc7e984dd02de016c0d583510e4a1ca43938d410f521f04731817d1d4e105c4aa408b91da2b1400a808b01371a3426e81ab0f8e3f4a045cac5002a37843818fd309ba144402d87270f823a9c45589ed03ee27aa03ec05b121e3d2c481406d8d523a8c00b8aa680b706ac36d4037806e27ea022cdb31b121b6a01bc02f126d00d617788d6804303940fb852103b500560108845004200dc18f80370a7a008401a8ac50052005458786a91cb2163c04580cf0766016c0228633044601f457f405b91ea016c4ae4045802a14f40108b0f011601b45588044811700dc01081f11fb101f601b853d004237841ab83dd0b7a29e2022c015019e14f40108de1069a1a347018d590b9a13141b68f0700aa09b4022406da0263a7a030c8f30fe2270202dc693063900de01b83aa80ab08e42e6404b9e0e10d2022c37306ae2d5c52d89190506115201bcd59004100d60108819103629e2010c015006e008402280611c521fb401480350096286402a84c713620c8c5104055808a005401b802100c200d40258a190fda00a402a81a9118e05644d8405580aa00844b4404b806a00dc03087ed0052011471484990042015402d84c7009625a407683eb0a52288447f80c301b5016e01088c7008a018401b87ed005200d402d83eb082602fc070405b806e0e9c01a8015008a01843f682350052008402a895f117a016c4ee88f7040209bc3928ea1138900d601b802100da005402280610042015450c8969118e00d451083e3141d01b604c8a0e80c301140108055006e00540f8807d00c2231c0f781f1143225a447f80bf0afa06a40e0872b0e261ca4390841302da0b94035806d07f200a433c866d028608a40658a93152a) (ReplayFast.packedGroup 6 0x82a050c3f3014102a6054840107b622ca070c60f045d03763078fca81b7199c362408381060992069cd590999032e35585411f8d031e49b86ed127102e62888521034501ce2d8832c80d32f2c19a8bcc805700a42938069029a00ac03981a9017a12ec3dc4073805201a40a6802b00ca15dc04f84bb1ab23a9c0b1895080d300140328943106620c40348187005600a42938fc3022229d417184bb04c6268a034c069005600a429380b900e612ec6d340b9800a238a039c7c30e421f0439387bf1a8206a40a4816d157a25140de406980ca00144a1402b8116356401585970a0100ae0458d59005202e40a6800500ca165c04f806900562bc47a086ed139e05c41e681ca8057019404f85271f823e8437689cf00e60dec1298eed02fe113c25384b5143200ac6d18a0e80d300a405c800500d23f043768065013e05b40d48597029a149c2bb8ddf06a21a4418e87290e4e0e1c34687a90f8213340be8da70eaa105c50740b9800a022c04acd591f8501ce0b886ed0a4e3f044ce83cd04c601cc77c84b5018e288404a8a0e813f1bb44b44071896a283a034c1eb02f23b346a4813d1fc101960328d5900e101960348065005e2752038c065019501a603280b880c7001c009806280cb01946df808a80cb001442280db01a601c42cb850100ca1bb429789cf0976367c756406580e2165c28080d301b6051c06e852f000a16540c08dc90d5a03541ba80691e82019474a86ed05f212dc50740699b9203542cb85771e5a10c47df84cd095202f417d85fe80cb14042668065013e0e1c034816515310376069807101b6165c28086ed13d212ec2f840db800a3f0a069cfc1019b00144224071819a356403e8005019a1e140f280d31aaa01c437286e706561acc07180e51de60a5432c86210571034e0028257019b00bc79e81e5000a03341c182ff202a3f0432d81e51f861bb454b89cf06f6307a066c0cd1f8200147e186ed139e09d44f440cd83ca359c04540cb805e3cf2063c9cf070225fa05fc60f0809012e153804a815303ec21d40a3822602a2050c541038d026e353840a811700141d6407f800a0eba03ec005075101de23783ee80db0014358406b800a1d22031c10702c1018628b832880bb0bb4383405b8abe15aa02bc6d5056d01561a0834480971d0411240458d56379201bc615087100ce37689ce803b11b4001400f854e172a002c015008a00144f383a7006d001600a8005036600540228005001e23f400e89cd145224dc019896701e2288c2bd8153118a07ac00a8045003a27340028a29126e012c6b1899a806721bc43681e0803b0054022800f00ae23f2007c015008a24dc0028a290d9621bc4368033139a012c4cd800f12ce096c7318719003a00a439986410c862b0c3938a1f0a3e103c0758a171b2a03bc0ab400f802a01140028a29126e00cc4e6804b13360f1c437886d001e231418180bd003a373c02a83dd16620e3c067899f0f7a0c040208b9e80ab0f7c60a830707021332025c3c70d4a1b2c32282c4806700540228937000a28a4356803312ce096c561802880670054022893703023f841a6878b006636b451181e50a8215ec4628a0d060601ac25c80768067060435683751fc20d340194045800a00540d9804b008a0e9c00280f100ae00a429386ed127227a44b489cf078a05c40e580a1028612ec25a88c71bb6283a025c045000a1bb4439887503c101161d3800500961bb449c88ff13d225a42bb801d008a1c943938d410f82398c70a89cf096a36b42a08a0e80970e9c00286ed127223fc4f48577003a011439387c11c2a12ec25a84b1094e231c5078a19097a3efa022c1ab081e06fc1808a18806740ec0ed401d8d1a1a7c4138028801f003c0314017802a06ca007c30904e50016002802f07ae005426e4005800a00cc36b8ce306b20e9c1ab8017008a00740078ff700963c742d98372803b0f7449e8310801f01140028033074e338c1ab80170b761b5c7fb8119009616cc00e800f01920dca022c0050066338c1ac85bb0dae293c6ed86f91fed005e2dd8d9b0dae1aa42a285931d463fdc00b81191aaa14942d9801b0aca2bc402e81d507ba3c743fd4035974633642728cda8067005422188510d52001479c86a9000a28146f3400581360e9c00a803313ce001404d80350146389c36785690b9a022c2fb85b3008a170402a8659069a0d246f0822d0a2208ac249807f07be01f418840358066026c1d38005006a239c5628029074e25cc48d89b700da254201ac03301361aa41d380051aaa1b3c7fb80d301d2012c0f283dd01ce193c030869d069a0d5c5168baf10d60dcc1fa8f1d06c220d46cc40338136001400a803500b6022c2e68e27014616cc2fb85690d9e00cc2e080550cb20d2c1a683491bc208b4288822b055e124c03f800110b23dc446d407f802a0f740fa812706e500ce04d805b011617342d99013000a028c01a8ac500521aa41d380151d4600cc00b82110d3a063c2f185e5081a08b424583250462129478883df03ea0dcc646828915aa13941db8cb9190a0a5c66c405b806a026c002805b002a23f45628029002a27344be893700da259a03ecf1b0ff5016e01a809b0d520e9c00280151aaa1b3c02d804b01d20f740738061069a0d5c5168baf10d60fd41b089cc80c30f740f28ff70d5235542b685690aba)))) (q (q (ReplayFast.packedGroup 6 0x2df20a0cd01065a2e545cc800b06823afc5be413181ae373c0d2801f000a00341ce81b514ca17ac09b8513009304c42378049005e05440b0816707ba020c0734137957e379c0b24131800a0e94243855f036a363c0b38efd02ca00ec01783dd0345048e51a8a55054629b208bcb7d05322b5a088c0d70fc218dc2e1862104b1007e00f809f07bd00ce19e8c20803700cc52d801b09ca298a019c29b054217f200fc01f000a00cc08b404b8222048c19a804b1721048e5358b1e82231cfc14d82a1066a2cb2032cb9d054e2b7a019c0d7013e007c1ad904500120b1c002800d00161f140888377011e00541db802500660dec42280648223035c04f801f05760014006801502460b1c1ad90450012002c01e87c5108a0442091c09f003e00141ef8117a0120692088cf71090103661cd80be81531cf4054833501a502fe06c80bf19be0cf467c40f3800a0a4a05fc0d906860cd467540a9998a2cfc14c8cac813f005407983b7013e0094019409f802a0334054848101e60edc047837b00cb031c2978507028e0194348809e8153005407983b7003e02fc1ad800510ca0b1c0668a7307ba1a5427f80c7004a14044308615006602f405484d7169a2c641b38b4281e7007c05f800510ca005406683dd057603cc2408695018e2a8c28040f381e60054066808f028e031a084c335167d03ce00f80bf208a002c00382c7000a07642f784df06b6219400a80cd14e60f7415d800d14862a7439f8ba315ca04145cb85010a8607ac0f2808b05e619f433d866d1e822eec5de8bc11a5a0a2c35d86b90fee061424440bf803e001400a80cd14e60f7404782bb034a373c2f288610c7a087474b822d0fba120405f85430e7a031c1bd81470066034e39f8b96817f001400f8015019a06942f2821d01a6373c539863d0fba1204430822d1d2e0f7404782bb017e045c06ccbc3175a0cdc5da40bf806604441bd80be81a714dc11340bf85c20a9c5ce409798fe09441518cd6812b2a2466282a3167d007e00f808f8116001400a8095135d00de00280150a0900ce31989c2803f022c6ac8033041a007c00a80370d2a031c06788d30a0100de15d801f00660054063808f09020e1c1068c7b11260ddc49f88708067007c04582bb002a033406384cd0a0e00dc1ef8097017e31ec1db837700ca00cc04f40bf802a022c00f80cd099a0aec01b80d307be025c1d0839b000a02fc06c893f0bb226b433e8b8681b3035c006810105022a2419a8a8d07ca059404d869b02bd025e06381eb012e033c28084d7015204da069c0cd003e0aec1b980cf0d2a023e00f82bb06e6005406380051b2e0a24043c147090100de002803706e60fd4067833f05121a546cb403787360422019c1470a5e1a4200fc08b002a007c06983dd011600541068037076e00946ac8bcd06f200ca01bc20d07ba0aec5eb401f806e007c18680150076023c0794037800a0054186801f017e001c183803709ae3a5430a827c806f005404582bb07ba0c34067801f001203640438037009203ce091813081b32bd468f40878a02031c21b80bd01522bea00fc3dd000a021c00f813d02c2059c29c80d90136340206cce7d04ee348a00fc08701160c341ee801501b2007c07980a9108d04de05e8b1081e73d4c2918e2e803f021c045830d019e0c1c1ee82bb000a00543ef81611dc209ac3fd8847016e3c7c24a801e81b30c34067830707ba0aec002801509a6135c2048f530a46369471787df0fde1fec78f80f3016e125a043c08b061a033c18383dd0576001400a8123090e07640988f530a26148c28b851b0a3e1ae43fd80b707460e842b7858509de021c21981370282036454d41379ab22ae2098c4d701523372091c08b061a033c1ee82bb07361fea08fc289191a0d0c1fa41159dbe3d6207ac0f50552336c15180f482230ddc0a58410821b355c28041079512041c1f24109821224fc086811105520dbc5974111998a0ccc668410d85462922084c1b11359041e19a82428203295c38b8a3081ef0a9459640f596ae0a9459c40f198da321c19b8c768123069413090071b5901ee5c782bd174900be5198a46803f01ec00f84a7095622e200fc07b116e12ec508401b994a2c92006c00d109e00bc40c400d906203c407a8203003e003400d820504123f9c07b80c90122048c0b08cdd0cfa26b207bc2030b86081c2da863706e503c637b80f1104903d606b85c70b86007c006801b0b6a084c41c80f1104a16d42e1830d0c6e081c10180f51e3a186a07acf1d040e080c1048c4b06c22072078c203040a0824106837918ea0da462040df8aba3ba206cc0d7040e3ada008c0d70022018a06bc0150cc101c60388c3b05862d82038c2c9057a2d8a012c0f101162acc2bb80650056165c04f80050a6e08446d681a9012a009428083f70e4a1c9c6a087c100e23f0406b81c90a061f2206bc1790b2e2acc35680d701b23d047df8509031101c60d485770a5e05b40a38abd1b4e04043b5402581e2022c2cb8ab30056001404a8065013e06a429b86ad0aee00947e0852f02da374c0a3876b0d2239e406f8067070e1c9c06a84cd0f820c3474a8da707be12640998591023e3d041e98070804b009407640f18b2e033406340ef86762f32076c79902f21ab409840eb817a2baa074ce0706c5039e25181a681cb0e1c17e40e38b06) (q (ReplayFast.packedGroup 6 0x241208ec0d101460b4c08e81230625028e051811d0256010c73f412b80c6312a091c3dd1795028e0178baf0086028a068c333068201b409180430256202c152829719d632bc06880b5061e0e8c231412b86660d0403f83dd1825048e1998341022e0aa40318cea824304841a0833315010486534833714b9045e02a811681033cac15880808237291452683331495046608c811b19a2331419a8ba28237046c0908335174a197c5d04121999e197c669411b998e197c66141198232199433a8bbf19ce0cd467a411999e6046419a8bbd0cd22f0208ccce50cd233a208bcb0b066e2c5a08ac069011d03be61080ef18150446233845c81f31a5c27a402382aa008a07bce0708f503d602b828e81572f0433c8ba4806b296c66d82a11671006e00d8034812f3914035894b0b0602aa007c251001e025a076c1211add03864ca800117ae0cfc1c440958672025415480f680df04541f2403781c204cc2608654804301bc4b381e5011640540378f4101da0794010865b00de19140238481011600dc1c189cd079e0dec67640ed80de28a206bc0d7025503ae06b81d680c3035c03040e981ae0d3a06ac0d715a902c606b88088133035c08c404d81ae0132049c0d70c51024606b81508113035c69a402381ae008a037c1f100de3b3c15d406f811202641c6830b0122196c18681f11c52397c0968a97186e18cc501897900de2aaa044c38d0616024432d808903e2011c47c8a971cbe0aec1bb854f11e902460f88090811307c40448091898e38a2044c38d0616196c3798091013202240f8804707720aec714812d121e191456888cb00de24a2048c38d061a2422044c0990dea00a402388cd0a560e34186890b06160bb40f8892b00de1824379892f077a15e4256863308421e1c3bc87910faa114c33f843f0c820efc2638ea50b4d011e023830d0d29011e00a80cd008e1332038ca8b160a093c58640538a1a14640d1404781ae00140068695003e07ac2a28053008e048456a81730345011e0248695003e0014185824103d6011c2ae855f0116160c076807108ee01f40498089007e39cc0d2407d8a8a39a40ce81a31bce05cc1ec40718a8a04b42658829033a08846f382b1129616dc478404780921a5400f81eb008e15a427684e9026a04b4414819d1d36379a023c0d704821a5400f804900fa3e4c0f5854500a6001400681e1008e00541858d571e8200dc32d820d00e211e405b8447103a08fc07c82cb05822d8a038c69503d6014c1208005008e0c2c096811d034639f428c851d046e0a3c038823e80fb15142db8445026a11e4414822080f303d47844063809201f46ac806280d3024403c806881232dc45b9833316d501ee0368a5f150a0cec53d406d80da23a4533406d86660d0453f4063802a01240d9405f8a8a1b0a02ac05516920cec59d405586660d045a040498fc210f400f8005002a09840888637006e18843118627009201b47e285370b0603a4045805500f6010402f83dd1456018c0488f41060e0df4266406381ae01042c1800d03ae3c3c0558062812328e45378a771479017e03d8055011610f400280491f8a01b413086370c4e188c31081110fc20f7c06b8041003e160c002800d002a043c1748f4100be0d3c78781eb0aa901ee024843d000a3f1402a84f30286005413081110116031c29b801f0b0603a431b86270c4a18843f08475093201ec2b3809101d6035408d850101622aa2075c0d7037200dc002800d002a0ba47a08a39069e04fc523833301d60b0415a8c4881d7314c15f8b66812314dc002801f0b0603a41ca407b803e10f400280491f8a160c13086370c4a01542798475002a0444063853701d2189c31080370fc200341ee807b099a0834048830b08a204b4008811d1e82361411d8071048d0246075850080f70f7400a8307061a3d0428080bd16022bbc1608af680ab035c00a82610222022c063843d000a01247e28537003e160c07486370c4e00dc3f0800d18f22aec237805507ba01ec1a781b7036a045c3e280870121045e2668221041a21c473a848081230f7400a80c7061a2a84280407b818e14746be8481028e290202ac0d7000a00342b38055027e0d3c091807b053a0a6452c407b91aa28ba02aca47135a159c1998335022d012604582610c6e189c3118111006e1f8421e800500aa01241a3813680ab001413086370c42189c0d28111002a01ec7a08131018e01546e786250c4600dc00f800d1b2a00a4015814d090e0e740a0847101220f741838d7d099a2b04240414181ae2a1c0a44091812206e436f8a288263402443082e680f701546e781a504c218dc3108111006e007c0028015026205042438a731dde402443087dd0902031c18082e1053201ea0a0c2610c6e189c3118111006e1f84045804981ae17ac6e781a5003e001400681370a260e940da80488263035c54387e1087a007c002800d01160e74098834f1a02100c0b2413181ae007c6ca8055150e098431b86250c4618840888037087a00140068015073a031c014814d028204c4238814980c2143c3604141834a3afc430800b045a0cb2098c09105822e14442834117710246573829d1715015606b8a87034a098431b86270c46044401b87e1087a007c002800d002a022c0638131069e00a40a683a502824034048822d02ca21841368b9900aa) (ReplayFast.packedGroup 6 0x941818026803b022c1b9808f000a0054363828900ee051c6ac8480801f002c0318007001e01fc0478005003a011c045839b06e60fd409386c705120cfc631867718bd00760078003000e018c005813f003e023c002808b00ee0e6c1cf837307ea1dec0168289067e053452b8029003a1c12007c003000e018c0058005001a023c03f808b003e26b4007804100d600c407d838f133e391404886bf1dfa02b40cd8195074a158c369804501d500c6020807f003e022c001800700c6002c0478005002a21142808047024e05942aa84f109e6006c2b08472801f01fc0478077135a022c1c9801f07ae001400a83730b9e0a04007805b0746013c02f833306c2318c08080bd021a011c0b284e309e213cc0398c5d055a00c43be876f07aa1b6400d4077800a005442280c6809f0dbc584401b801a0594240869701d203940ec84cc800701fc001800700c6002c047880b0036023c002808b07360e7c1b983f506820d0c52c8b7f005a04f402386be803701946464003800e018c005808f000a006c03f808b003e000c1d1839b074201ec03b8079015a0104064804702ca0284090804e814331f41528cf880ef023c003808b00060e6c031800b00c229f419d867918f501861a0833700c1000e00d807f003e022c00380630016023c002801506e632341fa806b00820cdc1a0810f175e0d9409e839f073a160c35f80e3008e000c232810d14c2040c51b401b800e018c005808f0036047c032c39b0115006e243808e800f018c005808f000a0084703807f014201dc051808b0052019400d8007054e0362032c00b0042027a00dc08f00360e6c05282ab00c902960528343066a3322052cba7066e2e6a01ac03506861cfc5c840a3800a381c03f801f001600843b140a1800a002c010809b801a186474b85af0b6202c203bc00b0042018c03b809b14b6260c01a409b811e002c031802100ee1cf41a1809b01a6027e31e81a481371cf404783430cf22b6c31e8671166901de005802100c6023c045839b00ea0b8431e807701360cdc59f86711679026e5a38671168901de59c867916ad01d603a8b41066a2d2203ac343067a2cea017c021011e001c03a873f053600bc5ab40758042001c0478a5b15b200be1a1873c800f023c14c82a7066232fc03a8b971f9216c431e8cbb000e0cdc6568d01027a18f4017835480eb0d0c658407387360e8407a40518a8a0372026c0bd060615d2015c5230a2635bc72281a0800300043fd8a5104e1009e00a88c480170f7403f40078e7a186c6588b4703fe029404784fd00e614d46788419004e0f842e9800719f20b1c1ad824104ce2ed464d805100161d1405d877f028a078a005c0510bea07fc0fd81fd06be0a140928cdf06320c6c2d5400780e633c42e9808f000a1a3403a85d1042e08545da80bf0b5a16c4003800b033e0cbc026877d07260d7c24787cb03f6326c11d82d705b22da40158cf680eb10641208267193617d430584190f9e1f443bf8709035e030403a4073800a381a02ac11700aa2c32036c2d5157101866338a5d0021017631f8496807b02dc01e80f6809b085410b800b00e5012e01c8041033900f60c980091d7d00de28d80608057187c0538f9e80430d6c00290451c0e00f4010805d006e00ac03b8a9c806f01b45d1402b86b60b1c0028021005617547e6805d0b7e026c822803d0012219404780150bde080c516804b01520414148809f013201340d98501147600dc00f409f813e09fa02ec0050056023c00a807f108a0282015c0051c0e0d6c015404d974619b4055404b82122b92010c07f004217bc318809b06b6023c0028865009604947038015004a3ea438283b68043411401e80051c0e0b1c00a835b0bde080c346804d04fe01fc04c801f01660082026d045001216e431882c7011e0d6c051402b8e0a0132010c7050052031c02e848100560c7401040b3808e017204dc005108a0014432807706b6019403f904500121cf42dc82c7011e0f7c04d80a384d2027e7588118813700f4002827f01361aec7e6824d013d026e047801501360286014814d018d01960328bb480bb001443280150a02031c18180bd00b901de1ad80051c0e01b600282bb087a1c147e2405f998a0aa462b405d86b62b6c047805d0d0a2cb419a8b2e80bb00140858fcd0b06013600f807e8087028407c804d01d100be356805e805b025c067401180fe121c1988011005a238409c81650a6e022c01d855500da003404d804501d2007a016c02d0022121c0cc83de80230044016c0d1024601fa008c07f01a2004402e802f090e0cc46398aad01e2202c021802d175e24fc02381650aaa01b404583a3009f00743b1402d816a097c225846f18d6176c016841707da1dc4385804f16ca043c5e5402f81e2202c0178133147619bc638405d890e0cc40518e45019e252c3ef80ad09ea038c03b8bae802302cc198806d090e004402e80d1155a2d9408b80fd002a018c0458c4b07460432059c0b3025e03445e540b3866201b42438011014703440318a88802300340518127002202cc05acd97008e01fa059c129018a11a422f846b01aa2ebc09d856f074618b2051ce45019e252c3ef846501c5017602e8043022639fa02ec0d1155a0474405825f014602cc036811700ba0b7405a845b187e09e41d1811118d20db41b3896d0186))) (q (ReplayFast.packedGroup 5 0xf741d1839b00120c2c168830705aa0b1c00f808f000a005408d80690cd6025c0a180770a02126400e806700990026045801f004e0f741d0839b011e0014004811b00d2000c3ef81650522136c2c1805680130014432803d208a160c00483ff0521005e0478015010e031a003c07f002e001c1ef401780fe0e6c04783dd004a001403f8e070782340c183801f00360a42009c0050135003e047800b87ba003a001c0030d5a05e4045802715660dd403f804707ba352470880590031000e001800500263cac0b982b1001635f2009c01300061aa479c85e1000a003404c40138026011c00b4013802601fc06685450052002c73481a30a3a384479c8053047a063c05c819d000a000c7898049003e003400a808b00fa00740258e7f019200b405786830112008c06f80cb09f500760478015018e133428080bd041a01c2009c07f01163564014801f0092002c04580050006086c00a8115005e0064009808515060f6427884f680330014001801f00520124045802f003200ec10d8545001a0274065801d08063d0c01884770bda10ac06d40318016005421782450999006600c894b07b220fa017c003005200140068039133e0e3c6b78091013a02bc77e869b09e2404401b901c800700a42a2808f000a0054017804719c6379c0d28dcf0d5636a401880030016140400f81a305f6039c405803f003e023c243800500ee006c07680bd00a9000e6f386a71b9e03fc0028d01000635f2018c02919c60054266402f8a8a00546f081b2805301fc014802b07ba24f40cb402b80160f7a014c545002a00bc36286a90366151401786c50d4e146c29180291a460ac4031808b004e0144002800d008e0c1c1ee801f0106346471780d7011a3a6c4a583ff012200ac14884e9074900be01480630116009c0288545000a003400a861504ee184c74d808900fe3564023830707ba074400f80831c22346405c80810a3a00b402d847709ee0e9426a855b00da0172014c0270a8a00546f081a51b9e09dc68c83dd0365009e00583df00fd008e2f0809280371f7c071894a8023008404780110046006a012c025004e2dec19a8c12804f0cdc1a18b70804b302c0198b7280470e6c079401d82b6008a008c0bf00220a9c052881480370084047873d005e00d2008c07505c1003e077806117b60ccc0908010801701fc00e800f000e018c005802500360dcc1818030804b023c33c8f6c8037002c03180070006003c00e801b015a391407d80308037022c1d183a1003e023c002801505020094066801b0606011c0864025820e0254037401d801e000c00380630016019403f800506e60074023899f1e56) (q (ReplayFast.packedGroup 2 0xac03f8063000e0f743fd83dd00c6000400380e1011d000604583dd000e001400680410002002400f8047025205942aa83a50ac6037c00780431d350026002899f00061afa000c007000a0e7c3638365008e14e4000400780fe0124013808f01160e6c004807f000e002a004c07f01160e8c6ab808b004e) (ReplayFast.packedGroup 1 0x2a03340d9804900060004010801300060004010809f0021000e066807f07ba00040029009000e000c0d2835b0092005c1c4400180fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22564 : (runProg 6 (evenMask 217) (s22564,get4 s22564 0) p22564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h56 h62 h64 h78 h92 h94 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4058,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5791,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,(R Z7336 u16 16),Z1780,Z1780⟩,(R u113 Z2614 113)⟩,⟨⟨Z174,(R (R Z4749 u62 62) u126 126),Z174,Z174⟩,⟨(R Z1041 u92 92),Z6528,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2018,(R Z7465 u95 95),Z2018,Z2018⟩,(R u49 Z2902 49)⟩,⟨⟨Z360,(R Z5061 u78 78),Z360,Z360⟩,⟨(R u56 (R u22 Z1216 22) 56),(R Z6929 u16 16),(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,(R u43 Z2213 43),Z3327⟩,⟨⟨(R u107 Z557 107),(R (R Z5519 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1421,Z7191,Z1421,Z1421⟩,(R u109 Z2357 109),Z3637⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4246 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R (R Z5852 u62 62) u126 126),Z941,Z941⟩,⟨Z1863,(R (R Z7360 u16 16) u92 92),Z1863,Z1863⟩,(R u113 Z2708 113)⟩,⟨⟨Z193,Z4849,Z193,Z193⟩,⟨(R u22 Z1105 22),(R Z6766 u16 16),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2053,(R Z7568 u92 92),Z2053,Z2053⟩,(R Z2997 u126 126)⟩,⟨⟨Z391,(R Z5151 u78 78),Z391,Z391⟩,⟨Z1278,(R Z6961 u92 92),Z1278,Z1278⟩,(R u107 Z2239 107),Z3434⟩,⟨⟨(R Z615 u92 92),Z5590,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u94 Z1500 94),Z7233,(R u94 Z1500 94),(R u94 Z1500 94)⟩,Z2483,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4546 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,(R Z6172 u16 16),Z989,Z989⟩,⟨(R u45 Z1892 45),(R Z7401 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2787⟩,⟨⟨(R u22 Z263 22),(R (R Z4887 u62 62) u126 126),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1163,(R Z6844 u92 92),Z1163,Z1163⟩,⟨Z2079,(R Z7633 u92 92),Z2079,Z2079⟩,(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩,⟨⟨Z455,(R (R Z5233 u62 62) u126 126),Z455,Z455⟩,⟨Z1322,Z6990,Z1322,Z1322⟩,(R u124 (R u107 Z2276 107) 124),Z3495⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5678 u62 62) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1582,Z7287,Z1582,Z1582⟩,(R u113 Z2516 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4644 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1007,Z6328,Z1007,Z1007⟩,⟨Z1976,Z7429,Z1976,Z1976⟩,(R u64 (R u56 Z2842 56) 64)⟩,⟨⟨Z330,Z4985,Z330,Z330⟩,⟨Z1190,(R Z6909 u95 95),Z1190,Z1190⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7695 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3237⟩,⟨⟨(R Z506 u78 78),(R (R Z5296 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1361,Z7068,Z1361,Z1361⟩,(R u109 Z2319 109),Z3581⟩,⟨⟨Z809,(R (R Z5736 u62 62) u126 126),Z809,Z809⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7310 u16 16) u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2550 113),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4088,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5805 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),(R Z7341 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u56 Z2647 56)⟩,⟨⟨Z178,(R Z4758 u78 78),Z178,Z178⟩,⟨Z1068,(R Z6715 u16 16),Z1068,Z1068⟩,⟨Z2028,Z7480,Z2028,Z2028⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z378 u16 16),(R (R (R Z5086 u62 62) u78 78) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1233,Z6934,Z1233,Z1233⟩,(R u43 Z2224 43),Z3357⟩,⟨⟨Z579,Z5537,Z579,Z579⟩,⟨Z1430,Z7198,Z1430,Z1430⟩,(R u45 (R u43 Z2393 43) 45),Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4370,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,(R (R Z5868 u62 62) u126 126),Z960,Z960⟩,⟨Z1876,(R Z7380 u16 16),Z1876,Z1876⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z221 65),Z4858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1114 22),(R Z6775 u16 16),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2058,Z7576,Z2058,Z2058⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z395,(R (R (R Z5163 u62 62) u78 78) u126 126),Z395,Z395⟩,⟨Z1293,Z6968,Z1293,Z1293⟩,(R u43 Z2244 43),Z3454⟩,⟨⟨(R u45 Z622 45),(R (R Z5630 u62 62) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u126 126),(R Z7238 u92 92),(R (R u94 (R Z1568 u78 78) 94) u126 126),(R (R u94 (R Z1568 u78 78) 94) u126 126)⟩,(R u49 Z2496 49),Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z993,(R Z6244 u16 16),Z993,Z993⟩,⟨(R u109 Z1931 109),Z7411,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2807⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4911 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1167,Z6870,Z1167,Z1167⟩,⟨Z2086,Z7641,Z2086,Z2086⟩,Z3105⟩,⟨⟨Z472,(R (R Z5256 u62 62) u126 126),Z472,Z472⟩,⟨(R u94 Z1338 94),(R Z6999 u92 92),(R u94 Z1338 94),(R u94 Z1338 94)⟩,(R u45 Z2300 45),Z3517⟩,⟨⟨(R Z746 u16 16),(R (R Z5696 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1586,(R Z7295 u16 16),Z1586,Z1586⟩,(R u113 Z2520 113),Z3764⟩⟩,⟨⟨⟨Z158,(R (R Z4688 u62 62) u126 126),Z158,Z158⟩,⟨Z1019,Z6344,Z1019,Z1019⟩,⟨Z1984,(R Z7436 u95 95),Z1984,Z1984⟩,(R u56 Z2847 56)⟩,⟨⟨Z340,Z5015,Z340,Z340⟩,⟨(R Z1198 u95 95),Z6915,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2177,Z7727,Z2177,Z2177⟩,(R (R Z3262 u95 95) u128 128)⟩,⟨⟨(R Z511 u78 78),(R (R Z5312 u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1371,(R Z7133 u92 92),Z1371,Z1371⟩,(R u109 Z2325 109),Z3591⟩,⟨⟨Z813,(R (R Z5752 u62 62) u126 126),Z813,Z813⟩,⟨Z1731,(R Z7320 u16 16),Z1731,Z1731⟩,(R u113 Z2554 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4116 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z923,Z5818,Z923,Z923⟩,⟨Z1833,(R Z7349 u16 16),Z1833,Z1833⟩,(R u124 Z2668 124)⟩,⟨⟨Z184,(R (R Z4797 u62 62) u126 126),Z184,Z184⟩,⟨(R Z1091 u86 86),Z6725,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z2043,(R Z7502 u92 92),Z2043,Z2043⟩,(R Z2970 u60 60)⟩,⟨⟨Z382,(R Z5114 u78 78),Z382,Z382⟩,⟨(R (R Z1250 u86 86) u120 120),Z6940,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,(R u107 Z2228 107),Z3394⟩,⟨⟨(R Z590 u16 16),(R (R Z5564 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1437 u60 60),Z7215,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u109 (R u107 Z2419 107) 109),Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4462 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,Z6042,Z979,Z979⟩,⟨Z1883,(R Z7386 u16 16),Z1883,Z1883⟩,Z2734⟩,⟨⟨(R u65 Z231 65),Z4868,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1152,Z6790,Z1152,Z1152⟩,⟨(R u56 Z2063 56),(R Z7593 u92 92),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u107 Z3041 107)⟩,⟨⟨Z400,(R (R (R Z5176 u62 62) u78 78) u126 126),Z400,Z400⟩,⟨Z1307,(R Z6974 u95 95),Z1307,Z1307⟩,(R u43 Z2251 43),Z3460⟩,⟨⟨(R u109 Z659 109),(R (R Z5652 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1573,(R (R Z7249 u92 92) u95 95),Z1573,Z1573⟩,(R u113 Z2508 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4584 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z998,(R Z6280 u16 16),Z998,Z998⟩,⟨Z1962,Z7419,Z1962,Z1962⟩,Z2831⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4935 u62 62) u126 126),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1175,Z6878,Z1175,Z1175⟩,⟨(R Z2098 u120 120),(R Z7648 u92 92),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u109 Z3147 109)⟩,⟨⟨Z484,(R (R Z5266 u62 62) u126 126),Z484,Z484⟩,⟨Z1342,Z7018,Z1342,Z1342⟩,(R u45 Z2309 45),Z3536⟩,⟨⟨Z750,Z5708,Z750,Z750⟩,⟨Z1591,(R Z7300 u16 16),Z1591,Z1591⟩,(R u49 Z2524 49),Z3799⟩⟩,⟨⟨⟨Z162,Z4708,Z162,Z162⟩,⟨Z1027,Z6440,Z1027,Z1027⟩,⟨Z1989,Z7441,Z1989,Z1989⟩,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨Z346,Z5022,Z346,Z346⟩,⟨(R u22 Z1204 22),(R Z6920 u16 16),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2200,(R Z7750 u92 92),Z2200,Z2200⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R u43 Z531 43),Z5368,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1409 u92 92) u95 95),(R Z7177 u16 16),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,Z2329,Z3613⟩,⟨⟨Z823,(R (R Z5759 u62 62) u126 126),Z823,Z823⟩,⟨Z1756,(R Z7325 u16 16),Z1756,Z1756⟩,(R u113 Z2558 113),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z932 u86 86),(R (R Z5837 u62 62) u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1853,(R (R Z7356 u16 16) u92 92),Z1853,Z1853⟩,Z2681⟩,⟨⟨Z188,Z4838,Z188,Z188⟩,⟨(R u22 Z1098 22),(R Z6754 u92 92),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2049,(R Z7526 u92 92),Z2049,Z2049⟩,(R u124 Z2976 124)⟩,⟨⟨Z387,(R Z5140 u78 78),Z387,Z387⟩,⟨Z1257,Z6953,Z1257,Z1257⟩,(R u107 Z2234 107),Z3417⟩,⟨⟨Z602,Z5576,Z602,Z602⟩,⟨(R Z1490 u30 30),Z7225,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R Z2457 u16 16),Z3679⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4506 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z984,Z6120,Z984,Z984⟩,⟨Z1887,(R Z7393 u16 16),Z1887,Z1887⟩,(R (R Z2783 u86 86) u120 120)⟩,⟨⟨Z247,Z4878,Z247,Z247⟩,⟨Z1159,Z6812,Z1159,Z1159⟩,⟨(R u56 Z2068 56),Z7614,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,Z6980,Z1315,Z1315⟩,(R u107 Z2272 107),Z3465⟩,⟨⟨(R Z665 u78 78),Z5662,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1577,(R Z7270 u95 95),Z1577,Z1577⟩,(R u113 Z2512 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4616 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1003,Z6304,Z1003,Z1003⟩,⟨Z1967,(R Z7424 u92 92),Z1967,Z1967⟩,(R Z2836 u120 120)⟩,⟨⟨Z309,Z4966,Z309,Z309⟩,⟨Z1181,Z6904,Z1181,Z1181⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7669,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3211⟩,⟨⟨Z499,(R (R Z5275 u62 62) u126 126),Z499,Z499⟩,⟨(R u94 Z1352 94),Z7050,(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u109 Z2314 109),Z3561⟩,⟨⟨(R Z774 u95 95),(R (R Z5723 u62 62) u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1630,(R Z7304 u16 16),Z1630,Z1630⟩,(R u49 Z2529 49),Z3842⟩⟩,⟨⟨⟨Z166,Z4740,Z166,Z166⟩,⟨(R Z1036 u92 92),Z6484,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1993,(R Z7448 u92 92),Z1993,Z1993⟩,(R u64 (R u56 Z2855 56) 64)⟩,⟨⟨Z352,(R (R Z5040 u62 62) u126 126),Z352,Z352⟩,⟨(R u56 Z1211 56),(R Z6925 u16 16),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2204,(R Z7764 u92 92),Z2204,Z2204⟩,Z3320⟩,⟨⟨(R u107 Z548 107),(R (R Z5395 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1415,(R Z7184 u16 16),Z1415,Z1415⟩,(R u45 Z2334 45),Z3618⟩,⟨⟨(R Z829 u78 78),(R (R Z5777 u62 62) u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1774,(R Z7329 u16 16),Z1774,Z1774⟩,(R u113 Z2603 113),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4076,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5794 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,(R Z7337 u16 16),Z1781,Z1781⟩,(R u113 Z2616 113)⟩,⟨⟨Z175,Z4750,Z175,Z175⟩,⟨(R u22 Z1044 22),(R Z6556 u92 92),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z2020,Z7468,Z2020,Z2020⟩,(R u113 Z2924 113)⟩,⟨⟨Z363,(R (R (R Z5071 u62 62) u78 78) u126 126),Z363,Z363⟩,⟨(R u56 (R u22 Z1217 22) 56),(R Z6930 u16 16),(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,(R u43 Z2214 43),Z3328⟩,⟨⟨(R u107 Z558 107),Z5521,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1424,(R Z7192 u92 92),Z1424,Z1424⟩,(R u109 Z2360 109),Z3639⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4248 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z957,(R (R Z5855 u62 62) u126 126),Z957,Z957⟩,⟨Z1867,(R (R Z7371 u16 16) u95 95),Z1867,Z1867⟩,(R u113 Z2712 113)⟩,⟨⟨Z194,Z4851,Z194,Z194⟩,⟨(R u22 Z1107 22),(R Z6767 u16 16),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u56 Z2055 56),(R Z7570 u95 95),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2999⟩,⟨⟨Z392,(R Z5152 u78 78),Z392,Z392⟩,⟨Z1281,(R Z6963 u95 95),Z1281,Z1281⟩,(R u107 Z2240 107),Z3436⟩,⟨⟨(R Z616 u92 92),(R (R Z5596 u62 62) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u94 Z1501 94),Z7234,(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R Z2484 u128 128),Z3688⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4548 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z990,Z6220,Z990,Z990⟩,⟨(R u109 Z1918 109),Z7405,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2795 56)⟩,⟨⟨(R u22 Z267 22),(R (R Z4892 u62 62) u126 126),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1164,(R Z6857 u95 95),Z1164,Z1164⟩,⟨Z2080,Z7638,Z2080,Z2080⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨Z459,(R (R Z5245 u62 62) u126 126),Z459,Z459⟩,⟨Z1323,(R Z6995 u92 92),Z1323,Z1323⟩,(R u107 Z2277 107),Z3498⟩,⟨⟨(R Z696 u30 30),(R (R Z5685 u62 62) u126 126),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1583,Z7288,Z1583,Z1583⟩,(R u113 Z2517 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4666 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1008,Z6334,Z1008,Z1008⟩,⟨Z1979,Z7430,Z1979,Z1979⟩,(R u56 Z2843 56)⟩,⟨⟨Z334,(R (R Z4989 u62 62) u126 126),Z334,Z334⟩,⟨Z1193,Z6910,Z1193,Z1193⟩,⟨Z2155,(R Z7709 u95 95),Z2155,Z2155⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z507 u78 78),(R (R Z5301 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1362,Z7069,Z1362,Z1362⟩,(R u109 Z2320 109),Z3582⟩,⟨⟨Z810,Z5738,Z810,Z810⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7314 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2551 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z5806,Z883,Z883⟩,⟨(R u107 Z1818 107),(R (R Z7343 u16 16) u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2652 u60 60)⟩,⟨⟨Z179,(R (R (R Z4766 u62 62) u78 78) u126 126),Z179,Z179⟩,⟨Z1083,Z6716,Z1083,Z1083⟩,⟨Z2029,Z7483,Z2029,Z2029⟩,Z2942⟩,⟨⟨(R Z379 u16 16),(R Z5087 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1235,Z6935,Z1235,Z1235⟩,(R u43 Z2225 43),Z3359⟩,⟨⟨(R Z586 u16 16),(R (R Z5540 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1434,Z7199,Z1434,Z1434⟩,(R u45 (R u43 Z2394 43) 45),Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4372,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z962,Z6006,Z962,Z962⟩,⟨Z1879,(R Z7383 u16 16),Z1879,Z1879⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z225 65),Z4859,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u22 Z1119 22) u30 30),(R Z6776 u16 16),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨(R u56 Z2059 56),(R Z7578 u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z397,(R Z5164 u78 78),Z397,Z397⟩,⟨Z1302,Z6969,Z1302,Z1302⟩,(R u43 Z2246 43),Z3455⟩,⟨⟨(R u45 Z628 45),(R (R Z5636 u62 62) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R u94 (R (R Z1569 u78 78) u86 86) 94) u126 126),Z7242,(R (R u94 (R (R Z1569 u78 78) u86 86) 94) u126 126),(R (R u94 (R (R Z1569 u78 78) u86 86) 94) u126 126)⟩,(R u49 Z2505 49),Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4570,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z994,(R Z6252 u16 16),Z994,Z994⟩,⟨Z1943,Z7412,Z1943,Z1943⟩,Z2827⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4919 u62 62) u78 78) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1168,Z6871,Z1168,Z1168⟩,⟨Z2088,(R Z7645 u92 92),Z2088,Z2088⟩,(R u45 Z3121 45)⟩,⟨⟨Z475,Z5257,Z475,Z475⟩,⟨(R u94 Z1339 94),(R Z7009 u95 95),(R u94 Z1339 94),(R u94 Z1339 94)⟩,(R u45 Z2301 45),Z3519⟩,⟨⟨(R Z747 u16 16),Z5697,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1588,(R Z7296 u16 16),Z1588,Z1588⟩,(R u113 Z2521 113),Z3765⟩⟩,⟨⟨⟨Z159,Z4692,Z159,Z159⟩,⟨Z1021,Z6352,Z1021,Z1021⟩,⟨Z1985,Z7437,Z1985,Z1985⟩,(R u64 (R u56 Z2848 56) 64)⟩,⟨⟨Z342,Z5016,Z342,Z342⟩,⟨(R Z1199 u95 95),(R Z6917 u16 16),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2178,Z7728,Z2178,Z2178⟩,(R Z3263 u95 95)⟩,⟨⟨Z512,(R (R Z5350 u62 62) u126 126),Z512,Z512⟩,⟨Z1383,(R Z7173 u16 16),Z1383,Z1383⟩,(R u109 Z2326 109),Z3595⟩,⟨⟨Z820,Z5753,Z820,Z820⟩,⟨Z1742,(R Z7321 u16 16),Z1742,Z1742⟩,(R u113 Z2555 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4150 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,(R (R Z5821 u62 62) u126 126),Z929,Z929⟩,⟨Z1837,(R Z7351 u16 16),Z1837,Z1837⟩,(R u124 Z2669 124)⟩,⟨⟨Z185,Z4821,Z185,Z185⟩,⟨(R Z1093 u86 86),Z6727,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2044,Z7506,Z2044,Z2044⟩,(R Z2971 u62 62)⟩,⟨⟨Z383,(R (R (R Z5125 u62 62) u78 78) u126 126),Z383,Z383⟩,⟨(R (R Z1251 u86 86) u120 120),Z6942,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,(R u107 Z2229 107),Z3395⟩,⟨⟨(R Z591 u16 16),Z5566,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1466,Z7216,Z1466,Z1466⟩,(R u109 (R u107 Z2420 107) 109),Z3674⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4464 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,Z6044,Z980,Z980⟩,⟨Z1884,(R Z7388 u16 16),Z1884,Z1884⟩,(R u56 (R u22 Z2750 22) 56)⟩,⟨⟨(R u65 Z232 65),Z4871,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1155,Z6800,Z1155,Z1155⟩,⟨(R u56 Z2065 56),(R Z7595 u92 92),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u107 Z3042 107)⟩,⟨⟨Z402,(R Z5177 u78 78),Z402,Z402⟩,⟨Z1309,Z6975,Z1309,Z1309⟩,(R u107 Z2269 107),Z3462⟩,⟨⟨(R u109 Z660 109),Z5655,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1574,(R Z7251 u92 92),Z1574,Z1574⟩,(R u113 Z2509 113),Z3721⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4592,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,(R Z6281 u16 16),Z999,Z999⟩,⟨Z1964,Z7420,Z1964,Z1964⟩,Z2833⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4939,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1177,Z6897,Z1177,Z1177⟩,⟨(R Z2099 u120 120),(R Z7649 u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u109 Z3150 109)⟩,⟨⟨Z488,Z5267,Z488,Z488⟩,⟨Z1343,Z7023,Z1343,Z1343⟩,(R u45 Z2310 45),Z3543⟩,⟨⟨Z755,Z5712,Z755,Z755⟩,⟨Z1592,(R Z7301 u16 16),Z1592,Z1592⟩,(R u49 Z2525 49),Z3823⟩⟩,⟨⟨⟨Z163,(R (R Z4730 u62 62) u126 126),Z163,Z163⟩,⟨Z1028,Z6452,Z1028,Z1028⟩,⟨Z1990,Z7442,Z1990,Z1990⟩,(R u56 Z2852 56)⟩,⟨⟨Z347,(R (R Z5027 u62 62) u126 126),Z347,Z347⟩,⟨(R u56 (R u22 Z1205 22) 56),(R Z6921 u16 16),(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z2201,(R Z7759 u92 92),Z2201,Z2201⟩,Z3317⟩,⟨⟨(R u107 Z542 107),(R (R Z5371 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1410 u92 92),(R (R Z7178 u16 16) u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2330 45),Z3614⟩,⟨⟨(R Z824 u78 78),(R (R Z5766 u62 62) u126 126),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1768,(R Z7326 u16 16),Z1768,Z1768⟩,(R u49 Z2576 49),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z933,(R (R Z5841 u62 62) u126 126),Z933,Z933⟩,⟨Z1858,(R (R Z7357 u16 16) u92 92),Z1858,Z1858⟩,(R u49 Z2682 49)⟩,⟨⟨Z189,Z4840,Z189,Z189⟩,⟨(R u22 Z1099 22),Z6758,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2050,(R Z7527 u92 92),Z2050,Z2050⟩,(R u124 Z2986 124)⟩,⟨⟨Z388,(R (R (R Z5146 u62 62) u78 78) u126 126),Z388,Z388⟩,⟨Z1258,Z6955,Z1258,Z1258⟩,(R u107 Z2236 107),Z3418⟩,⟨⟨Z604,(R (R Z5579 u62 62) u126 126),Z604,Z604⟩,⟨(R u94 Z1497 94),Z7227,(R u94 Z1497 94),(R u94 Z1497 94)⟩,Z2476,Z3680⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4508 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,Z6124,Z985,Z985⟩,⟨Z1888,Z7398,Z1888,Z1888⟩,(R (R (R Z2784 u86 86) u120 120) u126 126)⟩,⟨⟨Z251,(R (R Z4881 u62 62) u126 126),Z251,Z251⟩,⟨Z1160,Z6823,Z1160,Z1160⟩,⟨(R u56 Z2069 56),Z7623,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u65 Z437 65),(R (R Z5206 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1316,(R Z6982 u92 92),Z1316,Z1316⟩,(R u107 Z2273 107),Z3467⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5663,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1578,Z7279,Z1578,Z1578⟩,(R u113 Z2513 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,Z6306,Z1004,Z1004⟩,⟨Z1969,(R Z7426 u95 95),Z1969,Z1969⟩,(R Z2837 u120 120)⟩,⟨⟨Z310,Z4974,Z310,Z310⟩,⟨Z1184,Z6905,Z1184,Z1184⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7683,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u64 Z3213 64)⟩,⟨⟨Z500,(R (R Z5283 u62 62) u126 126),Z500,Z500⟩,⟨Z1353,(R Z7053 u16 16),Z1353,Z1353⟩,(R u109 Z2315 109),Z3569⟩,⟨⟨(R Z775 u95 95),(R (R Z5730 u62 62) u126 126),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z7305 u16 16),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u49 Z2530 49),Z3843⟩⟩,⟨⟨⟨Z167,Z4742,Z167,Z167⟩,⟨(R Z1037 u92 92),(R Z6494 u92 92),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1994,(R Z7449 u92 92),Z1994,Z1994⟩,(R u64 (R u56 Z2858 56) 64)⟩,⟨⟨Z353,(R (R Z5045 u62 62) u126 126),Z353,Z353⟩,⟨(R u22 Z1213 22),(R Z6926 u16 16),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2205,(R Z7804 u95 95),Z2205,Z2205⟩,Z3324⟩,⟨⟨(R u107 Z551 107),(R (R Z5401 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1416,(R Z7186 u16 16),Z1416,Z1416⟩,(R u45 Z2336 45),Z3620⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5781 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,(R Z7330 u16 16),Z1775,Z1775⟩,(R u113 Z2604 113),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4082,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5796,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,(R Z7338 u16 16),Z1782,Z1782⟩,(R u113 Z2617 113)⟩,⟨⟨Z176,(R Z4754 u78 78),Z176,Z176⟩,⟨(R u22 Z1046 22),(R Z6562 u92 92),(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨Z2021,Z7470,Z2021,Z2021⟩,(R u113 Z2928 113)⟩,⟨⟨Z365,(R Z5076 u78 78),Z365,Z365⟩,⟨(R u56 Z1221 56),Z6932,(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u43 Z2216 43),Z3351⟩,⟨⟨Z559,Z5534,Z559,Z559⟩,⟨Z1425,(R Z7194 u95 95),Z1425,Z1425⟩,(R (R Z2381 u78 78) u126 126),Z3641⟩⟩,⟨⟨⟨Z35,(R (R Z4306 u62 62) u126 126),Z35,Z35⟩,⟨Z958,Z5856,Z958,Z958⟩,⟨Z1869,(R (R Z7373 u16 16) u95 95),Z1869,Z1869⟩,(R u113 Z2713 113)⟩,⟨⟨(R u1 Z200 1),Z4854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1108 22),(R Z6773 u16 16),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2056,Z7571,Z2056,Z2056⟩,(R u43 Z3018 43)⟩,⟨⟨Z393,(R (R (R Z5155 u62 62) u78 78) u126 126),Z393,Z393⟩,⟨Z1283,Z6964,Z1283,Z1283⟩,(R u107 Z2241 107),Z3451⟩,⟨⟨(R Z617 u92 92),(R (R Z5615 u62 62) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1518 u95 95),Z7235,(R Z1518 u95 95),(R Z1518 u95 95)⟩,(R Z2485 u128 128),Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4556,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z991,(R Z6236 u16 16),Z991,Z991⟩,⟨(R u109 Z1924 109),Z7406,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u56 Z2796 56)⟩,⟨⟨Z277,(R (R Z4896 u62 62) u126 126),Z277,Z277⟩,⟨Z1165,Z6863,Z1165,Z1165⟩,⟨Z2082,Z7639,Z2082,Z2082⟩,(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩,⟨⟨Z469,Z5247,Z469,Z469⟩,⟨Z1327,(R Z6996 u92 92),Z1327,Z1327⟩,(R u124 (R u107 Z2278 107) 124),Z3500⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5686,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1584,(R Z7293 u16 16),Z1584,Z1584⟩,(R u113 Z2518 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4668 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1009,Z6336,Z1009,Z1009⟩,⟨Z1982,Z7432,Z1982,Z1982⟩,(R u56 Z2844 56)⟩,⟨⟨Z335,(R (R Z5000 u62 62) u126 126),Z335,Z335⟩,⟨(R Z1195 u95 95),Z6913,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2175,Z7723,Z2175,Z2175⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R Z508 u78 78),Z5302,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1364,Z7071,Z1364,Z1364⟩,(R u109 Z2323 109),Z3585⟩,⟨⟨Z811,(R (R Z5741 u62 62) u126 126),Z811,Z811⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7315 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2552 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4102,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z894 22),(R (R Z5809 u62 62) u126 126),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u107 Z1819 107),(R Z7347 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u124 Z2662 124)⟩,⟨⟨Z181,Z4775,Z181,Z181⟩,⟨(R Z1089 u86 86),Z6719,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z2032,Z7484,Z2032,Z2032⟩,Z2946⟩,⟨⟨Z380,(R Z5105 u78 78),Z380,Z380⟩,⟨Z1244,(R Z6936 u92 92),Z1244,Z1244⟩,(R u107 Z2226 107),Z3392⟩,⟨⟨(R Z587 u16 16),(R (R Z5549 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1435 u60 60),Z7200,(R Z1435 u60 60),(R Z1435 u60 60)⟩,(R u45 (R u43 Z2395 43) 45),Z3660⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4414 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,Z6008,Z967,Z967⟩,⟨Z1880,(R Z7384 u16 16),Z1880,Z1880⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z226 65),Z4860,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,Z6782,Z1148,Z1148⟩,⟨(R u56 Z2061 56),Z7584,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z398,(R (R (R Z5170 u62 62) u78 78) u126 126),Z398,Z398⟩,⟨Z1304,Z6971,Z1304,Z1304⟩,(R u43 Z2247 43),Z3456⟩,⟨⟨(R u45 Z634 45),(R (R Z5641 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R u94 (R (R Z1570 u78 78) u86 86) 94) u126 126),Z7244,(R (R u94 (R (R Z1570 u78 78) u86 86) 94) u126 126),(R (R u94 (R (R Z1570 u78 78) u86 86) 94) u126 126)⟩,(R u113 Z2506 113),Z3715⟩⟩,⟨⟨⟨Z87,Z4572,Z87,Z87⟩,⟨Z996,(R (R Z6256 u16 16) u92 92),Z996,Z996⟩,⟨Z1955,(R Z7413 u92 92),Z1955,Z1955⟩,Z2828⟩,⟨⟨(R Z296 u86 86),(R Z4920 u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1170,Z6872,Z1170,Z1170⟩,⟨Z2090,(R Z7646 u92 92),Z2090,Z2090⟩,(R u109 Z3143 109)⟩,⟨⟨Z478,Z5262,Z478,Z478⟩,⟨(R u94 Z1340 94),(R Z7010 u95 95),(R u94 Z1340 94),(R u94 Z1340 94)⟩,(R u45 Z2306 45),Z3527⟩,⟨⟨(R Z748 u16 16),(R (R Z5700 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1589,(R (R Z7297 u16 16) u92 92),Z1589,Z1589⟩,Z2522,Z3773⟩⟩,⟨⟨⟨Z160,(R (R Z4702 u62 62) u126 126),Z160,Z160⟩,⟨Z1022,Z6404,Z1022,Z1022⟩,⟨Z1987,Z7438,Z1987,Z1987⟩,(R u64 (R u56 Z2849 56) 64)⟩,⟨⟨Z343,(R (R Z5019 u62 62) u126 126),Z343,Z343⟩,⟨Z1201,(R Z6918 u16 16),Z1201,Z1201⟩,⟨Z2195,(R (R Z7745 u92 92) u95 95),Z2195,Z2195⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R u43 Z519 43),Z5355,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z7175 u16 16),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,(R u109 Z2327 109),Z3596⟩,⟨⟨Z821,Z5754,Z821,Z821⟩,⟨Z1754,(R (R Z7322 u16 16) u92 92),Z1754,Z1754⟩,(R u113 Z2556 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4168 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z930 u86 86),(R (R Z5826 u62 62) u126 126),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1849,(R (R (R Z7354 u16 16) u92 92) u95 95),Z1849,Z1849⟩,(R u124 Z2674 124)⟩,⟨⟨Z186,(R (R Z4824 u62 62) u126 126),Z186,Z186⟩,⟨Z1094,Z6728,Z1094,Z1094⟩,⟨Z2046,Z7507,Z2046,Z2046⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z385,(R Z5128 u78 78),Z385,Z385⟩,⟨Z1254,Z6943,Z1254,Z1254⟩,(R u107 Z2230 107),Z3399⟩,⟨⟨Z592,(R (R Z5570 u62 62) u126 126),Z592,Z592⟩,⟨Z1477,(R Z7217 u92 92),Z1477,Z1477⟩,(R u109 (R u107 Z2421 107) 109),Z3675⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4472,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,Z6052,Z982,Z982⟩,⟨Z1885,(R Z7390 u16 16),Z1885,Z1885⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u65 Z237 65),(R (R Z4874 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1157,Z6803,Z1157,Z1157⟩,⟨(R u56 Z2066 56),(R Z7608 u95 95),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u107 Z3044 107)⟩,⟨⟨Z406,(R (R (R Z5181 u62 62) u78 78) u126 126),Z406,Z406⟩,⟨Z1310,Z6977,Z1310,Z1310⟩,(R u107 Z2270 107),Z3463⟩,⟨⟨(R u109 Z663 109),Z5657,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1575,(R Z7253 u92 92),Z1575,Z1575⟩,(R u113 Z2510 113),Z3724⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4600,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1000,Z6300,Z1000,Z1000⟩,⟨Z1965,Z7421,Z1965,Z1965⟩,(R Z2834 u120 120)⟩,⟨⟨Z300,Z4943,Z300,Z300⟩,⟨Z1178,(R Z6901 u16 16),Z1178,Z1178⟩,⟨(R Z2100 u120 120),(R Z7650 u92 92),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u109 Z3151 109)⟩,⟨⟨Z489,Z5268,Z489,Z489⟩,⟨(R u94 Z1350 94),Z7031,(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u45 Z2311 45),Z3553⟩,⟨⟨Z772,(R (R Z5715 u62 62) u126 126),Z772,Z772⟩,⟨Z1594,(R Z7302 u16 16),Z1594,Z1594⟩,(R u49 Z2527 49),Z3828⟩⟩,⟨⟨⟨Z164,(R (R Z4732 u62 62) u126 126),Z164,Z164⟩,⟨Z1031,(R Z6456 u92 92),Z1031,Z1031⟩,⟨Z1991,(R (R Z7445 u92 92) u95 95),Z1991,Z1991⟩,(R u56 Z2853 56)⟩,⟨⟨Z348,(R (R Z5034 u62 62) u126 126),Z348,Z348⟩,⟨Z1206,(R (R Z6922 u16 16) u92 92),Z1206,Z1206⟩,⟨Z2202,(R Z7760 u92 92),Z2202,Z2202⟩,Z3318⟩,⟨⟨(R u107 Z545 107),(R (R Z5380 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z7182 u16 16),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,(R u45 Z2331 45),Z3615⟩,⟨⟨(R Z825 u78 78),(R (R Z5772 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1770,(R Z7327 u16 16),Z1770,Z1770⟩,(R u49 Z2579 49),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4188 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z934 u86 86),Z5842,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1859,(R (R Z7358 u16 16) u92 92),Z1859,Z1859⟩,(R u49 Z2688 49)⟩,⟨⟨Z190,(R (R Z4847 u62 62) u126 126),Z190,Z190⟩,⟨(R u22 Z1101 22),Z6760,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2051,Z7558,Z2051,Z2051⟩,(R u124 Z2987 124)⟩,⟨⟨Z389,(R Z5148 u78 78),Z389,Z389⟩,⟨Z1275,Z6959,Z1275,Z1275⟩,(R u107 Z2237 107),Z3432⟩,⟨⟨(R Z612 u92 92),(R (R Z5586 u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u94 Z1498 94),(R Z7228 u92 92),(R u94 Z1498 94),(R u94 Z1498 94)⟩,Z2479,Z3682⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4512,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,(R Z6140 u95 95),Z986,Z986⟩,⟨Z1889,Z7399,Z1889,Z1889⟩,(R (R Z2785 u86 86) u126 126)⟩,⟨⟨(R u22 Z261 22),Z4882,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1161,Z6833,Z1161,Z1161⟩,⟨Z2076,Z7627,Z2076,Z2076⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u65 Z440 65),Z5223,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1317,Z6987,Z1317,Z1317⟩,(R u124 (R u107 Z2274 107) 124),Z3488⟩,⟨⟨(R Z693 u16 16),Z5664,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1579,Z7283,Z1579,Z1579⟩,(R u113 Z2514 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4628,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1005,Z6308,Z1005,Z1005⟩,⟨Z1972,Z7427,Z1972,Z1972⟩,(R Z2838 u120 120)⟩,⟨⟨Z320,(R (R Z4977 u62 62) u126 126),Z320,Z320⟩,⟨Z1186,Z6906,Z1186,Z1186⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7691 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 Z3215 64)⟩,⟨⟨Z501,(R (R Z5290 u62 62) u126 126),Z501,Z501⟩,⟨(R Z1357 u92 92),(R Z7055 u16 16),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u109 Z2316 109),Z3572⟩,⟨⟨(R Z776 u95 95),Z5731,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u94 Z1665 94),(R Z7307 u16 16),(R u94 Z1665 94),(R u94 Z1665 94)⟩,(R u49 Z2531 49),Z3847⟩⟩,⟨⟨⟨Z172,Z4743,Z172,Z172⟩,⟨(R Z1039 u92 92),Z6520,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1995,(R Z7451 u92 92),Z1995,Z1995⟩,(R u64 (R u56 Z2860 56) 64)⟩,⟨⟨Z354,(R (R Z5049 u62 62) u126 126),Z354,Z354⟩,⟨(R u56 (R u22 Z1214 22) 56),(R Z6927 u16 16),(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨Z2206,Z7819,Z2206,Z2206⟩,Z3325⟩,⟨⟨(R u107 Z554 107),(R (R Z5410 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1418,Z7189,Z1418,Z1418⟩,(R u45 Z2338 45),Z3632⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5788 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,(R Z7332 u16 16),Z1778,Z1778⟩,(R u113 Z2605 113),(R (R Z4042 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5800 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),(R Z7339 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2628⟩,⟨⟨Z177,(R Z4757 u78 78),Z177,Z177⟩,⟨(R u22 Z1050 22),(R Z6620 u95 95),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z2022,Z7477,Z2022,Z2022⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z377 u16 16),(R Z5078 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1232,Z6933,Z1232,Z1232⟩,(R u43 Z2223 43),Z3352⟩,⟨⟨Z565,Z5536,Z565,Z565⟩,⟨Z1427,Z7196,Z1427,Z1427⟩,(R u45 (R u43 Z2383 43) 45),Z3653⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4308 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z959,(R (R Z5862 u62 62) u126 126),Z959,Z959⟩,⟨Z1875,(R Z7379 u16 16),Z1875,Z1875⟩,(R u113 Z2714 113)⟩,⟨⟨(R u1 Z206 1),(R (R Z4857 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1111 22),(R Z6774 u16 16),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u56 Z2057 56),Z7574,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z394,(R Z5156 u78 78),Z394,Z394⟩,⟨Z1292,Z6967,Z1292,Z1292⟩,(R u43 Z2243 43),Z3452⟩,⟨⟨Z618,(R (R Z5623 u62 62) u126 126),Z618,Z618⟩,⟨(R u94 Z1546 94),Z7236,(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R Z2486 u128 128),Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4560,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z992,(R Z6242 u16 16),Z992,Z992⟩,⟨(R u109 Z1925 109),Z7408,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u56 Z2797 56)⟩,⟨⟨Z286,(R (R Z4903 u62 62) u126 126),Z286,Z286⟩,⟨Z1166,Z6869,Z1166,Z1166⟩,⟨Z2084,Z7640,Z2084,Z2084⟩,(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩,⟨⟨Z471,Z5248,Z471,Z471⟩,⟨(R Z1330 u30 30),(R Z6997 u92 92),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u45 Z2299 45),Z3505⟩,⟨⟨Z724,(R (R Z5691 u62 62) u126 126),Z724,Z724⟩,⟨Z1585,(R Z7294 u16 16),Z1585,Z1585⟩,(R u113 Z2519 113),Z3763⟩⟩,⟨⟨⟨Z141,(R (R Z4686 u62 62) u126 126),Z141,Z141⟩,⟨Z1016,Z6342,Z1016,Z1016⟩,⟨Z1983,(R Z7434 u92 92),Z1983,Z1983⟩,(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨Z336,(R (R Z5010 u62 62) u126 126),Z336,Z336⟩,⟨(R Z1196 u95 95),Z6914,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2176,Z7724,Z2176,Z2176⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R Z510 u78 78),(R (R Z5305 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1365,Z7079,Z1365,Z1365⟩,(R u109 Z2324 109),Z3589⟩,⟨⟨Z812,(R (R Z5745 u62 62) u126 126),Z812,Z812⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7316 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2553 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4114 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,(R (R Z5816 u62 62) u126 126),Z907,Z907⟩,⟨(R u107 Z1828 107),(R Z7348 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u124 Z2663 124)⟩,⟨⟨Z183,(R (R Z4782 u62 62) u126 126),Z183,Z183⟩,⟨(R Z1090 u86 86),(R Z6721 u92 92),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z2041,Z7489,Z2041,Z2041⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z381,(R (R (R Z5113 u62 62) u78 78) u126 126),Z381,Z381⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z6938 u95 95),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,(R u107 Z2227 107),Z3393⟩,⟨⟨(R Z588 u16 16),(R (R Z5557 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1436 u60 60),Z7203,(R Z1436 u60 60),(R Z1436 u60 60)⟩,(R u109 (R u107 Z2409 107) 109),Z3671⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4416 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z6036,Z969,Z969⟩,⟨Z1882,(R Z7385 u16 16),Z1882,Z1882⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4866 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1151,Z6787,Z1151,Z1151⟩,⟨Z2062,Z7586,Z2062,Z2062⟩,(R u107 Z3037 107)⟩,⟨⟨Z399,(R Z5171 u78 78),Z399,Z399⟩,⟨Z1305,(R Z6972 u92 92),Z1305,Z1305⟩,(R u43 Z2249 43),Z3458⟩,⟨⟨(R u109 Z657 109),(R (R Z5645 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R u94 (R (R Z1571 u78 78) u86 86) 94) u126 126),Z7246,(R (R u94 (R (R Z1571 u78 78) u86 86) 94) u126 126),(R (R u94 (R (R Z1571 u78 78) u86 86) 94) u126 126)⟩,(R u113 Z2507 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4582 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z997,(R Z6278 u16 16),Z997,Z997⟩,⟨Z1956,(R Z7415 u95 95),Z1956,Z1956⟩,Z2830⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4929,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1173,Z6875,Z1173,Z1173⟩,⟨Z2093,(R Z7647 u92 92),Z2093,Z2093⟩,(R u109 Z3145 109)⟩,⟨⟨Z483,Z5263,Z483,Z483⟩,⟨Z1341,(R Z7012 u95 95),Z1341,Z1341⟩,(R u45 Z2308 45),Z3533⟩,⟨⟨(R Z749 u16 16),(R (R Z5707 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1590,(R (R Z7299 u16 16) u95 95),Z1590,Z1590⟩,(R u49 Z2523 49),Z3794⟩⟩,⟨⟨⟨Z161,(R (R Z4704 u62 62) u126 126),Z161,Z161⟩,⟨Z1025,(R Z6420 u95 95),Z1025,Z1025⟩,⟨Z1988,Z7440,Z1988,Z1988⟩,(R u56 Z2850 56)⟩,⟨⟨Z345,Z5020,Z345,Z345⟩,⟨(R u22 Z1202 22),(R Z6919 u16 16),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2198,(R (R Z7746 u92 92) u95 95),Z2198,Z2198⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨(R u43 Z522 43),(R (R Z5361 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z7176 u16 16),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,(R u109 Z2328 109),Z3606⟩,⟨⟨Z822,Z5755,Z822,Z822⟩,⟨Z1755,(R (R Z7324 u16 16) u95 95),Z1755,Z1755⟩,(R u113 Z2557 113),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4170 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z931 u86 86),(R (R Z5830 u62 62) u126 126),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1850,(R (R Z7355 u16 16) u92 92),Z1850,Z1850⟩,(R Z2677 u120 120)⟩,⟨⟨Z187,(R (R Z4836 u62 62) u126 126),Z187,Z187⟩,⟨(R u22 Z1096 22),Z6742,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2048,(R Z7525 u92 92),Z2048,Z2048⟩,(R u124 Z2975 124)⟩,⟨⟨Z386,(R (R (R Z5136 u62 62) u78 78) u126 126),Z386,Z386⟩,⟨Z1255,Z6944,Z1255,Z1255⟩,(R u107 Z2233 107),Z3412⟩,⟨⟨Z593,(R (R Z5575 u62 62) u126 126),Z593,Z593⟩,⟨(R Z1489 u30 30),Z7223,(R Z1489 u30 30),(R Z1489 u30 30)⟩,Z2435,Z3677⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4474,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z983,Z6112,Z983,Z983⟩,⟨Z1886,(R Z7392 u16 16),Z1886,Z1886⟩,(R (R (R Z2782 u86 86) u120 120) u126 126)⟩,⟨⟨(R u65 Z239 65),Z4876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1158,(R Z6808 u92 92),Z1158,Z1158⟩,⟨Z2067,Z7612,Z2067,Z2067⟩,(R u107 Z3045 107)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,Z6978,Z1311,Z1311⟩,(R u124 (R u107 Z2271 107) 124),Z3464⟩,⟨⟨(R u109 Z664 109),(R (R Z5661 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1576,(R Z7255 u92 92),Z1576,Z1576⟩,(R u113 Z2511 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4614 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1002,Z6302,Z1002,Z1002⟩,⟨Z1966,Z7423,Z1966,Z1966⟩,(R Z2835 u120 120)⟩,⟨⟨Z308,(R (R Z4950 u62 62) u126 126),Z308,Z308⟩,⟨Z1180,Z6902,Z1180,Z1180⟩,⟨(R Z2101 u120 120),(R Z7663 u95 95),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R Z3153 u126 126)⟩,⟨⟨Z495,Z5269,Z495,Z495⟩,⟨(R u94 Z1351 94),Z7032,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u45 Z2312 45),Z3555⟩,⟨⟨(R Z773 u95 95),Z5720,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1625,(R Z7303 u16 16),Z1625,Z1625⟩,(R u49 Z2528 49),Z3830⟩⟩,⟨⟨⟨Z165,Z4734,Z165,Z165⟩,⟨Z1034,Z6480,Z1034,Z1034⟩,⟨Z1992,(R Z7447 u92 92),Z1992,Z1992⟩,(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨Z349,Z5035,Z349,Z349⟩,⟨(R u56 Z1210 56),(R (R Z6924 u16 16) u95 95),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2203,(R Z7763 u92 92),Z2203,Z2203⟩,Z3319⟩,⟨⟨(R u107 Z547 107),(R (R Z5388 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1414,(R Z7183 u16 16),Z1414,Z1414⟩,(R u45 Z2333 45),Z3616⟩,⟨⟨(R Z826 u78 78),Z5774,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1772,(R Z7328 u16 16),Z1772,Z1772⟩,(R u113 Z2602 113),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4234,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,(R (R Z5845 u62 62) u126 126),Z936,Z936⟩,⟨Z1862,(R (R Z7359 u16 16) u92 92),Z1862,Z1862⟩,(R u49 Z2694 49)⟩,⟨⟨Z192,Z4848,Z192,Z192⟩,⟨(R u22 Z1102 22),(R Z6764 u16 16),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u56 Z2052 56),Z7567,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u124 Z2988 124)⟩,⟨⟨Z390,(R Z5150 u78 78),Z390,Z390⟩,⟨Z1276,Z6960,Z1276,Z1276⟩,(R u107 Z2238 107),Z3433⟩,⟨⟨(R Z614 u92 92),Z5589,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u94 Z1499 94),(R Z7230 u95 95),(R u94 Z1499 94),(R u94 Z1499 94)⟩,(R Z2482 u128 128),Z3683⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4514,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z988,Z6160,Z988,Z988⟩,⟨Z1890,Z7400,Z1890,Z1890⟩,(R (R (R Z2786 u86 86) u120 120) u126 126)⟩,⟨⟨Z262,Z4884,Z262,Z262⟩,⟨Z1162,(R Z6842 u92 92),Z1162,Z1162⟩,⟨Z2077,Z7628,Z2077,Z2077⟩,(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩,⟨⟨(R u65 Z449 65),Z5224,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1321,Z6988,Z1321,Z1321⟩,(R u107 Z2275 107),Z3493⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5670 u62 62) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1580,Z7284,Z1580,Z1580⟩,(R u113 Z2515 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4642 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1006,(R Z6310 u92 92),Z1006,Z1006⟩,⟨Z1973,Z7428,Z1973,Z1973⟩,(R u56 Z2841 56)⟩,⟨⟨Z328,Z4981,Z328,Z328⟩,⟨Z1187,(R Z6907 u92 92),Z1187,Z1187⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7693 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u64 Z3220 64)⟩,⟨⟨Z505,Z5291,Z505,Z505⟩,⟨Z1360,(R Z7065 u16 16),Z1360,Z1360⟩,(R u109 Z2317 109),Z3574⟩,⟨⟨Z808,Z5733,Z808,Z808⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(R Z7308 u16 16),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,(R u113 Z2549 113),Z3848⟩⟩,⟨⟨⟨Z173,Z4744,Z173,Z173⟩,⟨(R Z1040 u92 92),Z6526,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2017,(R Z7464 u95 95),Z2017,Z2017⟩,(R u56 Z2863 56)⟩,⟨⟨Z359,(R (R Z5056 u62 62) u126 126),Z359,Z359⟩,⟨(R u22 Z1215 22),(R Z6928 u16 16),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u43 Z2212 43),Z7837,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3326⟩,⟨⟨(R u107 Z556 107),(R (R Z5417 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1419,Z7190,Z1419,Z1419⟩,(R u109 Z2356 109),Z3633⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5789,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,(R (R Z7333 u16 16) u92 92),Z1779,Z1779⟩,(R u113 Z2613 113),(R (R Z4044 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22564 ok22564)
