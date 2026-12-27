import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s16316 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144001175226662940) (lf 90117) (lf 90117)) (node (lf 25841409253391) (lf 122606552809508) (lf 25841409253391) (lf 25841409253391)) (lf 679963) (lf 3375457)) (node (node (lf 95117487743115) (lf 139646433230876) (lf 95117487743115) (lf 95117487743115)) (node (lf 93696104703966975552176150) (lf 8781451897892126474254) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7047274535) (lf 116561319460892)) (node (node (lf 3691241495) (lf 1144001175227203614) (lf 3691241495) (lf 3691241495)) (lf 1614019) (lf 9298276040563618513108) (lf 900799095143366672)) (node (node (lf 1026919682631073957) (lf 954873078608461896) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14027448525) (lf 17249067257) (lf 6715371531134182948888))) (node (node (node (lf 4630585349) (lf 109962706092060) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260774) (lf 1004417077253636134) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6510321741) (lf 3375481)) (node (node (lf 96217938927759) (lf 810742501530304542) (lf 96217938927759) (lf 96217938927759)) (node (lf 11511308765289616048152) (lf 747687705076613156) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 16846282987) (lf 1135014319085289502)) (node (node (lf 118757524668552) (lf 927833888658145320) (lf 118757524668552) (lf 118757524668552)) (lf 1646665) (lf 113643749955258445950943320) (lf 7822131135164449013776)) (node (node (lf 26940786663461) (lf 1144052852273938528) (lf 26940786663461) (lf 26940786663461)) (lf 102762974726248130400632852) (lf 3424537) (lf 6715425574329711493144))) (node (node (node (lf 2617368583) (lf 900818886352863260) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 116011630624816) (lf 1482805) (lf 1482805)) (lf 1040479) (lf 3441023)) (node (node (lf 3288473613) (lf 7379508364282998194206) (lf 3288473613) (lf 3288473613)) (node (lf 1548461) (lf 1098969576328593446) (lf 1548461) (lf 1548461)) (lf 16040943823) (lf 918844288233209928)) (node (node (lf 86441664369572064459407374) (lf 1144050656337707128) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 15772278987) (lf 2056427) (lf 1116971880478933008)) (node (node (lf 11342758052) (lf 122604942131212) (lf 11342758052) (lf 11342758052)) (lf 1827033) (lf 3162411) (lf 9298059816646293913624))) (node (node (node (lf 110511187435657) (lf 1117002666804314140) (lf 110511187435657) (lf 110511187435657)) (node (lf 99517816152213) (lf 1071979319612260414) (lf 99517816152213) (lf 99517816152213)) (lf 1925315) (lf 918841536568459288)) (node (node (lf 29139004497941) (lf 9298059819944828796958) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292319) (lf 1071961172301299768) (lf 12819292319) (lf 12819292319)) (lf 7852679219) (lf 5829855753602429288464)) (node (node (lf 6509764625) (lf 927840485727911988) (lf 6509764625) (lf 6509764625)) (lf 100949364644900102929432590) (lf 2089087) (lf 1143997876691763224)) (node (node (lf 130304812884109) (lf 1004407180038225934) (lf 130304812884109) (lf 130304812884109)) (lf 8120967257) (lf 3350935) (lf 1134990677303361560)))) (node (node (node (node (lf 1204357) (lf 819747494782369820) (lf 1204357) (lf 1204357)) (node (lf 34637770711055) (lf 122606553202724) (lf 34637770711055) (lf 34637770711055)) (lf 1827037) (lf 3490145)) (node (node (lf 112711552868493) (lf 774711505487986718) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974220161174) (lf 738671706507608084) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15503777959) (lf 139651063988252)) (node (node (lf 12282175639) (lf 94569275064360) (lf 12282175639) (lf 12282175639)) (lf 117111747322053) (lf 9298276040562678857908) (lf 79171279880208)) (node (node (lf 1368103) (lf 954875277631717452) (lf 1368103) (lf 1368103)) (lf 114912724066449) (lf 17249050873) (lf 810742501127651352))) (node (node (node (lf 4630814725) (lf 136350985551900) (lf 4630814725) (lf 4630814725)) (node (lf 167129056133160) (lf 1153044111294464038) (lf 167129056133160) (lf 167129056133160)) (lf 8389369941) (lf 3506553)) (node (node (lf 7600770206283894702214) (lf 94568603975710) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 855787295240175770) (lf 801730897383931940) (lf 855787295240175770) (lf 855787295240175770)) (lf 1941613) (lf 138551552737404)) (node (node (lf 1302683) (lf 1116985074618466344) (lf 1302683) (lf 1302683)) (lf 57729796874309) (lf 113643749955258445145505848) (lf 9371657637358869921808)) (node (node (lf 57727649128487) (lf 1004392885984198664) (lf 57727649128487) (lf 57727649128487)) (lf 134704470204565) (lf 3440927) (lf 7822230218754297856024))) (node (node (node (lf 11208351879) (lf 1116991671687872540) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299827) (lf 129757338239024) (lf 64325524299827) (lf 64325524299827)) (lf 1826975) (lf 878285499884830736)) (node (node (lf 114908697059465) (lf 9150395795362336374814) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685058221) (lf 9002866885365735079978) (lf 12685058221) (lf 12685058221)) (lf 17114718383) (lf 1135017070347386952)) (node (node (lf 999903581552459918) (lf 819750796135940142) (lf 999903581552459918) (lf 999903581552459918)) (lf 100344237589254090412032012) (lf 68727329366077) (lf 756688302966538264)) (node (node (lf 1400875) (lf 122604942589964) (lf 1400875) (lf 1400875)) (lf 2023635) (lf 3244337) (lf 9298077831044803428376))) (node (node (node (lf 1006739467) (lf 1117004865827602460) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460757) (lf 9445471630853560107016) (lf 134702859460757) (lf 134702859460757)) (lf 7315726437) (lf 1116999920173121560)) (node (node (lf 117108257235091) (lf 9298077834343338311710) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325151) (lf 8781587032269226901566) (lf 17114325151) (lf 17114325151)) (lf 68727597867123) (lf 6715299469142098378768)) (node (node (lf 417827) (lf 1144013269855109172) (lf 417827) (lf 417827)) (lf 8191291231262545068174) (lf 115457138711701987074490430) (lf 6641539518842936737816)) (node (node (lf 1062952877763625100) (lf 1071979316391034894) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 8120901657) (lf 3408207) (lf 9372080980121890029592)))) (node (node (node (node (lf 1597575) (lf 954855485616750620) (lf 1597575) (lf 1597575)) (node (lf 96218744414351) (lf 1153044111160246308) (lf 96218744414351) (lf 96218744414351)) (lf 2056415) (lf 3342697)) (node (node (lf 25840603766799) (lf 7379454321087469649950) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772813337) (lf 1098959680723943444) (lf 31339772813337) (lf 31339772813337)) (lf 66527500509225) (lf 878300893987373086)) (node (node (lf 1253401) (lf 7600842277067709333544) (lf 1253401) (lf 1253401)) (lf 8412670172895966150788) (lf 8523800631) (lf 6198817656675055681552)) (node (node (lf 100617059377319) (lf 1117005965339394126) (lf 100617059377319) (lf 100617059377319)) (lf 696403) (lf 3285391) (lf 1135001674298916888))) (node (node (node (lf 13221568645) (lf 819750793317302300) (lf 13221568645) (lf 13221568645)) (node (lf 11289650596080848748562) (lf 122606955855914) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 8389369885) (lf 3375485)) (node (node (lf 7600842271574514024582) (lf 6715398556030482104350) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1126003272882405530) (lf 1153011673150717988) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 15906676909) (lf 918841538044854318)) (node (node (lf 1946329101) (lf 98967590010932) (lf 1946329101) (lf 1946329101)) (lf 7969930299079227113608) (lf 136905708437720) (lf 94567664451600)) (node (node (lf 57727649128485) (lf 122604673761288) (lf 57727649128485) (lf 57727649128485)) (lf 9002984002601856041108) (lf 3195173) (lf 7527091320773662916632))) (node (node (node (lf 79790579942186610048679940) (lf 918834384642424860) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 64325524332597) (lf 122608163455032) (lf 64325524332597) (lf 64325524332597)) (lf 876647) (lf 107212584484888)) (node (node (lf 114358941237384) (lf 7822239229252087496734) (lf 114358941237384) (lf 114358941237384)) (node (lf 34638307647519) (lf 140746078748720) (lf 34638307647519) (lf 34638307647519)) (lf 17248936173) (lf 113262784675918)) (node (node (lf 2080612369) (lf 1116988373153349678) (lf 2080612369) (lf 2080612369)) (lf 8707800064226900869260) (lf 114852675792889672658288700) (lf 819738698689249304)) (node (node (lf 11745468587) (lf 1004384090293698574) (lf 11745468587) (lf 11745468587)) (lf 1630359) (lf 3359031) (lf 9150512885654113337368))) (node (node (node (lf 10403045515) (lf 113256140750876) (lf 10403045515) (lf 10403045515)) (node (lf 1098981675319574676) (lf 9002893888271801679880) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 6778560549) (lf 107213658325020)) (node (node (lf 810731505810817156) (lf 9298086841542593069086) (lf 810731505810817156) (lf 810731505810817156)) (lf 12819226783) (lf 68727329169461) (lf 9297843639466133225488)) (node (node (lf 10773348921001831055364) (lf 900819987475267638) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1712209) (lf 9445881521099197104318) (lf 7600770210677578252312)) (node (node (lf 26941189349391) (lf 1004396185324437524) (lf 26941189349391) (lf 26941189349391)) (lf 16711885001) (lf 3424597) (lf 810734797835190300)))) (node (node (node (node (lf 873778601320824964) (lf 1144006672784883740) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 131403384971407) (lf 122606687027238) (lf 131403384971407) (lf 131403384971407)) (lf 2056347) (lf 3162479)) (node (node (lf 87420906365067) (lf 9150341752166807830558) (lf 87420906365067) (lf 87420906365067)) (node (lf 66524279136281) (lf 8781505944386189901844) (lf 66524279136281) (lf 66524279136281)) (lf 7449960491) (lf 927848736225869854)) (node (node (lf 972861642219094152) (lf 810740298346299432) (lf 972861642219094152) (lf 972861642219094152)) (lf 15503794375) (lf 16712130743) (lf 6715326490739862650896)) (node (node (lf 1035923583082487942) (lf 1135023662652194900) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1728659) (lf 3293449) (lf 7822203197156533583896))) (node (node (node (lf 13221666949) (lf 1116988373152940060) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 14160429104) (lf 12148170899) (lf 12148170899)) (lf 138553297895628) (lf 3506557)) (node (node (lf 44531361898509) (lf 9150368773764572102686) (lf 44531361898509) (lf 44531361898509)) (node (lf 173726931255324) (lf 846767993437749286) (lf 173726931255324) (lf 173726931255324)) (lf 1957999) (lf 107214464090164)) (node (node (lf 85837127663780156267462668) (lf 136350985551968) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 972891882211803272) (lf 2072827) (lf 819734303461523472)) (node (node (lf 57728186064937) (lf 1004380791624548364) (lf 57728186064937) (lf 57728186064937)) (lf 729111) (lf 3326245) (lf 9150404799263056248856))) (node (node (node (lf 92918464454789) (lf 1135007169977434140) (lf 92918464454789) (lf 92918464454789)) (node (lf 64325524299813) (lf 130856849883192) (lf 64325524299813) (lf 64325524299813)) (lf 1990885) (lf 878297595049787416)) (node (node (lf 3422740499) (lf 9371765731446508404766) (lf 3422740499) (lf 3422740499)) (node (lf 1564855) (lf 855787287454646328) (lf 1564855) (lf 1564855)) (lf 17181819116) (lf 138551552344160)) (node (node (lf 6509813777) (lf 9371765743541136310324) (lf 6509813777) (lf 6509813777)) (lf 61028197556239) (lf 139104664527037) (lf 954846689523630104)) (node (node (lf 130303739125925) (lf 122605076348942) (lf 130303739125925) (lf 130303739125925)) (lf 5973385289) (lf 3277113) (lf 9150539907251877609496))) (node (node (node (lf 1155085) (lf 1135023662652096540) (lf 1155085) (lf 1155085)) (node (lf 65424767508531) (lf 7231790286609372577804) (lf 65424767508531) (lf 65424767508531)) (lf 16443547813) (lf 107214597963804)) (node (node (lf 954862087049461892) (lf 9298113863140357341214) (lf 954862087049461892) (lf 954862087049461892)) (lf 17181425852) (lf 139104933028069) (lf 94567663894544)) (node (node (lf 99517145063557) (lf 1116992771199860790) (lf 99517145063557) (lf 99517145063557)) (lf 44535523123217) (lf 70927023841377) (lf 9297870665461944008728)) (node (node (lf 61026184060967) (lf 1099000914557960212) (lf 61026184060967) (lf 61026184060967)) (lf 1007709) (lf 3424599) (lf 954849988058529820))))) (node (node (node (node (node (lf 90119) (lf 94569274605596) (lf 90119) (lf 90119)) (node (lf 61026049810471) (lf 1004406082002976804) (lf 61026049810471) (lf 61026049810471)) (lf 1007691) (lf 3408225)) (node (node (lf 112709673787531) (lf 1135043453861691420) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407757334) (lf 1071934784022183950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7449927719) (lf 13087014940)) (node (node (lf 10268893331) (lf 9298275992726942973982) (lf 10268893331) (lf 10268893331)) (lf 1630403) (lf 9298276040563618513076) (lf 918813493921284112)) (node (node (lf 1026915284316102788) (lf 1117002666804510792) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 114912858316945) (lf 17249067257) (lf 756688306724732952))) (node (node (node (lf 2483134469) (lf 112161729380380) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664227982) (lf 122606687420454) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8389402717) (lf 3408249)) (node (node (lf 113810124972175) (lf 819749700785061918) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819341491) (lf 90163711967268) (lf 12819341491) (lf 12819341491)) (lf 16040943819) (lf 1144021518340046878)) (node (node (lf 2080612379) (lf 9298086847040151207976) (lf 2080612379) (lf 2080612379)) (lf 57729259987013) (lf 113643749955258445950943288) (lf 711647912404434960)) (node (node (lf 31338833174565) (lf 14965956656) (lf 31338833174565) (lf 31338833174565)) (lf 102762974708232082422267924) (lf 3522841) (lf 7379508360984463310872))) (node (node (node (lf 9597689991) (lf 918833285130780700) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579237) (lf 122608700391472) (lf 31339638579237) (lf 31339638579237)) (lf 778271) (lf 3473791)) (node (node (lf 3288473609) (lf 7527082316872943042590) (lf 3288473609) (lf 3288473609)) (node (lf 2072765) (lf 1153012772662345766) (lf 2072765) (lf 2072765)) (lf 17114718439) (lf 927851487487967304)) (node (node (lf 105014031999119) (lf 1144052855360962684) (lf 105014031999119) (lf 105014031999119)) (lf 8634004080183119200394) (lf 2072701) (lf 1134986279256850448)) (node (node (lf 92919873962120) (lf 122604942196748) (lf 92919873962120) (lf 92919873962120)) (lf 1777863) (lf 3195179) (lf 9371846792941266337816))) (node (node (node (lf 110512261177481) (lf 1135017065582231580) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702322573477) (lf 129757338239080) (lf 134702322573477) (lf 134702322573477)) (lf 1990851) (lf 927848735823216664)) (node (node (lf 46731190542357) (lf 9371846796239801221150) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325175) (lf 1098982770468175928) (lf 17114325175) (lf 17114325175)) (lf 16443662515) (lf 774702708455309328)) (node (node (lf 303139) (lf 954862083492184116) (lf 303139) (lf 303139)) (lf 100949364644899552838074382) (lf 115457138711704186634747998) (lf 6198817661073102192664)) (node (node (lf 846771849111306380) (lf 1004417075643023374) (lf 846771849111306380) (lf 846771849111306380)) (lf 6510288921) (lf 3547567) (lf 1143997876692320280)))) (node (node (node (node (lf 1597573) (lf 900812289282998300) (lf 1597573) (lf 1597573)) (node (lf 61027123585063) (lf 1062972118612672548) (lf 61027123585063) (lf 61027123585063)) (lf 1810635) (lf 3514795)) (node (node (lf 918813498284261508) (lf 6420223629252828135454) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107986125593821334) (lf 9002749779680795328532) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1108016365720617126) (lf 878294296917508126)) (node (node (lf 10671546515) (lf 6715398561528040243240) (lf 10671546515) (lf 10671546515)) (lf 7822338331541218279556) (lf 2023543) (lf 1116971880478375952)) (node (node (lf 30239724216359) (lf 1117004865827766348) (lf 30239724216359) (lf 30239724216359)) (lf 14027432081) (lf 2105597) (lf 819749700382408728))) (node (node (node (lf 9463472261) (lf 138550008840220) (lf 9463472261) (lf 9463472261)) (node (lf 1369121227842846736) (lf 122606955397162) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 6241820701) (lf 3539321)) (node (node (lf 7600842263877932630150) (lf 1116987276192055326) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126004373065187498) (lf 9002812838871671652388) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1639378441399517284) (lf 878300895061114926)) (node (node (lf 1269907) (lf 1134999473396383784) (lf 1269907) (lf 1269907)) (lf 57729259970569) (lf 113643749955257345633878072) (lf 6420223621556246741008)) (node (node (lf 57728185999399) (lf 1004393985495842824) (lf 57728185999399) (lf 57728185999399)) (lf 9003002018649834406084) (lf 3473695) (lf 810731502253277208))) (node (node (node (lf 11208417415) (lf 1135006070465789980) (lf 11208417415) (lf 11208417415)) (node (lf 29140480991253) (lf 130856849883184) (lf 29140480991253) (lf 29140480991253)) (lf 106390194929471084095537232) (lf 107212047613968)) (node (node (lf 114908697043081) (lf 9297969747952281223198) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091061) (lf 9003083058147849257002) (lf 16980091061) (lf 16980091061)) (lf 16040714415) (lf 927853686511222860)) (node (node (lf 999903581552427150) (lf 900815589428756526) (lf 999903581552427150) (lf 999903581552427150)) (lf 130305886822541) (lf 68726792364093) (lf 94568200765464)) (node (node (lf 1342097980609806346) (lf 1062972117002059788) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 1827015) (lf 3162419) (lf 9371864807339775852568))) (node (node (node (lf 2885804043) (lf 1135019264605519900) (lf 2885804043) (lf 2885804043)) (node (lf 134702322458773) (lf 1152996279987863560) (lf 134702322458773) (lf 134702322458773)) (lf 7047258149) (lf 1135014318682636312)) (node (node (lf 99516071190661) (lf 9371864810638310735902) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819292335) (lf 9003083069142965534782) (lf 12819292335) (lf 12819292335)) (lf 68727597867093) (lf 7822104113566684741648)) (node (node (lf 1351717) (lf 9298276004821570879540) (lf 1351717) (lf 1351717)) (lf 8781650092566125297806) (lf 115457101795695841518534718) (lf 6715326495137909162008)) (node (node (lf 1433647) (lf 1099000914155307022) (lf 1433647) (lf 1433647)) (lf 14564368585) (lf 3457359) (lf 756691601501437980)))) (node (node (node (node (lf 1204363) (lf 92365419511836) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 1004396186532397094) (lf 131403384971431) (lf 131403384971431)) (lf 1826971) (lf 3195245)) (node (node (lf 43432789811215) (lf 7527028273677414498334) (lf 43432789811215) (lf 43432789811215)) (node (lf 66524279136309) (lf 7010609506107596963860) (lf 66524279136309) (lf 66524279136309)) (lf 13282196222757368004648) (lf 878301993499017246)) (node (node (lf 3825410069) (lf 783718700582027304) (lf 3825410069) (lf 3825410069)) (lf 1630279) (lf 16712130803) (lf 774706006990241808)) (node (node (lf 100616656707719) (lf 1135020364117311566) (lf 100616656707719) (lf 100616656707719)) (lf 1745107) (lf 3350935) (lf 1144008873553674264))) (node (node (node (lf 10000375941) (lf 900815587817930780) (lf 10000375941) (lf 10000375941)) (node (lf 11289920813158069854242) (lf 1071979318270083114) (lf 11289920813158069854242) (lf 11289920813158069854242)) (lf 14832804045) (lf 3391869)) (node (node (lf 1187857) (lf 7600842271570151194654) (lf 1187857) (lf 1187857)) (node (lf 1126004372394033306) (lf 91263223595046) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 16980484301) (lf 107214061436974)) (node (node (lf 4093878293) (lf 100067101638710) (lf 4093878293) (lf 4093878293)) (lf 936859236700815496) (lf 140754200477912) (lf 1135001673762045968)) (node (node (lf 31338833158153) (lf 1004406080123928584) (lf 31338833158153) (lf 31338833158153)) (lf 778329) (lf 3227941) (lf 7600878297068635340824))) (node (node (node (lf 84122371432583) (lf 954863182198259740) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339638464533) (lf 122608297689144) (lf 31339638464533) (lf 31339638464533)) (lf 942187) (lf 711652306357305368)) (node (node (lf 114358941221000) (lf 819742000042917918) (lf 114358941221000) (lf 114358941221000)) (node (lf 69823216672815) (lf 1098982770468175920) (lf 69823216672815) (lf 69823216672815)) (lf 16040960209) (lf 116561319559252)) (node (node (lf 6509813789) (lf 1135002771931267118) (lf 6509813789) (lf 6509813789)) (lf 8707854109071898132620) (lf 114852675792889672121417788) (lf 900803493189877784)) (node (node (lf 11611234443) (lf 1004392886386851854) (lf 11611234443) (lf 11611234443)) (lf 2023575) (lf 3424567) (lf 9298086838244058185752))) (node (node (node (lf 11476787339) (lf 1135020364117164060) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319459988) (lf 6124985642184786214924) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 16443613413) (lf 13087637532)) (node (node (lf 954846693886673028) (lf 9371873817837565493278) (lf 954846693886673028) (lf 954846693886673028)) (lf 17114325151) (lf 139104933028083) (lf 9371630615761105649680)) (node (node (lf 99517413531813) (lf 918834385984782390) (lf 99517413531813) (lf 99517413531813)) (lf 44535523156041) (lf 9408965512754617893054) (lf 7822131139562495524888)) (node (node (lf 61026184060971) (lf 122605479002132) (lf 61026184060971) (lf 61026184060971)) (lf 14564270233) (lf 3490133) (lf 819741997224149020)))) (node (node (node (node (lf 1089541) (lf 95669054717980) (lf 1089541) (lf 1089541)) (node (lf 105015105872015) (lf 1004406082137194534) (lf 105015105872015) (lf 105015105872015)) (lf 9224371956932425629850) (lf 3285391)) (node (node (lf 113809185431691) (lf 9297915704756752678942) (lf 113809185431691) (lf 113809185431691)) (node (lf 66524279119913) (lf 9445588731040941719572) (lf 66524279119913) (lf 66524279119913)) (lf 16040960235) (lf 954870333990141982)) (node (node (lf 118757524684948) (lf 9371765736944066543656) (lf 118757524684948) (lf 118757524684948)) (lf 13490512007) (lf 17114783987) (lf 7379409277394614468624)) (node (node (lf 1035927981128999046) (lf 1144030862041153620) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1744981) (lf 3195149) (lf 783709904489005080))) (node (node (node (lf 13221798021) (lf 1135002771930857500) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 14965735472) (lf 16308936883) (lf 16308936883)) (lf 1826911) (lf 3359103)) (node (node (lf 26939175854089) (lf 9297942726354516951070) (lf 26939175854089) (lf 26939175854089)) (node (lf 173731159187508) (lf 855775192826708006) (lf 173731159187508) (lf 173731159187508)) (lf 69826438094895) (lf 1135014320561684532)) (node (node (lf 1302559) (lf 138550008840288) (lf 1302559) (lf 1302559)) (lf 5302231115) (lf 17114816755) (lf 9371765723749927010320)) (node (node (lf 57727649128457) (lf 1004392886252634124) (lf 57727649128457) (lf 57727649128457)) (lf 679959) (lf 3162407) (lf 9297978751853001097240))) (node (node (node (lf 110510650499205) (lf 1144014369366392860) (lf 110510650499205) (lf 110510650499205)) (node (lf 64324987297813) (lf 134155384815672) (lf 64324987297813) (lf 64324987297813)) (lf 1876163) (lf 878300893584719896)) (node (node (lf 10403094675) (lf 7822320294045380313118) (lf 10403094675) (lf 10403094675)) (node (lf 1564847) (lf 882808885621522488) (lf 1564847) (lf 1564847)) (lf 15973843152) (lf 139651063988320)) (node (node (lf 1946361873) (lf 900818887963639860) (lf 1946361873) (lf 1946361873)) (lf 100949364644900102929465414) (lf 9445872513900345000124) (lf 83569326391320)) (node (node (lf 103915460059277) (lf 1004400582968360974) (lf 103915460059277) (lf 103915460059277)) (lf 8120901717) (lf 3178813) (lf 9298113859841822457880))) (node (node (node (lf 9887580933094851559428) (lf 1144030862041055260) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 34638441930791) (lf 747674507715854348) (lf 34638441930791) (lf 34638441930791)) (lf 15369543845) (lf 109964249595932)) (node (node (lf 954862087250813060) (lf 9371900839435329765406) (lf 954862087250813060) (lf 954862087250813060)) (lf 17181425852) (lf 139104933028053) (lf 783705503086903312)) (node (node (lf 125906229469349) (lf 1135007169977778230) (lf 125906229469349) (lf 125906229469349)) (lf 53331750412305) (lf 70927023808609) (lf 9371657641756916432920)) (node (node (lf 34637904994319) (lf 1004393987374891044) (lf 34637904994319) (lf 34637904994319)) (lf 761883) (lf 3391835) (lf 86867861291036))))) (node (node (node (node (node (lf 155655) (lf 783718697226534940) (lf 155655) (lf 155655)) (node (lf 61027123585067) (lf 1004410480049553444) (lf 61027123585067) (lf 61027123585067)) (lf 1007643) (lf 3440993)) (node (node (lf 95117487743109) (lf 1144050653250650140) (lf 95117487743109) (lf 95117487743109)) (node (lf 855784546461073558) (lf 8781587005880947834894) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040911015) (lf 136352529055772)) (node (node (lf 10671562903) (lf 9372062969021915398174) (lf 10671562903) (lf 10671562903)) (lf 1663171) (lf 9298276040563618382004) (lf 927820693310242832)) (node (node (lf 1026919682362613892) (lf 1135017065582428232) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 14027448521) (lf 2105599) (lf 9150341748868272947224))) (node (node (node (lf 4630618117) (lf 116559775957020) (lf 4630618117) (lf 4630618117)) (node (lf 26941189333009) (lf 1062972118746890278) (lf 26941189333009) (lf 26941189333009)) (lf 6510321693) (lf 3424633)) (node (node (lf 113811198713999) (lf 900814494077878302) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819341467) (lf 90166933192740) (lf 12819341467) (lf 12819341467)) (lf 16040943787) (lf 107213658783784)) (node (node (lf 10671579283) (lf 9371873823335123632168) (lf 10671579283) (lf 10671579283)) (lf 40136939708425) (lf 113643749955258445950812216) (lf 9150296708473952649232)) (node (node (lf 57727112241189) (lf 1004379691844468744) (lf 57727112241189) (lf 57727112241189)) (lf 134704738771093) (lf 3391773) (lf 7527082313574408159256))) (node (node (node (lf 11208302727) (lf 954862082686615580) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579221) (lf 122609505796144) (lf 31339638579221) (lf 31339638579221)) (lf 1827023) (lf 3506559)) (node (node (lf 44533509398537) (lf 7822230222052832739358) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685058221) (lf 9445588740936546369574) (lf 12685058221) (lf 12685058221)) (lf 16040911055) (lf 954873085252239432)) (node (node (lf 999886538786652302) (lf 6715425586424339398702) (lf 999886538786652302) (lf 999886538786652302)) (lf 1679437) (lf 68727732019261) (lf 1143993478645809168)) (node (node (lf 11342758024) (lf 1004406080392364044) (lf 11342758024) (lf 11342758024)) (lf 2023641) (lf 3178801) (lf 7822338305145354944536))) (node (node (node (lf 110512261243017) (lf 1144024264971190300) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702322573461) (lf 130856849883240) (lf 134702322573461) (lf 134702322573461)) (lf 1089999768121016514) (lf 954870333587488792)) (node (node (lf 46732801187861) (lf 7822338308443889827870) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226783) (lf 1153025966801928248) (lf 12819226783) (lf 12819226783)) (lf 9224480056519836713138) (lf 6420151563962208682000)) (node (node (lf 319523) (lf 1116991671688233012) (lf 319523) (lf 319523)) (lf 131405532717199) (lf 115457138711704186634616894) (lf 774706007527112728)) (node (node (lf 1062952877763674276) (lf 122605076807694) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 8120901705) (lf 3391821) (lf 9298275989428408090648)))) (node (node (node (node (lf 1138823) (lf 918826688060915740) (lf 1138823) (lf 1138823)) (node (lf 61027123585039) (lf 1071979317867429924) (lf 61027123585039) (lf 61027123585039)) (lf 2056413) (lf 3342691)) (node (node (lf 918828891447050372) (lf 6641584558137745408030) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1107989974220062870) (lf 801722101290909716) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 66527500754985) (lf 107213927727134)) (node (node (lf 10671546503) (lf 7379481348182792060968) (lf 10671546503) (lf 10671546503)) (lf 8412634141899923931268) (lf 8523817079) (lf 1134986279256293392)) (node (node (lf 88859811084653856798556166) (lf 1135019264605683788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14027399313) (lf 2105593) (lf 94568201322520))) (node (node (node (lf 10000343173) (lf 139649520484380) (lf 10000343173) (lf 10000343173)) (node (lf 167129056083984) (lf 122606955462698) (lf 167129056083984) (lf 167129056083984)) (lf 8389369933) (lf 3187075)) (node (node (lf 7600842271574581174410) (lf 1135001674701570078) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1126004373065187482) (lf 90166933258276) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 1639370194860933196) (lf 878301994572759086)) (node (node (lf 1269899) (lf 1144006672785342504) (lf 1269899) (lf 1269899)) (lf 57729796874249) (lf 140754200477940) (lf 7600815242275805528080)) (node (node (lf 31339370061861) (lf 1004396184519131144) (lf 31339370061861) (lf 31339370061861)) (lf 8117540287063797563540) (lf 3490079) (lf 9371756720948718764056))) (node (node (node (lf 13356032135) (lf 1144013269854748700) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412517) (lf 134155384815664) (lf 64324987412517) (lf 64324987412517)) (lf 843877) (lf 878288798419763216)) (node (node (lf 79724123619464) (lf 9371756724247253647390) (lf 79724123619464) (lf 79724123619464)) (node (lf 16980091053) (lf 103358120001584) (lf 16980091053) (lf 16980091053)) (lf 140203773255855) (lf 1135019269370642508)) (node (node (lf 8191210140077751713934) (lf 927837187193028654) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8707854109071898132676) (lf 114852675792889672658419804) (lf 783709901133414424)) (node (node (lf 10994736874783047434250) (lf 1071979316256817164) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 2023647) (lf 3326259) (lf 7822347312344609701912))) (node (node (node (lf 9597722763) (lf 1144026463994478620) (lf 9597722763) (lf 9597722763)) (node (lf 846776247694688404) (lf 846751500763332616) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315693605) (lf 1144021517937393688)) (node (node (lf 117108257235077) (lf 927828391100006430) (lf 117108257235077) (lf 117108257235077)) (lf 12819292319) (lf 68727597867061) (lf 684626314640162832)) (node (node (lf 10773132748219717271556) (lf 9372062981116543303732) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 8781650092566125265038) (lf 9445881521099734106334) (lf 7379409281792660979736)) (node (node (lf 26941189349415) (lf 1153044109683851278) (lf 26941189349415) (lf 26941189349415)) (lf 16711885013) (lf 3375445) (lf 94568603435036)))) (node (node (node (node (lf 1597579) (lf 1116985074618007580) (lf 1597579) (lf 1597579)) (node (lf 105015105904783) (lf 122606686961702) (lf 105015105904783) (lf 105015105904783)) (lf 2056395) (lf 3260781)) (node (node (lf 43433863553039) (lf 7600815249972386922526) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772715033) (lf 9002857866071852417044) (lf 31339772715033) (lf 31339772715033)) (lf 13282128667113555558440) (lf 900827138461597726)) (node (node (lf 84628054252196339615170568) (lf 9297942731852075089960) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 5302198343) (lf 17114800375) (lf 6420178585559972954128)) (node (node (lf 819750800968704134) (lf 1144027563506270286) (lf 819750800968704134) (lf 819750800968704134)) (lf 1728707) (lf 3547567) (lf 6641611576436974796824))) (node (node (node (lf 13221601413) (lf 954858784151683100) (lf 13221601413) (lf 13221601413)) (node (lf 11289920812058490978322) (lf 1099000916034355242) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 16980353237) (lf 3416479)) (node (node (lf 1140973581) (lf 7822203200455068467230) (lf 1140973581) (lf 1140973581)) (node (lf 1548349) (lf 91266444820518) (lf 1548349) (lf 1548349)) (lf 16980484269) (lf 1135014320159031342)) (node (node (lf 4093878285) (lf 109962706288712) (lf 4093878285) (lf 4093878285)) (lf 972888033719779464) (lf 140754200461528) (lf 783705506442493968)) (node (node (lf 57728185999397) (lf 122604674154504) (lf 57728185999397) (lf 57728185999397)) (lf 729159) (lf 3260709) (lf 7822239225953552613400))) (node (node (node (lf 110511187370119) (lf 100062001020956) (lf 110511187370119) (lf 110511187370119)) (node (lf 64325255864357) (lf 14966128696) (lf 64325255864357) (lf 64325255864357)) (lf 106994141370981130044981282) (lf 711652308504789016)) (node (node (lf 1204243) (lf 9150404802561591132190) (lf 1204243) (lf 1204243)) (node (lf 69823216672799) (lf 1099009158747635760) (lf 69823216672799) (lf 69823216672799)) (lf 17248936145) (lf 1135023667417153620)) (node (node (lf 2080579601) (lf 1144009971320225838) (lf 2080579601) (lf 2080579601)) (lf 8707854109071898083468) (lf 114852675792886373586534460) (lf 918817891967795224)) (node (node (lf 1053937981860438154) (lf 1004393985898496014) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 9076798002143725928598) (lf 3522871) (lf 9371873814539030609944))) (node (node (node (lf 13624270987) (lf 116554675683356) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 666609713886167052) (lf 1499191) (lf 1499191)) (lf 15906676933) (lf 107214061027356)) (node (node (lf 954862087250813074) (lf 954849988864278558) (lf 954862087250813074) (lf 954862087250813074)) (lf 1556668) (lf 136905641320661) (lf 711647907975233552)) (node (node (lf 95119098552453) (lf 927841585239539766) (lf 95119098552453) (lf 95119098552453)) (lf 53331750412365) (lf 2105473) (lf 711652310450946072)) (node (node (lf 34637904994343) (lf 122605479067668) (lf 34637904994343) (lf 34637904994343)) (lf 16711884953) (lf 3539285) (lf 900806791724777500)))) (node (node (node (node (lf 872488965) (lf 98967589650460) (lf 872488965) (lf 872488965)) (node (lf 131404458746023) (lf 1004407181648838694) (lf 131404458746023) (lf 131404458746023)) (lf 1810525) (lf 3482023)) (node (node (lf 87420906365063) (lf 9371702681051725103134) (lf 87420906365063) (lf 87420906365063)) (node (lf 66524279119897) (lf 747687701318516772) (lf 66524279119897) (lf 66524279119897)) (lf 15906726091) (lf 107212987695134)) (node (node (lf 972861642219094152) (lf 900812290893873192) (lf 972861642219094152) (lf 972861642219094152)) (lf 15503843527) (lf 17114783927) (lf 7526983229984559317008)) (node (node (lf 1035927981531652230) (lf 1135043453861691488) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 102762974726248130400632900) (lf 3293453) (lf 9150368770466037219352))) (node (node (node (lf 1105927) (lf 1144009971319816220) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 122608163455024) (lf 12282388627) (lf 12282388627)) (lf 794719) (lf 3383707)) (node (node (lf 3288473615) (lf 9371729702649489375262) (lf 3288473615) (lf 3288473615)) (node (lf 1423205656064065564) (lf 936839987327336486) (lf 1423205656064065564) (lf 1423205656064065564)) (lf 13503516619794991923246) (lf 918841538581725238)) (node (node (lf 2080563215) (lf 139649520484448) (lf 2080563215) (lf 2080563215)) (lf 7181279307) (lf 2089211) (lf 927820694518611984)) (node (node (lf 57728185999369) (lf 1004393985764278284) (lf 57728185999369) (lf 57728185999369)) (lf 974919) (lf 3211559) (lf 9371765728147973521432))) (node (node (node (lf 92919001325701) (lf 954873077803057180) (lf 92919001325701) (lf 92919001325701)) (node (lf 93091568025198314593337364) (lf 122608163815484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1990887) (lf 878301993096364056)) (node (node (lf 7748434236364146507923) (lf 900806793335734302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564831) (lf 1098981670956531768) (lf 1564831) (lf 1564831)) (lf 17181819088) (lf 1144052856904466556)) (node (node (lf 6509797401) (lf 918833286473154612) (lf 6509797401) (lf 6509797401)) (lf 100948774286038799349235726) (lf 9445872513899808129212) (lf 1116976278524887064)) (node (node (lf 130303739125901) (lf 122605076414478) (lf 130303739125901) (lf 130303739125901)) (lf 5973385241) (lf 3195197) (lf 9371900836136794882072))) (node (node (node (lf 9887797105876965343236) (lf 136347495694364) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730989123407855654) (lf 1098955282677432332) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1892455) (lf 112163272884252)) (node (node (lf 1237015) (lf 1116979577060327454) (lf 1237015) (lf 1237015)) (lf 2097342) (lf 136905641205973) (lf 810727101253779472)) (node (node (lf 125906229502117) (lf 1144014369366736950) (lf 125906229502117) (lf 125906229502117)) (lf 53331750395977) (lf 70926889590881) (lf 774711505085333528)) (node (node (lf 61027123601455) (lf 1004396186398179364) (lf 61027123601455) (lf 61027123601455)) (lf 680011) (lf 3490139) (lf 1116979577059786780))))) (node (node (node (node (node (lf 1106053) (lf 810740295393411100) (lf 1106053) (lf 1106053)) (node (lf 61026049810447) (lf 1004417077119418404) (lf 61026049810447) (lf 61026049810447)) (lf 104576584825608356753915930) (lf 3473761)) (node (node (lf 112709673787525) (lf 1144052852273938460) (lf 112709673787525) (lf 112709673787525)) (node (lf 1107989974220161190) (lf 6567779561946705330196) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16577781927) (lf 138551552344092)) (node (node (lf 10268893319) (lf 9372080983420424912926) (lf 10268893319) (lf 10268893319)) (lf 46734412161093) (lf 9298262528114529304756) (lf 954842291477118992)) (node (node (lf 1026919682631049348) (lf 1144024264971386952) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14027448465) (lf 17249050873) (lf 783720903363379224))) (node (node (node (lf 2483200005) (lf 11543511068) (lf 2483200005) (lf 2483200005)) (node (lf 1369121227842846736) (lf 1099000915765919782) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 6241820749) (lf 3449251)) (node (node (lf 6420178585566483398790) (lf 954857689606422558) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819259563) (lf 1153011673150652452) (lf 12819259563) (lf 12819259563)) (lf 15772246187) (lf 13087637600)) (node (node (lf 10671579275) (lf 954855486422417448) (lf 10671579275) (lf 10671579275)) (lf 57729259986953) (lf 113643491687329514818043960) (lf 9297870661063897497616)) (node (node (lf 31339370061863) (lf 1004380791356112904) (lf 31339370061863) (lf 31339370061863)) (lf 134705007206549) (lf 3522845) (lf 7600869289869380583448))) (node (node (node (lf 10134610055) (lf 98962489376796) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864371) (lf 14966128688) (lf 64325255864371) (lf 64325255864371)) (lf 2089183) (lf 3539327)) (node (node (lf 79724190736521) (lf 810734800788160542) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091053) (lf 1098971775351783466) (lf 16980091053) (lf 16980091053)) (lf 17114718415) (lf 109964249792584)) (node (node (lf 999903581552459926) (lf 810743596881182766) (lf 999903581552459926) (lf 999903581552459926)) (lf 59928820162629) (lf 70926889492541) (lf 711652306021744664)) (node (node (lf 11342741640) (lf 1004417075508805644) (lf 11342741640) (lf 11342741640)) (lf 1777815) (lf 3211569) (lf 9150503878454858579992))) (node (node (node (lf 1138699) (lf 954875276826345500) (lf 1138699) (lf 1138699)) (node (lf 103915996881045) (lf 134155384815720) (lf 103915996881045) (lf 103915996881045)) (lf 1876069) (lf 107212585041944)) (node (node (lf 99516071190675) (lf 9150503881753393463326) (lf 99516071190675) (lf 99516071190675)) (node (lf 17114325167) (lf 9445588753031174275132) (lf 17114325167) (lf 17114325167)) (lf 2007157) (lf 6641512492847125954576)) (node (node (lf 352291) (lf 1135006070466150452) (lf 352291) (lf 352291)) (lf 8781650092566125297862) (lf 115457138711704186097745982) (lf 6420178589958019465240)) (node (node (lf 1062952877763674252) (lf 1062972117136277518) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 5973286937) (lf 3359055) (lf 9372062965723380514840)))) (node (node (node (node (lf 1204359) (lf 927833887449874460) (lf 1204359) (lf 1204359)) (node (lf 105015105904807) (lf 1099000915631702052) (lf 105015105904807) (lf 105015105904807)) (lf 1810587) (lf 3228009)) (node (node (lf 1171471) (lf 6715371534432717832222) (lf 1171471) (lf 1171471)) (node (lf 31339772813353) (lf 9002812830075578630164) (lf 31339772813353) (lf 31339772813353)) (lf 66527500738601) (lf 878297595452440606)) (node (node (lf 12282224791) (lf 7527055300772736909352) (lf 12282224791) (lf 12282224791)) (lf 8412670170696942895236) (lf 8121147447) (lf 1143993478645252112)) (node (node (lf 88859811120682653817520134) (lf 954876377143345230) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 941365585509941392) (lf 3252619) (lf 1116987275789402136))) (node (node (node (lf 11074084997) (lf 810743593928343580) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 1004410480452206634) (lf 1466419) (lf 1466419)) (lf 6241755165) (lf 3219847)) (node (node (lf 7600842271574581174406) (lf 1144008873956327454) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1126004373065121946) (lf 1098968476816965668) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 15906726061) (lf 900827139535339566)) (node (node (lf 4093878299) (lf 95669055127598) (lf 4093878299) (lf 4093878299)) (lf 972891882211819716) (lf 1153058410315284696) (lf 756683908678221840)) (node (node (lf 26940786647049) (lf 122604673695752) (lf 26940786647049) (lf 26940786647049)) (lf 9003002018649834406036) (lf 3178789) (lf 7379517368183718068248))) (node (node (node (lf 1122313) (lf 900819985864507420) (lf 1122313) (lf 1122313)) (node (lf 64324987412501) (lf 140752454680624) (lf 64324987412501) (lf 64324987412501)) (lf 876645) (lf 107212048171024)) (node (node (lf 114358941237388) (lf 7379517371482252951582) (lf 114358941237388) (lf 114358941237388)) (node (lf 1564735) (lf 6979780656) (lf 1564735) (lf 1564735)) (lf 9372022478413690945710) (lf 1144026468625399884)) (node (node (lf 2080612377) (lf 954858784957300782) (lf 2080612377) (lf 2080612377)) (lf 8117504253868195217548) (lf 114852675792889672658419772) (lf 810731499300290584)) (node (node (lf 10994736874783047434250) (lf 1099000914021089292) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1826967) (lf 3391797) (lf 927825092565123096))) (node (node (node (lf 11476770955) (lf 954876376337989660) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675319574692) (lf 1152996279987929096) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 7852564517) (lf 107212987154460)) (node (node (lf 117110136316053) (lf 9150512888952648220702) (lf 117110136316053) (lf 117110136316053)) (lf 17114325175) (lf 66528305913909) (lf 9150269686876188377104)) (node (node (lf 10773348927599102173218) (lf 9372080995515052818484) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 8781650092016033906830) (lf 9445881521099733975230) (lf 7526983234382605828120)) (node (node (lf 34637904994347) (lf 1004393986301149204) (lf 34637904994347) (lf 34637904994347)) (lf 14564368537) (lf 3391829) (lf 783713199668314140)))) (node (node (node (node (lf 1597587) (lf 1134999473395925020) (lf 1597587) (lf 1597587)) (node (lf 131404458746027) (lf 1004400584578973734) (lf 131404458746027) (lf 131404458746027)) (lf 1663131) (lf 3342701)) (node (node (lf 43433863667727) (lf 756691605259616286) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524279136297) (lf 9445579723841686962196) (lf 66524279136297) (lf 66524279136297)) (lf 7449976939) (lf 918841536971112478)) (node (node (lf 84122707067016) (lf 9371729708147047514152) (lf 84122707067016) (lf 84122707067016)) (lf 13893181639) (lf 16712130791) (lf 6641539514444890226704)) (node (node (lf 1035927981531660455) (lf 1117009263874277460) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1990867) (lf 3227913) (lf 6715398552731947221016))) (node (node (node (lf 11074183301) (lf 95663954444316) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 122607492284464) (lf 12282405043) (lf 12282405043)) (lf 16980353229) (lf 3441021)) (node (node (lf 26939175854093) (lf 783713203023888414) (lf 26939175854093) (lf 26939175854093)) (node (lf 68723570810909) (lf 801731996895559718) (lf 68723570810909) (lf 68723570810909)) (lf 15906480301) (lf 954870335466537012)) (node (node (lf 33537050976269) (lf 116559776055380) (lf 33537050976269) (lf 33537050976269)) (lf 972891882211819656) (lf 8523849851) (lf 810727104206766096)) (node (node (lf 31339370061833) (lf 1071979315988381704) (lf 31339370061833) (lf 31339370061833)) (lf 974937) (lf 3309861) (lf 819738701508034584))) (node (node (node (lf 84122371432581) (lf 1116992771199516700) (lf 84122371432581) (lf 84122371432581)) (node (lf 64325255864341) (lf 129757338239032) (lf 64325255864341) (lf 64325255864341)) (lf 1892581) (lf 878288798956634136)) (node (node (lf 3422724115) (lf 9297978755151535980574) (lf 3422724115) (lf 3422724115)) (node (lf 69823216607263) (lf 1098976173398360114) (lf 69823216607263) (lf 69823216607263)) (lf 17248919761) (lf 136352529055840)) (node (node (lf 6509813785) (lf 819754094670823476) (lf 6509813785) (lf 6509813785)) (lf 61028331806735) (lf 141304224719069) (lf 927825091356753944)) (node (node (lf 95119232770189) (lf 1004396184921784334) (lf 95119232770189) (lf 95119232770189)) (lf 6510288981) (lf 3227961) (lf 954846690329395224))) (node (node (node (lf 13624500363) (lf 1117009263874179100) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 666609714423037964) (lf 31339772796967) (lf 31339772796967)) (lf 16443547845) (lf 107214463729692)) (node (node (lf 7822230218758660702340) (lf 9150539910550412492830) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 17181425852) (lf 139104664576213) (lf 756683904920027152)) (node (node (lf 125905692598437) (lf 954863183003811894) (lf 125905692598437) (lf 125905692598437)) (lf 53331750412361) (lf 70927023841401) (lf 9150296712871999160344)) (node (node (lf 26941189316623) (lf 1062972117538930708) (lf 26941189316623) (lf 26941189316623)) (lf 778333) (lf 3359063) (lf 918821190502694940)))) (node (node (node (node (lf 2483101701) (lf 100067101294620) (lf 2483101701) (lf 2483101701)) (node (lf 131404458745999) (lf 1004410480183771174) (lf 131404458745999) (lf 131404458745999)) (lf 6510321749) (lf 3252619)) (node (node (lf 113809185431687) (lf 783720903766032414) (lf 113809185431687) (lf 113809185431687)) (node (lf 11511025036863824265240) (lf 747687701855387684) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 15906726059) (lf 1116999920575774750)) (node (node (lf 118757524684936) (lf 918826689403387944) (lf 118757524684936) (lf 118757524684936)) (lf 8486430125394151096454) (lf 2039929) (lf 7600770206279531741200)) (node (node (lf 1384489) (lf 1144050653250650208) (lf 1384489) (lf 1384489)) (lf 102762089264516544363790356) (lf 3375385) (lf 9297942723055982067736))) (node (node (node (lf 2617319431) (lf 819754091852234780) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177462849682) (lf 122608297689136) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 778319) (lf 3408255)) (node (node (lf 44533509398543) (lf 6715425577628246376478) (lf 44533509398543) (lf 44533509398543)) (node (lf 1548469) (lf 91266444886054) (lf 1548469) (lf 1548469)) (lf 17114718443) (lf 107214598307894)) (node (node (lf 4228112399) (lf 1135043457082949752) (lf 4228112399) (lf 4228112399)) (lf 13893214411) (lf 2056435) (lf 954842292282884112)) (node (node (lf 92919873962120) (lf 1004396184787566604) (lf 92919873962120) (lf 92919873962120)) (lf 103367511432038938879508502) (lf 3227943) (lf 7822320290746845429784))) (node (node (node (lf 92919001391241) (lf 109957605818396) (lf 92919001391241) (lf 92919001391241)) (node (lf 93091568025198314593222676) (lf 1071979319478042684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1892547) (lf 900827138058944536)) (node (node (lf 1220629) (lf 9150485867354883948574) (lf 1220629) (lf 1220629)) (node (lf 2089151) (lf 1153024867290284088) (lf 2089151) (lf 2089151)) (lf 17181802704) (lf 684626310076760080)) (node (node (lf 6509797393) (lf 9298077846437966217268) (lf 6509797393) (lf 6509797393)) (lf 100949364644900102929465358) (lf 9335178535360133824700) (lf 1134990677302804504)) (node (node (lf 130303739076749) (lf 1004406080526581774) (lf 130303739076749) (lf 130303739076749)) (lf 6510288969) (lf 3277117) (lf 1116976278525444120))) (node (node (node (lf 9887797112474236461066) (lf 138546787385372) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 93696104730989123407855638) (lf 8781397854696597929998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449944167) (lf 113262784528412)) (node (node (lf 3691192343) (lf 1134993975838244894) (lf 3691192343) (lf 3691192343)) (lf 2097340) (lf 136905641074869) (lf 819734300642738192)) (node (node (lf 810742502202318980) (lf 9372080996614564446262) (lf 810742502202318980) (lf 810742502202318980)) (lf 53331750363153) (lf 17249067261) (lf 6420223625954293252120)) (node (node (lf 61026184060943) (lf 122606552743972) (lf 61026184060943) (lf 61026184060943)) (lf 1007699) (lf 3318163) (lf 1134993975837704220))))))
set_option maxRecDepth 524288 in
private def p16316 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x141619f836688b3142422c8504889b1134116460b883e15f4275844b15ea0e8223dc51d0add00ee01d847b030d16f619d835a850b08dc142417b80720c320bcc17b02f20c4227ac037076111c627a85bc86db0fbc5a6427d8a222d12119c44506d908c62bf827c805311c4014416988d22c0a06bc16901ad073e0b48232831b05a4118416582ca06320b3c167039d0e8e1c883a282df058c0b7435d887e0d721d0c39107410e761c8839c889710f42254565888215920a0c4430281159e22085668ac711042b1456b888215aa1b1c43f06c50d8621f836086b710fc1ad435f887e0d7a0b6c16302d9101e30584068b2f187c2cb45d78c3e175a2eec62f0bb916c631785b08bff18bc30943bf8c4e0efa2fec6270c4917e631a85f88bcb18d42f245cf8c6a173a2f0c5e10c2116662ff85988bb3186c2ec45fb8c5a1862203c5fd080d17e62fd8406877f17e41df418f82ca063a184c3eb08660c222b4c4410ad10fde28783f689cb0fd45a541cd82ce0732155c44705550e5e1cb84e481bb0e6406e43ad87260eb21d8c39307610d0e182834286170c04185430d86020c321b4c44506d10c7e181831e86d711141b54367888a0d9a1b7c44506dd15ce22385728adb111c2b64571888e15c25abc1090241052e224814a828b11240a241478892051a2b7c4470add14ee28d853a95e311245784b55820604620a6c44902990d4e19f835296a7028409482f1029311240a44b25964a14922f1c4230a6e14342f14b5181fe0a0a5a7c3d302352d3608d811f01d22cb2093c449024d2226278839108620adc4444b398be618e2444c55101ca222204ecb2f0a4d026604c809d003111461f4843108a1178e1f0857d0bc518ce14b850f0a4917be28685770a6e10c415b84ed0bc72ce42a842358a1a15dc29b83db09d6149431186350bde18cc11a45a78bc6169a31ec5290c4218ee31e84410c7615925a5c5190a652d2614b850f0a512d1e0438018873f0e441cf42ef888e0bba1e8c3f300c2034c068806d011a00d4019833107a204622f9c60b0be5179e31e85e6968b0b4c59d4b4387720edc1414b4187220f6c07284ef08560e82184c39306112cfe1e383d30a5d05c6224817095df11245774b3d81ce2cb259dc18b05050ebe1c983ae96731494143c2870c652cde597852488a30e440718450966b162c17b42878c6a188a142c28507a60a1a207c3ef02351036206840f05592cce1c8845189d60e82177c2ef08a12cc60308af6965f2bcc3114b2d80ae014c00c4b2b8b160bfa594c4ef0a490bb622482ec964f14dc58545d18c7a1742580cb010ba12c9658986208bef18f42fb83be8c3b190c2f5c61d0bd509f616f82c305f508d6218839109d6154409983a081b309f414180d904692c8e0828b1c964311241798aee875f03bc1d7436d870e0db22adc2c30ab52c762248b1c963f0f341e98b1d85ba2bba58dc27f0ba7189c2e945a18c4e16822adc5390ab514ee1cb853b09c92c66223853d05e615ca58bc39308660eba1d5c393075d0c2618483aa92130e4c1d546098c161822261c237055912fe25f84c308c9200e1fa811a8efb1124170810f028d170e1fa85c2824f049c04c81448bab178c2ea46298c52200a30bc6170bdd18a6484877d0c512c563008b138c7a18ea588c43709661572587c23705112c36094844915de0ab4085810f047d1df648482dd089205c43be815d10052c2e220851105aa159220cc4190aa12c2631a8632911318dc2f883a08c53054c44445f18c4e17c2176c2ed021e2bba30bc6350c7d160e29e8515088e160c16f856e8833106431945c38212046a2dec39309fa128423244f989e613e423245ad8c1616b22d2c6350b4916ee304860b0c51122629b855082e304145774029805205c2243c489090e0f52228c53d0a3a15ba226c6170b61081e2d8862f0b8e08a20e6c499040e01ac0e64201808208040b185bb031a1134228816f16122c2a2ddc1630b7616f4316862f0b5e170c0b7844f1615177e30d85de961701ac10081cc8a630fc42984b0986aa16ba583c13500f52c163f8874f02ae211a0e5c1f100d6072a12cc16308de09640b74b03892e12aa29ac069016e01ea0e5c1630395128e01c84a28a5b14b41e285348c1f187c307412d825a04ac00c459b8c5e166a580c63d0c41089e05b82268b9706240e245a38c5a172a2cac5950b452bfe09a82b886230c041884615809a0f522c8c6150b22177c09a82bc8b83170415d4afd868a022a30bc62f0b8d164e2c986168c1b18b42dd45bf807611ec0c2458f8b1e16fa22ac4550b26183257dc03715f311e40c3449d893a106a520c5bb0c5a17122edc62f0b85035e06b82308b830d542ed440b860200ec23d830c861f0c0401d847b061d0d5631685c086a30d5420583508b3b17fc2ce45b3807611ec0c140af8c3e16ca056c3bf0b52189c2fc400d815a00340574541890a126c267453f948629041ea43c385620ce62a0853f08c90c6e093801886330c6418d819c86670ce41e1833289470c041d484770621128625184a1083504761f9811c95ef0fcc08f4af58c062bce31a85ee883318d430142c78a72074416382ae855714f42b8412187ea047a08bc121078e045a154c2ab08320aa2578c10b024a0532577c129028d0fde1f482990a490ece1c883b307ee0e82576c16302e1) (q (ReplayFast.packedGroup 6 0xcae15a81e483b707244dd84bd03ba282c504846913fe07ac0ed8a03088a08a42e485c70c1e163c2ff85fb141a136c24b847f095a12541a28321071e021406589a906562814186816908ee152450745fb83d6086410989d313f601042408164897b27fc0ee8a0b141226fc50089d30f06283424b81ff08fe272c4e780b3045617142fd84bd06ae281c4fbc0cb038d273e5048a0d08fe27fc0ff8a0b092e11a422289f7045617242e389cf09b527de2348445017e281c11485c90b8e273e30785ff092a12b41908345071d272e4ff8a0d03fe27da3c1c445088e1e0a4dfc445079e11241e082e513a6003406381c3023e077a172c9fb141227fc05e82e48f07129424284ce8e93104c20882370561024e22284491116024c48840a9808602a20e4c17303be07240b98411079e112420483c10f060ad408d826b0e9226fc4e781d91396157c2a488171256054c44d49f9945627460eb89c08f070f3c1e08783023507260b983cf078207243c189c58236077e4e281df13f2204a4e2c44913a21faa3c1c267138a1d263a481730f0627440efc14f03bd27462248763912e05743b1478382e60f3c22483c1023e039c4e8868b112e057c3c1871093a3054c0a886a50f061cba3a4c173079e11241e088130fd619c40ab81590e921bdc08f80e70f070204596477f8e92077e0a98782839307240b9841308220f3c22483c1056a077c4e881f305620984323811b111620140a7877e93f3055c3a449f78892222c564891283bf07240ef89d1856a05cc2098411079e0f041588261023627cc51d813302261d220efc1c913ee02cc05e8ad503be0ad40b9844508261044224864705620034130826313a127de0e4822d0b8e177456a81df056a0904209841105620ae415d826104c604cc4fc854913ed27462088409056a157c4f389d113d604cc2a4881695ab0ad40e481e7139a2b4e26882fe9597104c20886469593054c4024ac7804605b2500c445089201cc02480b0840b081452a8a3b03622802102c205148e06d44ff4205835a06e450441ef83de2b4c563820515a907be0f78aeb03e62b220f7c1ef03fa2b2a5cbc47f15db11ac5ca802315d9132611584c902cd0b9602082e4948308640ea42e5890207dc1158a4102c9028617280a0970712ec2b3435d862a0ddc1ae4ad7905605743c84aab87da10d427d890886cf131418e83668c2715dc30940db87be0ddc225407181b601c400c4aa987be108c2254a8f8c8619142f5860906b60ed4225478185360a4c14e8780951b2004543c15d0ef51ee62bf88fd0f7221f22bfc57f0ffa05743bb478b903e24cc0ae878a811b0054005808c830311e40c04787970614a23aec151118d15fe0a981570eb9096e497881b02ba1e1a12ac57f05f9094e12d82531556095c543425384aa094c547425b95ae2a3412d8aa89703054c455409d89de0272192c56117020c924b6c15f0e9d25ae4b5857912d9257e210844a8c370ba404c43fd87fa0efa045c06f01150eae464850f117d0cde0ae86768637108c210895e807324241d5803901e105261c68336821712ec18a833b0c3615aa04cc10b01320436085814b0292043418d4b95892a17842dc42fb85860b7417d4b93825205225c8c2d3128d1b7e0ac86de8667018c19941478b162c42085c1250216051a54cc4cf05a612ec54c4b8f849209fa58fc38d01a525fe43f8577110114960858b1c850f149414385548f73053c3ef461f871a187a2b7c53d163e15ba2aec15d0e7d12d625a855c8c57074415440a1814205222cfc50f0a1a216a293c2e90add02761ed809d07410cce1c683328767143c286897e874713b42758962872312d40f4432787c22e3a191c391064617b42fa8af30bee16543118115064e149a188c03906210c9628887b886470e441d983a3064a04542cf85950bee18ac1914325864a0cac2fb86210a4d2c562b48b1508952e3e1ed83e90fad2e363ec83e3132d03ee07d844a8e771434287873a9717107c317439f860e0e7a59ccb3909112e263ed815711f12e1e2768b258a6e2c942b24b858a4a2e0e2dd844a9703143428787bc96ff1434287897c96fb265c2bb899a96f702f4116464785b6074415745d58baa191a58dc3db09d610a4317463b89de13b43ed45db8a222c6c32044c98bb6171a259c2c316f5103616c82bf046e10321a6c4c90ae103ee31d860081eb10dc259834c801303ec00480f4865f0fc41974b7b85b20bda5bcc53711112dde182841a8c6b13b431a49418af225025bac2df09920aaa191c3230a4d2dce16d82f696e3131c1b34b6f87a605325b6c47309361192568c53d055906be0d78ad088eb11d4186431f863e0f525b5c0e5152d2cbe597852088bb11742814b698526149218bc31706cd2d9e084811e96cb049c1b6430b8716137a01ac03506152d8e1fa8b4f16bd2d8618a85bc96bf0fd42994b5d80be071a30cc41f07ae0df4183861896b7034c068808316b3027c00c4b4d89222d225a5c05f022d2d1602f811e960714443084af587a6047a303c5eb0c0d18d614e85248c5f2cdc1d04335809e0cd2316c2f30c4f14f42b74625806200ac1a844a18806158a1b2c3e9053a17ba1a1c4a106ca0d0a30fc06301a60344199803500da023230ecaf50739186e30e835a8c330e7c57986030895184e28686118a6e1592284c1290289) (ReplayFast.packedGroup 6 0x6c021cac70b6a177c57f8a3c808301a400d8ac70b62171c2db859d0046089c51e8135016a01ea00dc9ff141a274c0ff801a807b007c039802b037d006e4ff82270b8e166c05b8a03026a006c37d4035806a2274168891a806b0b5c169888e80631114224809501222252012c2c5159500763388b2d0ded006e03480b70a6a01fc00d801d004a0d144d48a0500c611d2002ca4708fe12dc25884d715da00d419080310619000e01e800303fa0012001c003147d00f64f48a6103f6292a01ac9ff148a291c5218329172d00a61e783c11389009e0cc801108c9007e1088a00800b07ac106820b13b2280450a400383d607fc0fc89e114022872000c2c5006a07241208445088e000c0008005003e05b42d785b70b7216c430685990bc2171c013803d03d2273424f89c908d600a40f584cf09a611f402089c6807b072401a800300020014120801f02da16dc2cc85b10b8e009c2da85df088a11240ee806b03d600f405980bb017a00344f389e913be135415d854713d901061968494807b000c0028241006a007c226816c804f007c0f281e30452013c222844903d6010403680b1001a00f402480b300a204440e181de800b00040018035039209042228449000a07940f1802703d601040368033016226b402481ed135501060f58445088e01042a0804313ae07b44ea404383e207dc5094041946607c44f44033888a11240194027888a11240138a31136a010401989e4808308a42e28355039500ce0368066804f11ac103816e800b00040018035048200140ee89cd134a2724235816f0b5e18340138029805226f4109878280531114224848102ca00f402089b900e608640584027888a111c22481eb0a8226f40fb89b900e6009a002c001000600d40e4824103d201bc05485af0b6a16e42d8860d0b46177c2c985e10b8e08a40f58029000a26dc0158b7b13d100160f5806f088a11243c18005135607dc06189a6800b07ac2528445088e133c23e8783048200ac00289d5144a288c0fd846d092a124c50e83e5054e285c01980d7039e27bc22984e1095a12ac51383450a8e128c5148a1f09aa0d1c510403383f6111422384490a1e08b415c82bb0122025405f84310a8a151c47680fb11e5001612081f703ea278415389db0066063c002818c806709dc4ee402b888a1124013402983d611142248a5f13661e0c50d81f713be009e02180b08003000c01a82410066000401381dd005200ac11440a982de11ac2368a62805701bc12081eb03f207fc05489a713ce00ac2368497045a05bc05985b90b262bf425640a9888a11240068a01018e26aa014c1dd048200042228449015207ac0ff802901870034059822c8053007c0b685b90b2611144f3846d092e08b425680b3017a0d141c783210052279205ec445089202cc062800d13c502a61208001045101ae061822a804f090401a8003006600040134067818e02a2013c027045100a6235847f172a05ba013c445089207ac0f981f903fe284c4eb804900da02c2000c1630b9217140578355005205b40b78001004e119c227846b08de11b453181dd00ce07cc0b34067945e27c451a834b07520c42019c003006a072412081e300ce08a42e480af006605ba033c1eb03f207fc4de8a01137100ce23589c88007078401a81c90482111422489c1147a28fc01981e5145601ac2d785b90c1a0d542f08003017a292c0e689d900da02c4024803d142a080c03340bd888a111c224849b0a82133c52384d3142a11f42358495148a080419689d9135e031c00640038006292c10e821f142a08044ec400383d612640e6816713b2000c10d8067142900ce0f08a3f138200d40e4824103ba2924236816f0b5e183401981eb042a083c10b89d9142a292c020806680670904524846d02de16d42ef8a3f01aa02f451e824105720aec2a48a4d026627cc1328a3705b200cc51d806f079e11241e08193111e077c3458277023e039c50a80450031064e0c981c1088e1124500878313b2292c25d8357012a29144fb8728832711141e78449078223b40ae815f0ee22d1438f40bd81aa0904524846d02de16d42ef85d9147e28f405e82a7057228dc1208445079e0f040a7815114760a7c13b8a151402276404b87cf12422d1439e40bd947a090405e40d584822924236816f0b6a177c51f89a3147a10ec223844901aa0a9c15c82bb146e152c2a28547147604bc13b8279142a28043c189d91496064c1ac84070c8a159445e815312a9064e22284491166054c4a640d584822924236816f0b5e168c51f8449065622c4347888b00de09041e683cf054e28dc145826d031a064c01980d500310cae1208a4908da05bc2da85d914760a7c0a7825982ae20da0f0c2cf05e9076e3c181c0817b054c15c406b82c60f2c1e683cf078200a40b682590a7e009c526834b094627ca033c48302c900d60e48a0903b627f44dd81e100ce0b2401a89fd0892111400689d300d6111c19581c113fe07942a080bd03e2283424c84c886571124222800d13a627fc05e81f10e5500d61e783c101122cc408f811b13fe017c06380cb01de274c503803503e22814194890c80cf27f4222844708920b240ef81c1038e27fc0f28541008a283424c81f3045217141aa81cd02ce274c03380b083c307240ed89bb0656282c0f08aca865712a419582c51405))) (q (q (ReplayFast.packedGroup 6 0xf94213830709de07320f1c2f115dd077e213839e83bb0bcc2b741db864e2e320ecc2c10c8d01f620f807c83af09ac57d41cf8a1a15920e6cb370739072e1bb831506b501d620d807506850726139826d09c614020e1c129089214e421b841a824f041408f8127165906f619d835c8377163417f419383261adc27586ba832713bc27686d4831f18fc584854c831b18fc584848882fb0b3c17e40bd871202f20b7c30108c6116c1f783ad121203bc281416d84a62a441218a8a82d30b0c17a411b8b16046a0b3c2cd165505961c680bc82c70b6c17a41378b12046e16182fe8227044c0a981510c9d044e34181590c9503d60a9864a8127024c06bc15702a6194206ac2cd05fd02fe1c580be818b056c34140af8a3a02ba061c371017202fc060c0c106ea0df436140c18d960ddc36040bf86020c1407a40bd86020c0c03083f3066102ee1c3830506062dc205cc30106060cba05bc1530d0902d61fa839506061464057c10907a902a60b981c68127199c0a7868280ff0b140b9826e80fb0f5c225407b83220bac146406f8a9e0fe42aa406b87c2182a034c073094a2902021c1530e2501062ba82fe807b22a4019c78d029e209a018c15d115100ae0a9814f0f1900a60ab874a80471ad4232401f8dc2057c3a3401b82a6055c36f400582ba1de2001c14f0fc100062088413058a191c1628001004601040018029003d000e00080230036010411280310006104c20882ff005600f4135800108220f3c20483c103ae07640e9855f000a04d4019870d0d0e2cf408f402b879e0f04015811b0266162c019404180ce00c401180010082006c034826b00560f3c1e0804280d311240018031082610442048069056207642af89531176054c41d40698002008c01880670082006c1e783c104c200ac021c11b0266010a020c19f032a01140204029833e07fc0f880290f0612145168199036e01144d6406785b20bd2021c44900de1d32019c4490ebe1ffc0ab887e805727d40d389ee805329940dc8a58804728f40118003000209044ec82050052292c5238033145627e40ec802b149100ce2e081cc805300a4000819f0f0612143a48196805716440b4402980520002011c001011e010a006c0490329000e0018001003e019c00689d5034e2772006c0670002000c00f8041000200340be841308220f2c1e680330056005403981e7095e2b4c2458465004610441e6823b072d019e00080030087007c014ca15148e06ac51d401f833e00a400f89d8805300a40cf801f803e01243a481948083010403589b4808306ec0db8a54805327740dc89e4800701042098411055e0104047802900061e0c0218a1d03f62852021c20903ee28fa014c04100860004020820503b2019c014807b082610440348a5114ae152403e8a5a80d3104c20881a7143601a403ec263055901ee000820503b228f451d89d1142a292413d85491062293409b826b13e5019e102819f0826104400d8195055a0114131806700d628ec0de89ae80d706e40dd89b08053067c51f8a53034e06dc0dc80291439010e20984110985010600082050082294451d807b1432010c03581ff03e229643c18a2c8087010c528407b808228ec5288001040a07dc035804384c209ac0218a5b0a92295a035c3cf08920f044fa811b026601ac037c2590fdd01060008041037206dc0d3819f14460b64014406b8e9a11142248757012e1d1a034ca250a92289a033ca630a92299a021c4130822010a020c001040a104c2088a3d008209841358a4d0a922924021c1d90561010622283cf08920f0408d89f3022604cc3ab8747012e1d32018c205000100a60ca80451369009602281948047098c158401b947a29440dc8a5c801b003400d89fb0362288a00dc1a903422822006c9ff148e069450a40059386069c4de400180020b14012801b00460034014800500f2033c26a82fe800b000416280250036001401480310082010c0354041888a11240204043808607fc09a8a3c808711244458153122501063f58805012e203a01ec261056100a61628413004a006c0028411079e0f040ef8029023e09840158073056100c601189d9045a17242e385d70bba277c12089dd03be04d4014811101de0af413582a1102213ac4f5400d888a1124006872b0e221cb404b89df026a1bda011c445089202cc011800d01822762011c0310125001601282c5000211142248005001a02cc011822d048217242e380af0bba2b1c57f8a028047090402189fe800b0b14000807903c607a424f801b004a09042228447007a01a4033800500821e0c26784d309a20e44172847d00462b1c2db85b90b6216742f085c700de29145278a47017211ac249849500fa15dc1b9892280df02dc116404180d228345258a5f00462b1c05b85b70b3a2c1a002c07903d200f40338445072212dc00289131222024c48a890f06ea1cac2bc806f0082033a037ca4509ae293a002c079088a00c40ff84bb13fe248439689230af2293c00280cc80cf11142238449113a249404b8916808301e40f4844703fe244c48b82270b9202bc26b8391158e28442bc8914807b274c4ec8ac70b62171c033401b804a0b140008079048205cc0f481e303b600f400d8ac70b62171c02089d900cf0304116404180362b1c2db859d00460104033853503fe01ae09a8a5e80cf) (ReplayFast.packedGroup 6 0x7fc06f852d09ce032427289330a26142c1e683c9008a18a41fa893b127a0f0429b86a705fe0bf413482cf12620a3c0eb84fd08e624dc26c8429097215ac31f864115e6174c1d083b905b612fa0ebc2690a0e0e9c19c82a508e2119426c4045808a1324257802b0aea14b40e081d716c5011626484af005615d40228b5f0a322d8c17e82db095901162ba84c9095e00ac1fa83c100890326264802b095e12c4064404596be13941e9819b008a047a064c4dd01921ccc59184d281931aa41fa80c9098113762ba852d0d5215d45af85170a26137c5b684dc896313242bc84b1115e054c41644b1964600aa256cb5f0a5a145c0eb845c8057132426d802b09c612b4015857909b6132425884e2875b03fc1d644e38f2615e43c8402b904e15d401588a909c30b7417e44db85860102019c15d02c21be2014c029006513560ac86f889a7056445644d182a6228a165c2cb165500c6014803083632afc0d88ab289970f641d044c985be08a2261c2c316e500a60a98028828b0e340a244c1915a04360a9882a801b065c006819508be001c08644bf84fa24ba25ec15108f90276072809c896b057449e409d88560272258c15d105512be25784b1127a15dc49d44b18afa15ec4a144af9272250449f44ad82ba20b2028c59700a1048602f8120895716cc1d8449f8aea0bf20efc49f03bd129e2c682fc894b162c16684b488d3056c3d5428d8a3a0a32066c05f01990de618a837906c101f6234807c894713ac2868b248943036c25d86010bce2c4c25081ca893f17b42f382f6875313fc1d4441b886a106a1bfc37f01f51206210837509010ff627782a086c716ac2f585a908860c5404b83fd06c500c63b280310fd9126e2c482fe8933126c24c449d8936232224cc4991195126e24d890309e223da24dc4ed09de23e224cc4eb118902be22380ae892f13ac27688c483fb14340fe431789820c5a232c55908e6141c23283a7093912562f38b130b7a0ef42b142898a320a22241c2bf00cd0be615f82f888fb120c3758b2308f900b62e18b57005a03e2249c28f0685122e1668b3489071574383448189760cec5478b8288ff04a423f40ad88860c5404b80ad021511fe17882c683331464587404d809a066223ec7210e7e054c383446986be180202ac10700aa2bda1a8c4b706a10f4637e884702b21fc212ac5770fbd051608183d0824f24a4093878502ba2052093c46916462262092c2e904a90326082811f024e03240928144801f003c00980aa857b0b6c209410382ca2cc40818107057911ee0a9890288ef15f42bd888688df24142bc890288db07c40a981f885cb15f4172446b87c21e1a234c46910290b9627682e488d3054c494446782a6235222ec1c7038201140ce414d85e604a431382ab07a601a40a6445385d208a21ccc399072603e2227c57b0afa25ba226c07516dd0ebe1f783ae869b24bc1a6889e86bf179c589835e888b145c27c852c88770fd429741a995462ab40d48a9e884f2a241278aae863f121c18f42838a220a0a209c2c105e910460828508880f143c14b8342880314742b9435f86c20d7c1de84a087cf02b42b286410c8a0efc2d68401028102b620283ff015a05021e7c53d0ad90f2e21a84fb0ab50dce25381d4869b054c40d41478586051a173c2e70699077e1ec81de86470f9c191410b86e6042a1e2c3db17150f0628b853281ef005c00580f684a315341288552828f14e40a343ad852a09f21a6c58506990ea61f68b168747256416b8944873f0b5c3094397872a2dda1c0c42309110c761c0850484670c74119438387062d6a1c8cb2f07410e3e248829b0a51090e2108242823314ec25f40e78206039c08c404f809e07121b5c08501990d761e28af486b7143431e412b81ce04aa162c23705890d6606f8b4a8093012400c4357896e07a21aac29b0bdd0d2e0848b30813f027c042434382020b4459d433389da084a198c10102810cbe02f80d283eb0a6c0fa432b8c26185c132417980c605e4199432180ae045a188c3e5169908061c580d2825704ac100405d80ba03ae0758116861b014c04280ce85d70e2c06742c585d60b1431542f786e62d82132c42904c907d624881f485df0fbc0f9406d80da034a172c42307c22e1215ec0850515082610483a312cd0476032811c841309041d184ef133106460c88208857713ac2a842b988ae1172158c45b08c6140a156c29712ad0a861ed862e853f25f416889548517018458f427b82e609ca025c195032e012c243427985ae0b544a4426b82e607a2132c3db1665063e29b818e84b30b8c23d418f831e184a107c4e3041d090e19d837509762a3c2b4423b86ea257a11cc58516e908ae04d8b588453161417e42278a1a2e1a110c2990a1e17f42e983f704fe139c1178270814b132c052836a83a30744110421f8c622c4c593421d87c210842778210843716141774219859e184a10bc58505be0bda10ac53701f5084e2878b6884230df4183861d0895083e23c8502841b0df407d407b878a0f1c03d420b89da1542104c2eb050906fe0b981be840f0c0c1ca83d4810b0204042801884070fbc0748b5482f305e40e342018472037608180dc83ff0f145a741fd87b62ca20fdc681003107e633c801883ef03bc5a541f58a460edc29541f382122d120f8c693003107b63508018839b)) (q (ReplayFast.packedGroup 6 0x4400a81f10b16051c34b847109861a3a05bc0b50cde1a7400e821b0d4615ec03e83e10d4214dc03382bf0d2217bc444829b0d36103c177868a816b162c259407d8cae11b434e401d803a02dc03e85830db501f600e807d0d3a024c05b858d003a02dc18080b50da6092c00e856100fa1a7405b823d08c2005422f801100461acc05884cf012e12ec07a8463002e117c00886bf047e09da05ac0b7016a150c1cd81d704b502d600e84a280fb01f400e8b230cce0314327407d803a02dc11e846108be04a459182dd0b061df405086670db61afc35984cf09760b4c57082f505220afc35c401d816e02f400e84bf16460934336401d816e007405a80bd017e08f403e80c18aea138203ec0d30a22030c03e8375084210fc06b83e301fe112c07d860107fe17dc18a8b530181035e061807d01ae0f7c18a8375084210fc22580fb0c0218141ff85e7037a0efc04780fd0822052c178865881af035c0f182950cbd035e32c81650d5d034e03e82ed16a61ab2061c2cf00fa0dd42108b53172605c432c808f07c6112c30085e7037a030614a86ae80fb0dd421084bb017214dc060824309420b3c1698b93011e0d7c03e8601071a08ec1f883e301a605c432e40c186ea10841db83bd0896181c2de40bf847a03041768b530d7a12fc35886cf09760b4c28880c3017e15a432186450bd6182422583b507c60d84330808f0821030e2ba857905f61b32060c295018102fe20e83f90846091421340bd816a007405b823d052a030405f80c301ae02f435184bb00461a3a06bc23d016e007405a8295018202fc06b80f58b1a0b6417e40d782a602f4344829502a619ec33e83df062a054c21f811b08e6035c30085e7037a04f41cb8b130a222c2c1ff85f681870a5405e80c302a61a2433d811b02a611cc06b86010bce2c4c1af81cb027e100c2b340d787be257c55486cc81870a5434b86950d460cec21082f70bd2179c2f2860101b615e40f6830703be19bc0988348817f118422f85830046133a05ac0b5081d02f628a8581079d02e6210833b151e12542b18601076e112a05acb23016a058412940b5817a2c8c20f401d816e02d400e80b9017b03d432640b9803a005400884b5083d02d60ac816102be1944591866e80471634064401d804602f405c80b502120fd4059800b002e005422d82d916ce07cc0cc801d030a081205cc153017102f606b80b98172008c33780bf017a0c0418280b508120e2c1a740bf8172022434640bd82ba195a011c583004608f40058017002a004413380bf0186091c34481f905aa14440be853701f60f7c05e417d82361a1a061c153017f099c2c18023017208f40058017002a004435181f10a2202fc29b858d052a1a541ef837702fa03ea05fc0bf0d41008e01185750191008e05c858308c2117c26780230d4602fc0a98472804715e405f8015002202c411e846108c6117c22d86a10046025c25d838b01862a1205cc23d060a11841ca845f03862d4c25f84cf01722c8c239815d0cd615e433644738d0e15e434440b985da2d4c1828395038611cc05c8b2302ba197205cc305072a070c5a982ed08e602e459184b089830afc17a40b981722c8c0ae86588173144413382d3097612840ae8b230cbe0b7405c838915d111ce133800b002e00540088687048e1a240fc86751646144429b82d308e6194205ec67b07c602f432844bf8a2a160431640b7816e1a7c34286d702ba2c8c33440b7816e1b5a25ac41103c602aa258c15d0cd9109e36c86cd09021b721a8c38b01120d4213bc19d04ed094e0af8650849b0574344424786ee0a5433d410f821e094c123824d084d128e08d86d888db0574337441f8c920574325427795022a0c13b8a7e881f044c34e864d02be19ba164c58d16bd07b6180800b002e0054008869b155607b2135c00b002e0054008869503da0ddc164426784ce1a0c218842b04d50e5e0058017002a0044236438d86021b1455586c884cf108c133425b8016118c22d850704b62cfc40142c98af203ea05cc3710171099e212841f04cd030e11e837706e2030c05c86c8852b0e3405c426b86021b6455586d284cf0c040058017002a00440fd8aab0d0d091629c8244849713fc0b64245889204a41cb423d8cfe1b440a9815d0d322c8c3314207859209aa0b6c3ef0479043e129816d048a092c55740d38a321124087820680b7021c02d80d2806f00dc133817e844f15dc113427581de103a12dc01701f107ae2bb84a2801b00345918b5304b50036591862904ea07ac0c582dd001a0a5455d84b1097e0b4c2c284b4896318a459182dd04ea07ac0068295031612c225fc62916460b7413a81eb001a062c01584bf158a0b4c0ee8792897f2c8c25f82d30b0a1e4a25fc2dd164618a413a81eb001a0a540c58aba852b0a5414b828f0f121e3c2c682f8896b12d441644b180562b0a257c29708d512b61698b53103511ce1f180fa88e30b4c121446585da207a1e6c6430bd60bda0d1c1a3159d043649d810d15ad0a262c684e4847b03bc1d8402d805a08f4144410d964622b4086893a878b13bc287829307890ea607783a883c704140f1431f8c2a0c7a1dcc15f08f900ae26d802a867307fc45442a595822a7c1268ab684d32c8c45441ff82a21cc20ebc2bf05fd032616d82fc808b10a4265402b80561324257857516be) (ReplayFast.packedGroup 6 0x51c43c4131810e0bb411b40878262021a0c1c083168d04c60c1813084cf016c04c4183857e055c0ae80d30ff104c615f875901a608da043c2510262060c340824302c20b7423e8087013107762c18876810f021c1c582010c4a016425b800c83070574098c009030609440ee87590f5219943ed87b504ce1f742c184590fb213b41498a91046e057c098847d14fa021c30d42678a221094332823702be04a416e847d0132028400e879900b61f3425087be830705f40c1422385860b7429c84370b12099c2ad4183844608dc0c1422384461d620a6c2c1029909763ec857d0fb5077612e826b04de15d40ee87dd02ba21ea137c57910f205743ed426b84ba15d417d426789e62c3212ec25d099207e212fc2310fb909762bc814717110946433898902a623945918250838714f4094844905e618b40e182aa84a305743e240ed8a6e144408082d5161618fc3208b090ba615342a98251171d005e076801684671314119425b86fa1d4a110c4910a1e11aa0dbc153119106ce0a78812835f0c1411041ad835a2ac455381b714d106b60d78a6f035a29aa0d7c1b3035d0036006803084a705740ab87ea849b053c47a4221860608840054247929e0b5c4cd42458726106a121c7590ff2055c43a423d846e23d40a787d6846f0574111c1530ee500f60a988a0806300c401e41f9951a054c0fc4221870e0da2108c3f5078213e4222843a840b053c3f141f982ae1d8201bc17f006e0c8205dc153017507c6462815312c5023604688cc83df230c0a9895c83db162417e402f805e2be4296411385c6044a0f1c0ef022d063629b818d039d07561f08212814f029c38881d5112d029e053815102a61cba053c6f702b2204a01ac035014e242a0efc2930bdd076e07283a083ab05640af87ea8397161426f41c38792113209ec2f3027906f621983528373076c19383d707ba1f7a0d4c1a90ee506d6276829d04b906ae1498adc834b06ac3ba400d801a1e2a0d1c1a5034506c60a781ab82a6054437641a982a61f5a0d2c14f02a61eaa0d1c76902ba231a0d0c15b0e45066e0af87248327054439b40bb82be1c5a008c303001602ec00884c706dd05ae0b5825e8323056437f418f9696033407480ed0102005a0c2cb01080d060e0ab87f882ab0554384416f82ae1ffa0b4c15f0e4d05960a987788297057c378414983162ae209fc00916d5029e48b82d51115005640f882d05aa1fb2008c011002a029a09ec12915a1016e1c4805a82270424146410f86820c5a07cc589079501de03b8372817702ec00540f781fe0882079c3db072103c61f2838e81870fa431a40bd8aee063a057c08906ad02ae2bc83808127018c0a4408d82a625a203fc08d0e6e01fc373408d811a11a4423408d92da01fe0b0815d0df901f603f807d0352069c0d58aa480ff01fc0d881ad036a2ad203fca9f153a06e4550407d834206940d1402782be1b8a00ec2dd01462e4a00bc0f90032041c1b6400b802e023408d801d012602ac057800b00fa054c36c86db0d7210c4286853709da0adc2a886310c7218dc0b28b130be617f43638b2716820f941c786bf0da60bbc352400b802e044c005801d01260afc0578017011a048c11e82f5059e0b6c0b281530202143c36d86b30d8e025c25d83e506c60502005c01d0a3e046c049800b011a005c0a986be80170afc005846108c6005422f845b05b20a14206823702de0aa4280826f00fe009c162818280ff08dc0c8807f03a902be046801702a60b7c20986a68157046c00e857501560b7c17e40938126005a055c0ab0afa15ec36e40ab8db215dc36d408d8d06046c34380ab047a005c00e8113012602340818672811b15f433e842d012602f408983e10476180458985e7072a0c0c22f80110cf6030c10882f7011e025c09f8681097219d430983ef05b60af43448223011a02bc066819a817b0c0427384ed09d619dc0b68680815701f418083510ce501f60898017815603c4333868300fa03dc05e86d301c6002c00b80f3047a118422f82dd024a1b6c17686bf02b6193c5a98a990d6503de055868301e2199c03e801d047a10fc36c80f70da6038c27584510bea16541f4830106060bb458e86bf078e03f428782990646045419a86c681ef0074078807d0a3e04f2078cb2300f902ae03e8b2305ba007428f8b1d078e03c416e8b9302960bb40b48015002202ac00e84c108c6147c22d85010016005c11f80f7057a061c08783370cb5052e16e82ed0252007428f800b08c2118c00b801508be116c050813d029605f406b823f032603dc270858505ea133c160818703aa043c0f786aa82fb162c17d414b88c6116c28082450aae0bea09ecb1d078e0b74078c0bd09820c04005801701e20ac41d840d7857e034e16e82f4818719ec0de867c817b10d412240b796320f4c590407d803a1a7405e86a300fa15f405b407d817a1a8c03e80b784621a8203ec23d0d3a01f406180bd0d46005c0058011002a02dc0f8801d07c2108c22586050bfa0ccc34880c58b0a0b7c17c40c386f60ddc32681650d2902f600e80170016004400a80b703e2143c03e869d07c208f42bd80bd0d42108c29b80c30d1e0b4c07d826b06f6059432640c3847a1a7405b801d002e002c008801503e2143c2bd80bd0d420f8405f8691052617bc33740bf85b6130205ec0170016)))) (q (q (ReplayFast.packedGroup 6 0xa44111424385da0354071824312660a4416182238b162b7a004c1110011038e07188c701a60b0449840e381c6035407682231151091e32085d304f9088e11b88d305220b042c68ade81c7035407188ff12020d9447e40e381c604fc08640e381c60d9409f893881c704fc49e400980f600240718a96827f0b0406940d58446091c09f82690b12035209fc7ab0f1a162416680f9027d091e1118247164622a4480825d059a019a12ec8fd0a1a231c469817700f6094629c843509490936170848a848f088c3ba878d04870b340694223844609a43c64223857a088a0ccc189033108f621884888447088c11bc2c100cd088e16082231646231c47f8901116e234c21882d3160618fc584848909da06ec47e42238fc61edc3f087ab0eea1e6c288843105ba0b4c3088ae70c7e2c2424484ed0b1a1f7a103c4ed031904fe09f807a831b10c40c641778526081a04ac1770129005e02f8203002e2d2a04fc387065e027c107416b96962d7406f816a843f24b4203897c835f06240e040a389220d6a005c00b014606ba0f4c47503d1086621983ae84030224100420f861a0342075c3db09d603aa105c22f0c5505c61678170841322740f988d8840f10ac07283fc81730dd405c41dd83ba12720f5c3db03d5021e29e808683f7098c107410f870a043a0f8c44107cd077628f8498810712ec04141d982ba1f920e1c10516c9003e0078af0835312ec1e68b8281bb006407480dc82fb0da40054175807613d2098ca3900962aca08fc10700a6047a026c3d5090e0132075cb390741025622b845c810f0bcc09482b280230c14008405982ea01640e34083812a0de203dc08700f6020c59187f88107046c03d80eb00f607c403d808710ea21e4041825110ee15f40a2885d06fa2aa4300860316262c240988853164e09aa098c07b10ea15f40418251085a0b6410d848305ea21ec42282b50a6e082a075c47d02b221d203dc11b00f6021c142807b0772021c59180eb0262234403d88f707c209dc47c808304a2051446d837d155218043028b130bfa0ccc46282bf09920bd410c88fa8263021c075807b01060944217821b07722c8c47c88fb0a6e0b6413b88f70696120c17a88db092e0ad41be8419155103ae0a9807b8236021c5918131010e01ec17881ba80f7266459188f5024605f44cb807b099203aa0becb2311ea0afc241828d02c613244bb8997129e091c4cd81010c26190432285d30b5a101c0a08927011e025c02f898f070e0342045c173040e022c0f2406d80da0342075cb7d133102961c380a480af015c075414782e62d72098c47d02be0aaa056c415082e0762050c2d70159021e08d808710ea21e405085790afa077443d40a1810e020c21c875910ea04c40e1887b05da214c28882dd0252020c1288161172611f405080a3106a11c443741318486021e04381470fae046c098858304b9051e0ae824d05ba127c043c087028e097c3eb808304a205f417681fb0f6905f60d48147810e05f40a3415b8a2211c20a3c2370499021e0418251087208f404381470fae08243da4147828e05744cc4147828e0024043823d05ba04a404184390386056c23e80a102ba258c4bb894f133603841b282d3132e163454d420983861f740fdc51103f61e6423887cd02be007423e41fb825202841dc41c38b0a070a0a3c2bf01a608f2043c2ed0479020e1a280870106088c43a8b2311ea12f42ba81fb005503b616e84a681070d14043887504462c8c47a8147133210c4041896300f6265c14485830b1a25dc4cd815101da11f4254830a80f726644b182b708622c8c47a851f0412116403d897705260a544a782d115c60b7c4cd821f09110a5616d823915c60b544cd407b856e10c459188f50436266c28684890c6218dc58985fd073e253c0a8847d06962604078807a8107051c4cc8b2311ea048c36982bf025602fc10b8483048e266c4bb8b03020219140a885ad08fa05041c5808280f7249c03d81f284470d1404387d710ea0a5417682dd12ee0b14004896301c20bc415485830446266c4cc82b715260b4c15842a9868a021c0be82a885e30b0449b42c581ae0a52158c15b129e2d4c23e4295868a021c14a42a9933221d44b182b705510aae0a888f48553265c43a87d700121164104896301c22a5214ac7d7049a21d2041c08f019e03440418b2c83f70e2c25b84de82631f6c2bc87dc810f021c098825103f60af441241fb906a2c8c0a387f910f207ec16c8289043621dc43d839f0c7e2c2424182f5108a0ad427680aa83f720d442981fb04d7132443d41fb96461fe41688101028e21e4340843d04d6144459386410bfa174c0ac847d071607c443b83e10666101c422881102560cbc02f805d010603440fd808f045601541f3886f062a21720f8c1bb058220920e8c3510b7e02ba0ccc4b903a104c612880870262054c59182d90826229a016c109033200b2098cb23050a04c40a984c911f504c60988b2302a6234459188f707c2051c47c81df052a22d416d84c103e10a560af847d1646051c47c88f707c20b4c58186410bfa0ccc0f882bf114e040c1a8830f015d0a3615f81ba850b2c8c0a981bb0582229a098cb230262051c0a9827791f215f447b41319646160c098815311f504c65918579028e054c47c4087810e04c4176824284df1624259426b8af2) (q (ReplayFast.packedGroup 6 0x54c15f8217057e058c08d82bf00f6003c030800500ae04ac24182f5059e00643518907003a017c5a580df00d60dc403680d10092071200ec00f11b2143c45e889d052e062c58d80df022e009400e401987ae003c212850d00fe22ec350805300320204036805f00a902061b88387162a12ec47840558d4222ec46b889b052e062c04040538d42014c02a811711c2037c250861911e20e0c4744081832a006455c813514f60204086400580c201ec00784c1059e00140ae877b00ff13ac0604061857e01ec1eb800f084a241434f8903117214dc03f80570256120c17a88d5059e144407d837100c2014c02a80d111be08ac25088ee80c30dc434f801900da018446f84a106fa23bc473822b019d033627582f5059e03061958133031902e6465817711ad02c6237857d042502a63b481770ed500160078004813323040bb88ce80ff003c2bf407780ca02a202dc00f02ba1b82017c37d1551009e07784ff04960ea4205825e801f2c8c007401d82662ae2007c15d001d001e296845d08f2061c0178007033a0712007c00f0472016a007c0270aea0b7400e80d700b614f412c85270ae2146c263800f047e021c0a6813c80b7016c16e8027091600aa02dc027003a01fa013c45302be0bb401382dd0252016c1618539055e007406b84490dce1bbc374817700f610d41228077058e1b8a03bc4a500ed016e00e816105da016c013801d029600740af86ef03721ba2013c2dd03da009c00e814a804f057c02d801d0de60bb437482b705ba163401382d300461b92013cae70582009a03fc15f0161016e00e80d700fd007622980c1003900e6227896a803b05745a98269003a046c212800b05da0b7401c87e90f7a1f5404c80ed0fce0f8419985bb01b500e658e83c70a4a0b7406b801d02361094076832500b602e416981db0976056c25085690c7e2bcc58480cd00721f2413387c080730adc24484e709da00e421987c683b71f4c0dc87d081731e7c0dc879c80b71e5c3dd87b30132128429b87af00b602e20dcc3e103bd0336212807b037203340ed426b89da0632134cb5301ae1eb432d84250f2a0bb43d0851105ba007404c87a702b612843d2805b0f4507a620581e881731e5c3d987b1097602e2066c39b019908f614c823c80e70afc0044047808e01ca132c2bf04f5098e15f827084bf0afc139425d857e09b2045c2bf011503de15f80f68423161c1084037857e00da0e4c2bf039105a61ac862882cb05a40b2423b90fa063c47e403386fa1fd2013c033004e1d2a0c1c90511c623640c1850f092212ba0dfc1bf02a6056438741bf9002057c39441bd837a1fbc0ac86fa8307238c1bb88f282c3060c0ae81610e1d060e3b0815f0de5036e11d80db0f96016c3e1416f91a6053c3db40cf8306033a0b2c7ff02b21c3200fc01f02c2057437a4093812605943af409382ba05ba031c3eb00c6024c18c81be83270e1c0c9425789aa1fb210cc4e709d608620b4c15302d1039e1f9828b00c2015407381828337054c0cd4219843201ea128c161104d05de2878176849f232c07588cc831b15dc0c640eb8aee03aa121c84b0486220a126c7f105261fca121c29310b108f62878b5084470b541498226843f0b5c113417d86060c140be41bd82be054c38a4143881606f418740b18de61bc42bc86ec80e701cc0a180b083830704242845c842715ec4834207840e21f444285791105081e23b897e834b0d1c406417f82fe06920d0c42b04ca17d42f885a70c6e04e420282ba832708ac1074181920a2de4481417f829e06820bac18102ea05fa0b5c1510e8504de29c82dd0a4a2c7458683c709ee00e2066c4f10c761f9200bc76916f21de2004c009029e005c07a801702d61e34498893d001224cc0a88731026e04340668023125d033628882d50202048c2188b270c7e190432285a51612174c2d6823d0926050411180cd0c5105ae00b80d5858206ea00bc009002e24f43c68939126205ac16c81ff069624d41f280d503e60fbc17a807b05862de408640d587ca18a41aa80d482d724e4498893305aa081c06ac11b0219005e004801700f608dc0b580d50fbe25944cf810313060f645bc811b1339035616082f5059e064c08d896901aa259a0c9cb7f02ee13bc4be818d023625ea0b5c16b031f05443a0416b96fe064c0bb80a582a21ce200bc009048608dc12880a5057a05440918279002e259c35c896512ae1cdc309810102061904322895b0bfa16b418881411232023c0c7401784f205440918017133a25e44a88741086204042888b270c7e190432285a51612174c2d6823d092605041118127019b023c09c80790199005e13c82070e8625ec149801681e32c0407840178db20fbc160839305fe05ac00b81d30102079c26b832e82d729444a9897b1256012c0a440a584a20b0403380a4815b05443a240a592d2267c4d084ed0862110c4be8b7f020205443a28103130e0f9410986210c4617442e78b090aa20ffc2fb8315132a05ac05680a482d725f4149895502d6087a121c7e30f561f7c121811b0fc1090e16081e1040d088e127825704fd038e04482ea81ab13ac0c682bd05aa0e8a004c0d501c6088c463893112d2093416689570486002456f83cb05322592121c9570b12259414c82cd05ba11fc5c88ad884470354071824311520b3403382cd11a6) (ReplayFast.packedGroup 6 0x36c3fd8709110221f442a885f164e14dc286810105aa0f9431f86430c8a2c242f585ad00ba130416d88370122020c0f8814110e20c4c1fd808b09ce13ac13280ef00f5022e0b9854d0952022c0e0831c81b7029c03b8b2302e6108c26082cf05b606fc29b81bd01b605643fe87f507c214341bf40db8a6e108c385873b0e020f8425080fb0e0a0dc41be8703067e0d9c22e408590fa13b429b829305822c8c16e875b02aa0fdc113862105a6174458988370416036a035c13f01aa08dc0c880a7010a014e10388550ff6220443e8847164e0b54111806b052619041f285d310be014c5a14085858206440df83d105ea0b3c072808502b2061a072c7fd049a03920c3c6f5023a1c2a084c109021d0306060810e830b054c45c407380e60bd20c0c18105a60b5445b4181853e24020bfc1d902a6241445c80b10eed029e16080a702d704a417a40cd856e1d7406640a781aa029a0a8c29b044d01ce17e82b50aea01ca0a6c16b11fd04c615a807281930a6c15640a7846e2c8c05382c1057a2c8c0c88151031e0b0415e8b2302fe0fbc0c88151030203240c2871881930b0415e8b2303220544064816511fd032615e8b2303220b0417a82cf05fe15d40bf83ef02a206040a682970c2619042e980c902be22dc054818b044a000409840c9852e1c8c38a80c904fa03f413a414d829a1ca20c0c7ef0dea1fcc1128297031628ec0984151814e0bfc2ba818102a2061a0c2c15f11a505460a88153030906461608216831f1ff40cd88fc8303065c0a9818e82ff08dc59181910302064403d8b2305820bd416782df02fa05fc05381eb052e1fcc00288d283232c8c15e82c1042e0bfc2ba80a70322065c002818e832f1c2c0ac887c8323061c0028151030b1d1439c8735030a1d0a0c3c06d02ca056438786ff0df6061614b8112830323f400287fc82ff23fc00287fe82fb2404002880082c30614188415587c60fa443e414d82be24020a5c9650aee25a209ec2550fc504e64038813102a203410e880a82530b7400d411781622412079c0f3021d036e07f851101b5043e020800881db081448040db850206642b140d182020b542ed8b26817324042bb88fc81630eb416985d5160502a600480a90012036c0818151019901b605c8812806b054c058401f840e00d400f87fd10021fbc3ff87f10fe60f840364035806a03b200fc10f022e220c00f810303a2034208bc117107220c4417811d87c2088a08bc2d70226215c072883e822704041238b26821f216c4268887107a221427683e1080e2c0431941098fc20adc3d540f393420adc4b440798e8e1fbc3f983ad05a6174c320861280df055c0378079073e175420340f1819e2462076c819102a205c40380e587c2089a06dc00901b626744bd895312ce26145bf80e481b70adc0468965128e256c29b82d707ca028a068c0db0ffa1fc43ff87f50fee167c06840db81b6212c42c8883076620ec43180e581e2124a06dc0d90a6e036c42b8831107e0f8410f40db9616144432085fd0ba60d0c41c83111065036642d884d110a2194436850f01a30df417240b9817221f2067c2b70011033639b82b70e8502e63fd883710fe02e444085d30c820e7a064c3e1037e05940af81530bde1c5a00fc01f07c206fc0de8165044e0b4c16b87f281830adc4b240b990aa1fec2038836803f1fc40ac86fc8037006c00f409981321d8c3f540a9918e0adc47f40a5856e068a00dc01b036205543ad40998efe094c0d94085810a029442a408582a6064200fc01f02fe1fea03cc7b702a61d42037c79b02a61d32036c2d3044d019603583e102ae0192035c88110aa1d6c43f83e9044501963b0875104461d7a013c0ef07de13fc013805b023a0f4c298405b84be016c131406182fa021202dc261095501561be846a809b0b8c29e804d0801014e03285ca809b044c28e844702120d2c0f9831f099a013201bc645003b182401740179182238c1aa8890800b057c01b8017000a01ec0a9800f0e2e1c9400e81770e3208dc389403782a6160c00b800500f6003c38b8729006e1c9c26d8017001e01ec00287170b061ca401b8727058614e42c68b110e3a0394326805b0c3209bc38d821116e61c64087871502b61c7a01bc3d70af22de200bc153006e046c00b800f099202c201bc01703760b04015401782a6001403d83d7001e109401b811b08b2077400b805300aa01840728b79056e22241d084050bea2bcc2f885a70c46180c31b8139089601bc03c837109520a2c197806b02ee02640fa888e80d7072c4824061801e046c00b805500a622fc03084c91199018600788c9084a158403f8235059e0a5c17a888d056a2d2c06f824e802f046c1eb800f084a086c16c806101ca0e8400b8af3046e0d2c311860305ea112c15a8371030201ac48388e3034207d403c832f113901ae21283d701ca0e8457986030896188c0078b790a1a07f447080f305360ca4196889b00be071c01d8a7080c3003c11b88a080ab02e44814053801e057405487b88093003c0d14037800a01ec1eb800f0b06163408d80f5002e06ec1fa80c905820f040038197006e01f4446889d16f2226a00bc3d7001e057400b81f8803b1c942be857b0e4e08c43944005857e085c0a9807b051a001415f800f0e4a1ca406682cb0e4d006614b818b01b1001614682bf0082))) (q (q (ReplayFast.packedGroup 6 0xe7431981a480230afc04480af07160d4425b80e302860c3c0f3804704e9002e00d8009057e01040818423001600140a981e3113a1a8c59680130305002e40c880110b6221441e816110c9002609f823701aa004400b801d108e0b0408788c712ae25a416a85110036046c4b385370d72002c4b28091001204cc02f810302c60cac100895b128e258c0f7810b0406027c4b04011802e007442380110345007600b811b003a01cc11b8017003a046c00f887f12f6035408080170036046c4d085110db2002c4ce814f05261f8402f8103057a08044c282c112a626341f28041039a02844cc89930406027a00fc0170236007443f80110005007609f80d50236005c1608217003e007401083650181008608d80170582085c005823700a5007e0798880803b007400b875b002e046c160821702110076005801b00be0d741648011002e046c16082370082033c0294017803a005c024801d002e1d3c0ab813f0fe1007600b811b0582034c04982c10376005c00e82c1042e034c0fc81e10f720adc135401d8582034c10b8017003a1d1c40087fd07c60a740f08226803b08dc16082170236034c00f80178236005c591801d0102212a00ec01b02360044005805f06ba0b2416082f5059e2c8c11b80170072080418d81030042054c46488cd0756230c46083e1003900864248841109a210c1f0850d003b14dc10640118016006c02f835d059208045a5811b088e114c11c85850022086c29e8229042e15b404a805905460e6408c8459074e0e94074811f06d601c403a40178036046c16082170016017c0208b23046e0af41008b4b002e007400280e902a61a8445d890711ae23a404f808a803b006c08d82c1042e017c1ae82c9008208dc15e82011696037c441883b10b21a1c443886b078a056c03d887301d2027a00bc01b02360b0410b800b00be0d7416482f5059e08dc15e8059012a010459181030402067c00b80c9000a0adc1f78b5d004200741358466803b2c0c0dc864511be00744734021823e0824351890500ba13b40d5401782a6108c00d800b00be0d7416481031696080411b82bd012a05ec160821705ea0b3c02080df0222067c05980170a6e011403d83ef168a03f403b8b0b006e190403585d3159a29b456d8283045a00fc01080510b9101de42b884f10a20f842cf820c806f14dc1498b0b10c200dc434406b8a6e2c2c06886410c8a09242fe860903aa0196430802f10d1005e442885b05260362005c0d5057a002c00b806500d6046c3f0814f00e70b0406988fe80d701940c88017001601ac16e807280d7002403b80b880cb064400b800b0036046c081807300ca267436c8967134224ac4c2829b0a1a124404e899903860b6408d80a905820102032c0170322002c03982d900c9004e00983870136083a032c0170322002c03982dd002e0644005811b05820104078806b0151005e11b811b0016003c00b8093002e002c1608217001e054c020806508ce1ddc45c8117113101960a982c1042e003c0d183e1001e1e042f78a86802f006c08d800b0582003c002810307de0bd4020811f032a005c23d801b02360b040e8800f00ca02060a988ca80cb006c08d82c1042e0ecc1f082cf084a003c0a988d7120e226c47488e111760a4c0c5805586fa020455e40178036002c00283ef023e0654160800f002e119c0c281b7001e0adc0a981270106052200bc01b00160b0410b82f5059e010408181d1001e015400b81530106223200bc3e1001e02340a98537002e028c446405587c20b3c212800f056e13b40a9818d002e236444e88eb09220a3c287805480170af4005811b10fe204c423887d106e0a6c032821b1102021411382d7027e1fea042c87d00360fa41f2875b0206217a032c00b108e046c42a8065032201b2032c11b10fe114c44082070109002e11b819100160b04069811b05ea0b3c0648b050582034c08d801f80ca1ee2005c2c100ce007c00d82f5059e085c08d80bb00f60324082800b16c903263ff87f101ca200205dc06705ea0b7405d40c7870e083a00fc13b042e046c00f8243018e20544038809023a2062063c0c7107e0a6c42b40bb87ae006c17a82cf05fe15d410b81d10206046c09c801f048602ec063883f02a2215a063c28f052e212205dc84d051e216a03ec07d004a06b2058c12f0bf102b6091833080c3032c0638060814b234c45b80b1112d025e3e780970f3500260528008814f06bc11e401b82ce006a048c14b12cd022e0ad88f08107020c14d828f11a9020e45f8297119101ae0648965051e25e200dc01b0252104a00dc01b164605940a6887e80bb0ae422c81fb025a0f0c0e980dc808b0114195851110ad011602e8611065618fc424886115e613c4022405d8852216c4268885052613c4150401b81aa01ac06b82370036020c16d82cf00d606440538173057e017404a808b012203bc132825d09ce0a9c0f284a9086202b405e823a815b02b448040918392037c03d8091065608ea048c0ad02f9022e05382bf059e05cc00280ef04ca097427382a703ca12a421881bf017a066a041c4c100d501de0a7813c80d708dc160819100ba0bfc17a857505ba01ac066800880d70b0417a82dd0322017405d815302be06fc0cd81b90e31017603582bf037608dc02e806b057e05aa02ec191040e01ac0538b2300ee) (ReplayFast.packedGroup 6 0x160c00a40118022126c00540158016001c00a8005005604c40dd401580162aac00a8011004e035c01840158016001c0078015002f009c01840158016000c1f6802b002618a40ba80230b1a01f2009c007001e002c018800902420f4c1644011821a005c003400b800e00ac00580110236043400a800b000e004401589391262004c03d8177043624ca009c0110026001c005814f0f1a14f41c983ef003224cc02681fe80330b9c09d834d05a224c449c82930b0a0b7c0158ae48027004c00888a900220bb44994013802224e4009810d000e002c00880191262143c45482e9056e00ac5918b93016e1e3403480e10186021c311822f0b9e06d200cc10d002f00ac00ac0cf1261004e008800b000e00ac49c8931115205dc092807b026210d459181368023002c003800f0022004c450811b000e000c00788a30526143c1f08425005604340ef82b709da0b94457828706e212a40e5401382a6001a008c011000d002e003800b127200460078b808017035c0058030801b001c00780308017120c003800b1266003c268400b80160b2c086400b801601ec0038b2301de0fbc15f802b001a18a402d84e700220f840a986330c422c4c2608217059e184c4574011801a18a414b82bf042e2c8c454802b127a02fc089834c801b001c0778b4b1646002419c400b800e0e6c0028b231152002c062893c80170b5403f400780161fb4232800d105a004400587ed095a001a006c00b08a61fb2005c029000e002c0b8800d0029002e00587ed000e003440f823905a2206a006c003104d002e0b88007801620a42c688270006207c08d810d0056129c17f82bf103a160c16d82dd105a206c3f68b270a22055c320874b0ba60fd424983c1000e18a2005c8270006207c008811b021a00ac1f0850f0016132441680130c2618fc3208af30bfa16842e98333103a005c3a5800d053203fc07b823d01be06240278114802f00ac4138003103e0f84008811b021a0ccc40e850f084619cc0738219104218cc29083290c520e740fb807a8017208c4138003103e143c1f0801102360434015800b0c3e20841be802f0026181441685fd0b0a0ccc0eb881c8017208c4138003103e004408d810d084600ac3148297002e05140058820802f004441380030019004e211821480231be4128874b104e056459187ec80170df41104003816a0004086821b09060004176803105b200040058005105a004403d8423005a0bd441482b501d6000c0b4401185da002c002800104ad002e241801105da000400582ef0061002e176800104ae0bb4005401185da019c008800101ea086c31482b5000600c4000834b02a622bc45288a111560f7c1aa4011800203d410d8629056a0024001c81d1052000c416400b800200260af8042800713b414d85e28003002414682bd046e002c000811b00120afc09f88ff0082000408d800b10fe000c00d811b0002002c4bd8953133a00240818147130a0584495400b846e002415f81bb057a0044088813f00120afc10b800b00020bd402082cf01da1ee429b8111039e19042e9816f029e004c0524011827e002415f801b042e002c00080170a6e00443ba87b7027a1f7c3cd8b0b0302190432285d30b5a101c0568099011e025c0b9823308b9004629b813f00120afc00d8057020604ac0a382f500820b3c008801d00322c0c47e86d712a2260c4c58645024604040d485ad0282264404780c68033073c32086450bfa174c2d68019123a244c44b86a5123e02b40d4808f018e248200ec6bf129225c44b981a9032625d200cc31111ba101c4a54017827e002415f801b042e24044be8955133e1f8c08181470082261c0b0892c801708dc09f800a802705cc053400b80120afc0dd800110fa1fec42a8009057e006c08d82171102081c16a8b030c8217f42e9800b10be0c444098173014e051c3ad400b80120afc00d82170002046c15e801700d9000609f8009057e06ec00482bf0236085c0058009057e085c000811b046e0af4049801b0236002415f82f5059e000408181470022004c002842503c600940a9889b1206241c46b88bb11c223a414b818b07c20ecc02a4013902e1ffc4418859107605844314001846e0002005c035040d0006004800b057a0afc00d821708460bd402082cf03f214dc0098153000205cc00b80af02ba1ee43b6876f064a0f8410640018016046c00482bd057e085c02082f5059e07e40098153000a0004120801911aa05fc44c4019872614dc211843d07c21434309815d013218fc320876b0ece194c32a85fd0ba60a5c5a4818b0c660c4413e848d091e139c274876d077600641f583090b9a012c3b7845515720cf405840138a6e108c00482bf00361ee41f0850d002603ec04c8173015e005c00e815700661fda00ec25b0ea9005e15f8173015e018c0bc401380de01e2005c009057e006c10b8057017e040c09584c100820b3c0a3800b0a6e004400b800502a603bc13a81e3020e009403081e902da139c00e869f11ce22e45968481002623ba00ec53708460f84286818d017a03ec09a813314e629d453c8a77034e0d1c44940178a6e002400d84c1059e0afc020810300ae108c03b85111606190432285fd0c1201941f080fb002e01ec13a81e3020e01840f4816d09ce18cc406802f1015005e58186410bfa18fc57984eb017a)) (q (ReplayFast.packedGroup 2 0xc0028931051a002a002c003099200ac003813104820042001c00702a6001c005800501f204342c1800f002e006416d803d056e22bc1678003114600ac581863f161202ac273889f001a005401d83ed0012004c08f8629032a0a3c0c58ab905460a9200cc4a70015005e003800b000a003c00b40158016) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16316 : (runProg 6 (evenMask 217) (s16316,get4 s16316 0) p16316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h32 h78 h81 h88 h92 h93 h96 h112 h116 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s16316 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5072 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1160,(R Z6312 u92 92),Z1160,Z1160⟩,(R u45 Z2308 45),Z3758⟩,⟨⟨Z276,(R (R Z5186 u78 78) u112 112),Z276,Z276⟩,⟨Z1384,Z7125,Z1384,Z1384⟩,(R u49 Z2579 49),(R Z4168 u78 78)⟩,⟨⟨(R u43 Z531 43),(R Z5306 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u113 (R u65 Z1714 65) 113),Z2993,(R Z4759 u78 78)⟩,⟨⟨(R Z931 u81 81),(R Z5802 u112 112),(R Z931 u81 81),(R Z931 u81 81)⟩,(R u120 Z2078 120),(R u120 Z3295 120),Z4940⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5093 u22 22) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1196 u88 88),Z6380,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2331 45),Z3858⟩,⟨⟨Z334,(R Z5209 u22 22),Z334,Z334⟩,⟨(R Z1439 u32 32),(R Z7406 u116 116),(R Z1439 u32 32),(R Z1439 u32 32)⟩,(R u113 Z2718 113),Z4248⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5398 u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1837,Z3073,Z4778⟩,⟨⟨Z990,(R Z5868 u112 112),Z990,Z990⟩,Z2178,Z3434,Z4979⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5118 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,(R Z6466 u88 88),Z1307,Z1307⟩,(R u45 (R u43 Z2394 43) 45),Z3883⟩,⟨⟨(R u16 Z367 16),Z5238,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u96 (R u93 Z1547 93) 96),(R Z7529 u92 92),(R u96 (R u93 Z1547 93) 96),(R u96 (R u93 Z1547 93) 96)⟩,(R u120 Z2816 120),Z4592⟩,⟨⟨Z750,(R Z5507 u22 22),Z750,Z750⟩,(R u109 Z1930 109),(R u109 (R u93 Z3151 93) 109),(R Z4895 u112 112)⟩,⟨⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R Z6056 u88 88),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,(R u107 Z2227 107),Z3517,Z5027⟩⟩,⟨⟨⟨Z185,(R Z5162 u78 78),Z185,Z185⟩,⟨Z1341,Z6620,Z1341,Z1341⟩,(R u113 Z2516 113),Z4092⟩,⟨⟨Z471,Z5283,Z471,Z471⟩,⟨(R u96 Z1604 96),(R Z7745 u92 92),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u49 Z2902 49),Z4734⟩,⟨⟨(R u16 Z795 16),(R Z5633 u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,Z2021,Z3211,(R Z4920 u78 78)⟩,⟨⟨Z1141,Z6140,Z1141,Z1141⟩,(R u43 Z2248 43),Z3613,(R Z5049 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5076 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1165,(R Z6332 u116 116),Z1165,Z1165⟩,(R u109 Z2313 109),Z3762⟩,⟨⟨Z289,(R Z5193 u22 22),Z289,Z289⟩,⟨(R Z1409 u92 92),(R Z7192 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2617 113),(R Z4188 u78 78)⟩,⟨⟨(R u107 Z548 107),(R (R Z5322 u22 22) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1768,Z2998,(R (R Z4763 u78 78) u112 112)⟩,⟨⟨Z936,(R Z5823 u112 112),Z936,Z936⟩,Z2088,(R u96 Z3303 96),(R Z4953 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5099 u22 22) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),Z6400,(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,(R u45 Z2335 45),Z3863⟩,⟨⟨Z348,(R (R Z5217 u22 22) u112 112),Z348,Z348⟩,⟨(R u93 Z1513 93),(R Z7434 u92 92),(R u93 Z1513 93),(R u93 Z1513 93)⟩,Z2734,(R Z4364 u22 22)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5409 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1849,Z3077,Z4783⟩,⟨⟨Z996,Z5972,Z996,Z996⟩,Z2201,Z3463,Z4985⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5124 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1314,(R Z6480 u88 88),Z1314,Z1314⟩,(R u109 (R u107 Z2421 107) 109),Z3976⟩,⟨⟨Z386,Z5244,Z386,Z386⟩,⟨(R u96 Z1556 96),Z7610,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u120 Z2822 120),Z4616⟩,⟨⟨(R Z774 u80 80),(R Z5527 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1965,Z3176,(R Z4905 u78 78)⟩,⟨⟨Z1042,(R Z6084 u116 116),Z1042,Z1042⟩,(R u107 Z2233 107),Z3547,Z5034⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5169 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1352,Z6792,Z1352,Z1352⟩,(R u49 Z2523 49),Z4112⟩,⟨⟨Z489,Z5290,Z489,Z489⟩,⟨(R u96 Z1608 96),Z7805,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2947,Z4739⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5646 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2044,Z3236,Z4924⟩,⟨⟨(R Z1147 u88 88),Z6160,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u43 Z2252 43),Z3682,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5082 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1186,Z6348,Z1186,Z1186⟩,(R u109 Z2320 109),Z3800⟩,⟨⟨Z308,Z5199,Z308,Z308⟩,⟨Z1416,(R Z7255 u92 92),Z1416,Z1416⟩,Z2648,Z4204⟩,⟨⟨Z565,Z5333,Z565,Z565⟩,Z1782,(R u43 Z3018 43),Z4768⟩,⟨⟨Z967,(R Z5844 u112 112),Z967,Z967⟩,(R u45 (R u43 Z2103 43) 45),Z3324,(R Z4964 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5103 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1275 u29 29),(R Z6432 u116 116),(R Z1275 u29 29),(R Z1275 u29 29)⟩,(R u45 Z2339 45),Z3873⟩,⟨⟨Z352,Z5223,Z352,Z352⟩,⟨(R u93 Z1517 93),(R Z7452 u92 92),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u120 Z2773 120),Z4392⟩,⟨⟨(R u16 Z682 16),(R (R Z5438 u22 22) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,Z1885,(R (R Z3102 u92 92) u116 116),(R (R Z4808 u22 22) u112 112)⟩,⟨⟨Z1002,(R Z5992 u92 92),Z1002,Z1002⟩,Z2205,Z3489,Z4994⟩⟩,⟨⟨⟨Z162,(R Z5130 u78 78),Z162,Z162⟩,⟨Z1320,(R Z6536 u92 92),Z1320,Z1320⟩,(R u49 Z2495 49),(R Z4052 u78 78)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5252,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1589,(R (R Z7651 u88 88) u92 92),Z1589,Z1589⟩,(R u120 Z2868 120),(R Z4656 u112 112)⟩,⟨⟨(R u16 Z779 16),(R Z5578 u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,Z1992,Z3181,(R Z4909 u78 78)⟩,⟨⟨(R u93 Z1070 93),Z6104,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u107 Z2239 107),Z3572,Z5039⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5173 u78 78) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1356 u92 92),Z6867,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u49 Z2532 49),(R Z4128 u78 78)⟩,⟨⟨(R Z506 u78 78),Z5296,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u93 Z1612 93),Z2965,Z4749⟩,⟨⟨(R Z906 u22 22),(R Z5675 u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,Z2049,Z3261,Z4930⟩,⟨⟨Z1151,Z6184,Z1151,Z1151⟩,(R u107 Z2276 107),Z3710,(R Z5060 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5087 u78 78),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1190,(R Z6364 u92 92),Z1190,Z1190⟩,(R u109 Z2327 109),Z3818⟩,⟨⟨Z328,Z5205,Z328,Z328⟩,⟨Z1423,Z7269,Z1423,Z1423⟩,(R u49 Z2694 49),Z4228⟩,⟨⟨(R Z613 u80 80),(R Z5347 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u107 Z1818 107),(R u107 Z3035 107),Z4772⟩,⟨⟨(R Z985 u81 81),(R Z5855 u112 112),(R Z985 u81 81),(R Z985 u81 81)⟩,(R u109 (R u107 Z2141 107) 109),Z3357,Z4973⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5112 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),(R (R Z6454 u88 88) u92 92),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2381 u78 78) u112 112),Z3878⟩,⟨⟨Z357,Z5232,Z357,Z357⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),(R Z7522 u92 92),(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,Z2787,(R Z4452 u112 112)⟩,⟨⟨Z696,(R (R Z5500 u22 22) u112 112),Z696,Z696⟩,(R Z1889 u116 116),(R u109 (R u93 Z3141 93) 109),(R Z4844 u112 112)⟩,⟨⟨Z1007,Z6032,Z1007,Z1007⟩,(R u43 Z2214 43),Z3496,Z4999⟩⟩,⟨⟨⟨Z179,(R Z5136 u78 78),Z179,Z179⟩,⟨Z1325,(R Z6560 u92 92),Z1325,Z1325⟩,(R u113 Z2508 113),Z4068⟩,⟨⟨(R u1 Z420 1),Z5257,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 (R u93 Z1599 93) 96),(R Z7733 u92 92),(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z4704 u112 112)⟩,⟨⟨(R u16 Z786 16),Z5597,(R u16 Z786 16),(R u16 Z786 16)⟩,Z2012,Z3202,(R Z4915 u78 78)⟩,⟨⟨Z1128,(R Z6124 u88 88),Z1128,Z1128⟩,(R u43 Z2244 43),Z3585,Z5044⟩⟩,⟨⟨⟨Z247,(R Z5181 u78 78),Z247,Z247⟩,⟨Z1364,Z6910,Z1364,Z1364⟩,(R u113 Z2557 113),(R Z4144 u78 78)⟩,⟨⟨(R Z510 u78 78),Z5301,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u96 (R (R Z1674 u80 80) u92 92) 96),Z2983,(R (R Z4753 u22 22) u78 78)⟩,⟨⟨Z923,(R Z5699 u112 112),Z923,Z923⟩,Z2056,Z3267,Z4935⟩,⟨⟨Z1155,Z6228,Z1155,Z1155⟩,(R u45 Z2300 45),Z3719,(R Z5067 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5073 u22 22) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1161,Z6316,Z1161,Z1161⟩,(R u45 Z2309 45),Z3759⟩,⟨⟨Z277,(R Z5190 u78 78),Z277,Z277⟩,⟨Z1385,(R Z7134 u92 92),Z1385,Z1385⟩,(R u49 Z2588 49),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R u107 Z542 107),Z5310,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u113 (R u65 Z1720 65) 113),Z2994,(R Z4760 u78 78)⟩,⟨⟨(R Z932 u81 81),(R Z5808 u112 112),(R Z932 u81 81),(R Z932 u81 81)⟩,Z2079,(R u96 Z3297 96),(R Z4947 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5094 u22 22) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1199 u88 88),(R Z6384 u116 116),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2332 45),Z3859⟩,⟨⟨Z335,(R Z5210 u22 22),Z335,Z335⟩,⟨(R u93 Z1493 93),(R (R Z7424 u88 88) u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2719 113),Z4252⟩,⟨⟨(R u45 Z622 45),Z5401,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1840,Z3074,(R Z4779 u112 112)⟩,⟨⟨Z991,(R Z5906 u88 88),Z991,Z991⟩,Z2179,Z3439,Z4982⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5119 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1309,(R Z6468 u88 88),Z1309,Z1309⟩,(R u45 (R u43 Z2395 43) 45),Z3884⟩,⟨⟨(R u16 Z370 16),Z5239,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u96 (R u93 Z1549 93) 96),(R Z7530 u92 92),(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,(R u120 Z2818 120),Z4596⟩,⟨⟨Z767,(R Z5508 u22 22),Z767,Z767⟩,Z1939,Z3158,(R Z4896 u112 112)⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R Z6064 u92 92),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R u107 Z2228 107),Z3519,Z5028⟩⟩,⟨⟨⟨Z186,(R Z5163 u78 78),Z186,Z186⟩,⟨Z1342,(R Z6676 u116 116),Z1342,Z1342⟩,(R u113 Z2518 113),Z4096⟩,⟨⟨Z472,Z5284,Z472,Z472⟩,⟨(R u96 Z1605 96),(R Z7746 u92 92),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2928 113),(R Z4736 u22 22)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5638 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2022,Z3232,Z4921⟩,⟨⟨(R Z1142 u88 88),Z6148,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u43 Z2249 43),Z3620,(R Z5050 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5079 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1166,Z6336,Z1166,Z1166⟩,(R u109 Z2315 109),Z3763⟩,⟨⟨(R Z295 u78 78),Z5194,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1410 u92 92),Z7200,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R Z2626 u116 116),Z4192⟩,⟨⟨(R u107 Z551 107),Z5328,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1779,Z2999,(R Z4765 u78 78)⟩,⟨⟨Z941,(R Z5829 u112 112),Z941,Z941⟩,(R u120 Z2091 120),(R u120 (R u96 Z3305 96) 120),(R Z4954 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5100 u22 22) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1224 u22 22) u56 56),(R Z6404 u88 88),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,(R u45 Z2336 45),Z3864⟩,⟨⟨Z349,(R Z5219 u22 22),Z349,Z349⟩,⟨(R u93 Z1514 93),Z7442,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R (R Z2756 u22 22) u56 56),Z4372⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5410 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1853,Z3078,Z4785⟩,⟨⟨Z998,Z5976,Z998,Z998⟩,Z2202,Z3464,(R Z4986 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5125 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1315,(R Z6484 u88 88),Z1315,Z1315⟩,Z2456,(R Z3980 u78 78)⟩,⟨⟨Z392,Z5245,Z392,Z392⟩,⟨(R u96 Z1558 96),Z7630,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u120 Z2823 120),Z4624⟩,⟨⟨(R Z775 u80 80),(R Z5554 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,Z1988,Z3178,(R (R Z4906 u22 22) u78 78)⟩,⟨⟨(R (R Z1063 u22 22) u29 29),Z6088,(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,(R u107 Z2235 107),Z3553,Z5035⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5170 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1353,(R Z6828 u88 88),Z1353,Z1353⟩,(R u49 Z2526 49),Z4116⟩,⟨⟨Z499,Z5291,Z499,Z499⟩,⟨(R u93 Z1609 93),Z7815,(R u93 Z1609 93),(R u93 Z1609 93)⟩,Z2958,Z4745⟩,⟨⟨Z883,Z5650,Z883,Z883⟩,Z2046,Z3237,Z4925⟩,⟨⟨Z1148,Z6164,Z1148,Z1148⟩,(R u107 Z2270 107),Z3684,(R Z5057 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5083 u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1187,Z6352,Z1187,Z1187⟩,(R u109 Z2321 109),Z3811⟩,⟨⟨Z309,Z5200,Z309,Z309⟩,⟨Z1417,Z7257,Z1417,Z1417⟩,(R Z2650 u56 56),Z4208⟩,⟨⟨(R u16 Z577 16),(R Z5335 u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,Z1784,(R u107 Z3028 107),(R Z4769 u22 22)⟩,⟨⟨Z970,(R Z5845 u112 112),Z970,Z970⟩,(R u109 (R u107 Z2129 107) 109),Z3328,(R Z4965 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5106 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1276 u29 29),Z6440,(R Z1276 u29 29),(R Z1276 u29 29)⟩,(R u109 Z2360 109),Z3874⟩,⟨⟨Z353,Z5228,Z353,Z353⟩,⟨(R u93 Z1518 93),(R (R Z7502 u88 88) u92 92),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u120 Z2774 120),(R Z4404 u112 112)⟩,⟨⟨(R u16 Z683 16),(R (R Z5449 u22 22) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,(R Z1886 u116 116),(R (R Z3103 u92 92) u116 116),(R Z4811 u22 22)⟩,⟨⟨Z1003,Z5996,Z1003,Z1003⟩,(R u43 Z2211 43),Z3491,Z4995⟩⟩,⟨⟨⟨Z172,(R Z5132 u78 78),Z172,Z172⟩,⟨Z1321,(R Z6540 u92 92),Z1321,Z1321⟩,(R u49 Z2499 49),Z4053⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z5253 u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1590,(R Z7665 u88 88),Z1590,Z1590⟩,(R u120 Z2869 120),(R Z4676 u112 112)⟩,⟨⟨(R u16 Z781 16),(R Z5579 u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,Z1993,Z3182,(R Z4912 u78 78)⟩,⟨⟨(R u93 Z1076 93),Z6112,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u107 Z2240 107),Z3575,Z5040⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5176 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1359 u92 92),Z6903,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2553 113),(R (R Z4132 u22 22) u78 78)⟩,⟨⟨(R Z507 u78 78),Z5297,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u93 Z1614 93),Z2973,Z4750⟩,⟨⟨Z920,(R Z5682 u112 112),Z920,Z920⟩,Z2050,Z3263,Z4931⟩,⟨⟨Z1152,(R Z6188 u88 88),Z1152,Z1152⟩,(R u107 Z2277 107),Z3713,(R Z5061 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5088 u22 22) u78 78),Z35,Z35⟩,⟨Z1191,Z6368,Z1191,Z1191⟩,(R u109 Z2328 109),Z3823⟩,⟨⟨Z330,Z5206,Z330,Z330⟩,⟨Z1428,Z7271,Z1428,Z1428⟩,(R u113 Z2708 113),Z4232⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5362,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R u107 Z1819 107),(R u107 Z3037 107),Z4775⟩,⟨⟨(R Z986 u81 81),(R Z5856 u112 112),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2155,Z3373,(R Z4974 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5113 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),(R (R Z6456 u88 88) u92 92),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2382,Z3880⟩,⟨⟨Z359,Z5233,Z359,Z359⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),(R Z7523 u92 92),(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,Z2807,Z4464⟩,⟨⟨Z724,(R (R Z5501 u22 22) u112 112),Z724,Z724⟩,(R u45 Z1892 45),(R u109 Z3143 109),Z4848⟩,⟨⟨Z1008,Z6044,Z1008,Z1008⟩,(R u43 Z2218 43),Z3498,Z5000⟩⟩,⟨⟨⟨Z180,(R Z5137 u78 78),Z180,Z180⟩,⟨Z1327,(R Z6564 u92 92),Z1327,Z1327⟩,(R u113 Z2509 113),Z4072⟩,⟨⟨(R u65 Z437 65),Z5279,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R u93 Z1600 93) 96),(R Z7734 u92 92),(R u96 (R u93 Z1600 93) 96),(R u96 (R u93 Z1600 93) 96)⟩,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z4708 u112 112)⟩,⟨⟨(R u16 Z788 16),(R Z5620 u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,Z2017,Z3207,(R (R Z4916 u78 78) u112 112)⟩,⟨⟨Z1129,Z6128,Z1129,Z1129⟩,(R u43 Z2245 43),Z3598,Z5045⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z5182 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1365,(R Z6949 u92 92),Z1365,Z1365⟩,(R u113 Z2558 113),(R Z4156 u78 78)⟩,⟨⟨(R Z511 u78 78),Z5302,(R Z511 u78 78),(R Z511 u78 78)⟩,(R u96 (R (R Z1675 u80 80) u88 88) 96),Z2984,(R Z4754 u78 78)⟩,⟨⟨Z924,(R Z5700 u112 112),Z924,Z924⟩,Z2058,Z3270,Z4936⟩,⟨⟨Z1156,Z6296,Z1156,Z1156⟩,(R u45 Z2301 45),Z3735,(R (R Z5068 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5074 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1163,Z6324,Z1163,Z1163⟩,(R u45 Z2311 45),Z3760⟩,⟨⟨Z285,(R Z5191 u78 78),Z285,Z285⟩,⟨(R Z1407 u92 92),Z7160,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2614 113),(R Z4180 u78 78)⟩,⟨⟨(R u107 Z545 107),Z5311,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u113 (R u65 Z1723 65) 113),Z2995,(R Z4761 u78 78)⟩,⟨⟨(R Z933 u81 81),(R Z5809 u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,(R u120 Z2081 120),(R u120 (R u96 Z3299 96) 120),Z4949⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5096 u22 22) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1207,Z6388,Z1207,Z1207⟩,(R u45 Z2333 45),Z3860⟩,⟨⟨Z336,(R Z5213 u22 22),Z336,Z336⟩,⟨(R u93 Z1495 93),(R (R Z7429 u88 88) u116 116),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2720 113),(R Z4296 u112 112)⟩,⟨⟨(R u109 Z657 109),Z5402,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1841,Z3075,Z4781⟩,⟨⟨Z993,Z5956,Z993,Z993⟩,Z2197,Z3452,Z4983⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5121 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1310,(R Z6472 u88 88),Z1310,Z1310⟩,(R u109 (R u107 Z2419 107) 109),Z3885⟩,⟨⟨Z372,Z5241,Z372,Z372⟩,⟨(R u93 Z1550 93),Z7545,(R u93 Z1550 93),(R u93 Z1550 93)⟩,(R u120 Z2819 120),Z4600⟩,⟨⟨(R Z772 u80 80),Z5509,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1943,Z3167,(R Z4897 u112 112)⟩,⟨⟨(R (R (R Z1040 u88 88) u92 92) u116 116),Z6068,(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,(R u107 Z2229 107),Z3545,Z5030⟩⟩,⟨⟨⟨Z187,(R Z5164 u78 78),Z187,Z187⟩,⟨Z1343,(R Z6680 u116 116),Z1343,Z1343⟩,(R u113 (R Z2521 u81 81) 113),Z4100⟩,⟨⟨Z478,Z5286,Z478,Z478⟩,⟨(R u96 Z1606 96),(R Z7747 u92 92),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2942,Z4737⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5644 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2038,Z3234,(R Z4922 u22 22)⟩,⟨⟨(R Z1143 u88 88),(R Z6152 u116 116),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u43 Z2250 43),Z3672,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5080 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1168,Z6340,Z1168,Z1168⟩,(R u109 Z2316 109),Z3774⟩,⟨⟨(R Z298 u78 78),Z5195,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1411 u92 92),(R Z7238 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,Z2637,(R Z4196 u22 22)⟩,⟨⟨(R u107 Z556 107),Z5331,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1780,(R u43 Z3005 43),(R Z4766 u78 78)⟩,⟨⟨Z959,(R Z5830 u112 112),Z959,Z959⟩,(R u120 Z2094 120),(R u120 (R u96 Z3308 96) 120),(R (R Z4961 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5101 u22 22) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),(R Z6412 u92 92),(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,(R u45 Z2337 45),Z3866⟩,⟨⟨Z350,(R Z5220 u22 22),Z350,Z350⟩,⟨(R u93 Z1515 93),(R (R Z7448 u92 92) u116 116),(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R (R Z2757 u22 22) u56 56),Z4376⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5411 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1856,(R (R Z3100 u92 92) u116 116),Z4792⟩,⟨⟨Z1000,Z5980,Z1000,Z1000⟩,Z2203,Z3465,Z4990⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5126 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1316,(R Z6488 u88 88),Z1316,Z1316⟩,(R u49 Z2490 49),Z3984⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5246,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u96 Z1560 96),(R (R Z7643 u88 88) u92 92),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2833,Z4644⟩,⟨⟨Z776,(R Z5567 u112 112),Z776,Z776⟩,Z1990,Z3179,(R Z4907 u78 78)⟩,⟨⟨(R Z1065 u22 22),Z6092,(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u107 Z2236 107),Z3561,Z5036⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5171 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1354 u92 92),(R Z6839 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u49 Z2529 49),Z4120⟩,⟨⟨Z500,(R Z5293 u112 112),Z500,Z500⟩,(R u93 Z1610 93),Z2959,(R Z4746 u112 112)⟩,⟨⟨(R Z904 u22 22),Z5651,(R Z904 u22 22),(R Z904 u22 22)⟩,Z2047,Z3258,Z4928⟩,⟨⟨Z1149,Z6168,Z1149,Z1149⟩,(R u107 Z2271 107),Z3707,(R (R Z5058 u22 22) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5085 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1188,(R Z6356 u88 88),Z1188,Z1188⟩,(R u109 Z2325 109),Z3814⟩,⟨⟨Z310,Z5201,Z310,Z310⟩,⟨Z1421,Z7263,Z1421,Z1421⟩,(R Z2651 u56 56),Z4220⟩,⟨⟨Z589,Z5338,Z589,Z589⟩,(R u43 Z1789 43),(R u107 Z3031 107),Z4770⟩,⟨⟨(R Z983 u81 81),(R Z5846 u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,(R u109 (R u107 Z2139 107) 109),Z3339,Z4966⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5109 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1279 u29 29),Z6444,(R Z1279 u29 29),(R Z1279 u29 29)⟩,(R u109 Z2361 109),Z3875⟩,⟨⟨(R u16 Z355 16),Z5229,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1519,(R (R Z7507 u88 88) u116 116),Z1519,Z1519⟩,(R u120 Z2775 120),Z4416⟩,⟨⟨(R u16 Z685 16),(R (R Z5476 u22 22) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,(R Z1887 u116 116),(R (R Z3104 u92 92) u116 116),(R Z4821 u112 112)⟩,⟨⟨Z1004,(R Z6012 u116 116),Z1004,Z1004⟩,(R u43 Z2212 43),Z3493,Z4996⟩⟩,⟨⟨⟨Z176,(R (R Z5133 u78 78) u112 112),Z176,Z176⟩,⟨Z1322,(R (R Z6552 u92 92) u116 116),Z1322,Z1322⟩,(R u49 Z2505 49),Z4055⟩,⟨⟨Z406,Z5255,Z406,Z406⟩,⟨Z1591,(R Z7685 u88 88),Z1591,Z1591⟩,(R u120 Z2874 120),Z4688⟩,⟨⟨(R u16 Z782 16),(R Z5580 u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,Z1995,Z3184,(R Z4913 u78 78)⟩,⟨⟨(R Z1091 u81 81),Z6116,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u107 Z2241 107),Z3579,Z5041⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5178 u78 78) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1360,(R Z6905 u88 88),Z1360,Z1360⟩,(R u113 Z2554 113),(R Z4136 u78 78)⟩,⟨⟨(R Z508 u78 78),(R Z5298 u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96),Z2975,(R Z4751 u78 78)⟩,⟨⟨Z921,(R Z5688 u112 112),Z921,Z921⟩,Z2051,Z3264,(R Z4932 u112 112)⟩,⟨⟨Z1153,(R Z6196 u92 92),Z1153,Z1153⟩,(R u107 Z2278 107),Z3715,(R Z5064 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5089 u22 22) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1192,Z6372,Z1192,Z1192⟩,Z2329,Z3830⟩,⟨⟨Z331,Z5207,Z331,Z331⟩,⟨Z1429,(R Z7399 u88 88),Z1429,Z1429⟩,(R u113 Z2713 113),(R Z4236 u112 112)⟩,⟨⟨(R Z615 u92 92),(R Z5385 u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u107 Z1827 107),(R u107 Z3044 107),Z4776⟩,⟨⟨(R Z988 u81 81),(R Z5866 u112 112),(R Z988 u81 81),(R Z988 u81 81)⟩,Z2176,Z3378,Z4976⟩⟩,⟨⟨⟨Z88,(R Z5114 u78 78),Z88,Z88⟩,⟨(R u93 Z1292 93),(R Z6460 u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 (R u43 Z2383 43) 45),Z3881⟩,⟨⟨(R u16 Z361 16),Z5234,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R Z1545 u22 22) u32 32),(R Z7525 u92 92),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,(R Z2810 u56 56),Z4484⟩,⟨⟨(R u16 Z729 16),(R (R Z5502 u22 22) u112 112),(R u16 Z729 16),(R u16 Z729 16)⟩,(R u45 Z1898 45),(R u109 (R u93 Z3147 93) 109),(R Z4884 u112 112)⟩,⟨⟨Z1009,Z6048,Z1009,Z1009⟩,(R u43 Z2222 43),Z3500,Z5001⟩⟩,⟨⟨⟨Z181,(R Z5159 u78 78),Z181,Z181⟩,⟨Z1330,(R Z6584 u116 116),Z1330,Z1330⟩,(R u113 Z2512 113),Z4076⟩,⟨⟨Z455,(R Z5280 u112 112),Z455,Z455⟩,⟨(R u96 (R u93 Z1601 93) 96),(R Z7739 u92 92),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,(R u120 (R (R Z2891 u88 88) u116 116) 120),Z4732⟩,⟨⟨(R u16 Z790 16),(R Z5627 u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,Z2018,Z3208,(R Z4918 u78 78)⟩,⟨⟨Z1131,(R Z6132 u92 92),Z1131,Z1131⟩,(R u43 Z2246 43),Z3599,Z5046⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5184 u78 78) u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1382,(R Z6999 u92 92),Z1382,Z1382⟩,Z2575,(R Z4160 u78 78)⟩,⟨⟨Z512,(R Z5304 u112 112),Z512,Z512⟩,(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96),Z2986,(R Z4755 u78 78)⟩,⟨⟨Z927,(R Z5701 u112 112),Z927,Z927⟩,Z2060,Z3276,(R Z4937 u22 22)⟩,⟨⟨Z1157,Z6300,Z1157,Z1157⟩,(R u45 Z2306 45),Z3739,(R Z5070 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5075 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1164,Z6328,Z1164,Z1164⟩,(R u45 Z2312 45),Z3761⟩,⟨⟨Z286,(R Z5192 u78 78),Z286,Z286⟩,⟨(R Z1408 u92 92),Z7191,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2616 113),(R Z4184 u78 78)⟩,⟨⟨(R u107 Z547 107),Z5312,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1742,Z2997,(R Z4762 u78 78)⟩,⟨⟨(R Z934 u81 81),(R Z5810 u112 112),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u120 Z2085 120),(R u120 Z3301 120),(R Z4952 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5097 u22 22) u78 78) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1222 u22 22) u32 32),Z6396,(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,(R u45 Z2334 45),Z3861⟩,⟨⟨Z347,(R Z5216 u22 22),Z347,Z347⟩,⟨(R u93 Z1503 93),(R Z7433 u88 88),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2726 113),(R (R Z4352 u22 22) u112 112)⟩,⟨⟨(R u109 Z659 109),(R Z5403 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1847,Z3076,Z4782⟩,⟨⟨Z994,Z5960,Z994,Z994⟩,Z2200,Z3458,Z4984⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5122 u78 78) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1311,(R (R Z6476 u88 88) u116 116),Z1311,Z1311⟩,(R u109 (R u107 Z2420 107) 109),Z3886⟩,⟨⟨Z380,(R Z5242 u112 112),Z380,Z380⟩,⟨(R u93 Z1554 93),(R Z7576 u88 88),(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u120 Z2821 120),(R Z4604 u112 112)⟩,⟨⟨(R Z773 u80 80),(R Z5516 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1955,Z3173,(R Z4904 u78 78)⟩,⟨⟨(R (R (R Z1041 u88 88) u92 92) u116 116),Z6080,(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,(R u107 Z2230 107),Z3546,Z5033⟩⟩,⟨⟨⟨Z194,(R Z5166 u78 78),Z194,Z194⟩,⟨Z1350,(R Z6684 u116 116),Z1350,Z1350⟩,Z2522,(R Z4104 u112 112)⟩,⟨⟨Z488,Z5289,Z488,Z488⟩,⟨(R u96 Z1607 96),Z7775,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2946,Z4738⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5645 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2043,Z3235,Z4923⟩,⟨⟨(R Z1145 u88 88),Z6156,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u43 Z2251 43),Z3680,Z5055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5081 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1185,Z6344,Z1185,Z1185⟩,(R u109 Z2317 109),Z3795⟩,⟨⟨Z300,Z5196,Z300,Z300⟩,⟨Z1415,Z7246,Z1415,Z1415⟩,Z2643,Z4200⟩,⟨⟨(R u107 Z557 107),Z5332,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1781,(R u43 Z3009 43),(R Z4767 u78 78)⟩,⟨⟨Z960,(R Z5838 u112 112),Z960,Z960⟩,(R Z2097 u112 112),Z3322,(R Z4963 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5102 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,Z6424,Z1254,Z1254⟩,(R u45 Z2338 45),Z3868⟩,⟨⟨Z351,(R Z5221 u22 22),Z351,Z351⟩,⟨(R u93 Z1516 93),(R Z7451 u92 92),(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u120 Z2764 120),Z4388⟩,⟨⟨(R u16 Z674 16),(R (R Z5426 u22 22) u112 112),(R u16 Z674 16),(R u16 Z674 16)⟩,(R Z1884 u116 116),(R Z3101 u92 92),(R Z4794 u112 112)⟩,⟨⟨Z1001,(R Z5984 u88 88),Z1001,Z1001⟩,Z2204,Z3488,Z4993⟩⟩,⟨⟨⟨Z141,(R Z5129 u78 78),Z141,Z141⟩,⟨Z1317,(R Z6492 u88 88),Z1317,Z1317⟩,(R u49 Z2491 49),(R Z4032 u112 112)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5249,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1572,(R (R (R Z7647 u88 88) u92 92) u116 116),Z1572,Z1572⟩,Z2839,Z4648⟩,⟨⟨(R u16 Z778 16),(R Z5572 u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,Z1991,Z3180,(R Z4908 u78 78)⟩,⟨⟨(R Z1068 u29 29),Z6096,(R Z1068 u29 29),(R Z1068 u29 29)⟩,(R u107 Z2237 107),Z3564,(R Z5037 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5172 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1355 u92 92),(R Z6847 u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u49 Z2531 49),(R Z4124 u78 78)⟩,⟨⟨Z501,Z5295,Z501,Z501⟩,(R u93 Z1611 93),Z2962,Z4748⟩,⟨⟨(R Z905 u22 22),Z5652,(R Z905 u22 22),(R Z905 u22 22)⟩,Z2048,Z3260,Z4929⟩,⟨⟨Z1150,Z6180,Z1150,Z1150⟩,(R u107 Z2272 107),Z3708,(R Z5059 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5086 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1189,Z6360,Z1189,Z1189⟩,(R u109 Z2326 109),Z3817⟩,⟨⟨Z320,(R Z5203 u112 112),Z320,Z320⟩,⟨Z1422,Z7264,Z1422,Z1422⟩,(R u49 Z2682 49),Z4224⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5339,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R u107 Z1815 107),(R u107 Z3033 107),Z4771⟩,⟨⟨(R Z984 u81 81),(R Z5854 u112 112),(R Z984 u81 81),(R Z984 u81 81)⟩,(R u109 (R u107 Z2140 107) 109),Z3353,Z4967⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5110 u78 78) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),(R Z6452 u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2363 109),Z3876⟩,⟨⟨Z356,(R Z5230 u112 112),Z356,Z356⟩,⟨Z1538,(R Z7512 u92 92),Z1538,Z1538⟩,(R u120 Z2776 120),Z4448⟩,⟨⟨Z688,(R (R Z5494 u22 22) u112 112),Z688,Z688⟩,(R Z1888 u116 116),(R u45 Z3108 45),(R Z4833 u112 112)⟩,⟨⟨Z1006,Z6020,Z1006,Z1006⟩,(R u43 Z2213 43),Z3495,(R Z4997 u112 112)⟩⟩,⟨⟨⟨Z178,(R Z5135 u78 78),Z178,Z178⟩,⟨Z1323,(R Z6556 u92 92),Z1323,Z1323⟩,(R u113 Z2506 113),Z4056⟩,⟨⟨(R u1 Z414 1),Z5256,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1592,(R Z7695 u92 92),Z1592,Z1592⟩,(R u120 Z2880 120),(R Z4700 u112 112)⟩,⟨⟨(R u16 Z784 16),(R Z5593 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,Z2006,Z3196,(R Z4914 u78 78)⟩,⟨⟨Z1127,Z6120,Z1127,Z1127⟩,(R u43 Z2243 43),Z3583,(R Z5042 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5180 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1362,(R Z6907 u92 92),Z1362,Z1362⟩,(R u113 Z2556 113),(R Z4140 u78 78)⟩,⟨⟨Z509,Z5300,Z509,Z509⟩,(R u96 (R (R Z1673 u88 88) u92 92) 96),Z2978,(R Z4752 u78 78)⟩,⟨⟨Z922,(R Z5693 u112 112),Z922,Z922⟩,Z2054,Z3265,Z4934⟩,⟨⟨Z1154,Z6220,Z1154,Z1154⟩,(R u45 Z2297 45),Z3716,(R Z5065 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5090 u22 22) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1194,Z6376,Z1194,Z1194⟩,(R u45 Z2330 45),Z3854⟩,⟨⟨Z333,(R Z5208 u22 22),Z333,Z333⟩,⟨(R Z1434 u32 32),(R Z7401 u92 92),(R Z1434 u32 32),(R Z1434 u32 32)⟩,(R u113 Z2714 113),Z4244⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5392 u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1833,Z3052,Z4777⟩,⟨⟨Z989,(R Z5867 u112 112),Z989,Z989⟩,Z2177,Z3432,Z4977⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5115 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1304 u81 81),(R Z6464 u88 88),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u45 (R u43 Z2393 43) 45),Z3882⟩,⟨⟨Z363,Z5235,Z363,Z363⟩,⟨(R u96 (R u93 Z1546 93) 96),(R (R Z7526 u92 92) u116 116),(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,(R u120 Z2815 120),(R Z4496 u112 112)⟩,⟨⟨(R u16 Z732 16),(R Z5506 u22 22),(R u16 Z732 16),(R u16 Z732 16)⟩,(R u109 Z1918 109),(R u109 (R u93 Z3150 93) 109),(R Z4889 u112 112)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z6052,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u43 Z2225 43),Z3501,Z5023⟩⟩,⟨⟨⟨Z184,(R (R Z5160 u78 78) u112 112),Z184,Z184⟩,⟨Z1333,Z6592,Z1333,Z1333⟩,(R u113 Z2513 113),Z4088⟩,⟨⟨Z459,Z5282,Z459,Z459⟩,⟨(R u96 (R u93 Z1602 93) 96),(R Z7740 u92 92),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,(R u120 (R (R Z2892 u88 88) u116 116) 120),(R Z4733 u78 78)⟩,⟨⟨(R u16 Z792 16),Z5630,(R u16 Z792 16),(R u16 Z792 16)⟩,Z2020,Z3209,(R Z4919 u78 78)⟩,⟨⟨Z1140,Z6136,Z1140,Z1140⟩,(R u43 Z2247 43),Z3602,(R Z5048 u112 112)⟩⟩,⟨⟨⟨(R Z271 u22 22),(R (R Z5185 u78 78) u112 112),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1383,Z7092,Z1383,Z1383⟩,(R u49 Z2576 49),(R Z4164 u78 78)⟩,⟨⟨(R u43 Z522 43),(R Z5305 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96),Z2988,(R Z4756 u78 78)⟩,⟨⟨(R Z930 u81 81),Z5707,(R Z930 u81 81),(R Z930 u81 81)⟩,Z2067,(R u96 Z3294 96),Z4938⟩,⟨⟨Z1158,(R Z6304 u88 88),Z1158,Z1158⟩,(R u45 Z2307 45),Z3756,(R Z5071 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16316 ok16316)
