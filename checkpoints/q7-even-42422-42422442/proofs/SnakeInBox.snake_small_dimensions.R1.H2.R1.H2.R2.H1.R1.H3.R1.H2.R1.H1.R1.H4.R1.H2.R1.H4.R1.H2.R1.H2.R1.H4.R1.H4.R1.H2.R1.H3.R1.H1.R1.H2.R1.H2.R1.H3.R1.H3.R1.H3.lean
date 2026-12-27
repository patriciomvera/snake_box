import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s36061 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 127555160834096) (lf 57349)) (node (lf 104464276177038) (lf 7527046280379342618640) (lf 104464276177038) (lf 104464276177038)) (node (lf 35738222026797) (lf 7600878308063751618604) (lf 35738222026797) (lf 35738222026797)) (node (lf 778271) (lf 6493893499862860808200) (lf 778271) (lf 778271))) (node (node (lf 110510650499207) (lf 734173610880778264) (lf 855785095276511268) (lf 110510650499207)) (node (lf 8560118009301034123428) (lf 7526983234382605828120) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486430125394151096454) (lf 112156629106734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474212521) (lf 6493893502061884063756) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113810124955783) (lf 94568939520044) (lf 8560226092389193351210) (lf 113810124955783)) (node (lf 26941189349415) (lf 954846690329395224) (lf 26941189349415) (lf 26941189349415)) (node (lf 936861435992506508) (lf 954865383637680186) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16443547861) (lf 9002857861673805905932) (lf 16443547861) (lf 16443547861))) (node (node (lf 3691192343) (lf 927851487487967304) (lf 1062977067757174888) (lf 3691192343)) (node (lf 7852236851) (lf 7600977379558972555294) (lf 7852236851) (lf 7852236851)) (node (lf 102762974726248130400632852) (lf 950362884863918092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3260709) (lf 6272631656766815633428) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3342697) (lf 15839199340) (lf 1597587)) (node (lf 774711505958748292) (lf 819734301314039824) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 34638576148511) (lf 94565516705836) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 129751499767816) (lf 1990891) (lf 1990891))) (node (node (lf 2885787659) (lf 89620398997528) (lf 8707908128071660404772) (lf 2885787659)) (node (lf 1053936882281627786) (lf 7379472332187444281368) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035269) (lf 837769594302578742) (lf 128107132035269) (lf 128107132035269)) (node (lf 1071986469458493610) (lf 104463000387596) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 44533509398541) (lf 13087146030) (lf 1062950678941237296) (lf 44533509398541)) (node (lf 91277957880799342247591950) (lf 6715389548831227346974) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 113813078204559) (lf 113256140750912) (lf 113813078204559) (lf 113813078204559)) (node (lf 1693419988264484952) (lf 103363622961166) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1261056275853262868) (lf 113262784675918) (lf 8707908142365311565886) (lf 1261056275853262868)) (node (lf 11437512784544503578646) (lf 774711499179786280) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 974871) (lf 14161362986) (lf 974871) (lf 974871)) (node (lf 3522863) (lf 828760197903564820) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 130855843250256) (lf 11074117765)) (node (lf 26940786663461) (lf 927820693310537744) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 954857687056285740) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 828755799051681800) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652990688889487364) (lf 89620801388574) (lf 7674692302657953431590) (lf 9887652990688889487364)) (node (lf 59926672416805) (lf 819738699360550936) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 918834387595395126) (lf 7181279307) (lf 7181279307)) (node (lf 62129856929839) (lf 9002749775282748817420) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 792713258540826760) (lf 107214598504502) (lf 9002893910262034235440) (lf 792713258540826760)) (node (lf 35737416605713) (lf 86868935163934) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412305) (lf 927851481917931592) (lf 53331750412305) (lf 53331750412305)) (node (lf 3350935) (lf 7674638246268285353998) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 684626311284719632) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 819747499211669544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901717) (lf 950357389721616432) (lf 8120901717) (lf 8120901717)) (node (lf 3375425) (lf 107763145932836) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 878301992559493136) (lf 8560054952304818077732) (lf 11208351879)) (node (lf 97318121824393) (lf 7822347307946563190800) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377247941) (lf 102261024309294) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 1044936277747367944) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758734477) (lf 819747502097350696) (lf 882806693443436586) (lf 13758734477)) (node (lf 130303739125925) (lf 954846689523925016) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 7527172404258653405242) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454063665) (lf 8781442889593360089100) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46730922074131) (lf 107214866939962) (lf 8781496953679609561138) (lf 46730922074131)) (node (lf 1466419) (lf 837756398552432670) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 112158240014412) (lf 114912724066449) (lf 114912724066449)) (node (lf 3358995) (lf 8781532962685419290638) (lf 3358995) (lf 3358995))) (node (node (lf 12684796045) (lf 7526983229984559317008) (lf 12684796045) (lf 12684796045)) (node (lf 94902964506261946789871642) (lf 954855487496159272) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778267) (lf 1062965523153518652) (lf 778267) (lf 778267)) (node (lf 3391821) (lf 96768432144426) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 12349489202) (lf 1138821)) (node (lf 352291) (lf 774698308261478416) (lf 352291) (lf 352291)) (node (lf 12685107373) (lf 819749698234925100) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457348688) (lf 9002650693891923230728) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 84122371432581) (lf 107212584632344) (lf 1098979475154960420) (lf 84122371432581)) (node (lf 8560118009301034107016) (lf 711652312061558808) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259970569) (lf 116554675683374) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108407095464) (lf 81373255860236) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 927828394321764490) (lf 100066497314862) (lf 8781713122063677227050) (lf 927828394321764490)) (node (lf 26941189316623) (lf 83570937561112) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806735) (lf 918844280247222336) (lf 61028331806735) (lf 61028331806735)) (node (lf 8121147495) (lf 8781713105571002810380) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671562903) (lf 109962102440008) (lf 7231979464182001549372) (lf 10671562903)) (node (lf 4093943829) (lf 918821193455861790) (lf 4093943829) (lf 4093943829)) (node (lf 134704470204565) (lf 1098994316951322636) (lf 134704470204565) (lf 134704470204565)) (node (lf 3211559) (lf 7674584206371291693076) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3342701) (lf 107764756545596) (lf 2483101701)) (node (lf 1026915284114751620) (lf 819734303461523472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819325111) (lf 7822320301741961707564) (lf 12819325111) (lf 12819325111)) (node (lf 1990819) (lf 6272631650169745866760) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 107212585173016) (lf 9003074047650059616292) (lf 11476770955)) (node (lf 26941055131685) (lf 774702706307989528) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668971721) (lf 954863182198341686) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129722466349) (lf 129751768203276) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035389090457605750792) (lf 878304194132918326) (lf 7231970450385677025328) (lf 10035389090457605750792)) (node (lf 35737416622125) (lf 7527046288075924013086) (lf 35737416622125) (lf 35737416622125)) (node (lf 936862535504150670) (lf 116555749425216) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007229) (lf 134149948997646) (lf 2007229) (lf 2007229))) (node (node (lf 101715094462613) (lf 116559172206676) (lf 8707800059272789360708) (lf 101715094462613)) (node (lf 101717107957927) (lf 774711502401011752) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023641) (lf 14161576004) (lf 2023641) (lf 2023641)) (node (lf 3391797) (lf 936849887495585812) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 134155988795496) (lf 13221798021)) (node (lf 57727649128487) (lf 79172890787856) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 837769590141796398) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 8560054936911655288840) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731940491) (lf 918823944785068062) (lf 6936768498711723900970) (lf 9731940491)) (node (lf 33538124849165) (lf 819738703118647320) (lf 33538124849165) (lf 33538124849165)) (node (lf 15772262603) (lf 954863184077553718) (lf 15772262603) (lf 15772262603)) (node (lf 16040943823) (lf 6494019602851450667020) (lf 16040943823) (lf 16040943823))) (node (node (lf 936845489248256136) (lf 900822190994817082) (lf 9002947953457562779696) (lf 936845489248256136)) (node (lf 62126769446953) (lf 7379517371482252951582) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535388905489) (lf 954873080219074632) (lf 44535388905489) (lf 44535388905489)) (node (lf 3211529) (lf 9002812826777043746830) (lf 3211529) (lf 3211529))) (node (node (lf 1302683) (lf 7379382255796850196496) (lf 1302683) (lf 1302683)) (node (lf 101717040758936) (lf 837761896110571560) (lf 101717040758936) (lf 101717040758936)) (node (lf 6510288921) (lf 950367285326413872) (lf 6510288921) (lf 6510288921)) (node (lf 3506497) (lf 130852890460196) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7305658333200028598407) (lf 107212047908880) (lf 828759099465662500) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 954842292282884112) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 112155286831150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 8560136001704948105224) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603766799) (lf 107213658914856) (lf 1098979475557613610) (lf 25840603766799)) (node (lf 103915728511141) (lf 7527172385566955733016) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 900822187572265018) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488242360368) (lf 846777894411141132) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268876947) (lf 113260637044800) (lf 1044938479991849020) (lf 10268876947)) (node (lf 7718002739) (lf 918821190502973470) (lf 7718002739) (lf 7718002739)) (node (lf 114912656949392) (lf 113257751511118) (lf 114912656949392) (lf 114912656949392)) (node (lf 3473689) (lf 8781695092272004923406) (lf 3473689) (lf 3473689))) (node (node (lf 103364428988556) (lf 711647914015047696) (lf 103364428988556) (lf 103364428988556)) (node (lf 105016045559987) (lf 837764092583591980) (lf 105016045559987) (lf 105016045559987)) (node (lf 614427) (lf 1062965523690389572) (lf 614427) (lf 614427)) (node (lf 3440975) (lf 104465013653546) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 127555295051826) (lf 1138823)) (node (lf 1400995) (lf 79169132544016) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 837764095133827116) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 93467615510536) (lf 1925349) (lf 1925349))) (node (node (lf 92919001391241) (lf 878304192119652376) (lf 8781496945983028166692) (lf 92919001391241)) (node (lf 58827026571307) (lf 7379454317788934766616) (lf 58827026571307) (lf 58827026571307)) (node (lf 99135754527523827993837576) (lf 8053850158) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315742763) (lf 6936642381429482881036) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 109962102112302) (lf 7010564485504485965872) (lf 9346855575561)) (node (lf 34637770743847) (lf 6715371534432717832222) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465358) (lf 109958679560256) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880247) (lf 7674512145478718750734) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 927853686511222860) (lf 8781532987974186729532) (lf 12282159251)) (node (lf 1387141673934684180) (lf 954849988864278558) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1098995421161226388) (lf 950373880114577422) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3424553) (lf 6936741465019331723284) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 130854501072956) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 7379535378184181071888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356260913) (lf 918828888426643500) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852597349) (lf 7231862342004387381256) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 774708756708950046) (lf 8560081975002093977638) (lf 13624270987)) (node (lf 33538124898341) (lf 83567179055128) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 7527172402059630149686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726093) (lf 6493992581253686394892) (lf 15906726093) (lf 15906726093))) (node (node (lf 114908697059469) (lf 918841538581725238) (lf 8781496952580097933360) (lf 114908697059469)) (node (lf 26941189333009) (lf 774706005379743774) (lf 26941189333009) (lf 26941189333009)) (node (lf 1712209) (lf 8053981248) (lf 1712209) (lf 1712209)) (node (lf 2023663) (lf 7231862345302922264590) (lf 2023663) (lf 2023663))) (node (node (lf 119309428007061) (lf 10939662432) (lf 8707908152260916215888) (lf 119309428007061)) (node (lf 105015777091735) (lf 92363272077352) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728663) (lf 950356289404665892) (lf 1728663) (lf 1728663)) (node (lf 3408183) (lf 7674692292762348781588) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 828753601907441700) (lf 2617319431)) (node (lf 57727112224777) (lf 900799096754339856) (lf 57727112224777) (lf 57727112224777)) (node (lf 55530505183301) (lf 954863182198259758) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369543845) (lf 6936768480020026228744) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758472331) (lf 86867861331998) (lf 8707655929791062081578) (lf 13758472331)) (node (lf 90671650296583557193433100) (lf 7600896311467144855576) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772246155) (lf 100063612108854) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946257) (lf 7674611223571009454092) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 954865386523361338) (lf 9003074054247129382960) (lf 10134659219)) (node (lf 91882494649641645491191848) (lf 819742000042917918) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62128917192777) (lf 7822347340931912024140) (lf 62128917192777) (lf 62128917192777)) (node (lf 3244301) (lf 7010609502809062080526) (lf 3244301) (lf 3244301))) (node (node (lf 10671579283) (lf 684626315713904656) (lf 10671579283) (lf 10671579283)) (node (lf 12416516248) (lf 954855485616947240) (lf 12416516248) (lf 12416516248)) (node (lf 14564368585) (lf 950362887414054962) (lf 14564368585) (lf 14564368585)) (node (lf 3195205) (lf 97867675353126) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541666230281) (lf 927848735286345744) (lf 8560081973902582349860) (lf 22541666230281)) (node (lf 101716168319113) (lf 79172891050000) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302198343) (lf 7516717102) (lf 5302198343) (lf 5302198343)) (node (lf 66527500738633) (lf 8707718961494147710984) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 43433863667727) (lf 837764099630121004) (lf 8560136020396645777450) (lf 43433863667727)) (node (lf 103915460010125) (lf 900803495874592792) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 918836586081779770) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880243) (lf 1062950676525318156) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295441557) (lf 10939531328) (lf 936853188446388286) (lf 14295441557)) (node (lf 133603213598867) (lf 86868935311390) (lf 133603213598867) (lf 133603213598867)) (node (lf 1745107) (lf 116556286525524) (lf 1745107) (lf 1745107)) (node (lf 3408159) (lf 96766955749396) (lf 3408159) (lf 3408159))) (node (node (lf 10551960982613777399830) (lf 756683906530738192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 102816351084699) (lf 954857684640055340) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728667) (lf 76974940848136) (lf 1728667) (lf 1728667)) (node (lf 3244369) (lf 129753781469226) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 12752191550) (lf 1204363)) (node (lf 3020201989) (lf 79171280027664) (lf 3020201989) (lf 3020201989)) (node (lf 35738356211759) (lf 918828887084367916) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925351) (lf 103363220307976) (lf 1925351) (lf 1925351))) (node (node (lf 6198790635083801870468) (lf 900827138058944536) (lf 8781532974780047196196) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 774702701878804504) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147973) (lf 7527109351664846848054) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 93467883945996) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 116561319460910) (lf 846777896827060272) (lf 44531361898505)) (node (lf 34637770711055) (lf 756691605259616286) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 112156629106752) (lf 114912858300559) (lf 114912858300559)) (node (lf 13872496543863466164312) (lf 93468018163726) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6715326495144419672198) (lf 112163273048140) (lf 9002947960054632546364) (lf 6715326495144419672198)) (node (lf 1499191) (lf 86869472444446) (lf 1499191) (lf 1499191)) (node (lf 680007) (lf 950357387842568212) (lf 680007) (lf 680007)) (node (lf 3391789) (lf 828759098391920660) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 114362363281476) (lf 10000343173)) (node (lf 1035920284480454790) (lf 837748703044780048) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1441187619047702576) (lf 927836087681400876) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693637) (lf 6494001586253917896712) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 819744752982736926) (lf 936849888703545382) (lf 1155085)) (node (lf 59927477723179) (lf 83569326538776) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769480) (lf 900819989085880374) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676909) (lf 7231862344203410636812) (lf 15906676909) (lf 15906676909))) (node (node (lf 97316510998665) (lf 107214598307894) (lf 8781505959779352690736) (lf 97316510998665)) (node (lf 62125695688721) (lf 900806791724908574) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523155985) (lf 918844282663174216) (lf 44535523155985) (lf 44535523155985)) (node (lf 3162371) (lf 6936723447322287325198) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850667668) (lf 10939727984) (lf 9003083094431732973676) (lf 972878684850667668)) (node (lf 105015642841239) (lf 92366493302824) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004269683425430) (lf 950373881590972452) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3391803) (lf 96768029491236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 878296495001272336) (lf 828755800930730020) (lf 10134560903)) (node (lf 101716168335525) (lf 7822338300747308433424) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907840344261) (lf 900822184887795758) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 8781442887394336833544) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552868493) (lf 89620801781790) (lf 8707664936990316838954) (lf 112711552868493)) (node (lf 97318390292621) (lf 837753101628162072) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 954865381221597242) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856716849) (lf 828759097855049740) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 107214866743354) (lf 1062950679075455026) (lf 12013723795)) (node (lf 11879678120) (lf 7379535385880762466334) (lf 11879678120) (lf 11879678120)) (node (lf 101553901283135817486237712) (lf 954875278705459276) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3440913) (lf 8781496933888400261134) (lf 3440913) (lf 3440913))) (node (node (lf 12550627467) (lf 711647909048991760) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 900812290893873192) (lf 33539064487979) (lf 33539064487979)) (node (lf 761931) (lf 134154580066420) (lf 761931) (lf 761931)) (node (lf 3293511) (lf 127554489745446) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605864921497911300) (lf 89619862257680) (lf 828760198977306660) (lf 79791760605864921497911300)) (node (lf 128105521225897) (lf 6715326495137909162008) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503794375) (lf 109957605818414) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 8707908112678497615880) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87420906365063) (lf 107213926957100) (lf 8707718980185845383210) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 918817894384107544) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 927843785336537146) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121131123) (lf 7674692288364302270476) (lf 8121131123) (lf 8121131123))) (node (node (lf 1237015) (lf 10939727936) (lf 1098982775032021054) (lf 1237015)) (node (lf 1089973376418857106) (lf 7822320294045380313118) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 950349690724188172) (lf 1744981) (lf 1744981)) (node (lf 3522847) (lf 114359142055956) (lf 3522847) (lf 3522847))) (node (node (lf 105014032031887) (lf 774698303832293392) (lf 105014032031887) (lf 105014032031887)) (node (lf 846779546229620890) (lf 6863008545114027376684) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321741) (lf 6936606350433440595976) (lf 6510321741) (lf 6510321741)) (node (lf 3490133) (lf 103365904662576) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 129754184122416) (lf 90119)) (node (lf 855771350710796430) (lf 7600833256674315042832) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094124077) (lf 7822239236948668891180) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600517712) (lf 6936615357632695353352) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325703) (lf 878288798956634136) (lf 936849888569327652) (lf 92919001325703)) (node (lf 8560081976655523119240) (lf 7600770210677578252312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 112157702848558) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 6936615359831718608908) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 711647915559436422) (lf 107213927219244) (lf 8707800044979138199594) (lf 711647915559436422)) (node (lf 26941189349391) (lf 954846691403137048) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062963875027697804) (lf 102262098362426) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 134706416615636) (lf 9002893890470824935436) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 2080563207) (lf 954873085252239432) (lf 1071984267011932264) (lf 2080563207)) (node (lf 3422855189) (lf 7822338308443889827870) (lf 3422855189) (lf 3422855189)) (node (lf 102762974708232082422267924) (lf 950367282910494732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3309861) (lf 6493992585651732906004) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 15973417070) (lf 7158066364012550996100)) (node (lf 1026915284316102818) (lf 7379517363785671557136) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 34638576082975) (lf 94566053576748) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925315) (lf 130851011411976) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 83569326710808) (lf 8781695104366632828964) (lf 2885804043)) (node (lf 8633913990596238000266) (lf 7527046284777389129752) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455598217) (lf 900819985864589366) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 107761535320076) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 10939727918) (lf 1071957878195994672) (lf 44533509398537)) (node (lf 91277957943850287122169870) (lf 6862963501421172195358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532717199) (lf 113257214492736) (lf 131405532717199) (lf 131405532717199)) (node (lf 1693419988130267224) (lf 104463134605326) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10330573011789929414664) (lf 113262784872526) (lf 8781695118660283990078) (lf 10330573011789929414664)) (node (lf 11437512780695877238806) (lf 7527046293573482151976) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038938879508502) (lf 14161412144) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3178801) (lf 7674647256766074994708) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 134154378182736) (lf 13221601413)) (node (lf 22542605918217) (lf 954842291477413904) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 94565516967980) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 6936741458422261956616) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797105876965343236) (lf 107212987432990) (lf 8781587019075087368230) (lf 9887797105876965343236)) (node (lf 33538393350157) (lf 7527091320773662916632) (lf 33538393350157) (lf 33538393350157)) (node (lf 5167996939) (lf 927841585239539766) (lf 5167996939) (lf 5167996939)) (node (lf 62129856700463) (lf 828753600296828940) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 936828446616682632) (lf 102258876825635) (lf 8560226095687728234544) (lf 936828446616682632)) (node (lf 62126769446957) (lf 86869472034846) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434513) (lf 927851482454802504) (lf 62127843434513) (lf 62127843434513)) (node (lf 3514795) (lf 8707655914397899292686) (lf 3514795) (lf 3514795))) (node (node (lf 2080595987) (lf 6715299469142098378768) (lf 2080595987) (lf 2080595987)) (node (lf 9076653869361651826838) (lf 837761893963087912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 116010826203184) (lf 5973385241) (lf 5973385241)) (node (lf 3408193) (lf 114360215797796) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 837759150552727568) (lf 8707628904894762926116) (lf 13355835527)) (node (lf 128104984289447) (lf 927820694518611984) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747289221) (lf 102262098051118) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 1062950676256882696) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046280383705464964) (lf 92369916002344) (lf 936849888971980842) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 83569326686232) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947140) (lf 7600959380553625829434) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510992464) (lf 9002803818478277361676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5704425491) (lf 109962102112320) (lf 855787295641944124) (lf 5704425491)) (node (lf 3959873587) (lf 837756399626174494) (lf 3959873587) (lf 3959873587)) (node (lf 114912791199944) (lf 954876377143345230) (lf 114912791199944) (lf 114912791199944)) (node (lf 3375385) (lf 9002893891570336563214) (lf 3375385) (lf 3375385))) (node (node (lf 10335977612) (lf 7822131135164449013776) (lf 10335977612) (lf 10335977612)) (node (lf 94905178124558541550665770) (lf 92366493712424) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 680011) (lf 1098994320172548156) (lf 680011) (lf 680011)) (node (lf 3457357) (lf 97867943788586) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 103366038880306) (lf 1204357)) (node (lf 417827) (lf 774698308798349328) (lf 417827) (lf 417827)) (node (lf 12685107373) (lf 837764092986343468) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457315920) (lf 6493920521460625080328) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92918464454789) (lf 819744752580083736) (lf 7674692301558441803812) (lf 92918464454789)) (node (lf 1400875) (lf 6346436649659320827928) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 116555749425198) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 6051198665889813790732) (lf 1925227) (lf 1925227))) (node (node (lf 927828394321764486) (lf 102265520603182) (lf 9003074050948594499626) (lf 927828394321764486)) (node (lf 61026184060967) (lf 83570937692184) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556295) (lf 927851479636181056) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147447) (lf 9003074034455920082956) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893319) (lf 109964249923656) (lf 9002866895261339729980) (lf 10268893319)) (node (lf 7852236837) (lf 927828391100006430) (lf 7852236837) (lf 7852236837)) (node (lf 1098997070630109380) (lf 14161133582) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3227943) (lf 8707601874500905631764) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 114361826410556) (lf 4630585349)) (node (lf 1368103) (lf 819734304535265296) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 900814489917128748) (lf 12819325087) (lf 12819325087)) (node (lf 1597603) (lf 6493992579054663139336) (lf 1597603) (lf 1597603))) (node (node (lf 13624254603) (lf 89620399194136) (lf 828755801064947750) (lf 13624254603)) (node (lf 33538393350187) (lf 774702706844860440) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311039013001) (lf 100062001102902) (lf 119311039013001) (lf 119311039013001)) (node (lf 13429734148749317144620) (lf 134149814779916) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10035389090457605734408) (lf 100066497396790) (lf 7674692308155511570480) (lf 10035389090457605734408)) (node (lf 26941189365777) (lf 7822194193255813709854) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071971074416656526) (lf 116556286296128) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1941693) (lf 6125057700878335901710) (lf 1941693) (lf 1941693))) (node (node (lf 101715094462601) (lf 116561319690324) (lf 8707908145663846449220) (lf 101715094462601)) (node (lf 101717107957911) (lf 774711502937882664) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777815) (lf 14161674320) (lf 1777815) (lf 1777815)) (node (lf 3506485) (lf 1062950677062189076) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 130857722298476) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 7527172381168909221904) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 100059853537326) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 8707628889501600137224) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743115) (lf 927848736225869854) (lf 7010555475006696325162) (lf 95117487743115)) (node (lf 59927477723173) (lf 837753097870065688) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980235) (lf 954863184614424630) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 6567806579146423091212) (lf 16040911055) (lf 16040911055))) (node (node (lf 936845489248239752) (lf 900827140340645946) (lf 8707908134668730171440) (lf 936845489248239752)) (node (lf 62125695639569) (lf 7527091324072197799966) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192781) (lf 109958679756872) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293449) (lf 846777894545358862) (lf 3293449) (lf 3293449))) (node (node (lf 1269907) (lf 7526956208386795044880) (lf 1269907) (lf 1269907)) (node (lf 12416630952) (lf 837761897184313384) (lf 12416630952) (lf 12416630952)) (node (lf 8120901705) (lf 1062965522348212272) (lf 8120901705) (lf 8120901705)) (node (lf 3522881) (lf 134151425392676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 900809545336029200) (lf 6936768495413189017636) (lf 1122313)) (node (lf 101716705222821) (lf 954842293356625936) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670170696942895236) (lf 113254932676654) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 8707709954294892953608) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 107213926809644) (lf 7010609518202224869418) (lf 43432789811215)) (node (lf 97318390243469) (lf 7600959361861928157208) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 900822188109135930) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312604388730732592) (lf 855785093665898508) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117108257235091) (lf 113262784528448) (lf 1062952878501363772) (lf 117108257235091)) (node (lf 63225610002451) (lf 927828389891932190) (lf 63225610002451) (lf 63225610002451)) (node (lf 696403) (lf 113257751642190) (lf 696403) (lf 696403)) (node (lf 3490073) (lf 90169885884436) (lf 3490073) (lf 3490073))) (node (node (lf 12617678988) (lf 6346436645261274316816) (lf 12617678988) (lf 12617678988)) (node (lf 103916399648939) (lf 94562295332908) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007643) (lf 1062965524495695952) (lf 1007643) (lf 1007643)) (node (lf 3457359) (lf 107763548586026) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 129754318340146) (lf 1204359)) (node (lf 1466531) (lf 900799095143514128) (lf 1466531) (lf 1466531)) (node (lf 35738356244535) (lf 837764096207568940) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990885) (lf 96766150443016) (lf 1990885) (lf 1990885))) (node (node (lf 110511187435657) (lf 89620398735384) (lf 7674728330355460833316) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 7527028270378879615000) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485877768) (lf 8053981230) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960491) (lf 8707529812508821061644) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854093) (lf 109964249595950) (lf 8707664940288851722288) (lf 26939175854093)) (node (lf 25841409253391) (lf 6862945487022662680606) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 109959216431168) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023655) (lf 9002677718788222386190) (lf 2023655) (lf 2023655))) (node (node (lf 10671546503) (lf 954875282128011340) (lf 8560226102284798001212) (lf 10671546503)) (node (lf 1387172460931465252) (lf 954849989938020382) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 729159) (lf 1098994317085540366) (lf 729159) (lf 729159)) (node (lf 3162411) (lf 8707628896098669903892) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 134153036005436) (lf 4630683653)) (node (lf 100616656707719) (lf 7527109330774125920272) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702576) (lf 918828889500385324) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 8560027915313891016712) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 878296495940796446) (lf 6936777503711955402790) (lf 11476885643)) (node (lf 24741897609229) (lf 900803493190025240) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 7822320307239519846454) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726061) (lf 6567779557548658819084) (lf 15906726061) (lf 15906726061))) (node (node (lf 97316511015049) (lf 954863187500105782) (lf 9002857881465015205936) (lf 97316511015049)) (node (lf 62125695688745) (lf 819741997224280094) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535523156041) (lf 7600977402648716738632) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023615) (lf 7674584203072756809742) (lf 2023615) (lf 2023615))) (node (node (lf 119309428007049) (lf 13087146080) (lf 8781695128555888640080) (lf 119309428007049)) (node (lf 101717107859607) (lf 900812289283047464) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023623) (lf 950357388916310052) (lf 2023623) (lf 2023623)) (node (lf 3424567) (lf 8781713109969049321492) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 734170311808974864) (lf 8560036937906308562980) (lf 4764803079)) (node (lf 57727649128457) (lf 900799097828081680) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681079912863791333380) (lf 100062001020974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 7231916385199915925512) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731940485) (lf 89620801650718) (lf 9002803834970951778346) (lf 9731940485)) (node (lf 90673421238059478307651620) (lf 7822257240352062128152) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8634004080183119200394) (lf 900822184887844922) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946225) (lf 8707628891700623392780) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094675) (lf 102261024309283) (lf 846777896961278002) (lf 10403094675)) (node (lf 91882494649641645356941328) (lf 819742001116659742) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 53331750363153) (lf 927853679867445324) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293453) (lf 7231970431693979353102) (lf 3293453) (lf 3293453))) (node (node (lf 10671579275) (lf 684626316250775568) (lf 10671579275) (lf 10671579275)) (node (lf 1531963) (lf 92365419708456) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 950373882530496562) (lf 14564368537) (lf 14564368537)) (node (lf 3227973) (lf 12349390886) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40133852274697) (lf 954852740864573456) (lf 8707655926492527198244) (lf 40133852274697)) (node (lf 128105521160357) (lf 79172891181072) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302181895) (lf 8053588014) (lf 5302181895) (lf 5302181895)) (node (lf 66528037642313) (lf 8781505937789120135176) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81604190059559036492267526) (lf 94562295316515) (lf 8707709972986590625834) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 900803496411463704) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 918836586618650682) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108019665060905138) (lf 1098979473544347660) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 117108257235077) (lf 13087014976) (lf 1044939579503476798) (lf 117108257235077)) (node (lf 837769598262853778) (lf 86869472182302) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728707) (lf 8053981280) (lf 1728707) (lf 1728707)) (node (lf 3440927) (lf 97866467393556) (lf 3440927) (lf 3440927))) (node (node (lf 10551960982613777399822) (lf 7527028265980833103888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 855787295844221098) (lf 94564442816556) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1663131) (lf 6051162634893771505672) (lf 1663131) (lf 1663131)) (node (lf 3375445) (lf 134151828045866) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 13154844740) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 79172353769488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356211743) (lf 927836086473326636) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990887) (lf 104462731952136) (lf 1990887) (lf 1990887))) (node (node (lf 7379454313395251101828) (lf 918823944382414872) (lf 8560226089090658467876) (lf 7379454313395251101828)) (node (lf 129204227498123) (lf 6715389545532692463640) (lf 129204227498123) (lf 129204227498123)) (node (lf 110514274869385) (lf 7822257256844736544822) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 96766418878476) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398543) (lf 10939531310) (lf 855785096081817648) (lf 44533509398543)) (node (lf 61026049777679) (lf 756691606333358110) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 112157702848576) (lf 131405666967751) (lf 131405666967751)) (node (lf 1693419988264583272) (lf 96766553096206) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1253401) (lf 112163273179212) (lf 8707908141265799938108) (lf 1253401)) (node (lf 34638307680295) (lf 86869472575518) (lf 34638307680295) (lf 34638307680295)) (node (lf 778311) (lf 950362885400789012) (lf 778311) (lf 778311)) (node (lf 3359023) (lf 6936768486617095995412) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 129755526299716) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 837748703581650960) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 175926223028272) (lf 927836088755142700) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 828753600028393480) (lf 7315693605) (lf 7315693605))) (node (node (lf 42332338626571) (lf 878301993499017246) (lf 1044936279760633894) (lf 42332338626571)) (node (lf 59926403964941) (lf 83570400280600) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443753096) (lf 7822338321638029361206) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906480301) (lf 8560027917512914272268) (lf 15906480301) (lf 15906480301))) (node (node (lf 114908697043081) (lf 100066497790006) (lf 7674728336952530599984) (lf 114908697043081)) (node (lf 35737416605737) (lf 918821190502826014) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412361) (lf 918844283200045128) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195139) (lf 828755799454334990) (lf 3195139) (lf 3195139))) (node (node (lf 7969822186296669536392) (lf 13087211632) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7010591510958326464662) (lf 6863008542915004121128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1062965521542905892) (lf 1777753) (lf 1777753)) (node (lf 3440955) (lf 97867541135396) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 89619861717008) (lf 6936741473815424745508) (lf 11208302727)) (node (lf 92919941079177) (lf 918813495263854608) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713432342661) (lf 918836583665713198) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 9002803816279254106120) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988677) (lf 107212987826206) (lf 9002812842170206535722) (lf 11610988677)) (node (lf 130304007577771) (lf 900803493190172696) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 102261024358458) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695761) (lf 6936768482219049484300) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013756563) (lf 102265521045562) (lf 1098979476094484530) (lf 12013756563)) (node (lf 11879678096) (lf 7527109338470707314718) (lf 11879678096) (lf 11879678096)) (node (lf 114912858317001) (lf 954875279242330188) (lf 114912858317001) (lf 114912858317001)) (node (lf 3457297) (lf 9002857862773317533710) (lf 3457297) (lf 3457297))) (node (node (lf 10403094669) (lf 6862900443329807499280) (lf 10403094669) (lf 10403094669)) (node (lf 33539064487963) (lf 918826689403387944) (lf 33539064487963) (lf 33539064487963)) (node (lf 1007709) (lf 950363987596787772) (lf 1007709) (lf 1007709)) (node (lf 3408201) (lf 129753513033766) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79791760605869319544422404) (lf 107212048302096) (lf 7674647265562168016932) (lf 79791760605869319544422404)) (node (lf 128104984289417) (lf 6862900447727854010392) (lf 128104984289417) (lf 128104984289417)) (node (lf 13490512007) (lf 109958679560238) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 78074720927756) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113809185431687) (lf 918828892922937388) (lf 7674728333653995716650) (lf 113809185431687)) (node (lf 8707709976289488486540) (lf 918817894920978456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 927843785873408058) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121131109) (lf 8560136003903971360780) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910035) (lf 13087211584) (lf 936856486981271620) (lf 1677910035)) (node (lf 8929061901273685835922) (lf 900806793335734302) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 950356287794053132) (lf 64327135043605) (lf 64327135043605)) (node (lf 3178789) (lf 127553281785876) (lf 3178789) (lf 3178789))) (node (node (lf 87421510402190) (lf 6715389541134645952528) (lf 87421510402190) (lf 87421510402190)) (node (lf 855786745484361882) (lf 819749694476828716) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820749) (lf 7231754255613330292744) (lf 6241820749) (lf 6241820749)) (node (lf 3539285) (lf 104465416306736) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 130853695766576) (lf 77978150488493595035746308)) (node (lf 303139) (lf 7822194185559232315408) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 819749696624312364) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 7674485120582419595272) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 774708756306296856) (lf 1044936279626416164) (lf 110511187370119)) (node (lf 8560118005452542083208) (lf 711652310450946072) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874309) (lf 112158239719470) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542568) (lf 7674485122781442850828) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7600770206283894702214) (lf 94568939716652) (lf 8781587021274110623786) (lf 7600770206283894702214)) (node (lf 61026184060971) (lf 954846691940007960) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062962225558880396) (lf 102262635233338) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 8707800028486463782924) (lf 2023543) (lf 2023543))) (node (node (lf 3691241495) (lf 109962102308936) (lf 1071986466035187820) (lf 3691241495)) (node (lf 7852154917) (lf 918821191845249054) (lf 7852154917) (lf 7852154917)) (node (lf 134704738771141) (lf 950373879980359692) (lf 134704738771141) (lf 134704738771141)) (node (lf 3326245) (lf 828752501322055700) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3244397) (lf 16376070260) (lf 872488965)) (node (lf 8412490009117514285188) (lf 7527091316375616405520) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638307647519) (lf 7527172396562072010796) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925283) (lf 134149546344456) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 107212585041944) (lf 9003056033251550101540) (lf 9597722763)) (node (lf 1053944578863022218) (lf 7822194189957278826520) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668906181) (lf 918834384642506806) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722712141) (lf 114358605185036) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10035389073414974177288) (lf 13087211566) (lf 1098979475960266800) (lf 10035389073414974177288)) (node (lf 91277957943850287122137102) (lf 774706001621647390) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 113257751363648) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255266875) (lf 114358739402766) (lf 8255266875) (lf 8255266875))) (node (node (lf 1261056275853262856) (lf 116559172075604) (lf 8781713133058793504830) (lf 1261056275853262856)) (node (lf 11437512784544503480342) (lf 7822194198753371848744) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777875) (lf 1728696) (lf 1777875) (lf 1777875)) (node (lf 3211569) (lf 846777894948012052) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 129757942218856) (lf 11074183301)) (node (lf 57727112241189) (lf 79171280175120) (lf 57727112241189) (lf 57727112241189)) (node (lf 614467) (lf 94566053838892) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 7231889363602151653384) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121270128132100) (lf 900809546275553310) (lf 6567833617236861780010) (lf 9887797121270128132100)) (node (lf 59927477755949) (lf 819738701508034584) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302214667) (lf 927841586313281590) (lf 5302214667) (lf 5302214667)) (node (lf 13503521126143666995246) (lf 6936723446222775697420) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7674638247921714299016) (lf 102265520652346) (lf 8707800048277673082928) (lf 7674638247921714299016)) (node (lf 62125695672337) (lf 6863008537417445982238) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750395977) (lf 954873078608461896) (lf 53331750395977) (lf 53331750395977)) (node (lf 3547567) (lf 6936777490517815869454) (lf 3547567) (lf 3547567))) (node (node (lf 2080595979) (lf 6862873421732043227152) (lf 2080595979) (lf 2080595979)) (node (lf 9076653868811560468630) (lf 7527109343968265453608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 950362887279837232) (lf 6510288969) (lf 6510288969)) (node (lf 3440961) (lf 127554355527716) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 878304191582781456) (lf 9002776810074652622884) (lf 11208417415)) (node (lf 101716168335497) (lf 927820695592353808) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670172896167502018) (lf 102262634922030) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 7231970428395444469768) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 107213658521640) (lf 1044936280029069354) (lf 1171471)) (node (lf 130304812884139) (lf 83570400428056) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344237589254090412032012) (lf 7822320309438543102010) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577312605488510992432) (lf 828760197366693900) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677893637) (lf 109964249595968) (lf 882808893406216252) (lf 1677893637)) (node (lf 3691405331) (lf 837756400163045406) (lf 3691405331) (lf 3691405331)) (node (lf 114912791199888) (lf 954876378217087054) (lf 114912791199888) (lf 114912791199888)) (node (lf 3408153) (lf 8560226076996030562318) (lf 3408153) (lf 3408153))) (node (node (lf 12617728148) (lf 711647912404434960) (lf 12617728148) (lf 12617728148)) (node (lf 94905178124558541550665754) (lf 92367030583336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007699) (lf 950373883335802942) (lf 1007699) (lf 1007699)) (node (lf 3359055) (lf 12349423658) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 104465550524466) (lf 1335429)) (node (lf 1351843) (lf 819734300642885648) (lf 1351843) (lf 1351843)) (node (lf 1548475) (lf 7379535393577343860780) (lf 1548475) (lf 1548475)) (node (lf 106994141370981130044981282) (lf 90169080578056) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499205) (lf 878301993096364056) (lf 8560136017098110894116) (lf 110510650499205)) (node (lf 32438747504683) (lf 6715371531134182948888) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485877828) (lf 116556286296110) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976939) (lf 6493920523659648335884) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394254614662) (lf 107214866432046) (lf 828760199782613040) (lf 927828394254614662)) (node (lf 34637904994319) (lf 6346436652957855711262) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465414) (lf 954873077803057216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986896951) (lf 9003083041655174840332) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282175639) (lf 109962102505544) (lf 7674728343549600366652) (lf 12282175639)) (node (lf 7852236821) (lf 927828392173748254) (lf 7852236821) (lf 7852236821)) (node (lf 972894631594852500) (lf 950362884998135822) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3309863) (lf 6494019607249497178132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 127555966140476) (lf 2483134469)) (node (lf 30239724216359) (lf 819734305072136208) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 7600977387255553949740) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 828752500516749320) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403045515) (lf 107212585238552) (lf 6567833615037838524454) (lf 10403045515)) (node (lf 26941055131661) (lf 819738698689396760) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035209) (lf 100063074844726) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016382146554406048989228) (lf 6125057699778824273932) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 79724190736521) (lf 900819991971561526) (lf 8560136023695180660784) (lf 79724190736521)) (node (lf 62125695688749) (lf 774706003769131038) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071971074416623758) (lf 7516979264) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16443613373) (lf 6493992582353198022670) (lf 16443613373) (lf 16443613373))) (node (node (lf 101715094446217) (lf 116559172272212) (lf 8781713136357328388164) (lf 101715094446217)) (node (lf 135802102669491) (lf 819747494782418984) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728711) (lf 15839420524) (lf 1728711) (lf 1728711)) (node (lf 3522869) (lf 1098979474081218580) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1105927) (lf 3219847) (lf 134156257230956) (lf 1105927)) (node (lf 26940786647049) (lf 7600959357463881646096) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 900819985864507438) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 6567833598545164107784) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787531) (lf 954852741804097566) (lf 7674638261661448142890) (lf 112709673787531)) (node (lf 59926403915789) (lf 7379535382582227583000) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 100063075106870) (lf 15772278987) (lf 15772278987)) (node (lf 131407344877774) (lf 828755799320117260) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1204243) (lf 918841538850160698) (lf 8781695110963702595632) (lf 1204243)) (node (lf 62126769446929) (lf 7600878300367170224158) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750395921) (lf 109959216627784) (lf 53331750395921) (lf 53331750395921)) (node (lf 3326217) (lf 855785093800116238) (lf 3326217) (lf 3326217))) (node (node (lf 1269899) (lf 7822104113566684741648) (lf 1269899) (lf 1269899)) (node (lf 12416630936) (lf 900812289283194920) (lf 12416630936) (lf 12416630936)) (node (lf 5973286937) (lf 1098994319367241776) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 93469628776486) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271623) (lf 900827137522073616) (lf 7231916400593078714404) (lf 13745036271623)) (node (lf 97318121808009) (lf 954842293893496848) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172895966150788) (lf 116553870213166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 8781496930589865377800) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 43433863553039) (lf 819749701120606252) (lf 7231970447087142141994) (lf 43433863553039)) (node (lf 130304007577765) (lf 7822320290746845429784) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 7822338323837052616762) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577896691) (lf 882806691430170636) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 116559171977280) (lf 1071960077756121148) (lf 14295408787)) (node (lf 102816619585683) (lf 954849988058808350) (lf 102816619585683) (lf 102816619585683)) (node (lf 942163) (lf 116555749523540) (lf 942163) (lf 942163)) (node (lf 3522841) (lf 91269397528596) (lf 3522841) (lf 3522841))) (node (node (lf 1302559) (lf 756683905322778640) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 900814488306303020) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608356753915930) (lf 1099008065611399276) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490127) (lf 114360618450986) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 134152364916786) (lf 1335431)) (node (lf 1351717) (lf 918813493921431568) (lf 1351717) (lf 1351717)) (node (lf 35738356244527) (lf 837764096744439852) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876163) (lf 97865662087176) (lf 1876163) (lf 1876163))) (node (node (lf 110512261177481) (lf 107212584779800) (lf 8560172045895129923620) (lf 110512261177481)) (node (lf 90068884532266470469812234) (lf 756688306724732952) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485861384) (lf 837769590544482358) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960235) (lf 90169349013516) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898509) (lf 112163272884270) (lf 8781451916583824146480) (lf 44531361898509)) (node (lf 61026049810471) (lf 756691603112132638) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644899552838074382) (lf 927853678659469376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023607) (lf 90169483231246) (lf 2023607) (lf 2023607))) (node (node (lf 12282224791) (lf 954875284275494988) (lf 8707800054874742849596) (lf 12282224791)) (node (lf 1387172460931465236) (lf 954849990474891294) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 974937) (lf 950349691261059092) (lf 974937) (lf 974937)) (node (lf 3309867) (lf 9002776801278559600660) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 114361960628286) (lf 4630814725)) (node (lf 819747502366670982) (lf 7822257235954015617040) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1441187619047702576) (lf 918828890037256236) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258149) (lf 8707601867903835865096) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 89620801241118) (lf 846777896155971622) (lf 13624500363)) (node (lf 59926403964965) (lf 918817891967942680) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 900819987475267638) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307900154029) (lf 828752500785184780) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059465) (lf 954870335600754742) (lf 8560145030894435418160) (lf 114908697059465)) (node (lf 35737416622097) (lf 837756396002197534) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412365) (lf 7822338331533634011208) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958079) (lf 8560027918612425900046) (lf 1958079) (lf 1958079))) (node (node (lf 828746454143238280) (lf 10939727968) (lf 8781713142954398154832) (lf 828746454143238280)) (node (lf 135802102669479) (lf 918826688060964904) (lf 135802102669479) (lf 135802102669479)) (node (lf 1630359) (lf 116010826104868) (lf 1630359) (lf 1630359)) (node (lf 3506487) (lf 91270471270436) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617368583) (lf 878285499884830736) (lf 6494019616045590200356) (lf 2617368583)) (node (lf 10920940892388331929636) (lf 900799098364952592) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 97926681115941660810297348) (lf 100063074762798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 7674638242969750470664) (lf 7047274535) (lf 7047274535))) (node (node (lf 11611021453) (lf 86867861594142) (lf 828760199379959850) (lf 11611021453)) (node (lf 90673421238059478307602444) (lf 837753100017549336) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 918836583665762362) (lf 1679437) (lf 1679437)) (node (lf 62129856913489) (lf 9002776796880513089548) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 102265520914490) (lf 855785096216035378) (lf 12013707411)) (node (lf 97318390276241) (lf 819742001653530654) (lf 97318390276241) (lf 97318390276241)) (node (lf 62127843385361) (lf 927853680941187148) (lf 62127843385361) (lf 62127843385361)) (node (lf 3293455) (lf 7674692289463813898254) (lf 3293455) (lf 3293455))) (node (node (lf 12550660251) (lf 6198817656675055681552) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399027) (lf 92366493450280) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 1062965522482430002) (lf 14564270233) (lf 14564270233)) (node (lf 3293509) (lf 103365233573926) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134926016521) (lf 89619862126608) (lf 8781442902787499622436) (lf 40134926016521)) (node (lf 128104447385737) (lf 6346391613663047041048) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217785703672605851654) (lf 918844280247222318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 8707745983091911983112) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 87420906365067) (lf 94568939257900) (lf 8781496949281563050026) (lf 87420906365067)) (node (lf 6936768500368374268044) (lf 7822338305145354944536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 7822347331036307374138) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 7010609501709550452748) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 10939662400) (lf 1062953978012991550) (lf 14295408773)) (node (lf 1089973376620322978) (lf 7527172388865490616350) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990867) (lf 950362884595482632) (lf 1990867) (lf 1990867)) (node (lf 3473695) (lf 12349243412) (lf 3473695) (lf 3473695))) (node (node (lf 10551960982613777367054) (lf 756683908678221840) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 855787295844221082) (lf 94565516558380) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14094516378) (lf 6493884492663606050824) (lf 14094516378) (lf 14094516378)) (node (lf 3391829) (lf 97868346441776) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597579) (lf 3211625) (lf 13960151120) (lf 1597579)) (node (lf 95119098552453) (lf 79172890640400) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356146207) (lf 954857684640202796) (lf 35738356146207) (lf 35738356146207)) (node (lf 1892547) (lf 114358336749576) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 927848735823216664) (lf 8707800041680603316260) (lf 1138699)) (node (lf 837764100167843978) (lf 6862963498122637312024) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455614601) (lf 837769592691966006) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 12349177868) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 13087014958) (lf 936849889374634032) (lf 26939175837705)) (node (lf 61027123585039) (lf 756691606870229022) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967695) (lf 112158239719488) (lf 131405666967695) (lf 131405666967695)) (node (lf 1693419988264583256) (lf 97866064740366) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1261021641035644936) (lf 112161125761100) (lf 8781713131959281877052) (lf 1261021641035644936)) (node (lf 11437260579116744491030) (lf 774711497971826728) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 974919) (lf 1062965520469164052) (lf 974919) (lf 974919)) (node (lf 3457327) (lf 8707655917696434176020) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 127557308317776) (lf 13221568645)) (node (lf 1035927981061849222) (lf 900799095143661584) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 175926223011888) (lf 954857685445673004) (lf 175926223011888) (lf 175926223011888)) (node (lf 6778560549) (lf 6936723444023752441864) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626565) (lf 837759151492251678) (lf 1062950678270148646) (lf 42332338626565)) (node (lf 33538393350181) (lf 83570937151512) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 918834385984782390) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 8707601870102859120652) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114910844559501) (lf 107214598438966) (lf 8560172052492199690288) (lf 114910844559501)) (node (lf 26941055115281) (lf 954849988058660894) (lf 26941055115281) (lf 26941055115281)) (node (lf 62127843434569) (lf 7822347338732888768584) (lf 62127843434569) (lf 62127843434569)) (node (lf 3252619) (lf 6936741461720796839950) (lf 3252619) (lf 3252619))) (node (node (lf 972878684850667656) (lf 5829855753602429288464) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925158) (lf 819747495453573160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 1098994318561935396) (lf 6510288981) (lf 6510288981)) (node (lf 3277117) (lf 12349374500) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355786375) (lf 107212047761424) (lf 7231889378995314442276) (lf 13355786375)) (node (lf 128104447402149) (lf 918813496337596432) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377215173) (lf 927843783054671918) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 882806691161735176) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758472325) (lf 89620801847326) (lf 846777896424407082) (lf 13758472325)) (node (lf 103915460059301) (lf 918817891968090136) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 102262098100282) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722695729) (lf 7674638245168773726220) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7748434236364146507923) (lf 107214866874426) (lf 7010609522600271380530) (lf 7748434236364146507923)) (node (lf 11879645328) (lf 7600896314765679738910) (lf 11879645328) (lf 11879645328)) (node (lf 114912858316945) (lf 112157703012428) (lf 114912858316945) (lf 114912858316945)) (node (lf 3490065) (lf 7674701296663068655630) (lf 3490065) (lf 3490065))) (node (node (lf 12684845205) (lf 711647910256951312) (lf 12684845205) (lf 12684845205)) (node (lf 67624059232307) (lf 918826690477129768) (lf 67624059232307) (lf 67624059232307)) (node (lf 761883) (lf 950367286131720252) (lf 761883) (lf 761883)) (node (lf 3424585) (lf 130853024677926) (lf 3424585) (lf 3424585)))) (node (node (node (lf 84122371432583) (lf 89619862323216) (lf 8707664933691781955620) (lf 84122371432583)) (node (lf 128105521160329) (lf 711652308303462424) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893165191) (lf 109959216431150) (lf 13893165191) (lf 13893165191)) (node (lf 108807751456828358694338600) (lf 6051171644292049518604) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113810124972175) (lf 954857689941966892) (lf 8560172049193664806954) (lf 113810124972175)) (node (lf 8707709974640019669132) (lf 927825092565123096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 954865382027067450) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121131093) (lf 8707709956493916209164) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080579607) (lf 918844288233209928) (lf 1062957276547874884) (lf 2080579607)) (node (lf 4094058533) (lf 900806794409476126) (lf 4094058533) (lf 4094058533)) (node (lf 102762974726248130400632900) (lf 950357387305697292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3195173) (lf 129752305074196) (lf 3195173) (lf 3195173))) (node (node (lf 104464276209814) (lf 6862963493724590800912) (lf 104464276209814) (lf 104464276209814)) (node (lf 1548349) (lf 7379517379178834346028) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 78074452492296) (lf 794719) (lf 794719)) (node (lf 3359063) (lf 107763951239216) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 134152230699056) (lf 1106053)) (node (lf 319523) (lf 774698307187736592) (lf 319523) (lf 319523)) (node (lf 1423172670715281452) (lf 819749697698054188) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1585320401457348696) (lf 8781289765007005958152) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261111943) (lf 878296495538143256) (lf 1062950678135930916) (lf 110512261111943)) (node (lf 8560118009301034123400) (lf 711652311524687896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535120437257) (lf 113256140750894) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541313192) (lf 8781289767206029213708) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 927820697673220230) (lf 107213927415852) (lf 8707908131370195288106) (lf 927820697673220230)) (node (lf 34637904994343) (lf 83570400690200) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062963875027648652) (lf 102262635364410) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147507) (lf 9002947933666353479692) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893331) (lf 109964249792584) (lf 1099008063799459948) (lf 10268893331)) (node (lf 7852154901) (lf 918821192918990878) (lf 7852154901) (lf 7852154901)) (node (lf 134704738771093) (lf 1062965519932293132) (lf 134704738771093) (lf 134704738771093)) (node (lf 3162407) (lf 6936714443421567451156) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3309933) (lf 104466221613116) (lf 1409359877)) (node (lf 1026913085091496068) (lf 7822239221555506102288) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 105015911309471) (lf 7600959372857044434988) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990851) (lf 6125057697579801018376) (lf 1990851) (lf 1990851))) (node (node (lf 10403029131) (lf 89620399128600) (lf 8781713118765142343716) (lf 10403029131)) (node (lf 1417261) (lf 774702705234247704) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 927841584031465526) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722662989) (lf 127552744914956) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10035389090457605750796) (lf 837769597188259894) (lf 7010609521500759752752) (lf 10035389090457605750796)) (node (lf 1450033) (lf 7379472335485979164702) (lf 1450033) (lf 1450033)) (node (lf 1071971074416656582) (lf 116554675683392) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007277) (lf 130851414065166) (lf 2007277) (lf 2007277))) (node (node (lf 1261056275853246472) (lf 116561319559252) (lf 8560226106682844512324) (lf 1261056275853246472)) (node (lf 105015777091763) (lf 774711501327269928) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777863) (lf 14161510460) (lf 1777863) (lf 1777863)) (node (lf 3375413) (lf 855785094202769428) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 130857453863016) (lf 13221666949)) (node (lf 26940786663433) (lf 79172353916944) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 94566053969964) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 7674611221371986198536) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121270329483268) (lf 900827138461597726) (lf 828759099868315690) (lf 9887797121270329483268)) (node (lf 59926672416781) (lf 819738702581776408) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893214411) (lf 954863183003811894) (lf 13893214411) (lf 13893214411)) (node (lf 110620845065368920025317422) (lf 8707610877302113878028) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 936845489248256140) (lf 107214866481210) (lf 8781587024572645507120) (lf 936845489248256140)) (node (lf 35737416572945) (lf 819741997895434270) (lf 35737416572945) (lf 35737416572945)) (node (lf 62127843418185) (lf 954873079682203720) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178761) (lf 7674647253467540111374) (lf 3178761) (lf 3178761))) (node (node (lf 3959676955) (lf 684626312492679184) (lf 3959676955) (lf 3959676955)) (node (lf 101717107875993) (lf 7822257249148155150376) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120967257) (lf 950363986791481392) (lf 8120967257) (lf 8120967257)) (node (lf 3473729) (lf 129753378816036) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 89619861864464) (lf 6567833613938326896676) (lf 13356032135)) (node (lf 128105521160359) (lf 927820696129224720) (lf 128105521160359) (lf 128105521160359)) (node (lf 7822338331541218279556) (lf 109955995140142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 7674692286165279014920) (lf 15503777959) (lf 15503777959))) (node (node (lf 43431850270731) (lf 92369916395560) (lf 1062950678538584106) (lf 43431850270731)) (node (lf 130303739125901) (lf 83570937298968) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 900822186498523194) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510795824) (lf 8707664920497642422284) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5704458261) (lf 112161125400640) (lf 936852088934760508) (lf 5704458261)) (node (lf 7717969971) (lf 900806791725056030) (lf 7717969971) (lf 7717969971)) (node (lf 114912791167120) (lf 113257214640206) (lf 114912791167120) (lf 114912791167120)) (node (lf 3424537) (lf 9002947934765865107470) (lf 3424537) (lf 3424537))) (node (node (lf 12617728140) (lf 711647913478176784) (lf 12617728140) (lf 12617728140)) (node (lf 94905178124558541550600218) (lf 819749693805674540) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007691) (lf 950373883738456132) (lf 1007691) (lf 1007691)) (node (lf 3408207) (lf 103365502009386) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 114361155321906) (lf 1597573)) (node (lf 1368227) (lf 837748699420803088) (lf 1368227) (lf 1368227)) (node (lf 1548461) (lf 7822257251347178405932) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370117) (lf 837759151089598488) (lf 8707709969688055742500) (lf 110511187370117)) (node (lf 25841543503883) (lf 756688304577249304) (lf 25841543503883) (lf 25841543503883)) (node (lf 99135164195684672269221896) (lf 7516979246) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742795) (lf 828743704692031500) (lf 7315742795) (lf 7315742795))) (node (node (lf 1187857) (lf 13086752814) (lf 6936777509209513541680) (lf 1187857)) (node (lf 61026184060943) (lf 756691601904173086) (lf 61026184060943) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 109957605818432) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023667) (lf 6936642382528994508814) (lf 2023667) (lf 2023667))) (node (node (lf 10671546515) (lf 109964249989192) (lf 8560172059089269456956) (lf 10671546515)) (node (lf 7852040213) (lf 927828392710619166) (lf 7852040213) (lf 7852040213)) (node (lf 1098997070630109332) (lf 950363984509779982) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3326247) (lf 6567806583544469602324) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 129754989428796) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 837748699823554576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015844192414) (lf 7822338316140471222316) (lf 105015844192414) (lf 105015844192414)) (node (lf 7315726437) (lf 6936714436824497684488) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 756694358199435294) (lf 828759099599880230) (lf 11476787339)) (node (lf 59926672416811) (lf 837753097467314200) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906121) (lf 100063611715638) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429720636300764741676) (lf 6272631652368769122316) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 97316511015053) (lf 918834390481076278) (lf 8707709976285125509168) (lf 97316511015053)) (node (lf 35737416622121) (lf 774706004842872862) (lf 35737416622121) (lf 35737416622121)) (node (lf 1071970524325265550) (lf 8053850176) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16376496316) (lf 7010501416418004992014) (lf 16376496316) (lf 16376496316))) (node (node (lf 119307280490633) (lf 116561319755860) (lf 9003074065242245660740) (lf 119307280490633)) (node (lf 105015777091751) (lf 837761893560336424) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023635) (lf 16376291444) (lf 2023635) (lf 2023635)) (node (lf 3359031) (lf 7010609506107596963860) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 6494001601647080685604) (lf 1006706695)) (node (lf 57727649128485) (lf 7822320286348798918672) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 918834384642424878) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 828759097586614280) (lf 16443547813) (lf 16443547813))) (node (node (lf 11610988683) (lf 954870333990141982) (lf 8560081977201117233194) (lf 11610988683)) (node (lf 59927477723149) (lf 7527109335172172431384) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893197963) (lf 100063611977782) (lf 13893197963) (lf 13893197963)) (node (lf 62129856946281) (lf 6936741460621285212172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82814444134824463330082835) (lf 927848738104918074) (lf 8781713125362212110384) (lf 82814444134824463330082835)) (node (lf 91880723694654925561987088) (lf 7822239229252087496734) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62127843418129) (lf 109959216758856) (lf 62127843418129) (lf 62127843418129)) (node (lf 3195149) (lf 936849887092932622) (lf 3195149) (lf 3195149))) (node (node (lf 1532059) (lf 684626314640162832) (lf 1532059) (lf 1532059)) (node (lf 101717040758936) (lf 918826688061112360) (lf 101717040758936) (lf 101717040758936)) (node (lf 8120901657) (lf 116010826219570) (lf 8120901657) (lf 8120901657)) (node (lf 3178821) (lf 96768163708966) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13745036271621) (lf 918823943845543952) (lf 7674638258362913259556) (lf 13745036271621)) (node (lf 128104984289445) (lf 79172354179088) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 6442975278) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 8560145008904202862600) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 25840603750407) (lf 878301994438541356) (lf 7674692304856976687146) (lf 25840603750407)) (node (lf 130304007577741) (lf 900803494800850968) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 918836585008037946) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443662515) (lf 1044936278015803404) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876933) (lf 116561319460928) (lf 1098981675520393276) (lf 10268876933)) (node (lf 133603213631667) (lf 86867861569566) (lf 133603213631667) (lf 133603213631667)) (node (lf 679955) (lf 116556286394452) (lf 679955) (lf 679955)) (node (lf 3359007) (lf 93468420816916) (lf 3359007) (lf 3359007))) (node (node (lf 10551960965571011592206) (lf 6715371526736136437776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911276715) (lf 918828887084220460) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728715) (lf 5239505895649074839560) (lf 1728715) (lf 1728715)) (node (lf 3539279) (lf 127554758180906) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 12617973820) (lf 1597575)) (node (lf 3020234789) (lf 954842291477266448) (lf 3020234789) (lf 3020234789)) (node (lf 35738356244511) (lf 900814488306450476) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876131) (lf 12349145096) (lf 1876131) (lf 1876131))) (node (node (lf 110512261243017) (lf 900809545872900120) (lf 8707745998485074772004) (lf 110512261243017)) (node (lf 102815948431499) (lf 756688307798474776) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455614661) (lf 7379535399074901999670) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 91268860657676) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854089) (lf 113262784528430) (lf 9002812845468741419056) (lf 26939175854089)) (node (lf 61026049810447) (lf 7379454321087469649950) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967755) (lf 954875276826345536) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577781943) (lf 91268994875406) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 112161125564492) (lf 8781587031169715273788) (lf 12282159239)) (node (lf 1387172460931350548) (lf 86868935573534) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 729111) (lf 950356288330924052) (lf 729111) (lf 729111)) (node (lf 3326251) (lf 6567833605142233874452) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 129755123646526) (lf 9463472261)) (node (lf 1035927981128999074) (lf 837748701971038224) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 175926223028284) (lf 7822347323339725979692) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852630117) (lf 8781388844198808289288) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 107212987285534) (lf 855785095410728998) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 954846689523777560) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262138234951729288) (lf 900819988549009462) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676941) (lf 6936714439023520940044) (lf 15906676941) (lf 15906676941))) (node (node (lf 114910844559503) (lf 100066497658934) (lf 8707718983484380266544) (lf 114910844559503)) (node (lf 62126769446959) (lf 86865713938462) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434573) (lf 918844281589432392) (lf 62127843434573) (lf 62127843434573)) (node (lf 16510730430) (lf 8781388847497343172622) (lf 16510730430) (lf 16510730430))) (node (node (lf 972861642219094152) (lf 13087211616) (lf 8781713156148537688168) (lf 972861642219094152)) (node (lf 105015642841255) (lf 92365419561000) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 950362886474530852) (lf 2023575) (lf 2023575)) (node (lf 3359035) (lf 93469494558756) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 878288798419763216) (lf 6567806592340562624548) (lf 9597689991)) (node (lf 97318121824421) (lf 7600977371862391160848) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747322053) (lf 102258876825646) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 8560081958509419560968) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758505101) (lf 107212987695134) (lf 6936777505910978658346) (lf 13758505101)) (node (lf 97318390292645) (lf 837753101091291160) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710789) (lf 927843783054721082) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856913457) (lf 6567833600744187363340) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403111059) (lf 102261024383034) (lf 936849889508851762) (lf 10403111059)) (node (lf 97318323159184) (lf 837756396404949022) (lf 97318323159184) (lf 97318323159184)) (node (lf 62128917192721) (lf 954875277631717452) (lf 62128917192721) (lf 62128917192721)) (node (lf 3375377) (lf 8560136005003482988558) (lf 3375377) (lf 3375377))) (node (node (lf 12550627475) (lf 6346391609265000529936) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399019) (lf 7822320299542938452008) (lf 34638710399019) (lf 34638710399019)) (node (lf 119311240331416) (lf 129756533555308) (lf 119311240331416) (lf 119311240331416)) (node (lf 3342661) (lf 114360350015526) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40134926082057) (lf 107212048171024) (lf 9002803831672416895012) (lf 40134926082057)) (node (lf 101716705222793) (lf 711652307095502872) (lf 101716705222793) (lf 101716705222793)) (node (lf 13893181639) (lf 954873077803057198) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 8707800026287440527368) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113809185431691) (lf 94562496806956) (lf 9002857878166480322602) (lf 113809185431691)) (node (lf 8707709976289488486564) (lf 918817893310365720) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 927843784262795322) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528306159701) (lf 7231970430594467725324) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954846693886673028) (lf 13087146048) (lf 1071961177267748926) (lf 954846693886673028)) (node (lf 1089971177395601554) (lf 7600959365160463040542) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728659) (lf 14161117196) (lf 1728659) (lf 1728659)) (node (lf 3490079) (lf 103364025614356) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572064459407374) (lf 756683909751963664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 855787295844155546) (lf 94566053429292) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510321749) (lf 828739306377019400) (lf 6510321749) (lf 6510321749)) (node (lf 3473749) (lf 12349472816) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335443) (lf 3309929) (lf 15570763880) (lf 1335443)) (node (lf 125905692598437) (lf 6863008529720864587792) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638576148527) (lf 94564442964012) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892515) (lf 127552476479496) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 83569326448664) (lf 8781587017975575740452) (lf 1006739467)) (node (lf 1053944578930204834) (lf 774702703086764056) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119311039013061) (lf 837769593765707830) (lf 119311039013061) (lf 119311039013061)) (node (lf 15772246187) (lf 103363488743436) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361882121) (lf 10939662382) (lf 1044936280431722544) (lf 44531361882121)) (node (lf 91276186993368266130636814) (lf 774706000413687838) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 131405532717255) (lf 954876376337989696) (lf 131405532717255) (lf 131405532717255)) (node (lf 13872496543863466164312) (lf 12349194254) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573011789929414664) (lf 954876383787122766) (lf 8781587032269226901566) (lf 10330573011789929414664)) (node (lf 11437512784544503578662) (lf 6862963506918730334248) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 581655) (lf 14161313828) (lf 581655) (lf 581655)) (node (lf 3506479) (lf 9002803822876323872788) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 129756331606096) (lf 10000375941)) (node (lf 1384489) (lf 918813493921579024) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 954857686519414828) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 8560036922513145774088) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217707533) (lf 878304192522305566) (lf 7231970444888118886438) (lf 42334217707533)) (node (lf 26941055082509) (lf 6863008534118911098904) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 918834387058524214) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 8781388846397831544844) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559497) (lf 100066497855542) (lf 8707746005082144538672) (lf 114910844559497)) (node (lf 62125695672361) (lf 86867861422110) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192783) (lf 927851480844189768) (lf 62128917192783) (lf 62128917192783)) (node (lf 3293443) (lf 6936768483318561112078) (lf 3293443) (lf 3293443))) (node (node (lf 972878684850651272) (lf 6346364587667236257808) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651925142) (lf 819747497601056808) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 950362886608748582) (lf 5973385289) (lf 5973385289)) (node (lf 3350935) (lf 103365099356196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 819744752043212816) (lf 7674611236765148987428) (lf 10134610055)) (node (lf 101716705222823) (lf 918813496874467344) (lf 101716705222823) (lf 101716705222823)) (node (lf 117111478853765) (lf 954865381221548078) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 936849886690279432) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835717) (lf 107212987891742) (lf 855785095679164458) (lf 112711552835717)) (node (lf 95119232770189) (lf 927825091357048856) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458639373) (lf 102262634971194) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722499121) (lf 8707655913298387664908) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220629) (lf 102265521111098) (lf 7674692309255023198258) (lf 1220629)) (node (lf 97318323159184) (lf 7822257243650597011486) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858284177) (lf 112158239883340) (lf 114912858284177) (lf 114912858284177)) (node (lf 3522833) (lf 7674728318260832927758) (lf 3522833) (lf 3522833))) (node (node (lf 12684845197) (lf 7379409277394614468624) (lf 12684845197) (lf 12684845197)) (node (lf 34638576115755) (lf 954855486422417448) (lf 34638576115755) (lf 34638576115755)) (node (lf 778315) (lf 950373883201585212) (lf 778315) (lf 778315)) (node (lf 3457353) (lf 134151559610406) (lf 3457353) (lf 3457353)))) (node (node (node (lf 92918464454791) (lf 107212048367632) (lf 846777896021753892) (lf 92918464454791)) (node (lf 6789194545579406164104) (lf 7379409281792660979736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15503777927) (lf 954875276826345518) (lf 15503777927) (lf 15503777927)) (node (lf 128108608430249) (lf 6124958620587021942796) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955787) (lf 954870334929666092) (lf 8707746001783609655338) (lf 113810124955787)) (node (lf 8707709976289488437388) (lf 927825093638864920) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697860) (lf 954865383100809274) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16443662549) (lf 8781496932788888633356) (lf 16443662549) (lf 16443662549))) (node (node (lf 1677910023) (lf 927851485340483656) (lf 1044949475108126800) (lf 1677910023)) (node (lf 4094058517) (lf 900806794946347038) (lf 4094058517) (lf 4094058517)) (node (lf 102762089264516544363790356) (lf 116010825908236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3227941) (lf 134150351650836) (lf 3227941) (lf 3227941))) (node (node (lf 104464276209806) (lf 774698305040252944) (lf 104464276209806) (lf 104464276209806)) (node (lf 4362575931) (lf 7527091331768779194412) (lf 4362575931) (lf 4362575931)) (node (lf 778319) (lf 6051171642093026263048) (lf 778319) (lf 778319)) (node (lf 3473751) (lf 114361021104176) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p36061 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c8fd534ba3fa078a9a4d1f7107d4d1e06b814aa68b022403e8022a49315c4924534387ca1ec43dcc84f0f714d062b5844f0af94cfe41d83a08f5f21443d7533d83ca057c5d585c725962e94961c56b0bee472437e92c2a6771c7441dc83b0f5d1ff642887fd0b454ce638787130c594cde969843aa66b10341fa53338ae205c42e9858ea6631bd438e532f86fa3ef2996c15f265717dc37e92c08f971f343e55329a39220444098847264f1bf438e4b9d87962e72992c33508751fae41b87eaa64701cc0d253218e16475291bd23707ed4c7e21591d8a63b172c98dc6730e414c6605c81268c0717142a88602a5df15c49775317814e008a98ac5770ae205da989c03900fa47f496292e58192079a5d4c7c10f922144409876f10224b940f84b9d973a2e845d48359066e3fda963d2c702fa20540f887798f9a1de2988c77307421ece42187b2a61f0684986c80d2617210c3b352b3a56607c2984c7c10f922144409876f102207c42ee8606a60f0e0442887af07414b6e2fe81c70c0a2024428817d08464b6a96ed2dd0edd4c162e485fd038e4bac0f852d18a3a1b32379c5750de51dde3bb92d1087144c618b9130a60710ac39b53018ae2163a97fc4570b154bf606b855d098e140297dc7c9257607ca97cc3591fed4bde0ca91c6a5eb163c0af81a0a5e715c42c552f190262042977c1710b1d4bb60aa8372a5d7479c0d052e982fa4afa973c47b0b714b962cb8606a5c703a45ce52e18ad6059c2c052df866e10ea8aec36322b94b764288808a5b71dbc0f84b1d83262c7296cc1d301ea07ea3b2c5c30ad61d9296bd1c925ab10dc969c81125a3204c3e452cf82be0792966c1d523b20fd40c7819506ed4b2e0b881e4a593109c0ca91d8a58f172430352c582de05a401147f58b8615ac2fb87f4a58747e42c052bf8c02105c0e381f08feb059c95f47db8fea213c3ed52c18ad616f495fc581257b47e48e447658b0206843fa884f0ec94aee4098776a5730d8c80452b78e3a4ad64088813108d4ace21b92b18ede21443e0421b806a086a957c5d10b194ab622b858ca557173c0d252a9815248d23c3c0790f0e212c3a346678cce19942dc415b8c4218940ad8378a54f211c952c8130ed54a8e31f8684a5431904342529f8c7e1af294ec69901520b9c151526ba4d61df294dc0b30be94a6634c829e9053084c41452978d260c5c0518292a52b197c131926c9057017c2dc47bd90561ef2949c0af05414a463c9877aa51f084c37783768fab201c3ea528d8426184c1bb528b89ea17d2944c47909714a1e27985f48d571b3c355528588f6008a941c4410af61152940c21300260dda355c68d0d5549fe04f8113018149f62e885b8a40b011c902527b83b2075c011474f909a1d3a93cc64524b120ee428883c8e731ce4002473b8e760012412c83b104911b622384fd08d946f610691bc8edb13c42fa4745834a1d143b64227841a191411352778c9649d61068226a4e7018c2dc5271888e11b2937c0670b710886106804105e20882936c061047149ae42687a4a4d3193c111c20d044548e610692389053055492147418e8220a2933c84b0f0d1e2e10680490ca2089a39ec6590d09149639e878a8903112403185250cc21202932c6970be91e8e1a8878710961e8a931c44b0be949860cb83c28453083432786ef0452002c1bb525f8d320a8292ec20d001208a292dc1cf07e949661068228a46708349195257888e01243288468a4ab111c024865108d5494e106864504451e4e4258792a4a3132c281524f802611ec0bb85d5097149368fe81e8a4971abc06288270ea7201c3a952498ba2163a923c751248b20ec3e952438dde0de2920c26b247f0834110523d841a012432882248eff20ec3bf523b8d3e02d415152398c9e1bbc1bc800b045148de05792358d3a0a82919c3e906e60dd40058613045148c61048055062608ba917c757245b21443b7410b81d231c2084c1090022042a915c6ef0e0548a610981cb039e0de2913c0510caa08ba912c5a524470734910c0b50be9487e2d2921d815a486e05885f4a43302bc34c82a4a42f10ec90ac84110861f12344c689162e2dfc33a8b7ca42720dc3ef4b1d81f24832344c689163a19cc58d46898cee19e45cd46878d12183c3435211869a0cd455d520f84920904719520d839207ea905c4a5093216e2904c69d0d99481e8f182030977074c01144b58976169c25a5205888e1624326846ca40708343288228a4031a6c2fa51ff8baa06ea8fec1cb039a008a8fdc5d5037947e640591f7909e1fd28fac4bf09c947ce7e0826b1ff947c674a826b1d351fb6106820f05091d0e3a187eca3df11dc263855b0a5147b623b852ca3d71a7415251e9881e07aa8f3c76f10a21d8a8f2c29d054206fe0e7869f0be906d60df85ab03690fb61f680b30545478e0c781d1040547863208682a3bf0ffc21b51dd8d621adc31651db8d661ae431651d983aa07f28ebc41323ab0d8c1d051d3812e12da8e8c36307fe0e528e7c5cf0e39473620d91c4a39705c40db81b901220f2a8e4c5fd0b7a17dc30351c7839207f28e2c18503e1470e2fc854d09c947062fe85570b92182a055c5f90bfa15342e48602814f029c05585f4a37f189430891bd808a08a28ddc15506ed3ae6102821a9bf73ae401680291bf53ae675c80251c61) (ReplayFast.packedGroup 6 0x212e2fe8ba89087001c92748418422479241bc5bf26f120b62e492da904717dc96048218082480a40cc38d270d205e19d925e843718f410d46ab8c5e1aaa409c2112531201e123920e8f9b092c91341f38c0207ca305c5fd0c1508be103822e85270824149429584120a52229c44108a5115622084548b0715ac2c1450f8bfe143a2c0c56b0b0115f62b5857c8c1317f430441f78c0207da0f7c60103dd07d630081f48a2b17fc28a45138bfe144a286c5ff0a1914462ff85108f5b1f343d6476190261d823aec8130eb91cee426873a8fa321343e8477d909a1df2402c84d10451f8e41b87e28eb720dc3ad479190861e42401c84310811f6642787d88fc3213c3f047a9909e1ea23ccc84f0f3117b642885ec829f21440a747b790a21eda3cdc8510f351efe3df882c90031efc41047d78f7e1f5a23ac80708e91d5640387548e97201c3a5460d9096183239cc84b0e71183640b860c8fff206430645ed900617b23ecc8050bd9168e3ff85a28ec320042d144758fb211d20a7c761029d4f4632a8231840e08c2301c5fd0c054f3e0c281f18c0207c29e6c5c90c0b17f430253cb80320de297fc5d125fd4f260e493c7831207f29e2c70b239d473630091cca70717549c152ed84264bb2957c571255d4a5e1049296a5270844949526d841e49b2954c211255148661089218a457193c91552438426490a8f5c663241146ee10891ea88cb111c232446b888e11aa1f6c21107d905762bb815c844b0834112423b841e08ea11ec20f04790a76108829c8473083c11c4237841e08da11ac20f046916462b885908b1b15c42c644d38896134a233c44708cd11a62238468854b0844152429f84220a7a151c21105450a8610882a086f3084c1bc437b84260dea1bbc21306ed0dce109837286eb084c1ba4bab842646ea213c42717554a76108929ca52b083c94a523b842248ea9e1c0d301924f0601192c5277f061c0db53798a924de29dec03d01314eee0af81e2a773035c0f353b7817204aa9dac16703414ece0be8181164a27ac5fd53b188f216e29d7c15f27554eb6011818f24194eae06b81e2a74b07bc2f4850ea6e7004c0bb52f58b921d148e44767898e140a3a2c745102912461e884910ece163c60b8c23102319e4343901e8ecf17449d28c1c8c0f19d49b94491953e307c248858f18464e9460e8c210cea15c42e48607102220344098843108e1d9c97a46078b9217f430391c10c1617e44ff85311832115c97f80d727531c9c28353a5953e307c611858f184219d42fb85c90bfa4e9430353a78c361a129a7c5710e024d3a9d2c8111026211c9b9c6fd0e451da60b393728923163c54f8c23183e305c33c8769092230729d1c0d302ea078a9d0c1e503ce05d40b6939e8ed3305c6118a9f0b1e1da48e4539f8192008a9ccc4770b714e1e1c7907e904b1ee43b847df8af637323edc34b0dd11f4e41287d28ed71f6c2464769902220344098843108e1d9c9c3458ba6921c8a248c57100ee173c9cc85a10b3a06943b4876b106e204c3ef884709221c8c22686f50b151c7e9a4871e81f303d407c8022a70f173c03b8679270d4e760c4931ea73717f430353998ae2173c33c93990e42167c4228847106e204c3ef876b09220674226815f0b194e662e780770cf206949538720a5eb1c8439185a10dea4bd29cbc60102fa07c29cad21508694e4e2a886e8a723057c980538f8b2e1dba9c6c7cb08691f7642187dca7174c340ce53898ece210c3e28436a70f4dc40d25385882e105458f53838312024c0db53818a6630c29bfc715085d4df63858720a6f70cc41168fcea6f319e403a844f09294dde05c84e88aff15ac2bf53758b164bfc22e86bca6e71bf43b253558c024d523b7c60108761f043e2885110861dbc42081f126e31684390473f8a96154429f8c19182e47bc60d4005800a201c39f52c78c024b1a91ac21124694dbe0be81a0a6db09047fb536b81d22faa9b4c1b526cf06dc0c683caa6cb03c45f551c58c0210948e253638b6a06da9acd35910891fe640987f88ebf1f343af47e590a21f9292fc349068e28220d3c21124bd06760d3859703394d863d787c0a6bf4c2c3e252ff8ae24bfa956c57125594d7640a935b8f9610f29acc6e9106b20dc41a53578cea1c829a7c45d0b1548de38a923726051e863e687a0a67b1f2c21d479d906e1e72959c60125654ca620b817d260b10dc95892bea5f7180419a80e925f610e291bc42903aa48dc5d543bd8b9e0ef2971d3490e392eae0ca8ba783aa080a5d2c67309252e8e2cf81a09743131c2fa4b9f82d6008a5cec5c726510ef60d092a70e390eee1dd85b707792c360be8764951705c40c685d3037127ae0ca842d238d163e5d38bab1742171c2fe8b9d161a163c545817d174a2e7c20b92bf260a4c2421b843b0ede057c1fe885103d61d8c40481a50c0e182c2fc81231746035c4f54ba5973a2c342c78a8b02fa2eac2e385fd039e10340f281e702be06843b1876710a2210c3b7880d0c0e17742fc81ef1746035c97189ea8b1f2e745868ba10bfa4cf45cf8417038e163c2e98ba50bee2ea48ef458f838e2e8420b8bab0b8e17f48ef87c526122ea442185a10bee21045d2871d0ae205c437a858ea67b073c206933c973b2e740ca934f238d4d560f89353a56210ea9a8c51d02114d3e2168b9ca69b)) (q (ReplayFast.packedGroup 6 0x1ebc3b15469889a1402a33c5f70c09519696e91c8a8c703a45f45461889e4632a2fc5b704055176212945b81d207d2a2cc42128af071c404922d279d515634f80b50541514e21181f2a8a3192ca27c04124b11a0633f86810c59513634a862ca8974ad49e254498ffe1f542295447801203449265445a48e114a47cc0eb11f21442a21c0eb03dd1e163eb8784a8831b2c364862ca87f192423441d383a603fc0fd543d8d861b9a9e9c8030e411d863b0884693ff27fc0f74c23a45a07ca610d2f127352feea1081e88c0f16cc25c40318062181c0b88bfa983f06340de4c1788ee149a5fdc0310c0e30842e98c1f0b1a4c04611844d0dea171c5fd8c170aa219cca1b93d2a877020c60cc18b036d2fee60f8c210c0e308c2e380310ba64c0437a92ad1832152c2fc8605101a200ca1c858f012e1c743858bfb078e06348ff54398cea1c8aa1bc8030fba1232a1ac093036950ce2d485b7036d50c60218466a85f16dc0dc542d8be6140aa15c64d08d550a62389308a84f17dc2de8545089e4d92a12c0fb0045508e06b92fd098e507e23586490a0550568fe81e4983b10a439b4607983e30743038c171842308c2fb8603101a200c2de86fd27a9504604881b4a7e7062496c8b1d25894dae1b786f2a38719449384c1b8e162e72605c18924192c963f5880e93ff167c287458b8dfa162c2c046a5889a12da303cc210062175460f8c1d0bee16f435289ff0aae308c30288f310122034916880327de302c59281b7012e181c2c74b25806206340c48bfb164a2e8e21081c7279d2a7e0c593c091f317a40f748f788ee1592352cc21006217542fb85bd01261a94611860510121ebc47981b727de4e0c0bc818d18162c945fd88f588424c82479c5bd02be4eb239fc35902811bee34a86bc8d4b00c447a88f90a7e1cfc2a58c1b183203ec07b92c527e505fe5d1850c806305fc01844938ae217d42c681e3008613cca03417f953e172460f417ba6021ca40f2406fa5c61602018cc21283e00c44ff8a9f183e5054611860b101a200c3ee930b00de305c039849280df00c44ff8a9f183e3084a0f94151846182c406930b1006202491688f711e6504460c936b0c162034401930b282217442b885f5097a01bc37a940d02be4abc0f1845f280d01be2fc860b101a4c2c401880b0fc24c04979815f089a50340d0819d2386138c37d86f90b4205ec0bf806f01761a9439080050cda1ffaa08c5d128215056a0a8c1ca6d707040e48b2502fa4daaa0aca9f1842507ca0a8c1ea843010c23453bb81724eeaa0fc03113fe155c60f541d82024832a0dc1950e2a10b41df5419889a057c2c653e1a7c2123aa0bc715085a1cdaa0ad40f18454dae9b581ee975303ac5d454138fd61dd2973c05f25cd504695692ff02be1bd4a06540f8b92059c9d6540d8342502e2d0871ca81313243165407814e038a402c8051039501606893faa80702bc91a53e18b3e0692249c673092a124c226859f0b3a067c38c815f27c1500635186e6a7231bd49c853ffa402148c26953fd88ee14a29fdc4cb0a014fe60c081a4a7ef11c428751cb832e472a9d4d2ff08ae4ea29fad22d10124e6a8fcd1f90af94fce06b92fd03c6116c8fe4031983e00c4610873f0a7e306c2a58c19098e154460b80f701f623d447c92fd08b6008c8fe85770be94fae8f381eea697035c9a553b3889e15fc27187e30fed4eb62fb93eaa6cb15fc8fb880b0c091dae2fd844f0ed615fa94cc1c903c549ae3a18838a4bf034c0f54031953e307c611936510121f9401881790b3e06040be8bfb164a10b438a820101ca03f460d92990e6d00c654f8c23183e17249b2880d2616068454f93b302be00c447a88f924be30749358b25163a07249d181e3026203249d653dd831e008a935c15f153e307c0188c2326ca20243f2922d24d630642fc93ef27b94fb62f9852ea5331afc289526b8ac2157494c4beb8b92182a338c64d08d117b69a4857c8923131c29343538d86144a018cc1f17d617b46118491021e08fc80e8e1d04fa09c413b8095207a3f0c7ff8c170ce200c43398eb924d60d4a9edc4bf0a1d17b660f85ed17d72fac59293ed183a23d447c901d27b63de29f8c5e90a1d4f6e58e817502da008c1e6819525b12fae54f85c902fa4f6c0d045eda7da307447a88f902be40742f68b2503922c749d181e301920f34011819502ba0e9c0fe45eda03a009c0af806b183e043c248823f27de302c5f585f91832035c752814b018e09ac13c87511f8617b481e53ef839e10340f24beb97d62a7a9f6cc1f1846497c2fb8a9f0b924fae302880b23ee4b6a9f4c60523f216029f3c18f02b94f96331823c8eff480436645ed8c6a1dfc75c43dd87ba17b29f1c0050ffd49861199260891b123438c537590064dd49ea844d27c31bd42c85299982e4a6460d53df82fa4ed29eecc0b17d720b45f553d9a7b20692901c04924054f6e54f8c230b9e4f6698593d2a7af4ad4305448d8b3a12329eac6730e454f4e406860aa74b48b49c3c8090c154de60e79334a6eb1f744018673091a167439053658b9e182a984c4bf0a194b6e37e8580a58312f405c84e4a53311c49b28ba8a4bf059c54f524f804e058403c873b0e91489e01c803d0b19483e0cb91e580ba16e28e5c19100452ea62ff93a490a315c49ba484f8ba6472a426c5fd2611) (q (ReplayFast.packedGroup 6 0x892ae1c26107855706054829cab7f1914adec041044956ee9ae91c8ab73142457f55b78cbe08daadac65f075e08daad9c1c7272d56c601d8224ab5f01e4ad6c74b0f0556ae30c86bcab53016c11d55a78d220a4aad2c0d503cd568e0308234ab43016c11c559f80b608d2acec05b0cbe08e2acdc04f00f1030608880c087bb120c2b143db87b60f723a9c7830ea60302ac7c0512b1d5666130805b0cc7198c11c559780a208c2acac10f0211564e329867aab23015418d958f8cae08baac6c0af2375562e304860b0bb2164c28754678b7a519aac4c67b2b0f20043c755858cc649b2948d2910525560e057958180c204321cfc6750666447a1cec39f0b420e72727c24f04a2393aabfc02f08a6491c061557d80523ae2abdc69905b64a4a968c6950cc64b427d0d57b1f420e2483c557b86fe0df47c2557981d615049d281f2aaef1034a8455758d8614fc288556faade34e429d8d54aae7421c1c19158877305641dc83769a67152c69955718a6e14f469b4d338a7e1544699556f8a6a15146a0556d8b8a14ec302415382a602b4011556b8b8a182aab4c06127ad559e07081e8aacb174c0448173036d558e0b885d30b1a4c0432693a303c64eac064846901262a7c0db55619db641ac166912eaabf0a7c15280a905fd129e01e8643094e11a2aaec6990c960b8435e555b8cea19cc5ec5047a096401436e9046aab305c42c65533854a0bd2730d0851cc2090c85d4e398b8e38e4305550d906a203a71cd50d101d38ae715824f0492094c7134e2b9c5609441228e389c5754cc7155543aab2550c76782b51d6d550e15d9542aab33bf484782b321e5555eaab82b70592418aaabced305623af2aaac2bb2329554e2e3854b292d55464db8673130d553e3258224aa9b5524aa5898b0a9625f2aa5c5510a8a266aaa4c9b3130e14f44d053e98b7a4fa2aa3c75f1029551674c82b11d29550e166905aaa83010491f553f8ff61eb41cb553da0ca42a41579076aa773b0485482c720ed54e691d869d07da17d2a4ad4950e4154de34e829eaa6b0ad47be55338496413a86cc26d247d415e6828363199d1ec60e388f508421ec2765cecb20ae0ad41598ee6a0af41f415d8eb29d97436482b82cd1d9554c6a98953322260aa483e5533855e0ad48335531a1b243141609056aa5f192c8de552da2b63e841c79078aa57192c11147b18f621ee41f05529aa5215342ab8af8aa5327442a589caaa4f171c9cd55258a221764302552382be540aa90c5f90c09547e2fc854b0c09547608080ff0045546e2e4855300e6182c98693f8aa33207c33d5517841e083414155158cd653b2a89c04500921632a88c61d0c461b32a87c61b0d0551fe30886cca7af08f438986630e6d4e46401930b27214ab62e3855127ae4c6a1d1c5d125fe4ab437a815f28fd082e103820b0745543641a86e6aa17173c0d05509839e079a9c8c5cf27224f1224ac44d09294e469c881a0a8ff1c2ca3f55078ace540c2b25505899e008aa81c5d12559540634b84d2a9ff174425c54fd8c321a0aa7dc03f0086163292fc17524bd53960e481e681f3539407c53a1a3fa4e8207cc0f90977539410081ff032612eaa7cd1c729ca07242d5819303fe078c2c680a50086008aa7bc1cd0396022c03f8022a94f0104a5354f5814a041a9a3c0950bc715849a340538bc612fc26087fd0ffe014c23a54f38b924e6aa78c61306e953be0ea81fea9db16ac2da84b6a8cb51949e754eb88fa03ec29454e98c421c0aa66c0d523d14f9e9f394cd07060dfc7df53e79ee6402c1c48fbaa73f034c9cf47858f0a114a0e8c1d127cd539e210818511ea071c3da92bb03ed53960c791c6a9c707240f252b7a56e4e6aa70c6bb0a09537e33d94dd80f21d2c40f54db8a3a1592a6cc53529af12fc28854d391ea534c5d15307a60e1d8a9eec19327b94d0e1b18421268623d23b0c7610e411c7e2e0871f0b014b8e971857c91eb061447a54d58396134c2fa54d3a5761ed2a68c1cb03c9533e0788f3ea99b3ddc1be8f6aa997045c79452eb830a4bac9e7547d8b0251f41ca54c985ea486417f54c3a986532ca6490c905923b22a65c2a9057e0af476754c985620acc76d54c3a98641ac75882b720a9530ea618eaf0586416aa63c2a905820af487954c585620ad489754c3855a0aac75b54c18c361c0a9b9c00726e552fe02294bd8c9e4962a5dc009003205da586c5f7161951c6a3881a0a973025425a54b78dfa331aa56c5c7295952d607281f6a96705f4a58d2eb272d52be0239270a95b17042e78b00a95717ec2c0465d8cba196c2dc54a98bee1602582cb050b9235baa43d3490b0140ce8199485a90a0e04a4354a78c96529a3b2c5a10ec9529e1799258a94b17dc03754a383024c82a50d30f015552260c081a0a06740cca449014a93f05dc01f81e6a93b1704a4dc6fd0bf601baa4cc44f0afd525e38e9495a56a1812a49c5cf10064c2ca48c7210b420682a47c6f1175552363778baaa9170024150548986fa3f2aa43c38b1f75521680583851f7d520e17381a6a9030a64316547f83020ef2a3ec7f90f5551ee73d8dfd023a3c6aa3cc5570c1151de20d818528eb213421b5473812e0f1c0c691faa897512c9cd474188be05d495746ad8e821ab2a38d30b101a47229d9c5bf276551be0578022a8db02a4150546b8742) (ReplayFast.packedGroup 6 0x59f4b3f810b17521bd4b428d2d2cfa2dc4b3f810b0dfa2ea62e385f91a221514302880d031a13548fc8d29286e5562085d67d1a5a2dc4b3f818d0b8e17e42ea810b0ae205c497793b70dea291c2a6939b1012203491687e510061c7438285a10b3a4e645d48d22821734a437e967d1a5a2dc4b3f85c70bf24e6c404880b101a205491691f710061d7ca55857d02be113438e871b0b4219ac08593b7a8e64d9a085c5d51a5a1354523854d11ee01ac0478085012e2f549db8cdd038e042c0f753b792ea25dc523840d276e0cc463848f7896e23dc25a567f995a5a04688967f0dea5a0cb42d3331a515a0e65696811a22171ca13815f2d0559fe2e385f92cfd5a062ea96810dea4bbc37e8d28ad0717e49cd8809245a2e8c9f78cdcad031c2c95b54378ba605c4b18844d244e50dc0dd8679078e2f52b3fc5450c0a20344019676a56f171c2fc92b6acfb34b42e38b7115ca597c404880d245a4c2c9b7815f2cf94b060e7840d03d24b042fa567d96e22b949f78cdd2b66108c638567b8a9a4eb2b3cc649295d59de385871ca3f3151422791f90c0959d623b93992ce757448e556719576108cb31566fa4420fdab36d2570b2153b6b0a93c28b6b03242ea934d012616d40c58a9f2c3e53b4107820d027a09fab35c54514a559a637a9332accf03a40f9483b90764c82b32c47b2c3d598e14683e6acc3057c9f748518e5e1744428565f8bf253cab2ecad729a62b1ab2dcbab251e184c31086bd0e5d59662e485f926de595e98694f2acab05c4b189653a44e06da192c1cf01aa10240f3431f906a1f1a14ac33706862a620c1c6fd26b102f6074854f066e1074b26843b0b2e16840c281830f821f143e3922d0f36200c3ad81f30e424c740938129038a19d433680bf017a01ec3a392670f26565c192831f0d820a52b28d6090b421da2b27c6c329ad5936074841d26a607d29c7c1c7082e4e3cb1f564b902e0d042c7564986920d0c2c7564788764d841d0564587fe4ca2b21c405068210f2b20c401265158fe0e3841726a91da62fd8768ac7b05b40ba8022a3cf105c0be95b323ce4aaaa4fd49f03c958ee83993f921a158e60e680cf03cd58de22485730b7158d60e680a9016a078c2fa85712975535600c857729a958ce35486e6aa2f185c30f86832a2d4efe2e9816b277d17b62e085ecab574a8c31f95aaac6355642e9867125dd2a7e2d58a9eac5f11f42b1562d84e61284025562b8a6615146b156298b4a16c40db553daa7a58a416082a9221558a68a882b521a554fea9f94aaac4f061c0ae542f8b5250bab12c18b00d154562e087710ee647dc40195149d1b185c30f94af1d194d9e2ea809326ce50d2a76d6210baa024c06993c30c2e187c9388e8d8d0a53b205bc1cd099e02da745ce931d160b04746518b8426083c1e04faf9f5e46242bd918aa6c7169c9b1562388f601a2b10c0932be757ccaf6561f897212ccb0ec64324e1584e2e99612ac3717540db81b9012e0f2a993c5c1264d298e2a7854b0a6e298a353d4d724d61ba2228c5470d4e1144271471b8e36165439153598bf61704b0d53438dfa17041a486750ec34d64a1c45e5a68617943b0561b8ce6113c2f6c5ed0e454cee385933b11e95596aac92ef2aca19c2b0cc18d0122585e1e381bcaa2b15f439188bb889a545245cc8b91176008ab0ac18b010a06dab09d55902e24bbc32681e329f611a2b08d55902e24bbc380872908d2010c0f552e38b9617ec22786fd25c553a630894e8a7fb157c9fe560f880258361a18434ac171c543878376ac13173c0b3949aac0f100421a56058bf65262b01c19302a2008a548c6750ce62a423d8c3630f614d0e0e39342abab173ca1c531b8b8a4c6a3b5c5bf0ed54f562e293d4aae3107497d556f8d325752a62cd332add517629f95708e7b190439e53e98bee4fa29fcc2a929892c16a568b04a6fb0614a2e456f8b9e4df223ac5cf27f1053e2b7814e8887110c23a43e38c9a0f8ab00c6592545436601d90d8843702bc14e4205840a086a378c6f10c42186c3668736a6cb16f42fb9364a69f17449a755058eee07ca295c52d0a5611f4a8255ff8c06154440788350dd549f62b8927cabfb15c4afdc5f527ff02c49ff55df8a9a13b4aef9466abf307542fa55f783aa07eaafad01908623fda8b2d16b1dd213848b255a5881e5692af7c4470892187430a85d12bdd57ce30e86150d0957c605c81eaabdf12c425980950d09554e223844b01ae1412aa8d1b122861b4c8d953ad8b8e4eb2838c5610a01414e2fc95529c7f55444d948079c5641c44039053049a38faaf6c4470892175425b55eb842a550c1659556abd3579c87382c1218d579e15482b5224157962b984492bb31c54aec55e3889615cc4c8c1cf0be926064c885350a8a26024c8c9910a7625f2aacc5d32ab157862258573039217d2aefc7e3101d577622384490126175425954618a665182858ced91de20abc76650719c56395c83882432161576e13795beabb306342dc55d7832a0f0aaeac2db0d793dce7b983851ed5574e41d88f4aba303dc2678528a76f4edc92643e38b1211aa1f0c3e30bd60f82963c5db0bd64b1a236c0430c9211b2ae7c29d053e0024ae255cd842608441fc54838152520a3e6c2070f99572e09c8356ab93213421d55c784220a8c3118022aa9f0104aa755c58c22)))) (q (q (ReplayFast.packedGroup 6 0x1c0435c872e81df03bc0e18cdb15aa32742e7817d0e16106c6818219087610dc1a6834307fa28dc60880d504aa07040f4815f2a164c1cb55425582fa4bac9e7837f2621086638585cf0f821f143d7880326160e849e28387034107161fe8436838703bcb5c80ef2c8a0596a698caa81df5ba410c8ad518c2336c38a965119fa15c40be85cf12a6255c68183372c9a10ec9aa8a370f821f0c3e287c7038217742f481c3038a48b43f287e110064c2c41a85f503ea52c40d080e501de33dc0b2800506d20954673855f23d90956228931d04aa1c2438386c10ffd0da6267895512b21afc28f825519ce1d04af942558ce6151c374421984aa0ffcb2281c72dd22ae4ab889cf160e0cdc21a87c10f861f143f291f7100652c457e8219295a2c042fd86fd030615f4a1c871b15de113454a866b0abe52e210cc2552c8a2ae4b748b0707fe0cdc21a87c10fca52c457e87150f8e20d43e187e10f321edc0e39571139e2284451889f114a15e49f694b504322a9c207925f21d50866354828d106658cc16983e107ce19cc336866f0d8208641b485db0bce1ffc27187d508a952d645088a50a62151c57784770e8259cc93e54b18a6e03c4b2753ed8d7e15c436496f727da58cc37486e7154e1a8c20780d505f619d41aa8a94a7db15c445088a50a62151c5778741269e1744a8d944084ab2b8c0be85cf038e5ba412a815f296143ae20793a12b4a03ec23e93ec8f23472c119807f01f611f40344771a40a1cba12ad6e915c631bc085817d038e0954522854f067203a40f887750eb6049c05c80bf23d200c212ac1c702fa31bc08590f91a421c542e790eb04aa349c37e818302ce52ac68787f308ee157c91694b50a5909560e3817d021643e469096f32de22f4c33a833303e21dc43b987750f72200c3c89493106a1c6c1c6838f070e1ba412a831507c15bc60e3817d21f2348426a96f1106600c420780d506aa07c43b887730f72200ca49871b071a0e1c37a83e12cda0a2c17a48338d52100c146832d0dd620bc41888330f6e1e6440183e105a60e1438d56f392e625c429885471a1e305c23b8741099e57ce8e5927ca1d705f487596511a4d43ae0e38c6f021643e469086c90d961afc4b9897121d65bcc5e9867506661ba4af9882ea1f314dc07881f72826593a875c5710d925bdc39a871509aa43ac87c80312cda087420780d52dce4932b7bd1bb2d865bd60e685f4a1f343ac018840f01aa0d5417a50eb8d52100c14690f90e5643aab78c66b0ce65bc468756f38ae225cc4b885310a8e343c3a0934f0ba2546c31656f18abe174423b809509715bbe20d8c9caddb349c20b8cfcadd35ba4b75c41d082e3182b74ccdb084631bab73c0130466065c92183c480ef01dc0d256e580825a32b70c7412dc207348fe96e3a3965b02b70c7410ba215c40f185f5014e516c2694fa19f4241fc8a983831f4957ce91681f09d1b05bc74695f3153d1a0e333823a8c2b185430e8682adbf112c26792c4a41f07342f8818d231658dc90792c4adbb170403756db814a5b6a99fc37f267d5b6e02b8102adb3200c38d51c38092470aa18c4672862011c0f556d7889e2b4ab6ac5fb089e19e437e85ecada71aa437544ad895a1a1ab68c1cb06f55b3e02181e8ad3f05541bc4bfb8b224924b4f8bfa8e231c5c38891daad9b185c31286bcad97050407294e6ad9308d411b80650ccd5b1e0ed85f4ad8b173c0be81a2ad8702d415256c188f649f2b5fd23b0be95af634c82a2ad77083410882f4a3c30df484444ed8ba24bca144c2890d024782273c4e70bb213b2b5ccad529a62b128f0c28904fe197c8f056898e4e5a7cb4456b7839e0fdab5ac0e90672049ab59c5190be95ac692d966f0426008ab57c04502ed0efe2d485ab077d59fe2d585a90782462cb3f56ad88f6021c25b56ab82fa0ef2b54c0eb0a1d5a9e02b8098ad4b45bc1c49088a30b44848c086d723095a8e16c9692ad43010c938544382fa510ab4fc6470c921642b4ec5c10b963512b4dc47b09715a6629a9520ad2f4c34a8556958c964962b49c0a901c55a460ba923ea84b03dca12568f852e0fdab46c64f24e959b6924966cad1711f42975689a49211a42c8568799ce19e45e4568588ee49f2b41c6790bf6113c2f6567f8466008aa8cc70b0b8e1c72221c4432a3159ee2fc939aac6b171c2fc967eac13108cad9551b8e2218a4b3a545ba3964e62a25c6fd29554e0e0be945a8217042ca2589751a5a25dc9c1815f02e24fcc694967b148d4e0e2e385f9279206240e484d5270618144068803085a32b4385961b264e584c69453838a8a15346889383148d53e69f99382a897042c4ba8d2d12ee2b942fc85c7289634442a2860510121ebc4f58cad0302546c5238b1d29f2057ca138d2902ea4e8407c840d2c1153e60858ae51a5a512c68889eb195a171c2fc85450c0a060438588090f5e25dc4ba92e31a5253e49f7960988224c8466e544b821634b42e38ae512ee25d40e49683195a1c2ca25815f2cfa291c58e83cd2c1234a43a0963d274203249a795a5081a00c48de8cdd25da0d8c77290792c6a0acc86a544b8e16171c2fc96091a52492437a944aad0727ac08556818a6a348ab3fc6fd23f159f60c094a0a86f0724a1b91c6ac0703f4906543783fe0294b014ba98b8e4e6c406880326165032085cd2d16e2) (ReplayFast.packedGroup 6 0x6ea41dc17126cd1a962ea81710e8258541ca431f81de0c7c049971f09aa1a949b3962102be05c40b7883b07964d342d88e8d0b6a0734abb95a503ce17d44a9972f07fa02c42e085fb0dfa05042c08327271a1fea41dc0ef063e1a949b3815f2e3e024c38a883b0b8217ec37e949b0b0216848fb883f0e3626946b181cf081a55dc21483251b9b1cdc95483f6934b17ec2c087fb0f961fcc91681c7082e0ffc4d281f7086a035407297009ac72f24a1c8d02934b17ec2c087fb0f96105c1ff953f086a093cb248be290771c54077818d09aa0c7c04986a526ce05c42ea816f2e5a05a4b8f89a517be358c6e6923f187a20ec202833b042e33f4206835920d5373620795a52c7217c494285b890772f7c61e833b2c0e1f1c41a8d6d0cea14dcb6946a5ae3e03bc18f80930baa1354a39883b0d4a057c0b4816f2e5a39742e085fb0dfa526c2c087050b3a1c2c3f987fb23ee24dc49c8cc30fca1f2c41f871b0cd6462c2069577064a03249e18c05250a2a7c42196ad0b7204f4902846d1b99462e25f8953193a33341ff853728d610d272ec0930baa5cb4a3989a5198e358c72e8cfd081a55dc19280c9187a4a14202961f027a04c4644889f299d3976a7380f119111a96077971f063e51cc41d80930baa53349f781b72e5e254c0bc85c10bf61bf4a8a86a50e164c9ca4e883d10921ebc3e5932107423044681837f2c191a962ea8093036e05e4a39895326c65854a1a89371272301464e8ccd2786071cb0781e303ee1f0c8fe80e523ee050c2be962d0d4920ee2ea81710e82213ca6693ef2c2a05e44a9839512aa24dc48089b126424d84b074395aab2111cb93431f872a03bc41d81712d3a057c18f85fb0dfa16048fb883f0e36556c5f196831a950c7e1ca971f09aa03bc41d817102de119c6a28bdf0cf2397420780d5064a5bb467e86871ada0ffc8c78efb0a8e0d2427086eb063e10d272ecd4517be19e461e92e3247e101410b840d0d0e42321cad71f01de20ec0b8969d02be02441ca8e5d29361c2cb9a4e5d9a8a331c72e8c3d01aa0c941aa96cb19f9397620d870b080a397498e8d6c9cbb21243e58435065232221cac0ef01225c7c26a883b02e205bc233969d02d2057c0c687152c320f1c8c596112c5617ec37e85810ff647dc3d6883f0e3639744c397332cfe30ac1b084050729397626a844f1cba122c71f973122f558ae26a89a71a8a3224b99841d187a101419484350f821f943c88d632c5612fc23880f10a1d5846064921f244a02dc2b18142907703bc9f794cd2e3e1354b08969d1076504497186fd2e6e5a0c6158ce70676581c3e288032872352ab9bcbd903062f8a971cd45187a33f45ef86790676581c3e388351ada151cb69483b92a65cbcb9a870b030a4b8c993883b19cd5cd665a818319995cbe61e8cfd198e100c3d8828d19115c7e077972f2e3e05c469385fb0b82057c37e858123ee20fca4e871b0e1632aca398bd30cea34b2b8fc0930baa25cc4b893ef2c2a06dc66d93c302f206340f18cab23fa1c2c21087412642349c3d7971eae5f5cbc0775733881e03541aa963902965cc63c88562ae5f343cb9781711a4e060c696572f9a1e1354b088d270bf61bf422792e30bda1c2c33c8cab28222f4ab08c5d32c21581e20b9606ae5b11dc2af961ea3ff063404b83c723fd5cae51b9729839e10340f45411878e5042b93d1fd2ac55c962e992ef0dea5c72b91c34d2e4319cc9c7571f907a4c9ab8ec1c7082e0ffc3a8859725655c0e25f80eb2e055c6e0748ab28ea3105c0e383ff23be4accb8287c48a4b14943a85719868658cab8bc40d0e5d4d4e0e3841726a607ca9bbc2f705ea1a8c9bb571583ea504cb81448d8afa1fdc8fb9213107e1232b89c6750e35485e90b871cae2359bcb87c3f72e1b1a7c269570b869a10f28fac53923e95c2619a8126ae0f0cd40c2964cae0b200ca0557038a72143ab80c32702815bfe34e922125520a842b894bb03d15bf61fb82d922355bee1d585b8adf31f1421e4dcd9bc637341628decade710ec9af950aa50b112494256f18686101421e56ef879a20cab5cc41d065210eab55c6a309cd59ce91083f8abe709e41e8551b8e9e1d22a5cc7c5087552d606791caa8d71b5c28653ed883a283a99fc41d18c548be9178126a6231b0c63652eba3961c54b605221a4422102875c3490cea4e3a4abc7cd00a21e1a4a9c4172ddd228e62984511451227e44f833706862fca44fcc8f0652310a3ffc7ff191e0d245db47ff865e0cdc5f147918f22008a12ac5f303d103be077840d04aa1ffc562818515c6106c38583cd157211444e78833154e0354583833708761f043e2922d0f5e1f9440181f5074a52c498e80e5045a2bf45778a95012a157c1aa81449067101480b47ff84aa0f34077889f081a05f40e787091066314c66684510ffe0cdc51480d5087607a43e2815f11434c2ca85483382fa086441984368fff301420287fe913f095465580ef081a0f346378425202e20ce385817d10660e341c0946b2a1520ce385817d278a4cfcb5547ff881a405a384c41d0836314a12ac0ef09aa103421487150e6e496c1b7836d04a91b062028dc484ab103492d8213039e578c12a949e88a30cd4b264369881a073c20883f506de25cc4b887150e6e095620681cf07ee1a742b8966f0bea210426994410387)) (q (ReplayFast.packedGroup 6 0x7041fe92ee874b5c7467341c589aa073c0e2840925de32220e2c1cf09aa0e942e592170e3a0d044248c3d0f96071497743a589aa489a037c41b00dd01d603a831f1146059203ac3a501de02f418f816509aa01d45ec83a5017a0c7c0b28495066a5c7463044959b26339c227822b2dd24cf43fd4075817a0c7c0b280ef047e0d1c6c98ce72d0e15242e5968300ea1c8c24a8cfc874b03bc05e8165063e13541d2876117b32f6419a92e3176d2f665ec84eb2d3a533c6444bd997b22edc2e594ce8ec302f40b2831f183a54543b04c1d81de0e941e3934c8ec31704214810f09aa15a43b0841d18f24d646474761a42e45c42d0845126c10e9605e831f02ca03bc26a93b1083a0e949609438874b5a0c63c422b8b8217ec2be40bda6860c7c0b280ef017a0e94115818508a2534c63043a5817a4d0c18f8165074a06143b084511b2631823b0c31f02ca02f41a681650e135c74681446fae3a33f2037c1850e1617042fd806f1cba1c721d2d71d193902f69a1831f02ca03bc05e86f526660e940c284510dfa32221d2c0ef04571bd499994b6817b073c05e934301de0c7c0b2810f2a7e1c24a3588a3030a11445db8c89012e15c43a081710bea1d840c28451123a246c21d92170f82164c91687af08de07d41d283a1190e0394115836108ee133cb1296270045228e087946b0e12314c4518335183954fe9a1831f02ca043c2e0870928d6485ca8ac3350ec151ae2d0870b114502f69a1831f02ca0d1c05e895308761f04916946b01d24df49a98c9ca8d7314c5d18c60817b0c7c0b28347268603bc0cd83d328d6593405e8185199951ae077946b0dea4ccc64486fd28d70c7c0b28347047e4d0c07783cb28d61c246298c8908761c2c0c2874102e249243e0968d0f5e0e8420683611f4151ae18f8165068e17043848c5327331c2c90b5343a686059418f80ef27321bd499986fd19fa071c64483ff2ae14e669a1816501de51ac9cc971d179233f40b891fe9b27364c2cb963ea7330c7c0b29343273151ae9a1831f02ca51ac07754cf883a308e611964c9b27105c6c9546b8bf61704b8e9399179247fc0af946b18c14e66b7493b0a6871c54077818d0baa13540e78429268615c40b89249273217d43949710a68703bc1e9831f02ca066c9a186fd293735b405e8c88a68703bc0b2831f268650e4a398bdea8734ec420e8c88a7630d1c21d94390f8a165c9d8546b80de0cd42d0964ca8730d1c21d92170f8a16849d8c80308a21c6c33a8c8ea68710a407787150baa063418f816509aa4d0c9d8947326994ec60e7810f047e0d1c1ae8dc327324e3620697110be94d0e21487150e6e03bc1e39343269b0f4c0b2831f01de066c5f180bd176d4d0e35f831f02ca4d3420e93612686323a9b0c54f191d4d3618f8165068e170421d87c323ee5984a5552efaab258c40b896cea5c713ac6445227a58235126c9d63f1847168490b4c1d8b2e485a422c71727611d861a68c8e88df03ac25f971486d30b7cb494165863e03bc26a81650216153c23785970b82349c0b89729017231bc0748339024e1d5c916937d03ea0da4655446f863e30740b2840d0216153c07785d525c613543b08cab0e1611bc38e47618baa4b8c0e7897312e2043c38a842907ea1cdc1fb836d06de1afc34e876117a647fc04b83c70d0205bc9308c6f11ee4b14b5880e9240a02bc6c947618cea0d2c3b047e9854e501a237d2271079059666d88451a4e05940778171183a1754971831f031a1c548ff846f17a61fa4401871b0cea042a422c0ef183a17549718cdb0b82211499d8caa908b17040778c1d0baa4b8c66d81c7063e21148ff815f2dd231bca5580e918461fca422c0ef0bf6170460e85d525c60c7c5e9810b0a9e0d2ca1c8675108a17b43ad88350dd6138463780e9024d4b8e37a86fd25de349a60ec31f1a1e152407784d5183a4b049714c1d863e343c2a48c1d25c7349c2fd844f0dfa12343398d2c983b336c687831f01de13542e992ef0dea30745e984eb02c94b062e981712c6253ecb94446f8ae249f49cc846f2e063482913d22d26fa31ba746c40903d130762a485cb00ea19e4b4187231a4e1256422955924261252372c715183913ae2e981712c62489c4d2431f863e1b945148185148a106c38584eb14d24c9ca4e8e5d907a21243d787cb07420dfc21b46e58e2a03bc18f84eb14d217ec2e08e5d148a1bf4a3989f51d1a28dc2148a6f0e6e0d2433a94390d7e17b44229343106a13643724e8d863e13ac53486fd2e3a2912275c0ef1cba175418f8a452ab205c497786ff09d627d43c58e8d14520f2c385841b030a4b0451b840d1f4229bc1b083492c8d4b061e983ff06c60dd439491529d1b175497786ff0dea4d3c3a0857110ee21d40c6871524fa5b0423c91fd2e3a18b42fa8a370d3e103421483f689d70c7c52280ef1cba175497786f52ab211340b8857123fe28a420d818529a628dc0e797290bea29bc05c84bd14320cdc21d93550f861f142ee87e110064b0427586db0e35397618f8a4501de13545288e5d13ea3a34b6a8a68a31719242324e8d8ba605c4b1894fb2e525c9451b4e5d863e291407784d51cba3a32246c5cb09193a365288a69030629ba72eca510b96174c0b892ef2c621bd4a7d9227134a28a4385841b030a1c7441e87af26425caa4d2c18d078e) (q (ReplayFast.packedGroup 6 0x24c41d81c7082e5c94adc9473085e1ed41ff971d074a409c37e87c11096103c62887b70bb6598c60155b9882e071c2e383a50f821f2491692f103e6182c07285310292050c06a835890771ffc41d95b90f6a326c64f8b01189156e641d85c7276e51cc0af92c30b8e2f1c67f8c5f066619d4b9e841d0ede2f5e3e485dd18412c068e492d32e792a46548880e907720ec35294730f6a249a4c2c0c9244a02da3a8cb010ffe1d444c38985112e3064b8e86fd1a891d4620b81c70ffe171c3a890eb2e4a2f5c04883a50f821f24425922d25e217dc2fc81f30c1634d407285312b712f5e9e98bd696031ffc6738c590b8e1074674973d0f8a213440185a1264e4bbcb348ce48ea31d4437a86fd2666351a57ed50d0dd12a4641a9522912f01bc69b47ff95221ffcb7f87ff1522225a54ac2790971225e2e7806f27de55dc192815f01ae4dbc6188c8126161f14b5c47ff9522225c3ff8ad5038e2ae4b74806f15ee0ffc5808a95086a1f043e2922d10064bbc0fb80e501e247bc57e4a95864e0cbc2f1809515291ffe54896e90ffe225a9a3c6d920391ffe2e7806f2c421ffc913c17d26aa10ec0e087c527564c2c91347ff864e4d1c3ff536b8dfe4daab7fc06f2aee035c57b558f848e563aa9fc3490cea54fa580c6f50dfa4bfc5805621ac8a33baadcc0d702852a4644b8a912b72171c9f79577039e0c9420695e301ae0324ae696212e721f2442692f1030a47249cd85f915862bd438a92baac43073c208962107ee1c54b7f8736ae7310ec14a8abb2d722aa2b10c41b2c4156e644b8a912e72105c0e385c7074a1f043e287c9109a212c916880325e205e42d092ef0bee17e40f9860b0e421bd4072973f0a6256e41e683d1012a050cb9d80d701922bd444d963d249156e629880e520321cd481191ed0daa56e2b9ccaaf083a171cb9c8ad70f92213419b92f10b42485c8e4939b0dea2b4c2fc92ff159d51ae40a87cb07491ed62e3841b28ee51ac1c087b4ae831cd481a573f81ca112c44493fd01e22272b9dc2332c455ce6557973d15ad548e33a83490dd12a462e388972a462a42b9bc21304220fcaa91d3ef039e10340af936f26162034a7985dd296610441fb83f502aa527c63ac5712aee03241928840952359145484aed808a5a32548c17d0b8e2a44a79965f23921774576841d268652cc678952319fd2bb62e38a910c164724b2f8c630a7e316c62f8c5d08ae4bf2574c40f2c712a462e3880d102a4c2c3e5936f02be533454896b92e7a304a548c5c7101a4c2c9b7815f299a20543e58c632de22fa244bd73b2e7231d45788897159a55dc192840d01ae2a8457484050686152c7fc813d2055225e44b88990ea2071c20b83ff074a1bf495987c10f8a1f244258aed0b4248b440192f10bf215c439081f30c162ba454880e50a6214fc06b8aeb0286131ca7b85f498eb5ce4b9b93ef2aee057c06b936f26161f14406965f1a725cf463a5737ae6e05f43b9922d26161f04404936f034a597c305815f00d614c4b9f80d703d6052c1fe832708795cfeb228ce0ae6f05f495f8ce92e7e53cc2ee9737272d5cfe406881526161f2c9b7815f299a5bc4606573d883a4b7ab9dcaef00de34dc06b95772c8a339ab9cc5c70b9e2bbab9bc41d18b15cd61998c6c87f71c542148737078a47ac1fd448f88e214cc2475733831a5952b98c15f28215cbe29e926b88e203c4361926a8fdf1fbc3bc81eeae5709f4b93c27902955c8e2668526ae3f157c56f9715a9622ac2b82c53501e2535aa34c6730cf22f5267cd4690aa214ec67c546999c614fc6744d518a7635423fcd2f10ff218142be853128d15c0e38593daace3071cb388aa8ae0317cc0f356ed8f161412b71c6a321620aec16390c686a711c41a9482b8be647f42318500904b018c41543e7904a0f9aa0fd41f0a015b6620d818526a9571602080a905be5714150522fa45e07ca5eccbd9086d5b5619a8128ad9f154c09556cb883a3122b58c4610b215a1e263855d0a0559fe2a89374ac97057ca494817902e592cb2489f6acc34d7c21e564d814e134ab15c77703e150a62999428ac4310745565505883a03c419b9504a42348444e0833713a1584633c871aac1b115caac53af8812502a9a2c5f3275d3066ab185d302e255640e681cb08c6008c9a28c18ac0f115c2e89285010212caa9fd3950e35533e22b9503296f501495d549b90960cdc21c543982e2556427981e2a5771d04b71963c8f6b1c2c0c283a10f6a4bc495d9438a92f106cb3b9215086d51aeb3b883d108e48b49789439a39a17749cd540b81c2079a9edc5c7292d4f4e37e971ca7635b643e253618dfa1c6a935c6e924d6144a9adc2790d0d4d360e09343883a0cdc9aa5325a6b62122977c59728152f665ec92b2a5c71c540c687370a3616e2913c15f26dd39762d093d29b2703a47914c8782fa07ba60ec34d14192f663e288a38b2e5c123b0c41d26491c8e1a4843c892b057cb0d446f883a2aba1d2c41723bd0c7e1a3843a838b104421d41658a6a4f6a077c5c728ed02f619b8a1680eb10240f2406f81de01bc37a9333017a01d46a2831f02ca071467e97231ad907161e9807501de01bc37a9333063e05940cd949a80eb1bf4037c0bd063e059407784d500ea1c2c20d818508a201bc0e283a50b961c7441e884908de48b43e593cf086e) (ReplayFast.packedGroup 6 0x1bd437e92f315c1129e2e3833b094e2f3cb2f880d26164dbc0af93ef299a00c43b986a9204a1c9c81044a78b8e0cec33a901f094e23a40af94cd006256ac81086a902ce345a253c6870e824d3c93a86851f7a1c4c32c865f0e6e3f4c20882431ac6385c0af84a7255d2f2e19f96d291d34dbc985880d18ea472468b4773870e0e3c8048fbd247e088c005861306f11c2615a8fe688df0cec2d5846e8b6b01bc68c45ab8216346c06b957719ba100c01884eb8b56158441d446f87a22f5480b840f0e5200c481282170dfa3ef4694923f0f1605d42c8433b88de16d42e58483067601bc27586730e122f7c9f79577064a05c406b8c311aae32f420286fd292d1c2603788e912aa25646778c19152233f460886fd27625bc2275c06f136626c46ae8c1901ae35b4abb86fd0e110cee23785b50b960cec95696230b421c2c404880d102a48b440187cb257e4f54b9e86f526661bf462f8bdf064a5bc4601433b88de0cec2da84eb0ee62f7cabb80d70f6a32fa3b9c0910b96120c5e58a910f6a4aac3b981c7082e477cb8e87c90dfa4bc4664860b078e385c1ff848b1cb91dce67f8b9d0b421dca955c5d302e25564b0c943b08c624ec1ca4bcb99e25c7437a86fd26663562275c46f067616d42e5848309aa15142fc956b101620548fb87cb09d62f7c20693ef039e0c949608bd702be0fd4a4c8411179630fa275c5452ad620543e584d509060e943da9635193e13ac67f45ab81ae5694a66840f0d7617cc397850507c7011c1f145a7a756164498081cd039653dc23185a70b56008c913c23300d131d6b2f806e88df11bc20693ef2aee0c9401f80d711ce10a45eb931517c52f5e0aa965a91cf55dc9f7803f039e103492d83f702aa31d40bb446f867616d4237832706aa2f5cb7488e715aa5c8458348e780de172c91388e697af2f5c2d0817d255a2b5c1d283ff038e105c3e0884b0f6e176cb384bd78b9658fc3b986730aa22f5cab5841d102a2fa43e596f08ee7318c609841d109a5ae2237c5b50b9611bc3b98ad5160e071c20b867328951dce237806f0b6a172c3b988e72dd2489a67cc2cd20051dce3b983372c8a31823b9d6451a0511be19d85b50b961dcc23783cd2cba3fdc67c92ad0b421c2c42691df157d11be2e592ab08de19cc56b83a507fe071c20b87c110963fe43db85db081e59c2237d38f08de2f5a955c5cb052a569420796390382072c95586730aa20cdcab58aaf082e4dc2955c8a9114e2b5cb8e92ab0dfa1e4492f8b02852b0a5455d832915514aae57f83a50a761f24978956a8ee70cec2da85cb02fa1dcc1e68ff719f2358c426815f086e0ff40f281cb06e60dfc8044cf9882e106c2188c9f202e0d0c2078bf88ee7172c38a87730822105c20e873718c61afc33985512ad62bf420b841d18c61544485890d0862592406a95a5299a103ca7b815f2056050428e8cf88ee705f42e584831ac621340af843707fa07940f581c1039a072c06b80d3272e1dcc916930b10124aac305806b298a552ca8b8790ac93105c20e8be90686318a67cc4831ac64dbc20b930b19f22034ab556238aa2182ab10c4011ff1556e328846aa7270f3480c4d63a9664dbc2ee965697c7073c192967297c3132cb1e4bcb880a10da473d62115ed1efe3df878e906701bc67747ff8ce64e4a19dc5b506762f7c1e5883286770cec3ff85b50b96120c4738be31792556c474c1c7082e512a473c8e72ad6203440a88030f962f2c9ea88e90dea105c99986fd178d2f2e1d28bca91d320543e5843b0b9619ccb248d6326e1239e2a8854511ce23a45e58bdd18324f4c5f0561f80de2f6a9b8c809101a48b4401937103e1397672e843697af1dbc5eb843a984330843e4544b87fe477c72ed2b31cba1f1299dd33b1019508e06c86bb2d0d4cfe022923e9523035cad294cd081e1aec2f9816f0e5e0f8c282433b8b6a19e4241833b0d0e407c5ef83ca867716d433c84830d0e2a44875938f065e0cec5fa83ff081e40b2548c5b50cf2120c34385cb267e0d248008a910822508c3b74d6383825692548c5b50cf2120c34387ff267e0d24800901f07961c540c685cb0ea21cdc35f8a9100de25646b18cef0dfa306467e4a918aa22a44ab5533f8b6a19e424186870b964cfc631832f0ede4004a11c1c12b4a0d6299dc80326c11ffe1e885b510661ffa663d1dd0e5d2a5e2ae9422912f5b5c567483389061a1c80f8679064a1034419858e8fff120c34383d1203e19cc33c8a972c8a2f2a3b8d65f082e4b74ad947518426083c1e245b58ea21ffcabb80d7267616d41fd88968b6b1ffc3a8933b198e0feeabb93ef02e2035c0b785d5081a073cae680c902d24a14b0f81312e5a0c94af185b5258a2a7cb1183fb2cb60f2c1fc826729061dc4b5643fb87520fea99dc40d039e57349f795e32625331e3ff87512aee035c9f7817102be2f7c66387b51961331e2e385f92736202c8fb87b5289632ca5efd577081a0c940e784290e2a37324a9c41b2d9524e62e086fd267520ee06b95a50d7650b23a8c953107601bc3ff875117be534cb8e8cbd126e24e437e8c19198d2f7e9db947302e25c7437e8d6d21d62f7a4a9c83b00de1ffc3a8809312aa33bc35285e319fa0c9c2e086fd1ac651cc64e89532731358e1938d6310921f2cb74843a907720ec3a855b9865e10ea41dc1ed0ffe))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac6528c1b1a2d08ae07b83fb0456171c19d85450bf258d43028ca9101a1c2c401931d1a5103de1fd822b02f60cec07b8d170dfa13acb088bcf2822057c9d685511a3513ae2fb884725e2180c68d40f78b8e17e411585450c0a20243f283fb067605ecb1a896d12de34a42758bd12c3250440b7816918da52c468f879101ee2612275d6351a5219cc2e385f90a8a18144078835101a200cb088bcb0dea00c4207872f0d465cd4aff43fb8456120c2e3817b06760fec2d38ca50e164b0427595d319a9169e2e385f904561514302817b067620342e381712cfe1dca275d33126650fee0bd85d30456120cb99422b867616d419d817b0456024c68485f90122258c03e8089072a13aa115c17b067608ac68483fb0b4e329438585ab173a345a2d5c9670d490fee19d8d1b02f617544b38bcf26d2057c1f386a51a2d0f9e2e385f70dfa521cb89422b82f60cec1f385a70b561e740bd85f90b8e0cec3b9854b0c0a20243d7822b02be1e849d688f507f633623d0d3ad195108ae2e385f90a961814406880310121ebc0bd833b2c3608ac0bd870b06760fec47a932719b108ae4068803101647dc65486fd045622ec38d479d99463444686870b0dfa414a2d5c33b02f60f9c2d385ab02f605c40bd85d306764c0437a877320a61c2c49586a48b57328c688870b2cd2414a2d3d4732c32504468885d302be16ac9d68d0c87cf17e419d83e709d60cec3b985c70bf2152c30288090fca05ec2ea936902be4eb40bd85d5067605bcb9688e889d7171c5e68d111a1a16ac37e8605256a5c4a248c54b2d0111be0af93ef19a50f9e0bd81ef8ba605c49b441918dea414a0bdc46f0b4e0cec0bd84eb0062035cabb81ef112a224c5718acb0b8e064456d8561012a178c0a18ab1064e0394211828d29ce2b0438a83e715c21bf42468adf0a7e1b0ca3383230f422052246c5f708ee131c24887f90d7e1e7c19143e78ac215c42e892e71055064606b833b09d600c4339855107ce2b842fb86fd275a519c246815f101e11349d588350be61414351819087cf19cc19d84eb00620f9c2ae8adf17c22ac21f3c893112a035c415807f0286052c55880fb064e49ac56f41ef867605ec275803101ae55dc0be81ef0ac202542f18143064e03941f38cdb2dd231bc0e381f7051a1dd43ce83230d7e1b0c690847709210f9e06b80950ac2050c072817d2aee0cec58693a919b231b40e3840307cd07be2e7833b02f613ac01881ef1a1e19cc4738d2702ce1bf438d883f108e47dc95285832d8a113424392fd18e9239e275803111ce14c42ae8c759a422f8e6378be1865a49aa473c97112e6035c415807f0286052c63780fb064e5cbc69041ef8b9e05f406b957706762c3447385310aba182c404880d101e48b4985883526de06940af806b275607040f881ef01ca05041938be10ce64dd437493111a3d2f86669842318cd239e58680d70676239c68686730aa240f4b95901c961b17dc0b386fd1751239e2e7833b09d600c406b957711ce100c586860b20562034395930b0a064d149b74b0d8aa214fc4b289631a1620ac26394ea91cf035c4a28cd3128e19cc2a8882b207a407403f972682f70cec2da85c702f62b742a595211012202c40787af0fca47dc41a8b0d15b602544738ae1275a1bf40af822b299a113401886a9032219ac63a419183221baa473cadd0ae2239c56588f515825c7c38a87410ba215c456e8893112a2ac4a58967515bd2c3619d85b502f62b742a585c72a4220243f287af11262254339963515c215c44738acb11ea2b04b8a8adf161a00c4ad294cd039a072c0ba8790961b17e435495ff03230cb4558417b867616d4586817b032123a668f94b118d906462e3833b11d2057c0b393ef1a2e152c5f0417b8ae2239c0bd85c70a62182c406930b10064d3c3a085d102fa0cec9c8936f02be533492492af0062496437a86ff092e1c74382927d17c606449218e5d8e524f9a5f1c15f079a32941ba86a92d1255ca0bdc57111ce0cec0bd8213041a259c2fc854b201e3f0c1c183851751239e20693ef064a2f8c4738bd682f757bc3a085d10ae2171c19d817b0a9614fc66a8d1529a611dc65295d10e2a516a0bdd34f0e821744305901d101a0f34985871526de057ca6692492dc205ec92c872902b64f9a586c33b0b6a2c342e3833b0b56182c406930b26de057c9f7940f17c30cec68b8cd90bf23972586c33b0b6a171c2d5860b101a4c2c2d585c726de057c9f793751a12334c2fc92aa91cf10a447345ab8aa2152c68445a788de0cec97c8d2d15ca05f419d84eb0062035cabb85a70ac202540a180e50b56337463881c707cf108c14681ef258e0f9a2d3c5cf06762c345f0860b10122034916930b12ea173c0be897701ae55dc66e94d3038e4dbc65681ef02be03940f587290b4d2f864ba8be0961b34a437e816716192f86298897701ae3444415853b00fe050c07d8d22905715c406b882b27562f842fa53158a76348a97cc33b0ee54aae4168c669cbb20b46364c75ae3e12d25e1c64924e11dce0858d1a894f073cae6446f88de0f44253833b09d600c406b95771d3a31d40188bc30806405c394872b204a408437e8773059a2f447ba96911f7931d619f92f8894f0cec2da85c706760f442538a8f15ba19d42fc854b203e4e6c80e86870952128440688032e26) (ReplayFast.packedGroup 6 0x1aec207872ea9cf105c96d425583ea07cc2cb82548b4f1f9491685a682f71dd40bd87eb0b26144a3f7c6090c1617643f753f58a824b6e96d880927e94e969d295b2a95314dcb2753ff8be64ffaa52c5bd2951239e0eb88e68f3b16f43ce54998b8e5a72a4bc5bf2c09521e2ea96148bbf1a7cb6140538bbe014aa06c5cf28194e8692f93a0a8ef1704a5252cdae6e4b32360ca17140a0cdc3605469839e10342d7870f0e660fdc1fa92211756102233cc1cf02e219e29fac0eb0a824fd430585dd0bb2164c0f994132d511fbe2cb87eea8b717743044d8f883a03a46c747ef81d61fbc2885453a3de293aa25c405087150d62a092daa83f154cab553f58a82182496d88088813073c2049566a7e31bc45d553d9a61e182a9d8c2fb24ee0bd275bc2c71d6d4ea69be92dd0c114e3e0aa96aea6eb4c3c8e053718c8a46f20cfd30d033d4daea5f952f0e5d4d3e0b3930ea697035cb945345a97a5ac492c53318896111c2824e859d0a04747a0531d8aee15d41bb53178b5a14a2746c0f11d194c5637a8822a6231724a3b45ab8ec64c2c916880d2621143e592850e83df16ac0f78d108b5715442d55311a9e617749cb52f9802e007422481030a514b6e3f2922d01d607d40f9859f27e14b1e2ab926aa5870cd451552c1a73e4932471c5c711c54aae0e785710bea1034ae695e308521c5437283f72cde5c449b5944103862102935d2d30c15498e05c96aaa43f182c406930b20a5433e0749708a14b1754af2436980820da2829c5c726dd3a3620e81f49a4f1074adc4d1f870e0e82662c0d50ff132ae2118c94994f073c1fb9221255216bc39b4c758bf24fd409f4be3883610ea5f0c53f14c12f3635d82fc9797285c2ab8c8a952b100454a4ae38ae6498a54bc17d2c7d2a56194843895230d3423749ff8aae182a33cc6792e5126168fe85f491f323e451e85571a2125be33086cc92a7141428384c70acd23e62a98551148d23a62ba870291cf0db4b1348e58dfa59da471c5f725b522ee283883b8b121cba3fcc1cf1d191e862e392c319911e762fb857c8f23105c4a9437b8aee15d41bd4773869a0d04603473f8aae150466246798ae24a1caac45eb8fca48b42f585e713fd18065868c8a8bcb154c03993d88bc7171c33996230aa22034b2593748b6b1aec39745b38b6601a22d3c0eb11f2118e2cf8512827f071c09f4461898e156c60b42558bba1812086c461021905ee3ba922d0fd62024a92413f81d2514a086c4c9267103de12a8500811305ec086833b01ee0fec044807d012204fc23181ad17a619e42418a91006248fc10b86872109118e4b88973269504fe231817b021a0fec07b833b0f3a16d4048815f0b4e51a42418687035a01f40448a91152e00c40f788bb0e7e4b14265941f027e4eb45e8833f223d16d6231817b021a024403e808907f603dc19d946909061a1c5488a97275600c491f81ef0b6a47f44b7896511c916d647388e288c705ec07b933302e2035c39481ea821b03dc19d810d08c6349c2da85e3195516d62da833b02f603dc086846307f634b4339941109062a440b78031152e1dca2dac33b02f603dc08684631a4e1bf41fd8d2d0ce6120c3438bd32e2620fc3d480d72aee2a4466d80310806085c19f839702be58a49d581cd18de21041ac828d219d118e07b833b02f604344b88973183104362f2815f08c604341fd848301ee05ec19d80d72aee2a440b7879100622a5c2da45e588c604341fd80f70676035cabb93ab03d617cc1fe87a10bca157439585028bcb19cc2e586010ff232a468f8cd9030a1c2c23885e48ff3172c2fb86fd0ff2211c9ea47a181ee035cabb833b195a34a449c8cdc8f2314c42a8814301ca1e82231c10d07f6120c07b817b06764efcaac933302e2035cabb8a91088e1184231924303d600c460c92590e5a0844495894506c63b2a086c10d02f650440af83fb090658642e980f706762a440b78031152e07bc2dac5b50ce61cfe9d68d288b6b07bc9d68d291a3e1e4463641ef8aa24c52086c17b03de0cec0bd83fb0b6a14c447480f70aba120c06b8a911076001c004873f03da04324b2c6fd28ce4ad4b0848e997aa2f4437e9467101a200c9ea483b82f603dc1fd84831522035c41d873e91cf185c314896d0e061bf410b90a4907703dc2da855d0a620cec1fd946909061a1c09b883b02be4eb46948c6d1a3e0ccc93548bba75a25ba41dc17b03da4da4a66921f247e560440345b581ee035c2da814a90572c94ab6479d81ae03da3c8c53d17c11dce690853d17c511be33995fe87f703dc19d83fb0ee611bc6558d270bc724e466d848d81ae55da237c5c70ee603dc237856102f6024c1fd833b0bc6035c41d83272aee050c01880e50f22057c3ce85f70f424eb437e853f0b0247dc41f9677192a312c6538423051a12323d0ccad29ce33723cecca929ce33623c8c5d5012650d49b4936315291dce0bd846f01ee024ca3985610bc616d641d83588b4f25b447183e712e911be1fd833b1a1e34342e385a719461c2c37e893908de52922d3c33b1a220fec686817b01ee343c2d3815f02de4eb454b85ab8a7e342a2d3c0d70dfa343c2fb85c728224eac5e685f32e261fe442344eb8be6078a1fdc17b01ee58340bd80f7067625944b18c18845716c40c5931681ef03dc19d8d1900de03de19d83fb01ee)) (q (ReplayFast.packedGroup 6 0x134e34d84d2a9734c2ca5c56b9953e06f2b59c0d703924fcc0f156b1ab6602245154c1998321a94b1855b3993e56cc656971d0dea1bf49998cc8ab672b1c8f38caca20b5c0428250fb8c6656ca861c1d508560fda149c6570d260c541494f69a20a0c4c8614e059c0a3d927afcf691ec212247034e059c0a12247af4e47a1f6122472350938912424a6fdc02b1bf55aae7f08ff905623ee2b54d31d0be947ee04b91faa83b062ca0e4a95882a2a52b52d38b27355a8691d869925360a8a3edc6750fb55a3e2ba8378ac9b057ca4e55058bf65b7213dc68704f209ec0da53af839e4ebaa34ca491a620ce46395453866e0d3450e52c399260cd45394c1da586307240bc16f01a6078a19fc34110f50cf640b8031067a2f541a289f0867b0cf419f8a4680eb073c03a54378162041a9fcce9b0222384a3c8c791248e2d1420a8b32a48f104c20c8b34a273105c20d8bbaa26f029c53585f4a26b44d489c86cf226d031692380c4a6a71224abf530583164792915d64d0be9423e05681c90209416e82d8fb8a0f30aec82a505b9fc20acc74d4fa58dfa02f2536cc57166e1084625496f87be0c441cd8c48845716e4900896e830f061c1154a6ba402145c26941f983f25aca534ca69298e4fe48644a69a0d6423c157905a949f03440f348199f4a2064b524a43871641e251ac38122b5289e83f838522a5285e137925293c7008c93d968e939b0ba486c476f807e50da230c54b0c1102f65218a6d14d602f4513846114d2171c527939a817b29ac98288150f9602f4208876f139a285c9e4973d13c51dbe0cd922b146a02f4208840d039e1dbc92d522ba45602f605e930588c229a49cd85c714d9118653485f908c130866108438a4d7172496a939aa457105450b4a59883210da230c46114b12f86033823894c30cdc20a8438949f20543e58599142d28161ff930490e7062c04291fa8edf0db4a4f40bd902a1f2c05e843a8d831724935843688c329b45218a1708c21dbc5138a4f10e6281420681cf08524e5c535835b0d81281650b8a43140a0ca451a9537051a1cd41ad90ca90e721cc20a841d146a278c2069236949f1dbc5138a43142e118420786bb29d6038439a8a4f082a107451a89e3039e109c2049649279252ec9b98106949f03840f381cf039a28d48dd82fd2ce248ac806476f9486285c20c870b0ede53ac53586f5066e29a42e392168edf1dbc23047b1839e48823b7ca051486101450b832908320e641ad873514d2446c07783cd2792278a201c4030f61118650b8a4328d228d45348a6d14d6171c230941713c6071c19b841507fe4d4c3b7950501ca19cca298a6088c3290c5368a1714d629a4513870b0b8e166495687c9149e4bc42308be10c1551a63729469144e4c0c4f18a690f6a29b2a2fd45f0e6d1ade0e48ba1098e16b42bb85750a4e14a4a20810101fe1adc01180dd0a054f3e3bb93cea8931104a2455f5abea405ab4ec65f24d95a4680b8f75071a4092b44c4d9090e114ab40c2a70d7959fe1d482368ab31b442848558aceb0e0c1c38fcaace33fa481383d507be3f9ab03c6432d413fa61ea83d91fd1555e7fc82411fa9550eaa19557059e0ae475744a989521a1aad6c02b2b5a01e23cbc78f0f2e0a4e117800305254c8e2e69322828f052c0a381e703d602340408152a80b15843a0950308ae50140b696072c7959be02b94f4a7771f848fb93baacbb3dd49769008aacb174c3528c192ac923de47b8568acb71934a104349899a14ba1a3c349068e0d2c638434994360d2450856538026006408355adab5a0812a4ac5c72929593e3c592750c8a12dab25c5932a8f551c09356499742131c2d785030a3a1cda417c82f1f7958fe93b82fb247d1c662e386730c064ad438c41738ba605ccb2956298dde0dd29ddc44f292e4eec27256158392176414e92d90b624882b08c735200958160278025022201e2ae9c62f0caa122c36d867aaad318cc3e684530fa21e229ebcfbf05523f9a75bc0af0549307660e8c5490733adc41c51e183aa4c0ca0183f6a2df4f5cab481930405456e8ad91e122dd26160da81bd02de16c40c58984aba336ac2fa55818b8e182aab0c03b044d0c2602a8309045d516e8349085049241427c2cf85070e42220ffc1c903fd3ade75b945b057a0afc77e545b9d6e3b7c16495609d6f0b2c16682c11db520e641c8eb71d620b3cab04eb7858a3ada41cd0731d7a0b0c847482f9fee093c80f45d9839256922c9c5f90a9a1822286c82f10721f9497886090c1617642c9850c8b33106496f450b8b32142c3ec47ef8e2a1cda2d3c5410b4e2024a2d87ee8e770ebcac040bb88821e243c687d10e761d2c22980bb00f15736005800907d60b74151862106f156e6012862f09c256ce2448452ab570b84b4a558184b208d2ab9c05f00c616e4ab6c1b10799552e08788f91a1e15546964fa59f4a3eb41c58f84aa4b0d349ae9478a5ef4bdc58f55178d324a4a5f7c181043210da5f6c03117de0cec5f489f92a2e2a645f6880b23ee073c20693ef2596057c4718bf0aa2f2fbc5f481cf00621ed45868be717e210a42b89397a4424e1e20683f697df00c45f7964515312fbe0188bef067627e25f7d46b17db171c9cd941f239217e45f68bf12c1a2fba8f3c417038e171c8f39397152e48b40919386a9ef071c20b81f2a9d7) (q (ReplayFast.packedGroup 6 0x110c1368e9502720d6a221d6111ff50dae7068e1304d6385a0a7c63908820144383881b103a207c933860d0e721f443a595970ada5a2487d845500f601e40c0836b0e1a1aa426b85c302c2049c3ab875b0fca053c28885e10886168a383c0510c72110433e867b2ba61aa487d94490f9e1f5c38392670e721d34acb807b00f206041b5812707421ecc3ac4e9d8c6e0abc15c95350d4656cc7fc8e9d04d6405a7b7c655091200ac31c95690f9a1aa4ac44e9d8d4654d4aa095b29c23010465fc2a7247d18dea9a86a3054e3edc7f286370e5a3f9c02082c524823f8231bcfe5268a3fac65f95351f6e1a8c1538e9d1ede09c41358e11195a18dc8de8c9e9edf3fcc31c8483247e088c00580450076184c3228f6f1c223fbc94187cf24ce3f32aa0c2a72a821cb2941c03325054d16a9a8fb724f30a9c9014cbfaa6a3edc93c8cbf24f254d47db82a7268a285c7f75345aa6a3edc153933f2dae3844a9a8fb7054e48f47f58f6f2a823a64adc87cf24ce48fc005926904463fcc3098fe51f9b0e1c7f1837707320ea47e6823180a219541258230a4f354d47db86a3054e32b464f8041247e1a8c6568c9f1fc20b147f381e1054e54d47db86a3195a327c02096d71c223dbc31b8feb24ae4d14aad4637854e54d47db86a3195a327c0208fe1297a3fcc31b92790faa207cb708fe4add31914a2756e1847e09641398fcd1fde195424486dd0cf549e601382a72a6a3edc3518cad193e0104a5e8ff30c6e4a0c24492791fdd5b5ea9a8fb72da609c47f256d3854e00ec91f56cf854e4362b65c27706ad5b1602c81ab01315ac60ef85f4ad5704f41ad5535856a1a8c38495350e523fcaa9ac2b50d461c241668e9903c20e3ca9a56679f7a0ad47f24e9d854e49a4327944f1d3a32b4135902105763f9274ecc9f04d63a72b31c7d11002114c354867a8e5b1cb474f8e9905723aa2ad9cfb71f8e0ae47df5535aa6a3dbaa14c64327e3010c234924924e11c269f882cb0e114fc67f882b1205d4f5e13b9391835a0f428dec1e11edd3f2e75591bd05663f2a8deceab1f6e0aec8de534fad3e48a40f152c1807a50fa8dec72b1f8d3f2e166872b1fe13aae7558fb705923f9a755c2b705663efa744d045091240ea664cfef056e40b265fc26b1fc91cb63968ff1056e40ba396c2cf05763f9a35ec2a7197e1af465b8fcb22de192c66491bd009200ec74482ad1ede3fac708811d0e5a3fcc2bd966d01793a2635e8cb71f9632fc744872d1d553a2635e8cb722de33240248ea3054e32fc32591bd1d1215ec96080bd06820d1469452c18dea192c8de966ca2df45bc74c82a91d2945be15f82ad1f6d3f2e66682c31b4b0ab47f34ccd9d3e0aac74c4cc9854e5a5465f4cb78d7a32fc7f08e9b05663ee415b8ff9054e192c8de81e3039a07247b8872d24b259b48038007009200ec7fe857b017a4fe40818f1a8d7b32fc1538cc9199a36947e581df196e499435e4fcbad560aac9eb4cb7996e36966d182a91b3d32de15381e11b4a191c309840d014e038c00583791f960aa465b4fcb9f960e1c7dd4da59ee20aa47b54ccd999232fc7f08fb7057a3f9c0f08f6f0e5a0e3c7f94cc9a94e32fe1538cad193e33246668dad1fe20aa465f8fc699a30e1c8094ccd854e0b041578fb71b4232fa664c2a7195a327c7f090031b460ad47dc8cbf8082501a65bcff5070e401a656ccad058e0aec7f04cad9fe20ab48014c9f9d363aa41578e9898ab4d3c8e442198302086260ecb1d273d301e0c0939096a71004b314ac7882e071cad94a6bac62119a34dc69b292d28ae9ee85b8927b05c42e981ba92770cd421c47a1ac4e535439fc62106e91ade9068017003a041a34fc081011a4b0234dc7f30fca50a20ebc3f307ee075c94744e5aa8e1822086c41d2ccd02ae66880ab0d6e3332055ca6b0b5e1a6c5a981c90bea2b1c3d08a2b19a2173c382893b127a33345868cc901561bd438091cf2672211c26692f10e7e182a055cccd158e29ac6688cad0f4228ac5868cc90d3e327c1ff85af0d362d4c0e485f5097a173c2d4893b127a4bcc980844d02be02ac0868cbe815717e4055854d2d4a202c40a87e10f96139408e843c8d3f24ec535893d0b5e1a6c5a981c90bea1034861869f267210ac92d8cd1158e1c3c2d48bab161a332438093008d3732b456387a10d3628aa535c7a1145632b460e8a6a8f4332b465b87a116a607242ec83cd1b4a301c2029017081a17d464f923b1fca0a3462a4f4f80e65b3a535ca6b199a32dc5638cad19a22c3466485710f422d4c0e48ba10e7e560440a87cb087a10ecb2183fd07fe10446038c9f24b64fc4ab34a6b999a32dc5638cad19a22c346648571079a1e845a981c9197e15342c988150f9610f421d964307fa0ffc2088c07193e31542fa83f7052e1cdc8b795fb14d63d3c18c90b8996f333466886b78b8e32b43d08b53127624f49e48411196e28acb58843b0f924bc430585930a621cfc35b8cbe996f1e845a981c9199a334449d893d2d6653e4ab18cbf196e58d466456b1983a32b2ad9c16729651e866668cd1011228acad98cbf0b26203498596b10f423322b58c5c72d6210340e793ef2596057c9b78ac6ab67334465695b319925ac420693af0cf25bbc60355b3811228ac3d0c7a127de56ca3d0c57902be1e82b61c0b92aed1a6e0be845118a9) (ReplayFast.packedGroup 6 0x22dc20a92de931f27ac46d498781ae41c21d8c23d076217444d385a7114a18542e78ac711ad0ec62d3887710e2007400b8715246258dc46b8105082e03ac78f83b11e45260eaf088b892fb104c38585c70c162024406922d0f5e200c9858ba32cee188c0c08d1f2911253e20991de9263578442b48c78baa5762454c447089624c4a7088ee8c2b169c4db823d115222b430a89af118e4722454c615135e17544db95e5128222a448bc413122d18562239559115a158eb2288a8847b169c438823d0ac618544db898f0b8a253c4569623118f202491692e91153578446f4615847a253c30a4883907e1ea48e846158b4e08f430a8ae290b3235c03789988c2b21c42b185c70a7e182c43885631012203491688030c2a226442c85a12635216695f8623abc2220a30ad2e90bc647e22b1c98b137626cc2e5853b129e22a43058809245a4ba427fd5e111b508f627f85a7250e08f44c589b3135658d44cd423d89fe55342b185a7250e1854438823d0d86244c2238673234e24542278918847b55342b18615047a19cca8891b2847b55342b18987130625f4a3388090fca21c4a6b83d30c46007430e8017054a244c366841529623da48cf88c7085a08f227fc8710b4e4a1ca4c84ff2bc2269c4678417038e55e419d80bc89ff169c94388712112169c9438ae30bee57842d3928710e22b8c29d94990c0a20543e58447089638fc2b384ff0d461aec5488417038e55e44cf960f10b12a4646d8a9110ad38fe19d88db0ce6554c35186bb2bfe0d0c4594ae38c2a169c71f95e111ae2b8c19d954910e2005c43b908f0ace03ac7b2528790e226dc4dd89af0a7e519c404922d2bc2237ca7b80f11249484e4928089116d42264c3908923f3578446350898b8e105c0e39579067621b25a9c41516a5169e2d3886912f6578404488c28b4f25dc43885a70d86243a2d3c87112e6169c57181c9118540362de91f89fd3409c7f4900c9f5b071ca214f859f5a54b41c28f84a0e3111c2259070948757acaa146b783121ada4d1d15b1486289a4d0c1dd0be9267e43d89b325b6236a4b5c5410a7e294a4a7c4472ab1123e909848e922f071ca3248cbac8a235a44ec3ff25ad21c648b88712bc2232a438c871113a59144b54917abc6253a438c9a112d6111caac899f13465784af188cb129e0cec8e48871101248b409f89169f5b54b47d6838321114a0e13a9560a4d3059c0c09470a4831c24ad95231832a58da4c0c5312bba260275aceb51d9a0ad477851f3859a41a28f8c2e924d1475e318848925053a9e138968c9993332475348e58b822392089c1131be147560c0950b261a549a8ded4f124e90dde3788376a2bb11445f941a5a972069287dc17d08a142ee985940ca037591460a44ef8bea13bca034ff3832a48327f7c3d12b0a0f0a7f5c18123a93f9607284e49f9b1bf438594769edf10548ef4f6b843210ea751d51329793a765978b310ce62c9a65bc15f2be130963d791d69043402499790168f1b11f4b12470f8e1e0dd23aac02b21f51ce685d824f215d1c362b085028e0f3ed41278fd88c8709347da46378aee15c42f8949e8bc3071ca5945a3807205da2b6c1b1035216e2288c41322b909ee2e18ac68443057ca4440f381e614ec9c040f3985614d461240558626015491880f30eaa1e3203dc07b0442599a12dc643284101ee110807b24f2406a110c07b0c6e0aec15782b92a6a1a8c15382212b6640a47fc826b2479088612d82211d4647c491e4221a89e088432891f284b7096c7dc827b1d29135e2dc83b50d0509ee1ad862f027204bc09e8fc30db6383478a848b04f63ed412f835884f71954125867b2b0e48c212dc25b09ae3a547e2827b1f8112960219287280d09ee7dc806b2be609e40f0827b094a4da226bc56d1ffa208474d407b8c6e0aec1579535054e3a7403d84d70a2215b474d96e9200115b61358a1704423a9a288cfb91f8a09e41ac44d7acce01ec80f863705761a8c153836b142e327a1b5c2a72dd1096e26b8fb91d2a383413b95ca80f73a7431b82bb055e54d4153807b091212141b5825b09af135c110923f007637c226bc26b04e2384a12dcfb91d2a383412d96ca8887174c979436baa6a18dc1b5807b090a122415d8e95054e0abc7dc825b06b50dae03d84891d3a18dc1578ff7139a385a12dc139027a387203dce9d0c6e0aec157953500f6096c7dc82211d35096e03d814e82c3092c7b7414f854e0d6203dce9d0c6e0aeca9a807b005600cc386814f055e09b41b5414f855e110c709407b8c6e0abca9a807b0caa178403d86550ada54d403d86551f6a097cb33407b8c6e0abca9a814f0bc2053c2b6953500f618dc15d82a71d2a3c54097835a80f708fc26b8e9d0c72110431b82bb055e0824a9a80a32462168c40d881d103e1f443a5845508a6135412d8511009e01ec39c81610e0e095c386ce9503c23daa383ce9703c23db212dc23f0c6e0abca9a8fb91f9e32dc12d810f2b36384a2d1c23f0c720a9c33d86a908a61f5c3a685a30bc33ee47e782591fed168e11f8511009e01e4087835a8adb09ac12b8fd28a23144470782571c191446130826d1f69135e31c87892cc61e3a0a7c23f029e3dbc31b82af2a6a0dac221826d04ee599a221cfb904e23fda0a7c23f0c6e0aec34882af041254d4153828f06260c54188814f06d6)))) (q (q (ReplayFast.packedGroup 6 0x3dd2974d017204a0e2c7de4bdd8be60bacb7649f397ba27dc2a589f297bb155c2a68bdca5c74784b48924300165a328f0c0452d3e184c93a4fe99fd259c48f083d71fc54b7607481c703e64b74ac052df81fa07fa96dc0f9258f07249d150d1924a41cc86882b31dbd32b619a8cab8832591a3e9c639248e1f4c3574c9f8da21b648014791acba3ef41c2902483b30a84a2a829f03b217d21f6c3ed2d7d166e6568c9e884b1e442cd8cab083e10945ab4cab99562d1a949ceb505760b3482c5287abf6080a927c1c7082e212c21b45cd8b9a1f7498593e08c5710ac31552478c7200bc2294dfda48e046c0918dfca48f384c08c8f1aa48b3ffc70e811d1d49030e3a4874f018548c631a82511d7148be6a5844f1ad9255e0128956a43301ec7548ff105663f1a909c54d19052c1658294ad0b7a170c58451e1ace2402a8d9cb65082a2d0a5facbf5082a304a8c5ca7b082a29da8b7c3e11bd71edc3e0491d8aee5a3a26ec4dd123a37aa172c2e51025456e1e992188e731864936430984920c22292c2490a4a0c22140c2810e72163a5e1c5710b5a16945e1918b007a12e226ec4db09b944be2d885a503794336ac493d0a16309cc11343098caa0c2282dc03d17853bf6185958e9cef196473b45a3835a168a757c3af2b3d2fb62448bec9cef15d42b9863f289937a6027811700f1379e2d285f49a73078401181df02b9156608c84d90ab11b1e32b95910f7e1b1a536c2ab1df928d651a8a6d1d920ae476d4a6d859e0aec8644a359dbe434415b912e944f5b8c85882ad21cd268eb719120924b249415f82c7055a418a492c9251d7a0aa47694925855e0b047574921857e0b1c6dd491d89c2379a26ec4dd1bd124662a985571a7124562b885f49227005c00e8102921f16fc9a048eb91d6153c2a58a5091d7292c2ab8d368a4316b429085f4916f22dc513915a916f28d44d148898c821c0a3f8c01100360074052924c8ab3433424392450fe21562402d51514320cdc53746b7a2de416a315c1d507e90e561058805072a03f49094395923a2014487862b1242082c007844b0892005c297852927fa1afc298855d122624544d9880f106a5c6447586b711120e54a66891902be509a35bc921100a243c48e95e1116e082c22593fd122626cc404922d25d21ada42ec4891ced201635b89251242247442e8557121e560440a87cb0d560ffc21e890e8d571aac4bb890f067221a2355c6ab12420cd443d46ab866e0d3442e445589121152329c62f0ca61aac402867a8b371e44536450b8b36142a8d3c42b23c12fb601595688c7b2fb45f945e58b9a179201ac0350c79467e2e79488a19b18e4b4450a58836491a847c987280940362fc900c952300745484dfb80d637ea844c12d2db5421613395b494cb112c53250718bde4ffa753c03b1d4d414617595daa09f0bccaa740b5816a5c32823c335065600c2222d26d0c324a4a029c44500a53da634e96f69ecb10a49714f2d8b92528278fc5c92cf91a9e29b86a69c7f09f4b164d638ba6595268fc5f92bbd2b8e2e48d62958f17ec9d94a918036511a532d2f9041526ce2e29622935717249b749a78be650e24cfc54d2c95266e3ab875b245a203c12a4999869a58ac21c8597258d1e161a696d9087617743e492f128f118f631e87850409263e021846d09fa53fca1f4983a10a092c828498185820b1c74a47398e722604a2d47398e7241424c0c241048a447a0fec5f50b6207f24bec53514c924d6a9489cf160e153c57b44bb8422002400e80af097524362d885f49153411c45486d30dae4112454d0030d9e4002446c5d5011e06da438d04f20ea0c6c79643518f4a0d423fec613274d131698f85b726050f6e078841d03e5082eaf184c507b602241058947098a21c443289590a824b6c20e890c898b578410584c48d6f578c486461580f6400a2ffc5c90b324b4ca8f45a78a6a17e42ca859d0c0a2c9498444c5abc622fa23ac33508e7106421d43fbabc222fa1edc20b2bc625821d8d2f12a3d08f687790cd057a417a105c20b047a0fec239810f07b607b485283b088e70fec1058615047a11cc4f588d687f7082c30a823d0b4e21c41ed83fb08e701bc43b898713310fee1fd94d301550fee07594f7245a1f040e3841700de150c1a6960f245e2f8c05c88a887b7082caf088d6841718542d388710b8e263c10589a707b61adc3058809102a1f2c1fd899f11b6215c21fc34d08750fee9168417174650d443043db934e171c3058809245a0f6c9748ba311190f6e4be800f0042007400b89828417263c30a85c70b4e08f42418871021e0fec4c3893504165604b4c853f1335082e2418447101a200c985820b1302174495792f302be1bd4977950b0c45082e21f800f0042007400b8623130617dc2b588150f962034985880310121ebc2e385ff0e16104c2b7818108ea52243fe92d70876082c1d0825308e60f6c262924e930357844674935930e171c223955901262604af6866b13562034401871b0e421bf4385893493575484a338994933f003c010801d002e104420993c91171263e11e90a50b4e21c44c789a7133e188ca738854933f18542e385a710e2269c3058809245a4ba44cf49a78a8214fc43d499f89fe18542e385a7133e21c24c7c8710b4e08f430a848307f6171c4c7899f8a7e182c40a87cb13d6) (q (ReplayFast.packedGroup 6 0x551e52e8551149550863249420aa8708fcb4e40c1813e03029efc5c327bd550628e9208aa6b0a9c0715533806e5a9a1afc2a706bd5176a2e8d3f0a8e354aa96c54714b5549eb0f8be4aa2b01bc52d516d838e45b2a88c6990bbe4a6c152550f82b617d27a5cd051e963242a7fc4151681276620a89d8a747177c2fa50d195ee2a140378b089f1b43447c682a9274553d603d8f7ca9e301ec81754e7857e3efaa38d02f28e23efaa3dc2a706b551a610b83969dcf3af41c28ee6a8a32c7c19b8b2e9d9f276419b89e6914310dc76787c50b4222828e8c0e9191d1efea7391d08d271a4c0288657062a1b1611787bf0d894fe6209841918c14eee15382a9055a3efca288e9ea72f15c4b60962f0b714e56309950e984b309441e4a998b322a625dcc33517714c9620c8aaea48f4e54b3b52158e164c9438e432f865e0d1a8e7d48107ed3b3e21b9215239d194e36786528ed71daca3440a3835a028a295cecf0a55156601585588fe300243f844558c661152918c0292461483e27092468e77018439d4a9180222a42144c5fb277502ee01280ba84ff09fc14441af839e4e5a051c1af241d01560518054822751ec9fc811702254c561e690168d8f0d3498a45098a120c6c36354e78826106450754e1ae7a2abaa6fc1d5084e57ec372482b90564fde25f93f68eff2e843bf516d882e58aa7a5c28d18890c5e8b690dd062e3d2aa6cc49b0135535e0cb823307811e1620d87848b8b17149cd54c782fa4aca9fbc53327ed526e20e949aa3c7594c8f152d5a5aa164a592c53529b22c9430454b98a52082aa59c6b52a6552b620e8329184152861948614a8e30b3474f545b883224eaa04c5070a061164a044be18b72199c5f0545397062aea961c415184109fe107820d04fd30963d787b718491daea2992c288e311c4299876aa8b3516419a834117ed516650e83291415513651d841514390d4e29e8352a8935984a4454478c9212d2a21c41d1ff550fe29f9364a8731c5421695d6a86f50dc98151319e7e44c48645437885616dc5d354359f9e40041258e12a80b0bdc88682faa7ff0bdcb7282fa8d9b186c3665315866a2d028e8ca1f082a28321cdd153216a0e6c8b14c25873a0c041f047a782be4c522cac36323a251f43d385970b2a30929e7c41b279d4fee0769574a7c32014b7c46cd8c421b329d4c419191d371e20c8dc6a7131074647535f8f8610ca9aec3370a961ba26f5d48926be16626add3892911355e0e981010045354619a85cf08320604385843b195a485c3e2930b070e52223aec75d108d34d693387cc9a2f13343504ced8dba40f257ac41307fe0d8c57a8434932b171c4ca4cbbaa4a10dc2ee85db15e931fea2c89fe985f155c9d44b83882a24ea57acdeb07c9296639a90308873266405e435381e20d4a205c40b0b690cee21c8b830676345a4cac9ff13274b4c21f44399a2e264c67683ff0871264e215899327922bd24c9c99313d632ea4c9cd171ab61c2c0c0842b08720ff492d8361132602f46568c7e93270cec5c184390bb230ba21ccd571ab60cec5c18439017a27ac65d8c7f083226544c98a5917de1f2457a92f1031253e4ac096031aa234d26acc34d26b910e66ab8c7f27c233b420a833508721f249788d5b0b8e27fc6ac53e1866a0cec5c1842b27922bd46ab8d59087a4f0e96991c0985f101461752dd87fe4a4e0e3957086770cec05e8d591aae155c6ad9581102a1d7c9498ced2aee02e48678c7ea52735646ab8557082e4b7463f433b8676356a71dc2451c754976ae088388a43018c2d685f50a4250da88bc373263a57e2886c041044d421e2a2956a9cc70aec7314f999f3244941c3910ca0fb1724b524eb5a526439c75a82b3210d418e7c1838d20ed4156b2d9558847b08f483182b120a9418e831908a9d670e3c88b4dbd9b2a36cc1c38dbc8ed33acc83382c720f91a9606980930baa4f0c35296648e3f1da40b385a10e3d43ce78583871dcd41ce028865529bd0c3e87a830f1e79418e11e82ab20dd415687782a922553b4e769905505620af47f050559f720aac7db4ed39f7e3f9c1548ff89d9f11242258527041529a65348ecf1da60aac16290629da741cc15c90549d9f29a4a6382cb2c7530b605482a2984f0a8405981e6921f17ec4874a6d80125a32079c0f3187230b42a28c26946b28d47678ed3055a29b2769cecf21e60b0c7694ecf858a0b1c1578ecea1a34ffc7c14f93a80a3e4c8344ea38ba63a8a7f8c547089e139a67cc07b1d9233e48014ec980f63fc267cc2a91f8d260667c89811f8e0afc7544cf99f7233e474d4925924a3b2283cc29d043602cc0fd46058b8e1812751d2031d450a7e14f829d0c224972513d3e12b9a49624d1ca2713453a8e75192f2820f041ca7a93fa9d93434476482cd20f13b2675882b51d915016af49059055e421a9ffcf8d055e3e2a9fec2c71b854f86308861327974f2c15153d18c9e513a9d9d23b053e0a74a7480b312294e9e1ba83730c42006415153a3856a3e727c9d5e7218d3e367c98f8d05823e02563c4bf158d4e061938123022e3a129b7d0452076121481f5345ae0602aa9a0c6450d094cbe21192dca637155caa391c0a5c7155c375500990424024974882925f140269718821a02e4024410837f07023dd45769024a613073c0f382d907ed4be680b8fbd0712) (ReplayFast.packedGroup 6 0x11fc8a7816b1072163c40381ad249905aea8985710ba6063442287170b7211fc999861f0c3a029c82a802302d616342799556973f50840538b9f0b19453e3939332a29b544c2b885d3031a211438b85b908fe452e30f861d02e258c48fe9566a28f45148a1914b0da245328a2d1450db61b548a75145a28e45128dbd5510db21b7c8db51b58dae1b848da5513831a05caa59d4b305960b2475454b39d2a0b3c7e3536f8c2a0aac7645273a4e60af41659002a4e73ee41628fc68f4f4be43d392e8a4bb01ec9b74eab9d363a7c15e8e94930f4974534483b9d565514939419f82be067a0a3c0d52e025aecb1c81470d7620ec282925529660bfa0a3c987028d52d622392fd04154d5e2af95ee8a931524aa38a512a5a29ba062c6390189110e2e9878b2a265a34221517f8b9e4d5a48cc7af294523ae0af959a8a9324644758d4b0a9235727f8c0db296932de7f88cb7292d28562a58a14906720cc9654e5fa17245fc1258e5e916f1b6c8964819916e4bb440c54398892111c25851cf810e5a6a1b8d27b00460fd41b891ce884f50e43729585084d4fae0be93eb1355576e2fc85f7067547a60b3907c90771aec0709105107647a295ad2b513fd5456a8a89e4ab373f3405e54d182de07aa419c1710e8253423a2cd0510662d82038c5c900e21d148e041478ac2051aa68d48723f9505697694d106e54ffe2a695daa37b50548de4a6da7fe0a94536955e91131ff44445307ab364c1c70682531f893dee7b682491ef5579e11b82350c364a02a93d5271631579607095672762011417a55dfacae26aa451c8a31019006600e801893c7092470740198022002400c89e2a60f566c127824d1c3d0ef60c0919f260e0ef2aeec0652d81278eb9b89e2833f17240be819f29e5576e2ab8b8695fb2bf49cd55d786960ce45d84e438aae390aae9c5411a45180e30185510cee2bf28a3c6cf228d478e2b88ba086ef478c1bb54958aa219cca4a44638a7e118aa77d537282d531626294ef21850c3e123830e81870444061409b84ca026a38fc5fb0e3d1a9606b86a49a6734cca6248eb821e23aaaabc5772aad546e317951aa44f065c9135533825a54caa10c4fd284152e609d812d2972034c064920ca8134cc4a04459587fe165238fc6fd0e3d41ce12590728d4b57743524b258bf22c924abc24b12ad2f761768bdc8fa713843e9451187fe14429afc5d1180d1ee63dc935e89c71724a24405380a6138a81bc07b206d243691d9079053a02cc48655cd87420e1ca8540778b9e01da4c0c2a70d6e5af44c055cba39202f2adcc5dd0bb62d4aadac41d17d156ce2098415155956be0e094649aaf10b49e441d1831207444468d56a983104c21b52e18bba176c3db8b52a44b16949128840a54f170c97051f38c1e53023bbc77726f9448687d8c7a9db306042e781a3254e59da5d2d12123e63b622e5c5cb17493eeeb3a9015071e3eeaa7ec61129f9566e709900104a23ee2acbcfa5149153bea0194eea5635cf49588e8cab273544631558f866e2852ac4c8e50179561e1ad900483fb072421584c503fa41c40ff557f82ce5032740c17d22d937be0c696168243046c0908dee9c83047c7404df79c8237da731c1e1243139067318e40aaf301ec71055558052094424595af2461390e2a58a3e876b390caaa43b387660ed2ab0c97d14dd11560158454aab704b4b3754c5a98a352c6ae85331acd555e0e585f482b305641b95555a326399c244918ca8bb1bcc8ed4d339a665172aa0c03b24e952e6224844b2971522e34c81d8a82b002c1b9539f8a3202d29a9cdb71b8a0afc6c05351a9aa4e7a939ceab1d3d479606892c52829466eaab8fbea26315345e74303860644c28cad56120d63944128912c85430a9c15045b38b6e16ca182c3051ff145a687795551df143c624185688cb31964aa0405980b2479285ac0512af14246111923f0c22522a846d5092119042608493510ecd4236b1c91ba91d71554475435986b203541ae507fa0fe45a2735d091056a43d2732c0072ab5390e721918f09163992721c485090e39a25eacbd5233538be7178e6b056a390a0d4c151035205da83fd07f21692ee65dc9194a0ff091483f4bd5a11a0ad48784bb9a1de0ad484549f7813e04449a940c589c20312198c0d527a10cbe4fb832f068e0cc452349f793ee2ee45ea515fa2be422c1c18fb095232a4420482a4a41b4f749064203a7ba080a182c3051e411b168e583c08caf195c3624efd820a3bf4939433f867e25daabcc02500f155d60908e1caad7072c0bb55698d1a142277ec05f0209378e091902a8f47378c6ee857b1b350a4e3c98292861f3bf418587a2860b045c70c4303861e0c141818f588137016c01b813b01355586ab08e2f04a64232ab0c24f049a39a2234c48308d151b60878102903709e41ae47978d3a08be16c946c8003206c40e92670fa208bc00084528d5b1a4418086ad0f2d030e012809f0186581226bc0290ea648c224ec4a124ad0ed61da85b881375b1404d849d0956135aaa3d5471233153448c555b8c1e08e24bec97d14b9554e18086550cf620043cb551b8d9e564a060c0c12a3637a2aa4c00300f1511604f9548818f51140635549822a5522062c02f018a114aaa7c2a72d29551eaa3854b2cd555360d681eaaa93121426d86332afd4d4e31784e126a5))) (q (ReplayFast.packedGroup 6 0x540c22b8887110a52da501c8b111662ca4a678b269403596c0f549038af2243c227942728620e3481448ef83d6521c55240f5839e5424b8b84fb01e91f9e47787e70336240a4c9c1cf2771240e2148637035d23fe06b910491df00c447f88ef120659144c988150f96477a4c9c0f30b92472430591c10b2607442a08b2f187630cc0e491e2929f578445948ff91de240c4a783ff01e610dc3e492f1127603cc2e4939b0bf21f9c2b888ff13d6220e4418b2891ff03cc2e4939b0bf2275c47f8a0103922e84501494f82fa281249dd2d703a123fe07985c90c1614fc50448ef91fe23bc4fe8089182923be47f890311de2024916817d28c607d2481c903082e56d2481c4110fce23fc20a92f691ff2c8c4f587e691df03cc8e08c128fcf23bc47f87e7120603cc01890a5085e0d6c7fd94590f6a5142481c0f30fce00c447f85c92aee4fbc653815f08225224571930b28a22c7c3e284729203060407989fd182630542f291c1161a3034406935f03a11f9e0e4803111fe23bc3f389031202253c5f4490391fe23bc07985c903361f143e4930b25e252248e4815f03a207ac2b884a50b224f441e696291f412406018841908e610dc1ff81a28fcf072447f80f30b92430ca2a89150fcd23fe47f8bf9083e23bc4fd80f311fe2fe405591c1102a1d7c2ab8031164255dc05c90cf17cd23fe47789fb006203cc05591c1102a1f2c5f388fb87fe2e0a477c8fb11de23b44808bf912062c842c788ff03a1240eb228030920323ec20f8b210112302247fc0f3161a302247dc0f30b9249a40c080f30b92074447f8901039207940af81a1261620349cd85f92bc223ec2c749019202074447f80f30b922ca42fc939b101a200c598856f180e174474e490183a203cc018808911fe30d462385ff17ed23fe01880f30b92035c47f948902be07aa47fc0d701e61d8c985922d101a4e6c2ee91cd29ca220e07988b1165e423c4d98b268fcf49a40e8473f901a4c2c27ac181276910ce018839d8112406a144c1c909e6079c0f28887110a05b460e41a393fa411c5f4418fae52498c39740f98b7a17dc4c9939a81eb13d4ae840f3988a03cc07a8b2d11fe00c207ac0f3154e0e74503890112062c74144815f01ea01ac07c92d92c7a07444f586fd1db2301207cc0f3154e240c1ce8a0712020a2407a803901f21044a5c806b02be07242e78179032a068c0f38c0508661d8a07ac28902be0e745038b1d01e62a9c480890301ea4b64b1e81d113d64c7c37e8031180a304444193c481eb0e7450381c91202240c0c78c1d03ce065460280f3154e03d40e888e5107a10343d78c1100624fe4a5140f587fa0654602890112060e74503818f183a03cc5538289163a4b1cb1e80f901ea10440a08327006210d43e084338f5e528c2068c1085130e7450381c91202240c144818f183a078a144c39d140e2404481960325b207249d58b1d27de27ac0f281e301a64d4439f8d3881e70e745038901120610cc0e496b329f2302cab18c311856039407e81d1187203cc25f93f705121f9a219cb2d073a281c0448c44873b0e74018893b1822104c5cf8c04873b00c449d8c1107fe0e745538b9f180a10dc10c8c44873b00c449d8c1107fe2cac0e4810f278e27ac5f98c05208e10cc1b187c10f5e1edc1ce83e1062a1cd4ac34b9f93d62cae018893b18222cb41ff893b182200c40e3957117e52a9606e91e4927724ec622493da666074249dc93d165a00c449d841d17e524ee018893d165a01bc618893b154e19e462181d1069a170437e92170b42457249ec93b273a2a9a49dc10f033600c447f8c45165a4b246028a07006235445f948ff954e24ec47f9645182124ee602841b154e59146088c43188a01bc3858219186210dc21f83bd140e057c9a548ff988a01bc6188aa7039e1b94214817d1202240c2068c432d6e496c34e836f06da23fc663862d0e02527a47fc6cb17e64ac461c48fda1020e2c8bc482b8bba176c1f247178e824a1493e458f963a4e820e8c1d11879107e21594c483a3074438b8b2b08561034a6241d1981e00c42c780bd0e2e2cac4f58c0317e2107c0e88aa50b9207241ff84371ab61f240af92f12756576c9cd458f8062163c20a8bf08b1f0744552858f0f924bc48e08c3e8b1f0ffc49d8bf083a31c5c5958c0b279203942088031105602f449e8c2903a230dc2a0858f086e0ffc018458f8f821f243f292f12b1507462ea882b017a1c5c59581892792302c47f88fd283a03fc5f892c5037206dc0e88097074e163c1ab95a326f6300a49ec031105602f438b8b2b27921044a0f88150f962fc4823843a90571c5c5958c0b01ca23fc47e94f92d6603f4614833b2bb620ac61b47178e2e3102422c3ff13311c5e38b8031083a2fc238bc031011202f44ca8c3e8ccf0c9c8da91b68c7b18f45fb461d81c22f32279c17129c5019e03383b288ff0844a40416b831a174c2b8884502d50a061fb83a707f105ae23f828106ba05aa23fd51308fe13cc041840f229513ce1e3818d127911fe0b5835b0503063430f861d2ac90336066925082d74ccc39487170c361864a89818d0ba615c48a68ea302d6199c1e183c1108a19742dc828108fe13cc1f793ca89e7187c30e85d30ae2530c5cf8a6882d706342e985710cce0f1c8a68ea30e2e187c30e9513031a174c2b8865d0b72) (q (ReplayFast.packedGroup 6 0x7419f863d109d0cfe105844b08920cfc1ca86ab14ca244c298852f0c2a1afc404880f245a20d48e288570ffe251c08688648fff15cc224813f2c1221fc43d88590ffe231c43648579282218499789288c2b5604a3389ae867f230c46d88cf117e472440a87cb10ae0e5420a843e803b57842b9844b0bea0704af18031067e0d6c00e433f92e6256446b8877080255c41ca401d80620cfc00b80212bc6007400795c72bc2185442b888311851856018833f002e0084af1801d001e571c434861511061cacb1088649107578c35e8fe10c2a1cac7fc8401056e257474d84fb0c1121a64bd8977128e21a42ab932f0729216644a810d10a9213e42c89b6908b3e34a9883872a7920aeaf1894a8ee70ffc610463d8d76038499846098aae3ffa249d36f29e110ce194839d881e00c217dca3505f600c21abd06720ee0e1c7c1433f867e0d141a1886885fb576c304428980f640bc7f393bb1ff1074617e8a430061068e018891d1b4237443958dd5055e0ad46e08db306ae09ac86c912e81e70d8c1ff86fd11ca309492340318062068c1ce828907fa03cc21984930c7a4b5c21b81d10f824ccc91686f50ee62e8cb8e8c088ee7124c21981a305120ff4079882b166118f620984171641124e21981a3270a0e740c6843305120ff407984930c7a022496b88b1129e55940e8463d873a124c0c6828907fa03cc48289072aca24ea249c4330512068c1fe84931662282c0e395710c79124e0d1839d05120ff407985c723be4b5c3e287c903a2200c97893330dea5c7438e89d70e0a2822219c39d279210b41ce93c9082206240e4828907fa03cc96b81d102e2174c427849283470a242068c1501e610cc0e891c9102a1f2c1ce828907fa4b5c21e841103464f240448b2288670e74144841f8e524cca1d2d6291cb90e7614483fd01e6107c01883a50b920e74219894f108a1dcc3d388f1182a2c345f781d108224b6c4804773908a0a2420f83fd00620e941ce8433129e03cc60488ed161a074444188150f9610dc21e841125b61dcc4fd488381e60e941ce8c09161a07442b888ed108a07242e4939b0c1617e45ff8ba11802150429d89fb211e2ff2422c28907fa107c01883a5073a10cc0798b31164620ae3f38b20886703cc988964517f10e7607983a50b920a2420f803107fa0e748e4939b0c1607442ee85f90a621c544f584331056507c5018aa5298d10ce20f839d01e60e942e489eb273617e48e481d10866220a415c9d72c8a27f21cec03105120ff440a87cb086e107c5fa8031074a0a241fe88150f9610f420f833710560e744f58b1e90570a241fe8031102a1f2c21e83372e1627e21d2c289083e00c41fe80f315562a743f38a9b105620543e583a513d629d2415c0f305120ff40188aab083e2a743f38a9b0e2a171c8e4939b0c1607442fc85311546221c55089b315511f9e2e387a7882653041b187c10f921edc978882b2735107e20682898fce211414487a7137e107c4598a748f4f03cc1448845039e4b2c0e893ef02be208c4818993051254249f781cf25960744079815f10461bd49b587a720662f5c1d38ca692071bf45054289908a0a243f389bf165a275c4fe80f3141600c42e38417120621348ef4903908a1f9c14489bf0b4224f40b48902927b16840f281cb1207211414487e7137e282c0798b2b24862e7449e42898512240c0448c1501e600c450281d1164f17dc553c3ff249d28160b8933325961bfc9148aa692071f9c14488b381122aaa144c7e701e622cc54e8a75051227ac01881d12b66281496b48b3929e22cc59688b0916722cc9f994e2916703cc3f388b303a2472440591f71206057c4718b30920703cc3f388b303a2472440591f703d6035c4428b2912062c9a597c44d0afe15f40af86f503d611b439748b38512497c45988b118312a660e792ca910b175404994ec90a3497c60c4845806221140e487e701e62cb454c81d10ae22aac55485c7069a27fc4078835110a1cbc351926525c621443398aa0910b03cc3f38845165a2aac2e38885155227fc40a87cb101a200c018834d0dea59dc54d9237140a10f254cc845165a00c43f38aa9069a2cbc0798845165a2a640f580b92392203440185bd0bee1f9c2ab84e501ca2aacb3b8ff315352cbe0798845165a2a640f580b90bee00c40e487e70dea1cbc3518aab1552155c1a684e51c72039435f89950822517a54cc0f3239220543e587e7108a2cb4018815f10461bd439786a315562aa42ab834d1c721afca0b8a9915352cb607984f329c627ac9ce81d102be4daca0a94851045211659688450852329cabb4b2d973e302459688450fce2aac0e780f3259607448e48809245a2cba5cfcb2d108a1f9c01880f3039e4fbc0af8b9f153602ac9658557275a07425cfd7070c792cb63f38a75165a2c82597d37d0c7928265cf80f2908b2824079884516462cc45968b210e2a00c41ff8b2f0f924bc45cfd1c90b26507cac081d10a62280a597cb83163d2cb60798b310b8e1c2c5ce81d126661bd459792b52a312cae0798aa702be05c499581d0954f07ac9f394a727a21cba422ca09108a30540188c1301e62654552c41d0c79211607981c7154a00c420b8844954b00c4623971d0dea1bf449e4a098fce03cc53a8aab153a00c420b89951551281e0e79672940b0ffc54e4887ac1a) (ReplayFast.packedGroup 6 0x1c423b7c00f0edd22d60078a9e9167003cb1e48b1801e472a457c00f2ac5054e0078152915b003c9d04681801e1a02455c00f27e5229600794409147003c9e04899801e4c4a44ac00f2589224600793389117003c9264887801e47f2441c00f240d220600791dc90ff003c8ed462d801e18b2011c00f004521ee0f5952f2406441243bc7e123ee32da436c00f002e4b12410c82125d2523497c486990d24284158910690d30b2c15c906090cb0afca9d4861972201bc6b74859a0c641aa42bd119224a0e2c834453d801e16c402f927b2436008a0f7c1ef1a1e348429e8d2c90ab3dd4812838f1f79213e47c954b148920ae6da8dd9070a373a3ffc6d90a111f7e6e487df1b2d1ee600793dd238d1e4648e950e8ee743a41c290d48ea352cca3846ab9abe1aa46b9463d8912255a314cfab22b20e1c8c344f3836a50bc0c695c2857f13cc1669151057e13ca313d06521520aec76046239b7217d230bcdb1124235e2304c2bf059a45441c291128a7313cc773838505823b5a279cf0b05823b8a225d23b2d6110e6225843909e614e42a08d5c89e75584225ca63089614fc2a18a5a8897298c52b84478aae354a21ccd6712fa15346aa4015802a25e4223820d042610e48194447802a102c4a284f31126111c10682130c1215cc460817d0112071c72e886702be112c79693eb12c6259c07280eb23de25a2304c6f5002a13cc44984470b8e0844109892b079a59dc1b190d5107a1ebc39494a307ae454a279c015088e182427993330dfa25b2304c629041a185c10986090e0513ce1068213266625b427988228893084410984488c2b4ccc05e44f3acea4052253d3af006110e62078031042201ec394820d04261cac8268fc7070a404a096cd5913fd007e2ec80308037302c0e481890ae2174caac817109e6078c0db840f025a129200ac4470c2a10e4311801507fe006c46c85730fce02aa00dd6452e3a59a445340158c4610e430a8447094e0054313801b003d189e04484172c8a2654429401f87fe22042f188c525fe23242a586c1082a22d200dc3ff0422084c37a971d1102178c462801b08221ca47f4401b8d8222842a5815f2a06232200ac6150872188c25383ff041e084c99986f52e3a005438a818d07821d441e384112a7e22ba00ac4470c2a188c37a971d07fe171c00f800d003600543d388b8894f0ffc1e985730392245431e8627088e0f3444585e3125a174435593010e52129a355c20d02be405c39487908c7b0ffc3f384468c4f06240b889a72c36358a311c439088e18542e386230816189c45e85630c7a218c2ec890b00620cdc20c840517de491cb34888e8c7b1c2c2e3899513fe1044956880d279225249af888e8c4f02244318995083a242a21cc6150872188c31486170e06111c20589510bee189c45e8c1b0ac5189e10682130112218c81983fd2a49188e205895a8873111c30a85c7087226a41ff85f7249e23642b980ab082603cc48f44398c52185c381844707fe188c2ee85db0bee576ca75803106862bd44998573119a022420b84388c470ffc22385c70c4615cc31e86270f4e24ca31ec413082a2422313d2d7088d188e1ff924f0b8e22d419b92c28c2b111c4dc840b12be0ffc30a89ad0bee189c46e81c72936248a30ac6230c4e185446e46278816257c1ff8573127e104c1b1952510fa176449180312c1e0a348b746238816257c2ee85db0c2a23742b9893f15ea0cdc49146158816257c10682132c8a22ac999860982e239722b1c573124d111e4b88447081625544da8563126e15cc46981c712360224ab888748ae71c541078213085a06541e24563881625544b884470422083c10983630ac600c420790d72166144439a9161062a246a2b1c40b12e2158c205895506c625c4108821312360ca414690c48ac70c9c4aa841306c6111c48d828d09ff1ee41f044ed851a0d8c7f144a7841a084c7d0444983aa0fe2223c3fd07fe129c4aa440b881a129a1fdc211041a5aeca61803085ef0bdc5348030872b58e40184379881600c206ac0d500610cfe307947e84d35334018420b801e0844a374021aa5648fc02082fa803b20a43974017839a4b92007d5e1002e003caf1833f11860224434401792e6003eaf1800f12b2005c00795e11195005e007801d088e5564452400f801e00742239559067e005c42a80890c45005e0108017001e59144984021867e02241ca801d067e47e42f184fe802f003caf1833f10ca02241fd400fabc60cfc00e820b088e043c27686f50ac615cc007894b255e057c5d485f9129a18f42ad895d06b60d34304400f888e007427686f50ac60cfc2b991e723f24abc0af85d1021e189caf1802106f255640078449002e0ffc3f386152b02470429884b32872026413e88a104d210441dd80aa8c2b0cfc2b1801d088e203440a880326161f2ca06970b02be4abc4c54573867e507c45185e48ac7007422395592bc60cfc448971d0c4513b600e84472ab2578c276856311222264a0f946b0c45158e00e84470b22057c276833f089620ac8f391f88897507c039938a872b00749ab820a867f007422395e32ab22584456856312f5007622585732bc657842fa81c1003a52d41ca884f296a576c19f88df1186236c45f85c7082a0cdc3b9433f811226ec4b0897b07fe526a00ec573089617d40e095e12bc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9c14a48cb854e2f5a44fd4eb00612276b7e803091330a9c44f487f854e4882436c2a72a5d204e153881290a30a9cb664845854e5a4a388c71100610c961928030908756940184841854e56fa40bc2a72b8d1f9e15395ce8f770a9ca9b47b3854e54e23d6d56700611e8615394028eef0a9c91a46bb854e54aa10dc2a704351ae615394be8d6b0a9c91b46b3854e4aa2349c2a724791876153923a8bb30a9c91945bb854e48e2114c2a7045116d643f80308b2b1ad401845818d6600c229dc2a7237d0bce179803085db0bb4018421d843a00c2295c2a724b10ba6174803085e30bc401842df85be00c2171c2e300610bae175803085df0bbc01842e785ce00c206fc0df00610386070803081b7036c01842e185c200c216ec2dd00610b5e16b803085b70b6c01842d985b200c214cc29900610a6e14d8030819f033c0184223854e088a112c2a704490a76153829c85470a9c15142ff85fe00c217cc2f9006113be35c8030843f087c01842f585ea00c2207c2a710810d561aa80308197032c0184297852e00c21d0c5b5006107f635d80308373233429541afac8a279a06cc0d9006104260c381b881c706bc018840f02122e5c0e4940b02122e5c07181fd1a05038e69683ff01c504266b98d2d035e00c40378d5d01c2042437a840f2e3a54246814109835e00c420783a081c706bc018840f01c604241d0c5b5074104266b981090112038a084c0e31a5a29bc08484ef01565c1c64744ef81c634b43f784291a064a4c647410981c629bc27781ed035e00c420791d10a7635cc393806f1aba0384084453b8e6a3d42277d3891a59038e0d780311a5a26c45cb85d901c62c1c29d84ef015613fc6b685950dea16049f04595936206bc018840f172e14ec20885d909de02ac0ca820109fe505c0e485b50e5e357494394db1cee2f0c2d285ad1bba12c49174581a616200cabf8d728a7734b40d78031172e103c0718b07039214ec0559417085a06546b98ddb250e10dcab394eb0f8a057c37a8803217514ee5cb853b1ada34b40718b070b86059c6ad453b835e00c42ec8a6f1a5a26c400d8b071ae610dc3e2930b09fe02ac0c08c07264617446a544ff839224542b885d9081e1c54a0b842d032a4a1cab380e10d7653ac26588b90b12254a277d3a91a59100e0c08cac874335cc0378d5c86b710643bb41af9a5a10142018b970742103415381af1ae602246968c8f083a227c1ad8429224d0e861d08b97080727ac0d74397854e4324ae08813072d0e866968d030802071c647957114de02246b94397853e20e20d7cd731a5a0a9c44f8c8f080a02ac3858419035e340c146836308060f845cb87bb0f664c847f58179160e41e400d83971ada0d6c37e90c52c52434a0d7cd2d191e02ac20c8d73054e227c20284350f8a200c4728d6d0ae20e845cb842b035d0e860558d2d080a10346b982a7113e323c20c84350f8a200c4728d6d0ae21f043d7870b030a0e841b08a0687ef0d8c27f4373883a0cd41fb42bf8c3a00c2083c10713d6041c0718d3101561c2c00d8d29264e211c97881891a5a3f34a33939d02be0e5cb0d88f883c7037446e410796e2038e15f93c903124c7c00d8411085a02ac071815f020e078c683889d1ae1078e7e68cff03470ffc3f341079ada323c6b98d030b8203ca071c1c91816062498f93c9085a0e5c29080ab0e661cd4208801b29c6078c1fe840f0e561ca448680a500620d6c29d80e30b020d8c0d185b9094a13bc5d085bb020e594caad859500c20dcc0da8341079608fc72690c5222a1a4c856459594e6286c07980bc8b035284631453b801601041b98844877f0e1ca984397802a06240e48b1d25b2580c46588ab102e1e8401142bf91b22e5c5cd891b13ce17b45c982bf16c6073c20693ef2aee4ee40af8b87275a58d429886a516f90afe5cb88d91236279c2f68b930bee2e6c2e383ff0dfa14ec0af859528fa16049d6947701560d848fb85310e0a20fc38d866b057e226443688430d120f1ca6b42bf9236279c5cd88d90bda2e4c37e83ff0a76057c5cb85c70bee16043fd87ad072e1f2ca3e83610b2a02ac207872b0e52078401882bf28d20c9c58d84352c320f1c20883be8bdb4ccc39488508a772e6c5cb85c70a765044055841301e62d0229dcb9b0dfa17dc58d936716fa1a244b296830bda14ec5c3844d25fa2e3248dcb9b172e247c5c991c9102a1f2c490891b16c5248699693ee923f2e5c99981710dea247c5b18679170e4ffc95585f92689247e1ff8b41082a2e0c96a87c9170e4bc4a81941f16f9246e7b78b409227005444a43f7a66e47221fac1cf27de1034abb83f707ea520ca4697168553368448982ab055236da489cdc5056236c2484c03f03b64a2ca0349078cbe4d02482ce9b058a3aa23b9c77320b10a4e9338292804342440104609a4e640bc7df82c11ff114e63048538920722c41e1400f801e4baa442c00f11092146007885091df003c4774901801e30722c7c00f0b1d20ce007883291e3003c7f8447f801e11fa1b8c00f06e123b6007951c91bf003ca2e48dd801e4792362c00f0d89236e0078a2a91af003c9064203801e080a467c00f2d71233600794248d3f003c34f48cb801e5aca464c00f27b9061e0078186918f003c4c248c3801e559245fc00f299d22e600792ba84ff003c13f4711801e) (ReplayFast.packedGroup 6 0x3be0fb83fd06b6105c96b81f707fa0d6c0e384172566165c21b87c925e2182c298924f0bf259140778715002a0e7410b82d1156e2ad445f8ab313660a52168c35b03ee0e7410b83fd038e105c21b92b30b2e1f24978860b083e32340448bca842f071c20b8a950f824b8442540ef81de02ac0f6835b07a610bc20b839d042e0d0c044947b1ff5085e1ad964503ee105c1e980ef07fa2b2410b92d71995085e1ce933302e225cc1d241f7873a0b4c168835b07a607dc0e3841701de0ff444c947b1d0210d43e087b707c20d8417292fb042d0b965148a19139e0c8c172829f04361eec4a68951174a1fbc29c83af10e10c8e39493331f4a434a169c08903ed0b461ad83fd03ee4ca414681c7082e085e55c8bd90dea1bf49998c8883ef0d6c35b839d192210cc45780ef199e0d6c0e3841707fa0a34394872b086a1f043e1922d0f6e1e645a983e10bce0d8438a80e306460f045f2821705a20b4c05c86ab2d0e35a436181f687830f1cb0c89a7218d0c8e0c6814f078e58641e089a704ae1dca0fbc0f103ee0c8c2cf879f0e861452219c433192122be1ad81c7082e0ff453892fb19211adeb228b088c2b1adc0f0885486b7103407783fd12ee0d6c65085c70112287c09680aa86b727ec1ce87290c2a4ccc4bb819b07fa280c2e388af06b6283c20e92d6915f25dc1fe96430f924bc48e4939b115e317a501ca3b1a020dce1b98c6493f718540c68977002a0ff4044839d118634042de85f7295a31924bbc0ef193a185439496eb1a0a0ff49998cfd01c61bf4a9f9025078e2f22457c5dd2ae12186430833a8c2b103430a8ad52dd6038c1ce96f10f8a4c2c9ef8cfd07fa531c0e0817d01c607b448a8745098e33dc9588c608c2b0ff4457861512ed22be1fe88af12ef0a5456c85c7011204b44e248af883a319463180890b920ff40968a0e8c2b0ff42e4817d28e90d6e30a89c481df0e74206835b07fa25dc0778185083600544578c931a0e0ca48b648af86864c448b692b325ae2b640e088af1a010d6e1fe897701de06144fd916d14060d6c2068c64940725dc4fd818507fa45b4077840d147527ee1a183410652286a4bbc39903da25dc206842e92ef106c1cc939308360e644fd8a0319220ca41fa897720ae432c4ac9110940710341fe808929a6318451b832906b527ee20d8185064e0e641fe83f50e5210d499987c10f8a1ebc3db880313f634144bb905707c127ee3859321264e33f24e8d2790a09254e2e493a482bb05740114935acd202f2465c40d2d6d229e21593a28f6318bc32a824b0cf51e769c08e8502223b7238bc6eb2a1a182a0fdc8c903f5199e8a386670dba46da1fbc633091241ca1d0d2bd0f390a5614a88cb150e072450188a7003e0e744e880e307422be449a8593101a200c38b872f07ee2c2c37a815f0b8e59dc0f580ab01b6033c478842d282e080c94394db1bbd1c5e14a839d1406232c54380e3003e274457283a115f2164c40a87cb0e2e2b5c86182db157648446e2945b29be02aa38bc2951406232c54380e3003e274457283a113f62be21fbc295073a232c54380e3003e27441d08af90b26203440188a70e5e2c2c37a85c7104659dc581803101550e8614a839d11962a1c071801f0392229c1d080e10f5a07f437a815f10462c0c48a81c302ea05b42c484c9099622444a988c90e2d0a564658a8715ca280c45380e3052a1ec420686b513a202ac58583410b8e485421e86f50f924bc4a0f859323922bc457c92ff16050a564658a8715ca280c56b8abb052a0a3420a89eb07ee02aa4d6c42d135a432a501ca03080a2b92501c3fd11962a1c4538ae514060ffc56b8031161602ac3858ae511962a1c00f89d1038615c40e488a70c56430c215836106ee0a6455d8ba1112232b49818179250d280e58183fd11962a1c572801f13a20724453839512d253940f28af9126a02e401f85fb01c6235c9088fe493fb51ec6d148cb95ca232c07149f98d7e0c8a465c8cb01561ed458548cb95762b945858715083a022407189d124220dcc9fa845108762c0c57f81790f925a144fc47b1a5920724421840d27de18dc9dc88cb0f620fe24fdc593102a1f2ca2949f9a5e2507c57844ff82be2332085cd1b021634c2018c4ff006124265748030854f0a9c48449d7854e30b2010c2a70041112e153844a937f0a9cb5549bb854e289a43dc2a710f526e69848030930f0a9c4c34147828e00c20e1c1c3006123c64788030936f29b4018447f88fe00c21b8c371006126c6a648030935f57940184019803200c24d6c2a729dd26a615394c4934f0a9c91248df91be00c24c9c2a72915262e15395b0930b0a9cade497d854e309a4bdd08d006125de1538f4a92e70a9c7514971952200c20d3c2a7034d25b6a02803092d3502c0184961854e4dc24afc2a727a125765ee8030853f0a9c14f41d9854e07624add4230061256615393a687db0a9c1f64951854e4eca4a7c2a72d41253615395c0888b0a9c222433d854e0cf24a5c2a72d79251e153933e92830a9c929493f854e545a49ec2a7253d1bee15386fa894b0a9c252493ba6ee00c2499c2a7142d1ec615387b092630a9ca27407580ea00c2495c2a7234d24a69d8803092470a9ca2a491f854e4daa48dc2a7297924361538dcc91bb0a9c6534409881200c2466ccc500611fe63fc8030852b)) (q (ReplayFast.packedGroup 6 0x8c43e68399052208a48ac836586ca0d9c9f1460d856e45ac174917d0c661bd43068947044632fc7d586290c1e001c8eb800b0f9e0e649338231047242f2306c4890882082411f8257217a195405f867d0dfa1be422a87cf24ce183414887cc817f122440e881f0fa21d2c3aa80bf21690b2631986310c5e46ba146c28d059236641c48db285930dfc1be8d94857b0af49a982c3059236c21fec0e10a090a366e88db70706366a018c031138e273c14a89d306862704a3d80ef137a107410b87b5135e3fea077c0ef006251ec4e089c7052a0d0c0e4828d0802271435a90c30856270c6e3887e851b271c0e480ef006251ec4e082950686371443f90c921860a344e240ef806251ec4e089c7052a0d0c1fe840d01de27144de828d082a26b421a89c306c645ba018c2950062227c37a8295139e0e74018872701c244140f5858902be214e41180bc8063273c4e985c7138e27041ce88531396547c406881510061f2c537872f0dea59dc4e18a87017a00c4b9e89bc950f271c1ce89cb139e274c2e386f52a3e202c8fb94ab02be07ac429880d100659dc4e188f1201a272438a88150f9654a490889c108765cf421e8411082a26f41c4873704022714a6f94db018a36e2537c9cf13a6171c4e389cb2a3e203c41a88150f9654a490888530d46160427786e711221afc0e28736935f271421489c292b3015c01148bf8be2016444347bb82be4cac05e47a78b8e10644dd45ef8ae215dcb5745a589ba360c6c384d91b090ba693c82e8818b03142d29279073916962b880c5238617c493c896885e315c46d0895908da26ba098c0cf0045031609880c505e200ec2f7954f0f4e1eea178c5a50b5a12dc32284b305e2031409885f103d217bc29589411c7e1cac3dd45ef826217c4178839d03d116566ce8ded070e3752178c20d0bde15c42bb85ad0b4a01140bb82f1096e42c446342f18aee15c40228177026217c404b8947073a079a062c1310be203144e681e6818b031402285ad0b4a12dc137964e818b04c42d685a505e212dc49982d705da36842418d771b5a36a405080c485e304c42f889cd03d104c62d685a505e204c482882eb2d9e12da178c0410ae215dc2d685b10b4a05dc178809723f609cc25b42f18ae215dc020817703c208342d685a51c22593c1ca8085112904c6a5380410b2a08342f785750b5a169417884b70966593c322868104ba24c416f86a114de04c406588be94df536c06788be85e316542d685a5250612c409d8a6f05e217c40f24a6f86d21af22cac20d0aee16942ca8a870082384449886452d5a29ba543c595041a17bc2ba85ad0b4a1414aa786bb007612dc3588680935f26bc6c082ab1af526be15b82ad1b89165610685f10bde0384282839d05c2165417687ad008a17c43d685750ae215dc2d685a5135e05dc34091d2857b0af49a9498f931e0acc15b8f86931f3e441648f80857b35ec15e8d78915b12d4236898f08f622b253ace33056239224fdc3a92b510a264fd828894df03440114a6d8872290a534c873112929968b582bb1dd1298e73c8e69057239224e8c92313f2274225dd1d90976232252bc1e72a12073414e4a2b8c2224c24f9c9f301c62f6c2a789f491df28ac0b788ee94873fb481582b11f852906022804103d528d67e1903f059640aa45fc5b10b5a15dc45f4a2b90e6281a513cbb9144e0ae4165905e944f440c158909c942f38a415c8e34941f3c1415b9102940f078c5034a0b8c9601141124a09a212467415890a6940f221c0f3486990d22f52502c92325360a72501c83b129e1d424fdc49313f60b0c15e82ab1f6e529c74c49fb9fc20adc1588e9b294e3ee2005ccbf0446002c94649f9834e0024ad549bb830210ec9cc87c10f8a1ebc98595cc93530d047a749a781520a8205ac0b52a020bda1cbc32908020a341cb497783924ee2230c79b13f1112e2fc846085c7112c1714973ac7e20e2492d55f05ed0fde01583f68a6714cc56342bf873a0afa35ac5730d6920ae107882a85bb26ec16e42f9924a0be241cd4c305e91fde1d6948e8ddf084c377862c8fe7221c2fa46ad855e1ab23f1c2492aa5123e3fb848f0fee1f8c3f987e5089e17ec8fa811127ed0bfe41c82fe92b336844ac82ab0572372a4accdc5055e37824a8c2110c32188434c9408917f01a401148af890a122c72282b11c611ade35b8db11b760b146db46b78d6e0af41658dca8d6f37841608dc48bcf37f47ff8f25022e3872090c5e71c3a048435b8e008d57036c10e82fe8bcf1aac2f3489991323aac16194e691333aac7fc82c91f7121c67078e1304823832425c1fd0a0d20ae05280610045048609093811c391f0e3e884548f7735fc9fe8dd682434e0409047a784e25b4a3cfc42b13511e761ff87a68ee71024b9488cb01b65a8a3a9c61d0be91d0e88f86cf22451cfe84c84891c6d1ade08d81151be91aae08c879c8bcf3a140918e4086af0d5c2f38f97070a3e7a2f3c3831d6514563a98eb889230ea4af344379f763dcc7bf4433923a20aa20fc16f112a4c1446743e1a246431c18a90ae878b1cfc9e643c18e2a0f121d2c3a5148a153c07143a58a9a152c523435b85ca574c52343238646155c2a98b7c8647277c2a889e685cb0b94690854314890b962ab853f14810b4e07184911a350b461f5895883ef43948c082bb1ddd) (q (ReplayFast.packedGroup 6 0xb94071417380f602aa02ec18d0ae205c4aac8a8b0ba6230caec8173078e06dc02e94d88017002c1ce407b8b921e72005c00b03ba01ec206829e83bb077c005872900f6367c17c81dd086d077e00582b50e561ca410482ad03be078415790db07063e52157c38f070a3e3a0efc21503bd0ab6394800b059a0824206894d055a2812104c40d123a082400582b50e563b22156cd7d070a36220efcecb070a0aba05fcb430dfa2cf205dc27706bd002e005872b0e5241346d68fc7071e3df40ee8e6280171cac39481df24f2002c11f9045209a36b481d82c9204209ac1388259200638847ed80bb008202fc087832b0fd213545f640bf80a2122401583f700f20cb469a87468177388475480bb091202fc85a86fd0f861d22118c02b0912088e0288787046107de36b91a480171cac0058e112da6043c1af80bba0063aa408e8e2080170dd470896d30e56077c0fb83eb00160fa405d83a91d9240dc1b583111fb507de3958729128e38440fb82230c2232fc00482a1055a053c40e43758446184c70889470fce4d3c395872929ea3344826436b80f64864abc90451d523f6c93c8e8912ad0d5e1ab86db0daa429a1abd09d0d9e427a17cc3eb0413187410442e3a7ca10b40ca888285bb15c447441df83be0e72160c8ed11ad077e39482dd06d607840ef8f85058224d413c935b26ce57ca160c2dd06d6077c0f0835705f21a8c1608dbd081a078417142f985ba0dac0f081df0e5610342ca82e385c624e41df8f8c85bb077c16e867d12661ca44b0881f1f320b1c395862885bb1cac39482f905ba077c7c283750a7221943b4835685f30be41ba8eb485bb0eac16e41dd83ba10343a943ab86ea0774394840d08661d4a1bac279029d0b760ef87290a72103430e861685a313ac28241df881a0e7448e8a05073a1ca40ef893305ba07841ba82d110a90dd61ce8933126a185216ec39d03be24cc395921885a309e49ad95f3107a1ff4b4f93b6855f189c40082b3059a442a0efc39d03be1914498872b0b360e720efc39d0e56247416887291f260be449c81df03c2029c2fa8f8d071e0abc06b94290b220b7438a83ab074e1fbc2699071226e147c0a485b9036612bc2eb42dd802a0f341ba888527290abe7c682f9094a1644157857b01790b461ce810f05ba24d433e872b081a33e448e82d10f660e9c3f7493990ca0b8ca9e493584f20d7a16ec10f073a0b74499861485bb10341ce89350e56191449882dd0b3524d648e872b140a3e4a30ac72910aa0e7449c861507d624d249cd47b073924d648e81dd27450abe8369097055e41720adc15b05490f0621683c0920f224439b487f8ace2e842b4470f8e6e1fbc38744e1805e18e4270924a90cf0974483481f903e3a3a427d3612692238a1e0c195078112062408200907b09e41e5437f86fe3e8c1c4907a86ff0dfc1be8f88906715c40ea91e329bd1da63b483871d160b1c7c5481f9de60e1c772481da2a23e741c391128cfb09cc4a042ad855a3b2205fc4890caa02fc33e48019daa0ad478544d1839a134448a461783c2185c4d0416b8e021bfc0b5862c8fa3096457647cfa1ee0acc78047cd88221fbc21242f585ea544417f47b1800656b2329ce730ca639c23c8c20d04220bda29ed70f0be9125624a840d039e14f49f74495892a27745108a49032228bc52488f50f5e20f452285c70e1624e449a871c892b29245108191148a1c2c00d8189017a565c2fb8a47292a5b7424a8a3c8f1f4b3c4714789800e05d42ec46f9a66605c4aac88331401078e0f194d1140d064652380310b9e291437c8a2103021c2c5ce80bd0322057c956950b147a4c2c1d1880d2a3e28fa0c8ca4500621c2c9568a3d074649240c88a3e8df3291452387150df200c44338b0d017a178c51e95031172073426589148df329145238031147e112c404922d161a02f42b892ab145e1e3c4ee81c9085a1aa6a0b8195250d14f6524815f148a291c29e92cb0df202f41f389f08a7b291c5248a450b8e057c3c48a210d5214f41728e430bee478c05e4789949200c45238a450b8e057c4f589dd0f12487a3c7d60914211e261728e430c6e2e8237cca45259602f47e693ad144251cc42746a9948a171c018860b261a467a29ec0310302057c5229697273507fe0ff8151263d037606e81e683ff10ac98f853d03fd18364438a4f116517660f581e529f6221a22ac611054511060b5870287db38bc50b82cb0562392a1b3ce6b14110d96b8b86b92e510ba6349850685771534095875b101e164a148c5f723d10a3e8988bd284131e441f641f7a1e63a4a0b1c3d325d902ee75a81f7134602ec0b18df7139a082476682b91dd1082615d82cf21b9058e05d820913463ad40b1828f057642ac12b82230c1e49b44fb8f3a851f3b0c103c2570446399465f41638176082401584410c5e3ad4103865500a205840b1823107320a4476682b90d220c441478ee91dd617641b28ee4852302ec10480510496122401589a3241e1f5c3a680790453043ca3d420993463ad410482bb059e438417490dc8413268c75a8eed1d9a0ba415c8a6482c71e3c40087890fa212243aa86a90f6102ee4d18eb521ce3bc410482b7014245ac4e682e91bee45f42448025088218cc306918723e21ae411f82571f5642f402882290f1202ec3e8816308a908a602886550412) (ReplayFast.packedGroup 6 0x37237cc00b0df1176600585d88c1b002c306478f80161e3a5cec00b20fd280e0058a02946b002c51a489980162262355c00b0d5523be00588ee972f002caa64a638016298a1f6c00b07d90e5e0058396816b002c05a48ff801623fa5c6c00b199121a60058868944f002c5134a578016295a520c00b148121ee005887a923f002c48f47ad80161eb244ec00b11390aa600582a883c7002c0f140218016008200ec00b00392cbe0058b2e802f002c00b4877801621da07ac00b01e929660058a5890b3002c42c418f8016063a224c00b08912a660058a9890af002c42b43fb80160fea2c7c00b0b1d26e600589b8828f002c0a341c38016070a5c1c00b2e010a060058280936f002c4db4819801620625a9c00b28290dc600583709363002c4d84b318016466a0ebc00b03ad006600580188f3f002c3cf4b2d8016465218bc00b062d0c0e00583029657002ca72497d801625f24bdc00b12f50c1600583049653002c6f14971801625c2591c00b29e11e8e00587a29643002c98a439b80160e6a4b6c00b12d92c7e0058fae92d3002c4b44b1d80164ba258dc00b201125ce00589728a23002c28847f180161fc217dc00b05f518ae005862a847b002c11e4b0b80163fa231bc00b0c6d1c2600587089277002c49d4b098016430a583c00b22092c0e005916485ff002c17f4929801624a245dc00b11752436005890c91bb002c46e4aff801657d257cc00b2e6d2bd60058fa095e3002c5fd4ae98016527a572c00b28c12b7e00593b895af002ca71492580162492564c00b27cd20e600588388d6b002c35a4ac780164b3255dc00b2595222e005888a9557002c7624aa980163602552c00b1b7d2a8e0058efa9543002c8cc4a9f80163bd254ec00b1ded2a6e0058f529523002c8c44a8b801643b2543c00b225129be005902894db002c8c74a65801642fa527c00b2319290e0058f549443002c8c84a178016465a508c00b1cd9283e0058efe9413002c7ac4a07801640c2502c00b1b6d074600581d09403002c7df42f780160bda4fbc00b1d2127760058f7693af002c80549d380163e6a4e7c00b1b89273600591269397002c6ef49c780163c3a4e2c00b204d270e0058fb09383002c6d349bd801635d24d7c00b1bb5079e00581e683d3002c0f441e5801607924d6c00b1b19269e005910e9347002c8c949a1801644b24c5c00b2265261e005906a930b002c8954983801643024bbc00b1df125860058df892b3002c74f494d8016422a4a3c00b1ccd25060058f389273002c7ea4935801638f2498c00b1ff124ae0058e18920b002c8b348fd8016405a474c00b1db5230e0058e50916f002c7a248ad80163d6a442c00b1ead220e0058e8287f3002c1fc43f380160fca432c00b21e9215600590ee9083002c79e483d801643da41dc00b219120860058e02903f002c790481d80164462400c00b22c51ff60058f3e85cb0b944eb47e78016175c35c81e88fbf132cb7a47c38016464c88082b121351e9e38587a68f671ecc87f82b1212d1ece16582b920b91e1e005902a857f002c819428980160afc3c382888f3b002c144478780160afc3c380d710751e36005883a8f0f51ec15f44418c1e186c2204769a106002c1c491668ea7002c20883f308491d4600583cb10411cbe00581c912d107ae00581ea8e5b2254b1346578616195a395d4131d19000631980008e530f4c92146bd89060f8a358c84105bd190632086ee8d4b002c1f181eb01ae596a1cad25723860e5493e469f801640ba2d8c00b12ed16be005842b0b6216bc4958ba68d2b060419b8caa8cfb002c15482a68c8b1604312947b0d32160435886bd0c4b1a642c08621027a529c30b462180161ac434b85810d2a1a643088645182e24c43108a6c86ff002c1bf915e8c43002c2c0861112621a64769800b0b02191430889310c4a19f40e581db0d3e22b4310922906b209e47d0467d8016191431286a50c6e4992322d4a70c8919ee0058a428c8b002c35886250d2a1a5c2c086992aae290c0dc80d30a9106e669981b90a9118a644a81ad0f19189e005902c80031954000867a8c3b002c020852b0c22269c14444938016124a30bc00b1da5185600589868c1300fca9a4607ae2e0a722ebc00b0e5d16a600587508b3717c40e78a048b2b002c30445918016490229cc00b0e59147e2b8943326c6174c45a85b88a2b174ca7d8186853f3c6c14f8f1889e722442dc44eba10242dc122917289a739842698e3b1c59134e1288982894b153c2a680e28903057c279443789aa11a2219c5350b4e4f6a206c8c92bed029601b80a512b10fae138954087d3027c0adc02d0a2902ce059815a878b17dc2de83c4877f22948f543ab808a42c21cec93305d90e562d4860687070e5445985d886eb07acab581e686d723f48b142cfa2d2283c16782b91da10d6e8498e1c865b2dac56f882d18d50c4624085b8860309c44c542f98dfe1c0431642e58c222612166c2cd0dbe22da166d1930dba44aa15bc2cd05ca0b0c15b8fe085cb36947fc42cd999a3a6a164cd771b460b0c6d342c7858e40bc80182c31d510b1e16382cf12090b1e7fc82c71d3d0aae6d087a305561f7a157d22903ca0554a4f41f7a26a07dc36e86d3234507de0fb91a0855b00ecaa7429f86023c5a104d18b14f907862e493d883bf17249ba41dd86b6)))) (q (q (ReplayFast.packedGroup 6 0x29fc5868b790ae24aac8f18915149a248425e815f0a7e5604404880d0fca4c2c0bf43c3842e1b9435f80f50a7a123469d854b0896203c41a97190649085e4f580f5042e02245758480842f085c4f580f516fe31f420e88011389085e4f580f50a7a104424083c316fe31f467582170d86071c490895b1a7617e4400949a890303d429e85c701122ce45ac81c5066e29fc21d87c10f921edc978844b17d64e6c5ba853f2b72256c49043c39002296218fc0f5066e43ec54b8a30863b27ac18e8b7f14aa03a463e431d93d61c5407a853d0b8e12044ef8323118a0f0c4ff8815101e1f2c41a8b39063a0f1c18f8411082a49845ac972911ce2374098431f81ea265429e431d81ea0d343448b170dd20c7418f4481890214f407a80e910d6017458080bc890314f44f580f51426244402e8c7709021b943e680f8890314f42e380f513fe203c41a8557069a1afc39a8e390fb61a8c5d985d7078e1bd457f848110451a9653f8af301125c6c4e4410393d6040c3f88a7f0d4a27ac53f853d1392155c6c58f250ace15a45798ba11566073c9978acc8fe325c44f580f50a7a28f44358a5500ba1fc4ae54a3d869a155c78d8f250ace15a45dc81e306ba11f4041922692e327ac40f81c50112200607a83ff080a0c9467541c5821e14f43bc91c910021bf44068803101647dcb8994a52e622c5a081c9eb038a040c53f89c90d4b022457941038a7a040c352897110d6472402e80bc92e3040c29e86a50fe3202c8fb8809245a03d443589df29ee28c402e81cf0f1e02f2352c53d01120f0c0f593ef04d204bc10d879c820703d429e810323922024916880114aa53dc5ef8cea82071c546a485710ba605c4aac933302061fc43528efc820715c40b895d90fe211f400a85ed02051de64ef88c50bda2de20e2c53d0aae071440a91c92b022bcc6a4898d00b9071629e855701ea0d344f587790f961d7c09380b912e203d41a68715038925fe4bf8994935f171c1ff812c8787057c0b8932b16f107160c680f503ce07ac2f881cd002a225403180610ada07141e1497181ea29fca7b95771599258e1ff878692330d3419b8a1291f30cd463d4767880a04b23b1c1fd01c21d9a35cca4b02be102207acd1301ea07240f2815f0a7a258c35c8adb00361a5468681ef27591ae668980f512c607240f281e7007e07fc669876f0822057c4f58ca3233e24643b140f592e214f447c8d11135e28f45b380f51a12164c40a875f18ce5b0cb5a40f592e214f447c89af039e129c07a81e727de1bd435c80d102be208c1448d0d0ae2103a4d7cc6719a625c451e8b670a7a04fc916880911f25604689497196ce0224689490d82de034c0f5480196fe22ac52a46959816507456b80ff112919e635c85948a7b343c34a8b7b100232d420d867915de353429e8ce7039e01bc69b848d14a225a410c834117c5200629e8ce70d2a2dec6a681cf08521c540378d3703ce24344b4469593d614f46738d0f0cf2038c31583611a9a2bbc65a870b0d2a31e233ccd4d0a7a339c687880116f6038c03780891a6e294433c834d1a8a526463c8d0f1a9a107437e8c22900314f49ce8ce68a7b31e429e8b7b038e343c1ff957114a202246a6453d98f2343c6a683ff0a7a29440e483d3082a0cd421a87c10f8a1ebc4018971196a065421687151fe6355ca0b89af10025634afd8289139a09ac7f74971a9462394577801b1a890e5e1e9947b072d14f61e989eb003e32d45a98c792c2a13b2098c0db02610c4621687150392065435a8b0900320b7438182990a7a0c442c3897096ef0d041a18a5295d725fc5ac4a4d839e4eac9c6497f882a2ce2490cd3f12fe24845bb8d4317aa2bac526858f161a34f2526cd431a16171c4908b77039229345eb8d3d0ae235042b3812d132a0ffc202841119c64e3407087ad03fa22ea5ebcbd515d62c346a14bd59a8624845bb801b15ae4cb469e49219a16248467184171a86022452689951a8124864908aeb02fa35046a18089149a2aee9f7815f03bd24860e78d431576248469e4bc18392505cafe8ff2977f06145dec5c92b912eee19b943c884f0f442134bad806e00ec17f4b11839e5b4211dc3a9250208ea113ca41044d080e0e4820282bb221c0ae4a8d839e0fe2455cad7002a22aa470ca8d13de23845888089178123865de80ab175a0cdc54689ef11c22cac56b801f06b222ac1e48bba951b2a340554bbb880a2072546cbbf177a2f042e389ff102a1f2cb7883cb177e2f045de89950822171c4ff880d2616200c5ea8b1103924f245dd8a8d0f5a057ca0686f5113d2f56208913913722bfa5ddcbbf17822ef44ca8411069a155c08781c9175a0d7420a8dc3223a2eec9c6899111964e7c28b9436979b5374a8d4bcb831649ba5dcc20d04220a225d4c01500220024a5d888a974f05bc48488b4974b057c0f54ba3897e4fea5cfd00d071a509a35dd503255e117c42246938d261aec5834a2ba09e124a1dac0a914560a82005c00b076903de00580f68593002c16442cd80160b321b5c00b06d50aae00582aa856f002c15b42c780160b1a1c1c00b07050abe00582ae86eb002c1ba478980161e221b3c00b06cd1e460058790851b002c14642f580160bd24c7c00b131d0af600582bc8d6f002c35b42cf80160b3a178c00b05e114f6005853c8f9f002c3e740dd8016) (q (ReplayFast.packedGroup 6 0x1afc0728521047e11c4404880b101a203c3cd87e523ee4c2c41a832108c6297c95595db26ba02f40b38291046215fa231c0e50b9210240fe80e102be59240d0846314cd08862e48a4908e617fc3e28a5f26160884204450b94e20e940188a4907a6142c03d8a2c8a170fac4f481c9149229c40ca87151fe61daca268521266e11c64d991c9003e49f405e43eb874a00c41f58a2d149211c451d84290ed628744dc944288e3591452443eb874a00c45248a7108362b8c0af81eb27de038451d8a5f0a96085a1d2ca4914e20e9440a87cb08e2142c516850f13d2106c1f5450f945a21f49ce86950e5e2d4c51d836308721594807447194e20e9440a87cb14920d0ca258a4908224f2423889e88a17355c4f48a71074a20543e58a4907d611c620e8a1c874b26cc8e483a487d71dac21d8a48874b02f400f844b2c1a297a1a3c3a51a3228fc2ab8d1a866708fc1a38333065d059666d936519b103c63f2853501e25c140b285eb0a150f6e17b813903a10d4e1f181e88653083cb6488b117c10c8e2b880c524a90c7e0f28ac90623072c0e7924284ab410c80e838b07d63f0a0fac5950c3a0b1a0bfd4831131024e049801e82f714cc34d86cf08e105e625a801e812f025c00f412d883a03c429f86c302f607d41ed82550b3e17a428741038aea229207fd503003d03d660b801e81e7152cb19950d089503be3958352803f040c07f80ef01ea33a45be8d4f025a02ac209801f052a006c6a3949901e631ea00fc0f501de04b405580ff19d2104c0818b7d131205e42c78d470a7a007c20092d682f303d40778a531a9e173c09680ab0e1603fc674841311f226ea096c0ef020627ac5be410381de353c07a80ef01fe33a40e3808914a60ffcab88c7a81ff03bc6a780ef01fe05e4081812d124203d40e7853d01fe02245bb896b10fe51ec7ff412d81de073c0818ba101fe17d4267812d02f31e7c5be412d839e03fc04493ef0c12079a081c0ef01ea03fc2d78b7d18f6022419489fc81ff040c07f80ef01ea0c945be912114a5040e0e780ef0a7a0a5425396131a8e472440591f70f1e353a07fc42b279203bc14a8af90a7a172407f858f0b6209a48e395db02be05e4987939a81ff03d407f937901de294c19a80f50a7a03bc6a787a701561b941b78b0d1a8e2f0441981c306220de207fcc7b01df0c7c096810301de03fc0bf8767030214f43b9801906461ae450981df02be5ca405c86888d7303d43b3853d0b920c7c0c080ff01de040c2ff85990f8a1f2498592f1034227fc35c43238a7a1d9c08180ef063e0c8c07a8b390bfe129c5ba477381ea1d9c29e80ef01fe05fc1918411085610ec9e189de8ecf03fc3b380ef08564f244e4831f01ea2acc20c853d132a2bca3b3c0ff020603bc0e7831f064603d459c89df14fe106429e87730f5a05c43b34773864603d407f89df063e03bc59c84190a7a073cb09876781f22de207fc103064a03be077831f064603d45ac80ff159a1d9c2d88c5919c217fc29e47678a7a03bc07f8acd01ea28c418f91c1102a1f2c2cc8c588de307a4352c0b9019e1a2606d931b09db039410140ff864603bc5ac812d020603d400d8c0b0a7a316467280e50e5e0cdc2de8ce10a96547c40488150fca1d7ca548921283a03f407f889514624c640f5412d81de102c4a4410381de0c8c07a810309da2d6454c8b790d12277c202812c8d130c8c0778b59039e14f456f81e516ea057c2a593ad16fd04b6276853d064603bc5ac8a9916f216f409680f489db14f4077801b279210ac67285bd01ea22ac3b38a3082070c8c0818a7f0a7a0c8c5bf80f5063e0d0c3d38b38820703d41a180ef063e1e7c6758acd0a7a1e9c62c40ef8a7a040c0bf80ee89034cdc5f543c38e1626ea077c0f50786040c18f841307fe0d8c21a8cbb0f8a295403d80ef1006006cac443c3820603d418f84130646277c29e899516fd040e29e832302062dfc2e380f5021e0c7c2098b39066e1e9c53f80f30ef1040e00a85b1039203d418f84130b1e040c29e95db0b924e6c40a87cb2c1e210a081c3d3063e040c00f88ab2c2a2d4c2768ab2863f0c8c0818b49063e12041e18c96890310ac31592df0de22b1a1e1c0f50a7a040c1918b49063e16c4658854b125a163c6599467102a1f2c62681c9152a210a1bbc3ff08790c7e29e81031446155c07a834d06462d240e48c4d063e325c2158b090c564f243cf83cd06ee4c745d08569223a1dcc16d948d0bad0c7e29e80f50206105418f432382060f0c1918a23011232e21e1c32301ea061420d853d0f6a0f0c5798a55131a17b46a485bd28ca21340e096f110850f0e07a853d08362efc19b87b518f90c8e29e83230f0a03d2191c103189a040c29e80f5083a0c7e4ca8cb8863b10749c141c5902a1f2c47d417f923203d2081c0f50a7a27ac0bf8103038a29545bf855702fa085c55d8cea842f105c4a941c582fe27ac29e80f5038a085c4ef897f16b1085e07a8103038a05fc29e831f042e479c5094217838a05fc081831f18b10716081819b01ea14f40e78429266a0db40e293ef02be26ac574930b25561f14b7884a6820705fc4f58103063a1a920e2c6e50d7e14f42e3817f13d603d44ef8323069a27fc71c880d0d46200c2eb86f525de2aec081831d14fd05fe4f5853d042e1b940e784290d7e0f0c2e38089038a) (ReplayFast.packedGroup 6 0x113c37a818e80ab037406280550062005408181af148a28fc37c8187017a565c806801e835f0154018801501ba06bc37c80bc835f03cc06e810315ae0e8c1ff95150bee493c4ec92d6830f0794a43888d110d040e08180f300aa00c40b880bd02be291406e83472759040e0798055006205c405e86fd002a03741d183ff0206072434a8b2b0aca10e455089cb29d248aa081c3a307fe03cc02a803102e202f40af80dd2a2a17dc92793ad13c2152c4f340dd81e6015401880c502e603744f88a470cea29145dc81e3092a017405e81030a66213a0b9cbb903c608c4081896901c207f444f85f10be62c1c0f5850329d20f8c22c8497093e13ca081c011000e040c144954f1236175a081c94b054653a42eb40dd9772015401881e30022001c06e8715020625a407081fd113e17c42f98b0703d6140c1f184970ada29a2081c3a3197e0d7c19e8401051218544e7894e81bb2ee402a803101e603741e588ef1022007a06ec0f307460884397839713d9031602a8031002a02ec0b7818d02b22b2402a8031041a290405dc18b110e061c0f34055874602ec0e480dd00aa08340d78173018a040c2fa8a411192133c21c8565047905ce02a80dd017607240cd836903d617bc9d14103835e066c1e6819b01e606440d780dd04be1efc1118103142a286a081c1af01e6066c0c883a302060cdc0b94103835e0374079819b03221e9c081422384be088c0cd80f3032206bc06e84390f7e152423b80550a62201450c822d04f209b41ca84b484f303cc0cd819107460ffc40e422d84de097488d873507c1088e0cd80f3032206bc06e87bf00aa0d744f983330446040c11687a7215e219c13c425f817607241d180dd00aa06bc06285f501e6066c0c8823d0ad2159428c851704021efc3999685017a0ffc12f427986ba03cc0718a19073e27d212fd2d714320c0c18b826b06b908f60d7819b04f20f3448240c5818a36841bd85490ad2374c1ec89ca835f015406e80bb03920e8c21681951fe6505c943958d29b603142a4821a80ab066c079819107460ffc02a410381562894514854b0901015612f947b064e08f402a81af01ba02ec079819b0322173c08185d703a21bd406780db119209dc3df8435248e1f240558a25076228a213bc1c9085a3fcca0b88ed0aee4a1a081c25f28f60c9c11e805501ba02ec0e480f3033606442e782ef09de07ac0af9449087a1f2497882771fe6505c08195fa84ef02ac512844b1451097e05d81af10720bdc13c825f085a066c590425f8e4e08f406e80bb0392066c07981910ede2bc405e846d163e1e8c35487be847b037405d819b01e606442b9850e80ab06bc06e80bb03920e8c21c856500aa20e417b823d0b0248ac6d089cb04360f64216837b1ba5015606e8565087206bc05d81c903da51ec1ae823f04f221544a68905103609dc12f89a3128e260c918865500aa1dec5218293142e272cafd427981e6066c0c883ff0745088e079819b0322173c1e18a0c843736846f283d7139506be05d81c90bbe17d40d7821b10261ada10dc1af017607242ef89150436175ca748924843702ec0e485df122a066c2c0929d17520a920d7c0bb0392177c48a80bd01ba03cca3d82d905b607ac2eb815f0dea208c52d85fb0eca541206ec0bb039203cc0cd81910b9e0e8c06e87ad03fa227c0af86f5035e0a2428683270bbe24541fe80bd089a208c2c18a190ff6105499e41af81ba227c05d81c90c9e0b742fa85df0176072406e87ad113e2bb441486f502be07f4070819b01e606441d182fb04d6506c3df83ff114103765dc80bb03922cac0f280dd01a2235c10d891f051102ee079819b0322173c1d18521035e14d44f2846308020d0c47e95bb126202f41af80bb04be09e413585e3047e0a4449589390c4e28041cc80290445118e4b480e103fa227c0f58b07285a1bd40af85890a62118a29ac4172c821784299c0e1174914860cd80f303220e8ca8a852113ce1dc452e45218746066c07981910a422784ac78a968a4303cca8a819b03220e8c2a5821713b203cca8a819b089620543e581910746152c10b8ecf0875143e43a885f10f2216c2ff886e874703cc2878031146e14845868a1f017a28e42f1801f0ba20e8c6038a33101a112a290ca2f10c628dc2878031161a02f451c85e3003e003c1a1840528f624c2007c7410ba2242400783828a1f218c5178a3701e6143c50f8d5713b6017405e91c91012203491688030a4207940e086fd25de4fb40f84521946e03cc2878a1f10c601743dd450f945e28dc07987b513b62b5c00d88ea8a1b03840fe82fe8a17021c00f44e382be47fc00f447181c20bea231d3e901790fae15281d087bf05f45de43a588ee007a148c015164208c60b885d328761762110c9d513de1ed44fa40f394e629241108405046228ec1d280f3006229245168221068629c498884e3087a56ec4f4815f0f9202f458481eb25e21aec4d9801e84630e940798031149228b403d8a7081e729241108343074a00c453882311476100474089e90392505c2168ff30d7e1e84a3d80f3139a273c41d8a5f17420f7c1448a67134e16ec29f850d2802175a118ca4904420d0c0e784290dca232c0f384050f2e24c2110ca71074a00c42e48a4907d627a40e4850b147610ac584876b143a0a2c1108a2d032a1c54a0b8ff3084e))) (q (ReplayFast.packedGroup 6 0x205c106885103a1040e25a8102868b1c54481431ba6161734a0c819c86133aec73e83091d590c6614a848101c50c567dc8e0d022e3c52189ce252996401a178c9f905c10b56a41822085971a8c68f42b581c207aa155c5d5003d0a9e5b9882d15cd09fe1328eae84f340fc82086d31ffd098e72382b910ba46a2125c24b0916121471882cb1ce9092e11782cb212a428c71985591e6908be73c84872355081e24584851cea0ae472241af802e069a05ac0b51655051e0c780d72aee21ec0a3418f81ae063c43d8354831f035c0f3869312b903de10681eb03c62904306837481a7035c069850701ee07f20b0d13b0912450a07bc0f7008a553c28340d381a6035c088d42d03cd034e024954f03f9030e498892b04a6189a012c0c305e20094069905102c1034e178802501a61e5c0c78b230c7e04420c7c2f1004a030c0b040d385e2009406180d302c326fc00540d385e251ec1788025025e04f40b080d3047e098ca41869f031e09fc50886d1128d063e0b082f1004a04f4069822f0d16520c34f8263047e04bc0618a07031e293c54d8a650da214220c7c69f025e04f43c38559103d05860b082f1031e51ec061800b0c7e0cac012418f804a26fc1784161940200941788367137e1a7c15a82f1018600941f68855035e04bca3d402b87a65a7a012c02b004a1a644be402592b200947e5411185121bea015c5a9004b030c178818f004a24cc00540258a620bc41938215004a1a8c08882d50f3220c44958207155601440618a9d0056043c09b888306322a8c1538489049601e43a392672b221b9a088c2f11256081c0128111073a030c178800b02c2063c09b827882c3192c00f947b021e04dc2b08a9b110a2504ab786fb0c7a210418a8a08822324ac012864b040e030c088803102c20d1400582ab003e158437d893906b20c6c189886486b304444ab8b8c8557030c1554345804a0c661ce82f082c3009432582f113a255ba012c92b040e030c1a282f10d3e002c1558161153a2994536947b04960144012810f026e255c5e68a9b063228841a3c73515210586a3d810f026e058490787d70e9a0d1c4428941049642d21a3d20f0fae1d34b02823f029d0586015888315462aac027824b02c22f3418c8a0f0e6a2a7a1a2c93305e1081e10382f08683046408f88828667251c1a08a428187063c06183330012010c023804903a25ca414e433381860ccc1a282a30ac2035c281942d0fce248c1444345a4aa11ac23382890c22035c4be4343a85a22ec0f443338ae2030c93c8333019228042078708866749e42d440c38666030c93c878c8187030c2b8899281871924061925508d6119400482b3834e0a22061c3330c92030c27b967923862804178956f056627dc393838f0f9d0ace4c782b3071e1c9c41e4341823204444bb418fa8f60bc2061c3410686030c0e681cf12960a22061c33305e249e42788de709aa120c14482112af61db42d68575137a281455489ad09722204061865f031d0d0e22d86490a550d06199967903d50cce27e864906650c5e25b801e85e307d418b82f10656192c19ed4830c2d0cae06b818685e30bc4018892b165224c2178c03106560c0c18b81f5130e13ec32296810c8e262c1789535007e0e3c4e942f183ea0c5c4e7800905e10cce3229680865707d4a538316854353f41504317858e0adc49f814086070d14195834118e10bc627d87e8857b0d34aeb42ab9256189c2448a6e8203230c08089a0854f2a741fb8aa2854749c4148c64d0bad09fe49a8a11128e55a44104279910a122454d425f925638541c08e24847b2294297422d885e4dfc362422583d608945208aed24ee175a112c1e7044a17c4abb82f4828305040898030844b073c0e681eb13022904505822508aa0bea111c72727e1034e1ac80d50442034ca41859481a703540698cbe844328ac30b41af95161564420419186ba26da0c7c2431549061e06a86252d0104062448a8681fb192427e80d50c425a02079c78714de121431340d18b360792005c4b50016007a05ac0150192034c46b812f01fa24040e480d701aa555c0f294d50a7602d205ecf2302223a8202ac6531cdd00c602a80d12aee02f4b8b82e7119610a402a81cf03ca0404ab680d100aa55dc20581cf03ca02f4b8b82e707f2055409884a7006221cc2b48549203900c601880f2820301540689577017a5c5c17388cb0e6603cc20581cf03ca0fe40aa81311212129c0c38101006300c40c84101839e0794205931d083d00c602a80d1017a040425380f32a2a55dcb8b82e71196104417781cf03ca057c0188ae31d9e3fda0c3d6a9263a0f34a809573179618a2080c0d100aa55dc20581cf03ca02f4b8b82e707f205540988909094e00fc964840d0202540488b40bd81a2242402a81cf031e55dc25383f906d20b6414c933503ca481437a815f081603cc0c381af2a2a1ccc41180bd0ae2556437f8587116601641e6827f0ea106be0c7862b00a9063e02a81cf03ca52340c3c6f500aa4b2406884a701e654540e781e502be4aac42940d1a8f601540e780d103ca1c9c33c40d180aa5c5cabb81cf03ca0a9c2b880bd031e03440d3947b030d063e02a95770c8a073c0f2803f2d022114325947b0cf9061e15482f110da0aaa081c489003d037641c82bd132503168e4880b0fc2509c0af8545201a) (q (ReplayFast.packedGroup 6 0x38caed810b2736203440a930b0f9626ac5b18b41082a1b1c21d404d809a005c05691c324ae017c1798113079a0834b3680170e22242445c405f809a005c8e180490f1642c492b85d1041a017c8e7838280bf495c24b804d002e02b41e680492386083438a85d724fa48140cb88f111150156166869e809b02b48e192570ba21944191820d002e037402a849d093202c43c586ff0cfe09742da862d009a0b7c02f85b9014e17cc39886a0814f083492b805501621e2c12e867f002e470c37f85b50ca218b402682df015a037424e849900be174419185b9014e480468b811f0e1e005c16f8121066210e2090c3bb2172438c8ab896f22e1047e8e192570ba2126419187330b71029e0e78733270d017e1918651014e0b7c106862d047e0124458805f03ae0ee4546405f8646029c024820d116223242db868b2386495c2e8805f2402345c08f83311df9047e2178425223645dc8b88f4d0ffe42da02fc049041a22c446485b72386495c2e883230be6055c0cc8825066214a421c901c809b470c058925700aa1e2c328820d002e19fc37f85b5093a03740248323004a0bec090922308fe4e8c026805f02ae008a026d1c30162495c02a878b0ca2083400b867f00921bfc06e85b505f611fc316832327461a7424e868b04ba08fc24c85d10b721ccc38a888703920134212911b22ee45c485b86d90cad02c602a849d01ba19441068025002e175c2c082f302422244024925723860834b3685d10646482c9738151004602c43f94055841a470c92b85d1023e48143c58055239e176202ac02501ba047c3c582872386481410686510092495c24b8055041a1744aee85d880ab0a1c241805482bb46143a186d30dba460a02ac66505f21c9c26886650b6e005c398873300aa0dc4387815c80ab1c542db823f002e004c02680612c160d2410093792a0e1094087805522ee45cc8ba8fa7004e2f3208fc651023e175c10680170b02224208fc0250092470c92b80dd2cda175c08f801705e6174410692890972237c23d81550046073448a80b1024304840a2c1450061047e8e180492cda083492b849724fa05440b0805f023e008a0b0c01705e60374012814081bb005c17680cd002e0bac0f540ad804a012419191c324ae037405685d108860834a4393bf036e06d4135851505f6082c0a040adacda1bfc221820d002e160417682f30b6a1a0423c9487277e50cc0da81410046096405695fb0cd104f638985b8823f054c058891481bb05c48e140af9fea24c401ec381200d0096012803d002e29ac04280af02d200544848022815f009401e8a6b010a005444381e4810f1da47d44025815e00f41518025007a037408f92050ce2161404393bd07a2004c57a93ef2485021e00b8015010e0e0a08fc0af0bad044e90281ea81bb02bc00b8269019b48142eb40c9875a5bea057d2c1093600f482d80250e4e2c7400a8017079a1c4493e89091161009601e80172386495c01282ed05e60b8449480870ba2083400b8382804b495c2eb878b010e48148e185d1041a176200bc01703ea02bc156801701ba520c0578025055a0a22012c0c9015e00dca9a8017004a0332057c113015e005c19e811f015e005c35b82f7037e02bc00b82f70d6e076208fc0af002e185408980af002e4a7430b4113815e0d7a07ece13248a047c74d40af827a21ec057813d002e557415b40af827a005c17d8113015e03f2089c13d019200c400b8112827b0ed400b879c81fb005c17f818f05f5034625a801f01a203f40b08e5481fb12142458e5281a312d400f91431cae121c89e40c9802e032424980d10192175c00b8678819b0aa405340c9804a005c0d78616804b529c00b82c7002e0adc1648992802f005c012878d002e247c0f540bd817a386a012ca57002f51ec09e80250bae257c00b8a34804b009405481a6804b005c4df947b0272035c0648645127a061c07e864b00490326a3d80d7027226fc00b8a27019206e40664025804a1f0c25a801f1c8e0ac41ad41b986f6007c92b82630049034e27c9270819b44048d882b9134503261679051144d005e064801f002e00c42aa855301c5005e00b81af019a005c064801f01a618fc32481b902721e320dcc025037207bc2439095056243f20f7ca75004906e6457802481a7033400b832b0f19033600b80cd0c965a0434b88510df603242989557148206e200bc0cd0192007c00b81ef24ae24cc06981390a7107be00f81d107b600941f68487091621a412d87b281a700941038a63045e121c15c90fc802f034c00b85d712be063e1b2829c81a70334064801f0b5204e409780a90f2e00942eb965b0542092a066c0c90a62034c066818f0c0e035ca1683530a0d063e0c7853101a6032400f828924f249720c7c53101a6033406482a1051209bc82882e881a70324298818f0452009406982892af60acc20281ee85672e842639316845304e40f3418f839a063c15940c9a8f6032429880d30512035c4a8897c819314c4114803106b204e4064862506cd03262988359045200c409c837b004a04bc06482d323da1ddc2c8437ba0a20dea1acc229006214c41ac835f12660dee93c84b486bf0d7c0f34367ad0224f4a2342d386ce101416983698a7e14dc68c4367880a0b4c68a854b1a410d7e2f881cf14050d660468081002e079cabb81cb110e) (ReplayFast.packedGroup 6 0x1cbc0f2815f00da044a055d41d122501b6007806d085a02ac08382e501c617240c0948903c24c2c08587c508e9046612b83c080db003c4f5806c82170b9490980e280db042c1728107001e4f2414a80ab00da564c683410b820e003c9e48295015601ec07140b1803e58740ee406d801e4f2414a81c9020e0b94071810b032a1c54a0b86b500da0cd46498b0d191615c4955883304aa1eb42c3822a80db003c9e48295020e042ca0b86bf1fe6039435a839916120a2c31580e30b920b94213823f0232167c2d080b117d6202440688150f361f9440187cb0ebe144c21e812701721fe409e81930e421c7431886f5015a01b45e08c8a80db0c84b6a865500da01cc8664193801e35ac4198d70827b0a5400781c901c615e458687f5271e35ac1c585230a3a188a058c00f27920a5417280e30a9a02c458687f51ac21bd412a4119801e4f2414a8ff301ca038c2e482e502323154058411997d6078440a815f0ebe4c64b9440b1801e1ad4298811901624aaa08cc2e501c615042a6800f0d6a3fcc0e4833b1aca03840fe96488217003c584828b0c560d8407193c9052a172408382e50156060409e810b0832100c2398319034a1c143e0811908c21cda085c10b01c504f6083800f27920a5417280e3066a042e6498601002e038c17281810bca0584603880d0b262fac641853101c206e41314107801e07244ba82e5020e34a42b88017122a042c26384c90996038405687ad11660a842c382f90326082c0a3813c820f003c0f6810701c60a545868d3085d3005c39742e5816a003a171c09116350b4e1d28528821f043c878420b821e082a04cc10f01310b460878564820b043c082414b821e0d72018c14b0061050e0a180308293052401841b1836200c20d7c1af006102360468030812b02540184081810200c2049c0930061036606c803081ab035401842cf8aba00c206bc0d7006104de09b8030825f04bc0184135826a00c209cc139006104ee09d80308117022c01842cd86aa00c203fc07f006103ee07d80308197032c018407d80fa00c2099c133006102d605a8030859305c428f42c78bf210ca15cc20f05c507fe0ff8ad6856f16fc24742b39c0a05e2158c1cb0e590ab600b8ba684cf099c1e542a98f2e25ea151d1b316e50a860fe83428443088415b429d842212ea069c04301a50a1e00b850c81670fc4059427d84b21242134c2e505bd0036006878884c7005c425425d83fa140a12dc0170b69095600b83788497005c484422f802e16020fec01703f908a600b84ee8417120c2b34207890611aa100c48308cd07d62418686803f12e400f41ef8962007a0eec4b3003d076622f801e83af156c00f41c38942007a0dfc4a3003d06e622b801e8363158400f41af8abe007a046c08d003d069e24b801e812b025400f419988ba007a0c8c4af003d063e24f801e830f12ac00f40818102007a042c085003d023e047801e82c3174400f415788f6007a0a3c479003d048600a876f1655037600a88c6819315e459740a784fa12b2044c015119d017e2f68030801f003c05380c9011234c2007c05f0192029c14a810f002e0374404922d0216003c07081fd015a25a45838cdd03d650b47d683e30ab6348a06ec01701c6597c5f58d1b0a621d8c0ee40a78192005c071805f052a05f409080ad01ba058400780a681bb0a540be803101120372090c05f052a038c0648017024200c40448157091a051c683850d082e0c9c1ef4157852a05f400b80dd81ba358440485f9245a4afc68388cd02be577a090c72700be0a540648017024205840ab800faaee4fbc0af800e82c3038c10b91e7094a35820abc17d01c6029e6788d070bf2029a090c6f5052a038c07084a7160e07ac5c18503089a162429883a1042e33fa06ed65f1ac103260648b6316e2005c02f829507fe53fc06e411f81c207f444f86f510460e840af844d05a1044e083829481932e6c06480ab16822dc400b811300be0a52089c70b083235445f7803109fe0ef2064c017039e23643728429020e2e6c4658019266a038c14a836f161a2e4c2b892ab03861dfc1bc8409077e19842c3817501920d1206ec0e324d61b0496b85dd0bf214c4a638b93170e02c607081fd068502460488030815b005c44f4089811200c202fc05f002a005c44f81fd01c202b425381e3160e07ac0c583e308ae05cca748190815b17b447f890d17061c34a15405f81c6041c00a80ad002e042c55380b100be00c2058c089064a341a02fc0e30216041c02f8d611926164c969876080bf038c08385c7273620543e5876118c6017cabb40ad8df2576a053c5c701124e6c018880908a248b495f8c6280bf038c00b80e102160354018840b039e1be402f80ab030a029c22885931905029e404880b245a47dc9be8c930f1e322a02fc01701c2102c37c93ef0216035421488cb13720b9c57f85d7035a06c41e39205065e222447b80d0801f038c00b80e101aa00c406d819b0b92003c9f7805f2bb64e6c406930b291202ac214817702aa4de202fc5c9255602ac1fa8f1f291210442d58b86801f038c2e4801701c2042c06a803100be070c00789dd07fe33c4b2c8b62801f066c00a8031014e02b400780ab25da0f3495c8f1f19e102b6018801f0a92507c039831b1019029e01885d10b0e007c2b4854900e61e1c12a8e1c80bf))))) (q (q (q (ReplayFast.packedGroup 6 0x2fac66a80d50369014e086870b255a06042e78943239217dc97a8809101620348ea87e1100615bc9e2866f0cda1bd437b857b015a175c66a86a30a96014a0f1c1ef004a007a0dac5310541046605a83990ac610b403b85571fe6563435f81c9021a1a9437381e90d460bec0e8969f0232052a086c10d00ed047e35f89068037006c1748320821b043408f81b48107020c0f1411f852a00540c6811f04620c7c1718b5f03e7302c59586952ab5047e00a824b0662472440a875f00d6047c0f981eb03ca02e401b8887010a154c09582c9869a003a14ac11f020e328400b81091936472440687dd04964cb449381f303d6079401b80e10396008c64c8085010620dc47041b5821a047c08381b50212326c08f8107036a07cc2fb91c90636205414a87cb0ec231220dac2c9067a06d40af822b265633ca0dac33d0592005c0c681f3036a07ac0db83c701c20aac5e28cf30aa6259219ec3430592063408f81f3067a0dca1a1c2c9031a0cf44f58b64867b4cacb1a815f055606da164c18d04960054164831f05c627ac5af42c98ba60034164431f802e07cc19d80e102e6052c11242e3802a047c0f984d50b261be440a87cb0ec2317a08fc945023e1be466c8cd5063e005c19e815f03d6036c06788b5036e0b8c66f433d83e6047c66a8593101647dc4a286f919b2238c66f411f863e25140f1800700220b2466c8017023d0c7e4a2823119b2092c18f8331912a06b40418b1a863f16f42fb91c9101647dc0648017128a07ac0f2803701c2221c66a8085089e2e7c537423184624ccc0b88443063d0b2e125889515ad04b6a54800e821b003c5658077021a2b4416580b514f604b4557432b812a0502165c32b159e043456884bf00ee17e4a3c88090fca4fec557410d86562b3c03b854b002e0b2c1d2833d14f6043406a81af15962abc20e8b832e82149a086cacb067a29ec03b832b159e152c1988ad328ce20543af8809245a2abc08696b5038202e40f3433d80ee0cac5678acb020e2afc44780b5069a06540e480b5002e3fcc13b941701ca036cafd851d0d96267c0f4857504b6011c26e4331867a0cc453d433d959601dc1958acf067a112a165c2cb14f62b2c03b832b159e421c19ec8150f965382165c07706562b3c05a81c906622b4c44b94270742057c37a81e90bae02e416543319596041c55f832b17810cbe7f981c9002e02b43d6941710525634a0d83c10fa20a22195c01701c207f403b80ad03d62c1c0af858904562b4a171d6350555097600b80d904b90a565ab8107168907ce03b80b5002a017c0f98b5f052a005c06a8b6503d6057c9d6853100620b3400783e716250a560f980b5002a017c5af807700fa024c0f18b5b2c6a2d920f9c11303e62e5c17141f3822607ac0b78b83002a017c0f3888703e607f412e80ad0a0a06c4326820683e7005402f80772bb6044c14a81070656326c19d8d010b8e4e6c404880b102a079c91687cb0382317c20e80f11a4e07cc67a8bc701ca11f4913432b83ce17c403b81eb02be062c083932b19e63284a13871505560c660ab85b8852b07ac0b7815f002a017c03b8cd9052a0c6466a824b284e22541558157065602c218cc1eb02be0a5402f8cd9170601dc0f18319065714c49d68cde8633050c28080fb089a003ca1f8cd6852b017c66c807700fa024c0f1942719a908662f881e8820f086405a807706320a5418c80770f6a041c56c43198432005c06a8015016a01dc02f81eb02be0cac20d87b506323402195c07716be3f345b24323864e089218cd5af03cd086618c8077002e0864195832306361cbcaed432b883601dc1958d0101f303e4007432b883601dc192c995001d0c8e03b8b6518362d7a10cc21906310c86aed831b98160394595800f0172155c1a684e4863301dc083800f15b24c944ca42e58556024c0db422b8456208a14ac10714f50956070846884330e64084c01502e2174c118800d03d60f2c084419394b2271203bcd0519b6095464e807703262b549fc821904c710fc007419399b6095464e8077002e003c1a6819316c21d1420d818526aa2f8c07081c10f8a07a4401817111ca33f20c9c01704aa3274385819284ab01dc66d8d0504c6355c5b0874518c21d8422887c510060952131c07719b62b5463090fb13d62d8212ad2ef04571bd4056419380362b5c3978cfd2c9a33ba03bc955016a01dc3a2819315aa078c0c581728327005c03b82cd19b602d45b0817d0e8a035c0fe80ad050e003c17d821f05ba31849a693a280ef2f240c98ad5016a2d840be8d050e8a035c00b81fd015a003c37a95d5108e4a94a85807702be06c4a1687ac834b092c44a4193816a25543a281e301ae079c003801100fa089400b81fd015a0b24a74895d07d504f61128113802e0352085c3a50a59041e00780e3002e035403d85c90302041c085841b15c62134b9e815f03d20704a328c5e821702d45af91c9102a1f2c2cc8b34820f003c071801701aa02d403d810702162d6c15081b10bc62d92085c5c92a3e20345b2870b255a05846034107801e038c00b80d500f6172420d87b515c6057c0f481c1239a48b4404951f136605842c681b919e5038e00b800f069a155c24090a5001e155c1a684810826106420880e312161a92071c00f0302077c0af929880db072400b86f0801f003c0e481ed002e) (ReplayFast.packedGroup 6 0x3cc0058a6f01aa033c16f80eb09b2046c01e8f17053e000201ec0a52a66015c1584021804208fc02d822112da00f4033823f021901c613c8c9f200a1b7c825403d8042016c03882f7250600f2038c021047e07d40618071007a0084007834b012604ec11f960107a2026a038c23f018600f401b80210c7e016c1108da31fee029c7ff80cb03221a1432d865d00e201640d5809880e3024c04081910c3e197403883ce8197030c007823f00b608842aa80d48187008401e805b250620e204dd347204500f611f803d01360434709800f0696016c17d823f04420352057c6e500a5016e01e8021047e016c04d86b1028202bc4958e131be20b0c1708e21019619640618e22819737c47099575006102be02d823f004200f404d86b1028202bc7e789391d2e0b0c08e82e100623f6c32c8fdd01871b4c00740af848e005c02d823f004200f404d86b1028202bc32c90051d360b84801868d03ea070c3e98ffc815f03f4018409b90e2019e0338243048e3ee2033c03d0c863f3a02dc05b007a2cc411f8067013602bc7dc838907a206b47b840af847e008402d8067095a09047e1800f0db21b7c7e496011f8d026e9b68fbc80cf016c01e8fd31f6a2cc411f83d1035a0e247b6405b804208fc3588224807b0084033823f004200f402d910d0281019e32f823f2b4100f601e80671fed01c601b818d116202640654067807a368c010865f047e5a74adb95a104720104254806680b7550c010403d804200f417b823f0cbe4a8a020c5e7029100f611f8225007a0b542ca403d807a08fc11280212d3a197c06a95a1062a093470b403d847e008432f967f004242149bc803d0042421411f82252d3a4a742ca80d5062a0c1412680711c3500f611f959d004308fc083803d00424c1c057870700822eb402d820f05ee0bfc05480230aee198c04d40418082030a075c03700b6083c06a8131110e02640d69627036606ac1d4868281870084983803d015e1c1c083827f004200f40578707022e01ca057c24904823f12020c04105ce030a038c05307aa01c2020c17f0043041c11f811f015e0084827864b0082088422283010281010611f82e100e61cec0754021804202bc08f81070082030c16f827f00e5030e11f8224808302bc08f803d047e030c02081190281010611f80412d1a097c12981df2091008611f8020815f041c01e811f033a3a9c0da80af039a077e1c09010839b09241c08fd0823f00f4083823f09220674753811f036b3f7c1249048823f08fc112823f020e00f402092750c1e047c0da819d833a094c4f141b58c26183c11d419d9fb2091c70f411f807a041c11f939113f63dec1c680af92720924313403d820e400401e94351f9e09147dc803b047e49dc1228fb91d4e02bc11f811f1d4e3f84b8b893100a646f41eb83a71ff500f66d18107047e045c01e83af00e6047c983805b0cc6026c0bf82e70449026e17f809b00ed047eae2822482335614454800e807b045c7fa8931047e567c11a9307000e5a3401e4117820e08fc1d4827d2b3e4c1a083cff7105e08fc083810da09e0892083d021203e1b7400740eb85e6050401d897280ef199c007407396160fcc029407180e21ce475b4071841e01c402d8225006e09a494e80a900461654158809901a901c678e8ff51c2a050408b8269253a165406a405380a6041c086807302fa01c403b801701d603540f5815f2bbe07842fc8531033a3262075c07100a601cc08690fb189101ce086805300e601c40758927168a02d40078077069a03be2ab91c1132a20342088803261601b40af940d0dea175c3518229045e047c71c40eb820e014a06bc0b50172036c06784ed09c901ce0388053020e3282038c11900e22d940298c65083a01cc0af810d15c601da039c07118ca01dc08c807116ca014c20e810d02fa01cc67985f929e6202491681f103820792038c00f021a014c2e7807700e604640388b5b2cf6203c41a880d2616200c2a588bd002e1c5459a8337090210443e686bf1c72548c3518b130bae1bd4b73940d058e057c5ae81e50d9207340e58887054a04c410e81d080e304340298077002e01cc0be80d70172035406d834d21f6179403881df2636316c4858baf02be039407582bb03ca31740358887074a489a06bc10d02fa07ac0f3815f0382577c9a185f918b501ce03b807301de067408680d70a6206c45f5800f0ce620345d2949281df01cc029810d02322d940be800f033a06c41678cfb01de31920cec0d717060972039c1b5101a200c9858073002e0382039c073021a07ac0af80ad03fa08ac37a8b07281a06e46804073821a014c039941f101a4c2c0f781eb02be06720f7d41f102a1d7c05c89a901c106d608681658b9227fc0074119865e01dc7f981c9016a014c086800f282e0d348e09071101e005c41a85f50aea0462029c94519be014c00b800f02ca02e407080d501b623c466a81b516ae3fcca0b827700ee039435f8b2519ad06d62a7810d00de470440a875f2d6a315a0b2c16516ae01dc086817d001e07ac5c1815f2bbe07840ef85f90a62097466a4165801e014c4a280b5039210b47f99417065e06540f4807701ca1afc94395fd19aa057c2ab8b250aea059466b844d114a147411485a480a7005c0868cdf192a1c2c2e7800f00ee4ab40298cd902c2301c406951f13fe)) (q (ReplayFast.packedGroup 6 0x51b40a58825050a1c541e640bd80ce13dc03481a7037e063c0f59577028259e40a580150706489c05e406180c2083c1c140c380d213dc1684089a95e034c0f4406980ce06bc0d881a7037e063c02680b501aa07ac023806901120b340618838811303540878089183e18dc38a824b065102260f58235046e004400980650cca02249cb8176821f079c2f883b32d9101a60268067037e070c06a810d059a07ac0d8806909a6043cb3c817107a1043e03380d5036203ae06681ea80d3019c06a81b103d648142eb804d00ce06fc0e180d5021a04dc16681eb008e02d40d881a705b659e40b8816d121255dc00a802300d2065c0ac875311c20f2421780eb073504361418224820f15c4a57821880cf037c06a81eb008e041c3248066820f1af42eb40438086095204cc09903d5040e32680ff809211a207ec51d05a102f62178425017903de215805281d7437c14580ea81e710a402940eb87e6014c1ec83d722a90136024804c81c3264402940df8092043a06ec26f0295036601c88be8197012417e40bb801e12942ab83ff1a3102b602482d08153003c2528557132d020e00784a50a86111a024c1fd0092005c07081108093005c07080cb01b2012404180a903720dd2054c0d9015a005c07086bd03d5020e05680cb0c9e036402480a90496020a054c2ab0ba6081a041c015002e032c06c878b0106012405482d703fa03742048ad7134a02ec0dd8273001e10bc21291bb03ed037600a80cb01b21e2c04180dc81b3005c07081fd160d032e00b80e103fa2c1c00b80e1015a03642c4804706ea02b414380cb01b21af40df801501bb0ab400b84a702e5032e00b80e103d602b435e814b036102a60fe85d70512005c0548aed056902a6144864f01ba02a400b821d040e038406581fd0a0a131c10540dd83fa175c0fe801701c203642c48b0681b3005c15a40cb83fa005c06c82cd05f502a6054816103724bcc14480ff15da07f42b88017002a03843ef88b305f6055c285826f062d02a605482ab002e0ad49b980de815302a4546828901960114056864f0e060b7437680dd0b72055c06fc289002e038407b40dd802e00540d4815102ee03840f38b83117e0372065c0ad03620a240fe80170196037c10e814b05f5032e00a94e90512193c44882dd0e06075c05480172d1a032c13582570d9a1cdc3d681c90fbe08b2065c1fd002e11c2061d583028102a60548311015902a600b8968814b023c05240a7874a5c8a052c085004502860c583188137258408a88208133011c1ba407187a626c2033c4f708d1015e00782d11aa6150c00040558aae003a01ec1ad03c9008600b82ee8017025401840018016015c01080011f861e1c1c48f7927ae4072005c057047e00047e1803d0f0e387400582431fae197c950805480af00dc7f6878700ce015c7ff80712e824102038c0011f8600f481c80370cf608143bd87931fda0a4c94b8fd71e4a4a540058261029604ca033c41107ae016e465805280af000401b832705ee3f0c02b8786807b00dc000828900023f0c3c3838b0712410c9028f788003005c000803d04da00dc7f682ed207e1a441758ea5014213843c59038807b00f480e4059aaee014a01ec00105d600f400583ab03d500f6000826b0f15002e81e8e1d020640e2000c0371fda00847ff8001002e087c10e8059007a3874179903f0d2240748588259207a002c7eb862f0fc6195424486ad086e40e202ccfff000209c480e405787161c9c82140558716410a01bc00f00aa3f0c01b878706fa403c05981e680ab00dc00b82d705c23ffc01e903f000209d4005403780aa3ffc000801705ce1aac02a8fff002e0b9c81f82df1f8618ec0108037015208443c3805700b640d4218805880b7005c16f8fc30f0e0e2c1be83892086403c7bc901d074e523202cc0d508221ee4844946d1c3a0184abe8fd70efa0c1c1a8405780aa3ffc00b82e7207e0b7c7e1863b004200dc3c380712b1a0f4c39a9741053a10c484480571c390106634833901a900de02a80a9042236ac3c38041002e00dc16f8fc307160df41c49043201e3de480e81550fee008c2d1858700b101563cb904105b2520c81f8a3520a240f4367800e807b4914018400b8dbe33b2000c0010042089409e800b01c200f417b8055066a016c0338bb50a9a2eda033c96300a5016e19a8bb5176e15343c38fc3086240d41f7837d201d0156000803d0f220084112800b01b6033c070813d01722f4c5e7828f0b263f0c81f88150c761d7c02a83d31762016c09280e501d2235c58a405b80420894070828f0f0e015eabe87810f7a101a02ac02117a6000409e8225001603845e78593102a1d7c404922d051e015401e82f70f22036c06780b900a6015c79281252b1a01dc820969d061e3f5a02bc0e511ae2c5409f8bb080ab0af409e403d8042089400580e1000204f405c86a305ce003c1a6833917a62f3c147844b0bf23f0c7f6880b0fc224ec27384c109864a44102400b860604f2000c225209e00048108001203a1b7c0074001844a29040008cbf24ea0b7c309922903ca48a45d582812d3d0006520968d044a413c000869f209a0e04809400194825a3411280010016410c1c0900e80170b1406780d5041a048c08d825f007a3c741c08f288003089c0108225209e290410689c10c4e01543c3878b197e) (q (ReplayFast.packedGroup 6 0x35e08b80f302fe08240e6403381ae0542008c2c9001a355c00893330bae032c3518815101e1f2c41a80330475004600a86f50462355c164800d04fe0c6c065856b0b7a208c1d0880b102a203c3e5875f106a0044019c6bf03b210ea008c033002e0b24006823b062a18e417184530eaa08d4094827b01d20042171c5fd0faa209c35787250d1e1f640e3833904f503f60e3841705c5012602480fc808301241ee400f801e012402043419746003a02bc04900ad0806024820083c701240f140b1809202c2012c04900490cf60248369001d0cee5dd800e867326bc007417b82f6003a19bc357001d0cd602488608667112c00743318e2e003a197c877001d0ca68bf800e8643172c007431fa28a003a18dc0492bb50c66301800e862b2bf400743138092549a187c04921a10c16a4a800e86070124943430180924e5a17ed35d001d0bde63f800e85eb30bc00742eb80922f0a174c785001d0b8e4cc800e85c3166400742d594c2003a168c049226d0b3e391800e858b549400742c38e32003a0bfc04902fd0af62f1800e8307060c00742b588de003a158d6b5001d0abe875800e854b4d6400742a3a1f2003a150d4b1001d0a7eb89800e853b0124b36415d82ba003a14dc04929a90a66353800e852f0124afd42959c72003a149d479001d0a460249070851f4f54007428d8dae003a145c675001d0a260248af6850f01246af428580923452140c049169509fe024833a84fb01245b4427b80922e2213cc049170909de0248afa84eb012444d427180922b0a137c049198109ae0248d1c84d301246524261809232f212fc0491a310976024899684b301244b342578a6e003a12ac547001d0936370800e84931b6c00742478daa003a121c54b001d09060248b80847b1b8c007423b8dce003a11cc677001d08d6339800e845b1544007422b80922a4a113c04915b9088e0248a8084431b0c007421f8a7e003a10ec6e9001d086619b800e841f0ce4007420d8dd6003a105c049189d081e0248ab483ff01246404169809231a2077c0b900b102a602480bb001a03bc65e8cc1015217243058b4b101a4c2c0ff40ef801e012407785cf033600340b482070c1626544068411261607fc0418415024a05fc104c115055d07fe8f381ff1355081e024820882d3012416894170a3a3fca0b3c01500d903be024800f069a00346af899d0b92182c404922d01de2e24216806c81df012418e8c8480db01b400740bb801a0002054c049001e0d344978cbd01de3302036c12100d9020e0248b3a80230124642400d802e003c02485570aaa153c68c834d001a0aac57b8011152e02ec5c289eb1641003600780490a9e155c68c834d002a003419d80a9017627040418af70b8609ec0b38b85289227ac65e4083801e01242a785571a320d342aa8083074a1a545c281c7279e576465e40a9801e01242a785570aaa14c404183a5002a00340088af70092092c0f180590246581c0b480a503b90046024800f0a9e155c68c800d0676170c0b38011170a01946408deb1979004600780490a9e155c1038d18801b012400785570aaa153c0b080830152346400683830df200440098af7058208265c28207a1f632020e9c1610b1902ae0c481d3015507fe0af812283fb035402c400b801608920fbc13b16dd07d600b80d507f5076e02483a505560b94049816f016104ee0248d1900de34ba083c13b0449038e08381da81370ccc1a0809a818b0f4c0714053818a014a0f8d39d00a507be206805283c3131402941df87a64e8a0edc3d3041107661e987cc83af0f4c17a41d583fe014a0e7c89d00a5073699a805283870fd4029407580ea014a00ec3d3003906fe22480528373102c02941b58502014a0d9c3d3103106c61e98b528033006402941ab87a654420d4c3d30545069e1e991e0833b0f4c212419987a624720cbc3d32b1906465848052831f5c5c029417fa556014a0b9c7f900a505b657c805282b33d940294151ae52014a0a4c3d31ed104f61e985de824b4de40294123a7de014a08fc3d3105104761e991ba82370754029411987a60a9208bc1cf00a504561b7805282230db4029410f87a610ba025c21d0095041e2118417156103ae14c805281a70aac04981dc819b3484b228b8a81870a5c029408988fa03ec29440698ae24872021c04303cd019e98e828c80cb4b2402940618112019c0dc80150df20184034800f02960af41e88ff680c302240338571034e06fc0c780c301a6018400a83cd11e21c542dc406180ce02240dc8069037e01340e182d10fda0a1406981d9033215c40d3818f00c217cc0e581db110e20ac9f880650b721bb411e406180ce02240dc8061019a0792069c067011206e403080ea818705c44d28108811301842eb80c3009a018432680d303a201a40448067034e1a7414d804905a249c41a4800728d9030e02680610c9a034c0e880c30c9a0a94004804924e1030eb9480bd80924812044c069015a019c0eb806105220724044406180ce13dc0618061039202f4236967903d102f60e481a7031e15c40ec8727122a4c0400a84cf02421ccc46d406180ce030c27b864900d206fc026806101a60bbc2b880bd240a5b1c28c8315060a0e2c18940bd8c9213dc1114061817a13dc324810700ce01a40e181bf031e01340f592052cf201849998909021a) (ReplayFast.packedGroup 6 0x9fc045801701aa09c413a817f082e09dc157824b03d608ac45982cd04660ffc49c819312620c2c1034091811a2c9c032408d84f6005c00880d5265a07aa040c065002202043da891704fe09dc045c01500bd020603281a304f501e600b81fc80cb005c00881fc80a3076c1424047901248b4b048168806f0a9c639403581aa15c41c18825028500be97980df02c100b60d780f48053037c03081d2804709b40a54003805e008c0168003002e0b9c3938037006a01840144035806a005c1738003005a008c01787270c6a093c1f4838b1e0d00de00b8635049e0fa4146838b1e1900a600b82e70e4e00bc01686350006093c01183e90e6a00a41c58f02805318d412783e9040a1df43d280291d4100be00b802d0c6a000c127802307d20b9c4ac402988620c341a7402380060a340178029026a3c9c014801705b600bc0168107011601fc09a8211006e030c01180470e4e22b41c789c702aa0e1445b40478e4e0e241be838b1e2605547a44037805200bc001802d049e18d409a801705ce39ec0ad809d023900a600b802f00c200b401b80290e4e011c2448a9b07163d8a023c0370e4e00b402888208053005c1738003051a00b4127802f00c200dc02381af23d600a4410872700a30e2c70440298c6a48c401487830e96073403c80511cfd011e3358e071ec23d7c74387b109ad00de00b82e722b60162017c035006d00b601a803700060a341788fc9005a00941788fc1008e000c00b82e705e201947da802f1d290196178802d026a3c52023c02d002e0b6c083808b00fe024409a802500d6000c178826505723f0478a801705ce0bc416d87270e6a2bfc1b5830d02d231bc5588b371d2a07ac26f819e805b000c146801705ce0bc416d866b005a011c030873f02824b44086404780060a3400b82e705e20b6c01a8046805b000c146801705ce0bc416d8035005a011e0a28db9011a427a016c003002e0b9c17882db0cd601840d7802d008e47ac71580651bfe38c46f98e27005f00bc292927e80cb19ac6fd80651cfa3cac040863d1e61020618387351e5d01966f487470e92499c3a7927f0611011e14690991c6e3cdc75f802f04a60302016c01705ce0bc416d80c68007005c16d800305e23ee2001c01705b6000c1738e9a8007005c17882db006a19ac016808100ca26140688e55013e1924918825100061e0c3a5807901fe011c0df4065810218d4178801705b619ac0308095013e0274032409f8c6a19ac26b815b100e393c1c4837d0716382c7268e5b02aa0ea49474065802e0b6c0408061013e01940808ffc80cb0bc434c801705b619ac11f82510472201c70081af2b46560c08c80648203027c001866b002e0b6c04081010912384a080c01705ce0bc416d81af2b5a3804063c225050602d4ac14095965a230c0808a870f62056a040c7270c6a0bc400b82db0102027c0ad823f0472024c1e888568103005c16d803501021ff409a8984810300d400b82db1e36005c16d81350716452201ac24d006a020400b82db05e20254012906d150e0e2c3939140812b020400b82e705e20b6c12682470a6219ac06882eb001a05140468ee120ea396426b80032aa90236148819701c1020612680350492020489f8017009a0bfc00680d48103005c16b82d9006a25ec12382490a6246b419b869f07120e2c7d980bd237100d612682490a62073c01a8081063e1e847a194450d663b7a040c00d0cd61134298848502f200d404a814e806b073c335844d0a6212140bc8633048e092410880c703de0b6416b8f091b0e3af4acc8ec7048a00d42528081011a2e0c3f941ef801a073c124824d0c66121406380d51dbd073e00b82e7049a0bc416d8633090a031c75888e90e4e0e2c77140c7801a136c01780c6839b55240ad41bf837e0e241c587271f3d06fe3938858832b052c88e411b8556046a0b6c16105f24bca08dc0971bdd032e1d280ac80af032c02b40c583920034595824b03ca02e401f80c5024d032e1cc81b106c60ffc4eb40c581ca07ea02bc01b0592015c0df8017001a064407b81f10242030c55c8c9102a202e406d82e703de063c07286f5024e1d749e2405783e2106408d8399002e0b2407b812102a20f340e7401b80220b2400685f900ae006c2088413006705b400b81210065015e00882c9001a015c2088413083610645a1870b256e1bd4054c16d002e016c2eb80eb0d4608a448386bf0529015e008801b866620543e582628023003400880570036031419280a8818b106c20c808281530ba413d401b8152104c0628325003609da054c2c901521064240832503e209da054c0f7037e01b40f8820680af0044143805704f25c1c0ff405784ba0b2402b82891ed610640ff40118152004413080cb051103be07782b08197005402b827901964b740ff40cb850e005402b8279059205fc0ff827f0dfa10742e08c2280af1a5402b401181520044065827081af02b400040cb81960ce413740cb859200340f88281041603a420e899b01de049a008c0a901ae004408b8015002e0b2400680af01e605fc0e686bf04fe0c6c0658115022216f440a880f062a1d7c41a866b04761a8c0c786f50e06208c1d0833f0c9a057c0a880b9026204ac23e806b09120aac18b40d7801a035c094822304ee4cbc1034129832a0724a0b8ff3085a0c0c0cb80490435)))) (q (q (ReplayFast.packedGroup 6 0x194558932f035e03545c1800b011200b429482cd026601cc3318a8f07a2580472f4073801e00dc02e803f0486014c0328ab1265e005c02881af01aa002c16681eb0bae01cc57681d080e7092c08c800f00ca00dc02e85c700a600fc02884cd0d3a00b463a8ab080cb003c02e80370486171ca908809245a00fc1258051074a071c4a98c870822039403285d700d2046434e834880d301cc08f81e503961ca2032c00f002e00fc01b805d048600040308051035e17e44168727005e019202ec13b007d014e007805d006e00fc09d85c700a601a400a8093046231d463640698212003c0348053801e00dc01f805d0276090c2fc8605101647dc2e3805100a60bdc63a80151896003c01b803f04960aac09d82430bf2181440591f702361e3c9d681cb02be02949b4405d802e003c01f813b048600dc2fc86051016017c02e8109001e01a601f813b048600dc2fc860510121ebc47a8ca880bb003c01b803f0276090c2fc86051016017c12580510e2a005402e8c6d265e03545c181eb03ce225405180fb08fa489c0a0852f17a20c9c35f831880bf003c152832f0dea1a8c2eb4037801e00fc09d82430002003c00b803f0276090c2fc805f12f201440308037022e05fc07980af1a56049400c86c90d96145c28d9467022a04446f3880b04b647dc2eb86f50c82243c9538317014a2b9a01bc00f002e01840288c73007e04ec12181ed006e556469594670b7a202c63a91f7035e03545d2949680bf003c657803f027617e4046807905ea31ca029c3a5035e0324069403f80a200fc5b98d2f12f202d434a8c7315ce083c0b288150ebe031201fc00f00a200fc0fb88c10bf2090c3028017101220343d7880300a6017c53e940f16da15c404e871500d21bd4147871b074a058433585b903c6015447881af005203640f340698ae2005c2eb81ab057a15c41d28161260216e40ba88b111e201a405b409d968e0674a51405f807e005c46081f700a202745a380a916da017c99981712ab2544c37f870102d600a408188a5014d02a6007803f03ee02745a382430306031c27193ac80a700fc0fb80c300a62d1c04ec00f048617e4302880d1006032a029c00f007e005c59b81f7018601e4107824300a205fc07980af013a049405484410d92014c0638641074a0242061c00f022e090c2fc8a7d03ca057c8ea8b4702fe503c5b6406d815e18dc168403f80a2072400a89eb00da07940078695002e02d425281c90242523407b8b2b007e033c16088d70aee07e41e688a7120a455c1ec90e280db00544f580170bae01b40288695002e07240f382f3079a06ca036c1c901ee064409082e703d1014600780c3016a07dc12185f900a201e40ce806d006e03445608b47105a312a068c00f048617e430288090f5e1c2c04680b51fd629f2036c00f0186005c06a81eb02be02d40288079033a079c0e081f7048617e40cd808b002a01b406b860501a220243d788f5275a2db206bc00f018602d40288b73195e34940c282a281a3003c1218ac100be07ac4798ca88187003c05680c281972394a8c966916d9030e2528000813f000c11e4037801e17e401b4051801e030c028809f0276090c06b801700f203540f5800f02be071c2fc83331012202c40680f126162ac48298c728187003c028809f0276090c0f680d70bf20cb403c409f813e27ac5b5409f801e014412b89eb16de29f45b985f90c0a005c404880d0fca200c06b80d5013e010459b812d044203942d38329162a0b34195409f801e095c0004051801e0054028809f0186095c118811b013a355c063cb6f16e62c54a33828b2675030e007804101830954000409f9aae2daa04ecd5716d90146007813b04860144007813b0486035c049c18d05ca05bc1558093037a046c00a8231002e092c06a88a303ce08940ab85f1076602c409b9624812b037c06540918556025c02a408d801e1084a2b833280db31bc63693ad18e50196a078c6c80ab007c030831680a30104000404784aa037c00040118306003e0088017001e035412c8055008e089c02f8065012607ac298833d055a0142023c011001e02d413e819b00aa005c06a80591706011c298833d00160a14166802d02d21cd421183d120310156008825f045a019402a822680cb004412f8017001e035412c805f03d609fc0af93ad04d50156008825f045a011e00b800f01aa0164008825f001e02d413e804717d5003e008825f00aa02340328227002e0964048842d02520484036800f02a102460088065044e097c0b2880d00aa09a40c083c50bca09fc0b08c0704d502360088065044e003412f8beb10122054916875f01190196008825900ca08c413f40658022097c02a94671012202c40a922d23ee1d7c032808d82d2004412f827d00aa020e09f80ee80cb004412f8ad702be238c135401180220192040c2ab0161019605a806504f20194040825d0512005c143801101aa017c02c93d304fd02060329645022e05f40f2815f03fe086420e96f3050d019604180812c8a0192041c083011a09fa041c011002e035404085c901220a0403d815102be522498587c505c2020a048c0810b9205fc13d82bd02c20ffc041821905aa105461084810f821f142ee85db0a62087c3db880304820f941d281e30cd61c6c1c3949281030044048827f0116088c00880810122) (q (ReplayFast.packedGroup 6 0x228c004c0170012033c445401b802a069200cc01503e6005c0068019003600e406d803b011e2e5c06f80868033000401295591722003404280df0182006200dc01700020094aac8b91002a029c0068887007e00f400d8b8b015a003c04b81948037006c005809501be061caec401b802e00040129559172201ac00a8b510036002c06f8085011e221c01f85f500020054053800d2dbe222c05c812b0eb2200c4728b9880370094000955917222e2c056800f012e029c0068085002a023c443803d0329006600b8025149e45ec02f81ad00e9003e05b85bf0182048c0648145071a15f2000c0a900ba0a4c40a875f014e00040dc80c5002e02a402e829310121f9402b800f003200c40b880290036002c5a64031802e0064054805d052620243f28057001e2034401801b169e2d545a686fd26c20a7c005866b00a2238200cc05d00ae000400b817f022e06e40548293101e20d4053809101e6049402d80af0032044435f8113047619ac351818f23e64824005851b0a2e037c6f3803080af0004031817f00ad018e02e801b1665015e00b805d00022cf40548293101a200c053809101f2104402d812501d602fc411815f02e60b9c16f82d9031e03d48f98b430712190414f906f00a22c3a000c0a900ba0a4c40a87cb014e00040c68189033a010a000c05d0122000406f82ab014e015c0f581b7017201ac0a54057802e0174048800100c2556405680a9052620543e580a702be02ac02b808d0085017600b8079016a035404581eb02be015c046807100be017440a87cb0059017605480910c0a519c5ca405781222cf49d68b428047008c0548037101248b402b805d00c601e405180ef018603942cb805f00fa0c9c086406380c6005c0538037101e20d404881b9022e01fc07980af02fe049402d80190d7e044408a821d047619ac351818f23e61c0c904864d0016146c28b80df1bce029418b407f8372006c11881c318a2104407c405d804600dc40a87cb00ba01e40518809245a03bc072807d064e010a03ec01701aa079c2f88b8303d607d4112807f0281017600b80230036015c048805d00fa01d455e88f3156d01f6031802280bb008c02e806380be03f202ec05702fe2ab202bc023006e20543af8809245a02440418079004600dc40a87cb00e2022402f802c8047005c0f6806f00ae008c0058061192226d4aac8089066a017406f80c101aa01e412581eb1706225402f834700a5017603780231922002c0d7814f0556002c0d7806f00ba333c057815901e61474078405d830a0342011c06f00463242018c0a500a9008e00b806f03da008c02e80d50116092c0f58015112a05bc01880410126043c0b18109199d00c600b807d0062050c16680e500c602040388be51ad208e411080d680bb008c037813f0eea1fac06e8d68804702240f68079001a03a405695951b220174026802280af07b4187403580ae00d200dc01b006903f607e8034829f4b7401a400f8682003a0a5c2bb001d01ee03d8034828b0adc007413b890200d209cc475006904de1bb8034826b085c01a4133a4d600d2097c33b006904b618e8034824705ec007411f858e003a07cc0f90069046e54b8034822700d417e800e821b308401a410b8e3e003a084c5110069041e131803482072c0c007410185aa00d207fc6c1006903ee167803481eb0b1401a40f19b1e00d2077d4f700690376150800e80df01bc00740d9ac8a00d206bc299001d034e096800e81a3114401a40cbaca2003a064cae5001d031ea4e800e81874afc01a40c1889e003a05bc5fb001d02a62fc800e814f0b2401a40a3882e00d204ec4130069026612b800e8123090c007408d882a00d2044c41d006901ce20c803480e3086401a4069a3be00d2032c43d0069010e21d8034805b10d401a4021801e005c25281712666556438086ff009a040c021837f2a262c4200fc00f006a17e40e282928017019400f80690176002c00b82cd2c0200845c1802c80d3019400580bb00d200b408585f3025e079a034c01f0176002c00b85d7059a1cf200fc065074a01a400f81790556058405d801701aa0262034c00b017604e40998b8305a50196060800e8017002c05d81128017003c05d80c10015017e1ff803480bb003c2528f33148601741c5837d07123d9c7a3948d1e21008e0078035059212947a080dd00460aca02ec00f022e129405780f3052e3d72029c0fb2d15014604a80df012100fe2bb813103cd00de199800e806b003c01f8037006a017412185c72a42202c406881523ee200c3af805100b2048c03c818f0172057c37a82b1294a31b40bf96771895014600780170d4600dc02e82430b8e548440587e10bf200d402c80b905e613a425e80e11382367c393838b1b5d00d601f81ed03ee003c028806504aa005c0298037007e17e42e2824b008e2024405880d01aa48b43ee81eb0bae017c37a82c30e0a1674385832100d601a44498ae11582161c459817511620c0401a40698bae005c0e38953190e104407280690e6e0aa40a0405180ca005c028804701a901460f5800f0d46019400b803700a201cc02e85f9056a2e0c0f383270be20fec023807f028203ec0a98a4100e101fe03f80390fe5011e023800e80e71a8c0328037007e07b40fb800f0bf20c8c15a4065801e005c0298037007e01441d2805d0486) (ReplayFast.packedGroup 5 0xe00b807901aa02d400182cd002e00240d382ed03ca0c442eb40098012007400881d08013001c00083270d4608a411786ef00320f449518009001e028c04681a9167e2c3c2e7828b0661003e003800107a2006409d831300be0dac1db8b9c801306740878009046e13aa001c001002e01e406a80b50332000c00e822f001e036402f8b9903ae001c00085cf02be0d841098215009a4e3c1c8816d0f561ea411a92a5107e5242007c0b500f2000c00c801d02be003c38a8361002e000401b880f106a202c3d480a90d4601e406a805f02660e4420882150e6e20e435f809e8007005c000807901aa02d40f281cb0e52175c00c8013000620e414e801b01524f3409a880b102a1ea43e5821506c2017c08080bf0725006e000833501b2032c5cc4019800214c4048809900160332009c00103ca072c39485d70d46004441c829d002602a49e68815101e1f2c41a823d0d7e0764034401380020cd406c810b1731004605981e4801f06c403c400980020c4c03d88e0800f066c000c0230002001c54480091506026454280a90c0a203c41a8a77025e088435185d70dea047a004c023000e0004004811714ee01c4005853115122a140548605102a1f2c0078005027201640368a78801f001c0118001150a024454480a90c0a203440182b50d46175c37a828e8013001c0118001150a024454480a90c0a002440a87cb00d10026003800101c5001e4f580b5000200d45628aad003e02a405a80a7001a03dc019400180460002002c1af0015000600b8001000a02d406a88d30116092c0f381eb172217c40af88951732004406382ab0e0a0282002c0170002003405380150032001400380130012011c155815700aa19ac0078061015a556434a8b9100be2e649b088490f960192007c2ab016207749998171009a1ca41bf4009800a001c00a800903aa037c0058005000e00045c58021172208040074009800a004c0038019001a0aac0ab800901020774999817102fe0134947837e8013005c002815700320aac02a866b002a000403080ad2ab21a545c8800902be2e6405b85c10b15002600b80612ab202b40ab82ab00aa045c0c58173037600244d281b511120b9c2eb4009802e055c1558055000e062c0dd90b100ce005c0ab82ab00aa028407082670a3216ca002c017003601d400d8001002a0b2c00c805f000a037c0124005802e002446a88d1014e00340058e1d130a270c5c58105004e026c521813105b20bbc02780e701da053442a869f000a1e54ad34025802e0aac00c8001002a0b2c02f801b00c202540148055172219ac01280db00962c6407d87c510064d845cc4025802a))) (q (ReplayFast.packedGroup 4 0x2ec3e2930b100603cc2eb86f5281a057c014801a801f0004053811b173100262088005199e104400289370006029c083806f0f8e2d443ad80c4800b000400180a700861f043e2922d10064c2c00293c5192204b401a8b98800b005c003800100061bd401a80bb00c200bc58284f50669000e0008079016a002400880d900be2e6400186a3167e01c4046802d0f8e20d4097820d171608d40024003802e01e400186190c1e03540074011802e01e400186190c1e0354008800f8bae003c17d82dd24460462008c017016a01e4004800301aa07ac0008007002e1a8c01b880f106a203498588030b9204d4054861f0c36186430780b502be00ac0d0907d0b4201ac009829b0022524ca0683050cd61bd40a3805502c205dc02282be8027000445289070822017c07f4011971e04bc5a140098a62024404c800b171601bc6b440038006005400980190022005c03c80d505fe0024003801701aa0bfc2eb864f05ba0bec91186ab002a01e41e682730e2a22c40ef813d02920464443807729d2014c180804102c1002602680088033005c0038013000601e406a80190bae0bfc17d83d12682193c16e9223023a057200cc0150021004e00a8003001e0046114822f04b6224439386f2801f001c00b82cd00f203542eb83d103d602f4004c05f0205) (q (ReplayFast.packedGroup 3 0x6740e140098002029c0068009082204ea004c001014e059a002c0030016003c002803518a500160078009002200140e14011999e01bc5a84005813a0012007c00b0012000c0068007025232440378b3e801700240058007011a017c4e24007800e04940bf82088017005c001800f00de004400480a7001a24dc5a881c9024207a405c80db019e080c07281270eae1d6c3f287c701a6041c661808d001614740f0400f8022003c667401180e60012007c00900061fbc4f580bb173201240448d928013000c00480f3085a003c00b8003001210b405d806101e60044393802f003500460008017000600242168411020e) (ReplayFast.packedGroup 1 0x18005000200240798006800300040b288150f96029c09b40098002000c0028165102a1f2c00481070822)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36061 : (runProg 6 (evenMask 217) (s36061,get4 s36061 0) p36061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h26 h28 h64 h78 h80 h87 h90 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s36061 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R (R Z7338 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R (R Z775 u80 80) u111 111),Z4805,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1521,Z5447,Z1521,Z1521⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6736,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z174,Z4054,(R Z7445 u28 28),Z174⟩,⟨Z1037,Z4929,Z1037,Z1037⟩,⟨Z1833,(R (R Z5561 u87 87) u112 112),Z1833,Z1833⟩,⟨Z2670,Z6889,Z2670,Z2670⟩⟩,⟨⟨Z344,(R Z4350 u112 112),Z7618,Z344⟩,⟨Z1149,(R Z5042 u112 112),Z1149,Z1149⟩,⟨(R Z1991 u110 110),(R Z5740 u124 124),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u126 Z2989 126),Z7007,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4596,(R Z7759 u28 28),(R u43 Z522 43)⟩,⟨(R u26 Z1314 26),Z5285,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2178,Z6066,Z2178,Z2178⟩,⟨Z3493,Z7189,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R (R (R Z7358 u16 16) u28 28) u80 80),(R u65 Z32 65)⟩,⟨(R Z930 u90 90),(R Z4839 u96 96),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1584,(R (R Z5469 u96 96) u120 120),Z1584,Z1584⟩,⟨(R u113 Z2515 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4102 u112 112),Z7479,(R u1 Z200 1)⟩,⟨(R Z1091 u87 87),Z4957,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1875,(R Z5660 u124 124),Z1875,Z1875⟩,⟨(R Z2731 u125 125),(R (R Z6924 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z369,(R (R Z4408 u87 87) u120 120),(R Z7648 u28 28),Z369⟩,⟨Z1171,Z5210,Z1171,Z1171⟩,⟨Z2035,(R (R Z5769 u96 96) u112 112),Z2035,Z2035⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7059 u16 16) u80 80),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4656 u112 112),Z7808,(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1383 u28 28),(R Z5317 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2224 43),(R (R Z6242 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3543,(R Z7238 u28 28),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R (R Z7385 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z990,(R Z4861 u96 96),Z990,Z990⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5496 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6808 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4214 u96 96),Z7533,(R Z268 u14 14)⟩,⟨Z1108,(R Z4992 u96 96),Z1108,Z1108⟩,⟨(R u45 Z1898 45),(R Z5684 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2791,Z6944,Z2791,Z2791⟩⟩,⟨⟨(R Z400 u80 80),(R Z4504 u124 124),Z7671,(R Z400 u80 80)⟩,⟨Z1215,(R (R Z5231 u87 87) u120 120),Z1215,Z1215⟩,⟨Z2058,(R Z5798 u120 120),Z2058,Z2058⟩,⟨Z3328,Z7112,Z3328,Z3328⟩⟩,⟨⟨Z618,(R Z4737 u87 87),Z618,Z618⟩,⟨Z1410,(R Z5360 u124 124),Z1410,Z1410⟩,⟨(R u43 Z2245 43),Z6450,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3614,(R (R Z7300 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4004,Z7418,(R u65 Z126 65)⟩,⟨Z1021,Z4883,Z1021,Z1021⟩,⟨Z1774,(R (R Z5537 u87 87) u112 112),Z1774,Z1774⟩,⟨(R u113 Z2613 113),(R Z6843 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z293 78),Z4266,(R Z7590 u28 28),(R u78 Z293 78)⟩,⟨Z1128,(R Z5015 u96 96),Z1128,Z1128⟩,⟨Z1962,Z5717,Z1962,Z1962⟩,⟨Z2859,Z6979,Z2859,Z2859⟩⟩,⟨⟨Z463,(R Z4544 u124 124),Z7702,Z463⟩,⟨Z1254,(R Z5263 u112 112),Z1254,Z1254⟩,⟨Z2088,(R (R Z5832 u120 120) u124 124),Z2088,Z2088⟩,⟨Z3401,Z7155,Z3401,Z3401⟩⟩,⟨⟨(R u78 Z714 78),Z4776,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1487,(R Z5404 u120 120),Z1487,Z1487⟩,⟨(R u45 Z2305 45),Z6586,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3672,(R (R Z7320 u16 16) u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R (R (R Z7343 u16 16) u28 28) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4809 u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u78 Z1553 78),(R Z5451 u124 124),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6746,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z178,(R Z4068 u87 87),(R Z7451 u28 28),Z178⟩,⟨Z1041,(R Z4934 u124 124),Z1041,Z1041⟩,⟨Z1853,(R (R Z5572 u87 87) u112 112),Z1853,Z1853⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6901 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4374 u87 87),Z7627,(R Z350 u87 87)⟩,⟨Z1154,(R (R Z5048 u112 112) u124 124),Z1154,Z1154⟩,⟨Z2006,(R Z5753 u96 96),Z2006,Z2006⟩,⟨(R u43 Z3007 43),Z7031,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4606 u120 120),Z7769,(R u107 Z545 107)⟩,⟨(R u26 Z1324 26),(R Z5289 u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2201,Z6094,Z2201,Z2201⟩,⟨Z3500,Z7196,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R (R Z7363 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z934 u90 90),(R Z4844 u112 112),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u127 Z1611 127),Z5475,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2519 113),Z6780,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4108 u120 120),Z7484,(R u65 Z226 65)⟩,⟨Z1096,(R Z4962 u120 120),Z1096,Z1096⟩,⟨Z1880,(R Z5666 u96 96),Z1880,Z1880⟩,⟨Z2750,(R (R Z6928 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R Z378 u16 16),Z4472,Z7653,(R Z378 u16 16)⟩,⟨Z1203,Z5214,Z1203,Z1203⟩,⟨(R Z2044 u111 111),(R (R Z5775 u96 96) u120 120),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u128 (R u126 Z3197 126) 128),(R (R Z7066 u16 16) u80 80),(R u128 (R u126 Z3197 126) 128),(R u128 (R u126 Z3197 126) 128)⟩⟩,⟨⟨Z594,(R Z4678 u120 120),Z7819,Z594⟩,⟨Z1388,(R Z5323 u120 120),Z1388,Z1388⟩,⟨(R u107 Z2229 107),(R (R Z6266 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3564,(R Z7251 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R (R Z7390 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z996,(R (R Z4865 u96 96) u124 124),Z996,Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5521 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),Z6813,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z275 78),Z4222,Z7569,(R u78 Z275 78)⟩,⟨Z1112,(R Z4999 u124 124),Z1112,Z1112⟩,⟨(R u109 Z1924 109),(R Z5694 u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u127 Z2827 127),Z6959,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R Z404 u80 80),Z4518,Z7676,(R Z404 u80 80)⟩,⟨Z1219,Z5249,Z1219,Z1219⟩,⟨Z2062,(R Z5804 u124 124),Z2062,Z2062⟩,⟨Z3352,Z7126,Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4742,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z5368 u112 112),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u43 Z2249 43),Z6466,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3618,(R (R Z7304 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z139,(R Z4012 u96 96),(R Z7424 u28 28),Z139⟩,⟨Z1025,(R Z4889 u112 112),Z1025,Z1025⟩,⟨Z1780,(R (R Z5543 u87 87) u96 96),Z1780,Z1780⟩,⟨Z2626,Z6851,Z2626,Z2626⟩⟩,⟨⟨Z308,(R Z4300 u120 120),(R Z7595 u28 28),Z308⟩,⟨Z1132,Z5021,Z1132,Z1132⟩,⟨Z1967,(R Z5721 u120 120),Z1967,Z1967⟩,⟨(R Z2865 u64 64),(R Z6992 u28 28),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4562 u96 96),(R Z7736 u28 28),(R u78 Z486 78)⟩,⟨(R u26 Z1261 26),(R Z5269 u96 96),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R (R Z2101 u112 112) u120 120),(R (R Z5844 u112 112) u124 124),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z3436,Z7164,Z3436,Z3436⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R Z4781 u124 124),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1493,(R Z5420 u87 87),Z1493,Z1493⟩,⟨(R u45 Z2310 45),Z6638,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3683,(R (R Z7324 u16 16) u80 80),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R (R Z7348 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4816 u87 87) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1572,(R Z5459 u112 112),Z1572,Z1572⟩,⟨(R u113 Z2507 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z184,Z4080,Z7458,Z184⟩,⟨Z1046,Z4943,Z1046,Z1046⟩,⟨Z1861,(R (R (R Z5578 u87 87) u112 112) u124 124),Z1861,Z1861⟩,⟨(R u49 Z2688 49),Z6908,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z354,(R Z4386 u87 87),Z7635,Z354⟩,⟨Z1159,Z5196,Z1159,Z1159⟩,⟨Z2020,(R (R Z5757 u96 96) u120 120),Z2020,Z2020⟩,⟨(R u107 Z3041 107),Z7047,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4624,Z7779,(R u107 Z554 107)⟩,⟨(R (R u26 Z1328 26) u28 28),(R Z5298 u112 112),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R Z2206 u110 110),Z6146,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3510,Z7218,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R (R Z7367 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z960,Z4850,Z960,Z960⟩,⟨Z1627,(R Z5483 u112 112),Z1627,Z1627⟩,⟨(R u49 Z2524 49),Z6786,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4194,Z7507,(R u65 Z233 65)⟩,⟨Z1100,(R (R Z4969 u87 87) u96 96),Z1100,Z1100⟩,⟨Z1884,Z5672,Z1884,Z1884⟩,⟨(R u126 Z2768 126),Z6934,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z383,Z4484,Z7657,Z383⟩,⟨Z1207,(R Z5219 u124 124),Z1207,Z1207⟩,⟨Z2049,(R (R (R Z5783 u96 96) u120 120) u124 124),Z2049,Z2049⟩,⟨(R u128 (R u127 Z3242 127) 128),Z7075,(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨Z607,(R (R Z4694 u112 112) u120 120),Z7833,Z607⟩,⟨Z1392,(R (R Z5330 u87 87) u96 96),Z1392,Z1392⟩,⟨(R u107 Z2234 107),Z6302,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3574,Z7259,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R Z7401 u28 28),(R u1 Z91 1)⟩,⟨Z1005,(R Z4871 u112 112),Z1005,Z1005⟩,⟨Z1743,(R Z5526 u87 87),Z1743,Z1743⟩,⟨(R u113 Z2558 113),Z6820,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4233 u112 112),Z7574,(R u78 Z282 78)⟩,⟨Z1116,Z5005,Z1116,Z1116⟩,⟨(R u109 Z1936 109),(R (R Z5702 u120 120) u124 124),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2843,Z6965,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),Z4530,Z7683,(R u65 Z434 65)⟩,⟨Z1223,(R Z5253 u112 112),Z1223,Z1223⟩,⟨Z2066,Z5817,Z2066,Z2066⟩,⟨Z3375,Z7137,Z3375,Z3375⟩⟩,⟨⟨(R u109 Z657 109),(R Z4747 u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(R Z5376 u96 96),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨(R u107 Z2270 107),Z6498,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3633,(R (R Z7309 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z158,Z4024,Z7429,Z158⟩,⟨Z1029,(R (R Z4895 u112 112) u124 124),Z1029,Z1029⟩,⟨(R u43 Z1789 43),(R (R (R Z5547 u87 87) u96 96) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2642,Z6859,Z2642,Z2642⟩⟩,⟨⟨Z320,Z4326,Z7600,Z320⟩,⟨Z1138,(R Z5025 u120 120),Z1138,Z1138⟩,⟨Z1975,(R Z5728 u120 120),Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R Z6997 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4570 u96 96) u112 112),(R Z7742 u28 28),(R u78 Z498 78)⟩,⟨Z1299,(R (R Z5273 u96 96) u120 120),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5857 u120 120) u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3462,(R (R Z7176 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R Z747 u16 16),(R Z4789 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1509,(R Z5425 u87 87),Z1509,Z1509⟩,⟨(R u109 Z2324 109),(R (R Z6715 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3691,(R (R Z7328 u16 16) u80 80),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R (R (R Z7354 u16 16) u28 28) u80 80),(R u65 Z28 65)⟩,⟨(R u26 Z900 26),(R (R Z4821 u87 87) u112 112),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1577,(R Z5465 u96 96),Z1577,Z1577⟩,⟨(R u113 Z2511 113),(R (R Z6770 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z188,Z4088,Z7471,Z188⟩,⟨Z1077,(R Z4952 u87 87),Z1077,Z1077⟩,⟨Z1866,Z5655,Z1866,Z1866⟩,⟨(R u113 Z2714 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,(R Z4400 u87 87),(R Z7643 u28 28),Z360⟩,⟨Z1165,(R Z5203 u112 112),Z1165,Z1165⟩,⟨Z2026,(R (R Z5763 u96 96) u112 112),Z2026,Z2026⟩,⟨(R Z3073 u64 64),(R (R Z7055 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z559,(R Z4632 u112 112),Z7785,Z559⟩,⟨Z1360,(R (R Z5304 u112 112) u124 124),Z1360,Z1360⟩,⟨(R u43 Z2216 43),Z6190,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3528,(R Z7228 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R (R Z7377 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z985 u87 87),(R Z4855 u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5489 u112 112),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z6794,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z4206,(R Z7525 u28 28),Z247⟩,⟨Z1104,(R (R Z4974 u87 87) u112 112),Z1104,Z1104⟩,⟨Z1888,(R Z5677 u124 124),Z1888,Z1888⟩,⟨(R u126 Z2778 126),Z6939,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z391,(R Z4496 u112 112),Z7664,Z391⟩,⟨Z1211,(R Z5226 u87 87),Z1211,Z1211⟩,⟨Z2053,(R Z5792 u120 120),Z2053,Z2053⟩,⟨Z3317,Z7086,Z3317,Z3317⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4710 u120 120) u124 124),Z7849,(R Z614 u80 80)⟩,⟨Z1398,(R (R Z5336 u87 87) u120 120),Z1398,Z1398⟩,⟨(R (R u107 Z2241 107) u111 111),Z6326,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3591,(R (R Z7295 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R Z7413 u28 28),(R u65 Z116 65)⟩,⟨Z1017,Z4877,Z1017,Z1017⟩,⟨Z1769,(R Z5533 u87 87),Z1769,Z1769⟩,⟨(R u113 Z2602 113),Z6826,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z289,(R Z4238 u120 120),Z7584,Z289⟩,⟨Z1124,(R Z5009 u124 124),Z1124,Z1124⟩,⟨Z1955,(R Z5711 u96 96),Z1955,Z1955⟩,⟨Z2850,(R Z6972 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z446 65),(R Z4536 u112 112),(R Z7693 u28 28),(R u65 Z446 65)⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),Z5259,(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨Z2072,(R Z5824 u120 120),Z2072,Z2072⟩,⟨Z3394,Z7142,Z3394,Z3394⟩⟩,⟨⟨(R u109 Z664 109),(R Z4770 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1471,(R Z5385 u112 112),Z1471,Z1471⟩,⟨(R u45 Z2299 45),(R Z6562 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3649,(R (R Z7315 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z164,(R Z4034 u120 120),(R Z7434 u28 28),Z164⟩,⟨Z1033,Z4925,Z1033,Z1033⟩,⟨(R u107 Z1818 107),(R (R Z5554 u87 87) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2648,Z6874,Z2648,Z2648⟩⟩,⟨⟨Z331,(R Z4332 u96 96),Z7608,Z331⟩,⟨Z1144,(R Z5032 u120 120),Z1144,Z1144⟩,⟨Z1982,(R Z5734 u120 120),Z1982,Z1982⟩,⟨(R u26 Z2950 26),Z7003,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z512,(R (R Z4578 u96 96) u124 124),(R Z7746 u28 28),Z512⟩,⟨(R Z1305 u90 90),Z5279,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2155,Z6042,Z2155,Z2155⟩,⟨Z3467,(R (R Z7182 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z764,(R Z4799 u87 87),Z764,Z764⟩,⟨(R Z1517 u125 125),Z5443,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u45 Z2331 45),Z6722,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3713,(R (R Z7334 u16 16) u80 80),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R (R Z7339 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z776 u111 111),Z4806,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u26 Z1524 26),Z5448,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R Z2456 u64 64),Z6739,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z175,Z4056,(R Z7447 u28 28),Z175⟩,⟨Z1038,Z4930,Z1038,Z1038⟩,⟨Z1837,(R (R Z5562 u87 87) u120 120),Z1837,Z1837⟩,⟨(R (R Z2675 u120 120) u124 124),Z6892,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4352 u112 112),Z7619,(R Z347 u87 87)⟩,⟨Z1151,(R Z5043 u120 120),Z1151,Z1151⟩,⟨(R Z1993 u110 110),(R (R Z5743 u112 112) u120 120),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7020,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u43 Z530 43),Z4600,(R Z7760 u28 28),(R u43 Z530 43)⟩,⟨(R u26 Z1315 26),Z5286,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2179,Z6074,Z2179,Z2179⟩,⟨Z3495,Z7190,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R (R (R Z7359 u16 16) u28 28) u80 80),(R u65 Z34 65)⟩,⟨(R Z931 u90 90),Z4840,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1586,(R (R Z5470 u96 96) u124 124),Z1586,Z1586⟩,⟨(R u113 Z2516 113),(R (R Z6776 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4103 u112 112),Z7480,(R u1 Z206 1)⟩,⟨Z1093,Z4958,Z1093,Z1093⟩,⟨Z1876,(R Z5663 u96 96),Z1876,Z1876⟩,⟨Z2734,(R (R Z6925 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z372,(R (R Z4410 u87 87) u124 124),(R Z7649 u28 28),Z372⟩,⟨Z1172,Z5211,Z1172,Z1172⟩,⟨Z2038,(R (R Z5770 u96 96) u120 120),Z2038,Z2038⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7060 u16 16) u80 80),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4664 u124 124),Z7809,(R Z589 u28 28)⟩,⟨(R Z1384 u28 28),Z5319,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2225 43),(R (R Z6246 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3545,Z7242,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R (R Z7386 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z992,(R Z4862 u96 96),Z992,Z992⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5499 u112 112) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2551 113),Z6809,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4216 u96 96),Z7554,(R Z269 u14 14)⟩,⟨Z1109,Z4994,Z1109,Z1109⟩,⟨(R u45 Z1899 45),(R Z5688 u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2797,(R Z6949 u28 28),Z2797,Z2797⟩⟩,⟨⟨(R Z401 u80 80),(R Z4513 u96 96),Z7673,(R Z401 u80 80)⟩,⟨Z1216,(R (R Z5232 u87 87) u124 124),Z1216,Z1216⟩,⟨Z2059,(R Z5799 u124 124),Z2059,Z2059⟩,⟨Z3337,Z7114,Z3337,Z3337⟩⟩,⟨⟨(R u45 Z631 45),Z4739,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1411,(R Z5363 u96 96),Z1411,Z1411⟩,⟨(R u43 Z2246 43),(R Z6454 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3615,(R (R Z7301 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,Z7419,(R u65 Z127 65)⟩,⟨Z1022,(R Z4884 u112 112),Z1022,Z1022⟩,⟨Z1775,(R (R Z5538 u87 87) u120 120),Z1775,Z1775⟩,⟨(R u113 Z2614 113),(R Z6844 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z296,(R Z4274 u96 96),(R Z7591 u28 28),Z296⟩,⟨Z1129,(R (R Z5016 u96 96) u112 112),Z1129,Z1129⟩,⟨Z1964,Z5718,Z1964,Z1964⟩,⟨(R Z2861 u64 64),Z6980,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4554 u96 96),(R Z7733 u28 28),(R u26 Z469 26)⟩,⟨(R u26 Z1255 26),(R Z5264 u120 120),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z5838 u112 112),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z3432,Z7156,Z3432,Z3432⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z4778,(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1488,(R (R Z5408 u112 112) u120 120),Z1488,Z1488⟩,⟨(R u45 Z2306 45),Z6594,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3675,(R (R Z7321 u16 16) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R (R Z7344 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4810 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u126 Z1554 126),(R Z5454 u96 96),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6752,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z4074,Z7455,Z179⟩,⟨Z1042,Z4937,Z1042,Z1042⟩,⟨Z1856,(R (R Z5573 u87 87) u120 120),Z1856,Z1856⟩,⟨Z2681,Z6902,Z2681,Z2681⟩⟩,⟨⟨(R Z351 u87 87),(R Z4378 u87 87),Z7628,(R Z351 u87 87)⟩,⟨Z1155,(R (R Z5051 u120 120) u124 124),Z1155,Z1155⟩,⟨Z2008,(R Z5754 u96 96),Z2008,Z2008⟩,⟨(R u43 Z3009 43),Z7032,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4608 u120 120),Z7774,(R u107 Z547 107)⟩,⟨(R u26 Z1325 26),(R Z5293 u112 112),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2202 u110 110),(R (R Z6106 u16 16) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3501,Z7198,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R (R Z7364 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z936,(R Z4845 u120 120),Z936,Z936⟩,⟨(R u127 Z1614 127),(R Z5476 u112 112),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2520 113),Z6781,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4110 u124 124),(R Z7491 u28 28),(R u65 Z227 65)⟩,⟨Z1097,(R Z4963 u124 124),Z1097,Z1097⟩,⟨Z1881,(R (R Z5667 u96 96) u112 112),Z1881,Z1881⟩,⟨(R Z2756 u62 62),(R (R Z6930 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4474 u96 96),Z7654,(R Z379 u16 16)⟩,⟨Z1204,Z5216,Z1204,Z1204⟩,⟨(R Z2046 u111 111),(R (R Z5776 u96 96) u124 124),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u128 (R u126 Z3199 126) 128),Z7068,(R u128 (R u126 Z3199 126) 128),(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨Z599,(R Z4680 u120 120),Z7823,Z599⟩,⟨Z1389,(R Z5324 u124 124),Z1389,Z1389⟩,⟨(R u107 Z2230 107),(R (R Z6270 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3569,(R Z7253 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z87,Z3866,(R (R Z7392 u16 16) u80 80),Z87⟩,⟨Z999,Z4868,Z999,Z999⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5522 u87 87) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2555 113),Z6814,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z276,Z4228,Z7570,Z276⟩,⟨Z1113,(R Z5002 u96 96),Z1113,Z1113⟩,⟨(R u109 Z1925 109),(R Z5695 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u127 Z2830 127),Z6960,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R Z405 u80 80),Z4520,Z7678,(R Z405 u80 80)⟩,⟨Z1220,Z5250,Z1220,Z1220⟩,⟨Z2063,(R (R Z5807 u112 112) u120 120),Z2063,Z2063⟩,⟨Z3357,(R Z7128 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4743,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(R Z5369 u120 120),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,⟨(R u43 Z2250 43),Z6478,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3619,(R (R Z7305 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z4014,Z7425,Z141⟩,⟨Z1026,(R Z4890 u120 120),Z1026,Z1026⟩,⟨Z1781,(R (R Z5544 u87 87) u96 96),Z1781,Z1781⟩,⟨Z2628,Z6852,Z2628,Z2628⟩⟩,⟨⟨Z309,(R Z4316 u87 87),Z7597,Z309⟩,⟨Z1133,Z5022,Z1133,Z1133⟩,⟨Z1968,(R Z5722 u124 124),Z1968,Z1968⟩,⟨(R Z2866 u64 64),(R Z6993 u28 28),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z489,(R Z4564 u96 96),(R Z7737 u28 28),Z489⟩,⟨Z1270,(R Z5270 u96 96),Z1270,Z1270⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5847 u120 120) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3437,(R (R Z7173 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z4784,(R (R (R u78 Z723 78) u80 80) u110 110),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨Z1497,(R (R Z5421 u87 87) u96 96),Z1497,Z1497⟩,⟨(R u45 Z2311 45),Z6658,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3684,(R (R Z7325 u16 16) u80 80),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R (R Z7349 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4817 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1573,(R Z5460 u120 120),Z1573,Z1573⟩,⟨(R u113 Z2508 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z185,(R Z4082 u96 96),Z7468,Z185⟩,⟨Z1065,Z4944,Z1065,Z1065⟩,⟨Z1862,(R (R (R Z5581 u87 87) u120 120) u124 124),Z1862,Z1862⟩,⟨(R u49 Z2694 49),Z6913,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z356,(R Z4388 u87 87),Z7639,Z356⟩,⟨Z1160,Z5197,Z1160,Z1160⟩,⟨Z2021,(R (R Z5758 u96 96) u124 124),Z2021,Z2021⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7051,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u107 Z556 107),Z4626,Z7782,(R u107 Z556 107)⟩,⟨(R (R u26 Z1329 26) u28 28),(R Z5299 u120 120),(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R u43 Z2212 43),Z6162,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3517,Z7223,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R (R Z7368 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z970,Z4851,Z970,Z970⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5484 u120 120),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2525 49),Z6788,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4196,Z7513,(R u65 Z237 65)⟩,⟨Z1101,(R Z4970 u87 87),Z1101,Z1101⟩,⟨Z1885,Z5674,Z1885,Z1885⟩,⟨(R u126 Z2769 126),Z6935,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z385,Z4490,Z7658,Z385⟩,⟨Z1208,(R Z5223 u87 87),Z1208,Z1208⟩,⟨Z2050,Z5789,Z2050,Z2050⟩,⟨(R u128 (R u127 Z3244 127) 128),Z7076,(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨Z611,(R (R Z4696 u112 112) u120 120),Z7834,Z611⟩,⟨Z1394,(R Z5331 u87 87),Z1394,Z1394⟩,⟨(R u107 Z2238 107),Z6306,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3575,Z7287,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3974,Z7406,(R u1 Z92 1)⟩,⟨Z1008,(R Z4872 u120 120),Z1008,Z1008⟩,⟨Z1754,(R (R Z5527 u87 87) u112 112),Z1754,Z1754⟩,⟨(R u49 Z2576 49),Z6822,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4234 u112 112),Z7576,(R u78 Z284 78)⟩,⟨Z1117,Z5006,Z1117,Z1117⟩,⟨Z1939,(R Z5708 u96 96),Z1939,Z1939⟩,⟨Z2844,Z6967,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z437 65),(R Z4533 u112 112),(R Z7688 u28 28),(R u65 Z437 65)⟩,⟨Z1227,(R Z5254 u120 120),Z1227,Z1227⟩,⟨Z2067,(R Z5818 u112 112),Z2067,Z2067⟩,⟨Z3378,Z7138,Z3378,Z3378⟩⟩,⟨⟨(R u109 Z659 109),(R Z4748 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1466,(R (R Z5377 u96 96) u112 112),Z1466,Z1466⟩,⟨(R u107 Z2272 107),Z6510,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3635,(R (R (R Z7310 u16 16) u28 28) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z159,Z4026,Z7430,Z159⟩,⟨Z1030,(R (R Z4898 u120 120) u124 124),Z1030,Z1030⟩,⟨(R u43 Z1802 43),(R (R (R Z5548 u87 87) u96 96) u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2645,Z6860,Z2645,Z2645⟩⟩,⟨⟨Z321,(R Z4329 u96 96),Z7601,Z321⟩,⟨Z1140,(R Z5026 u124 124),Z1140,Z1140⟩,⟨Z1976,(R Z5729 u124 124),Z1976,Z1976⟩,⟨(R Z2942 u125 125),(R Z6999 u28 28),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z500,(R (R Z4572 u96 96) u112 112),(R Z7743 u28 28),Z500⟩,⟨(R Z1301 u90 90),(R (R Z5274 u96 96) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5863 u112 112) u120 120) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3463,(R (R Z7177 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z748 u16 16),Z4791,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1514 u125 125),(R (R Z5426 u87 87) u112 112),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u109 Z2326 109),Z6716,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3707,(R (R Z7330 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,(R (R (R Z7355 u16 16) u28 28) u80 80),(R u65 Z29 65)⟩,⟨Z906,(R (R Z4822 u87 87) u120 120),Z906,Z906⟩,⟨Z1578,(R Z5466 u96 96),Z1578,Z1578⟩,⟨(R u113 Z2512 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z190,Z4090,Z7474,Z190⟩,⟨Z1078,Z4954,Z1078,Z1078⟩,⟨Z1867,Z5657,Z1867,Z1867⟩,⟨(R u113 Z2719 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z363,(R (R Z4402 u87 87) u112 112),(R Z7644 u28 28),Z363⟩,⟨Z1167,(R Z5204 u120 120),Z1167,Z1167⟩,⟨Z2028,(R (R Z5764 u96 96) u120 120),Z2028,Z2028⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7056 u16 16) u80 80),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z565,(R Z4636 u120 120),Z7787,Z565⟩,⟨Z1371,(R (R Z5307 u120 120) u124 124),Z1371,Z1371⟩,⟨(R u43 Z2219 43),Z6198,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z3536,Z7229,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R (R Z7379 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z986,(R Z4856 u124 124),Z986,Z986⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5490 u120 120),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6796 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z251,Z4208,(R Z7526 u28 28),Z251⟩,⟨Z1105,(R (R Z4975 u87 87) u120 120),Z1105,Z1105⟩,⟨Z1889,Z5681,Z1889,Z1889⟩,⟨(R u126 Z2780 126),Z6941,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z392,(R Z4498 u120 120),Z7667,Z392⟩,⟨Z1212,(R Z5227 u87 87),Z1212,Z1212⟩,⟨Z2054,(R Z5793 u124 124),Z2054,Z2054⟩,⟨Z3319,(R Z7097 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z615,(R (R Z4712 u120 120) u124 124),Z615,Z615⟩,⟨Z1407,Z5352,Z1407,Z1407⟩,⟨Z2242,Z6334,Z2242,Z2242⟩,⟨Z3593,(R (R Z7296 u16 16) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3994 u87 87),Z7414,(R u65 Z117 65)⟩,⟨Z1018,(R Z4878 u112 112),Z1018,Z1018⟩,⟨Z1770,(R Z5534 u87 87),Z1770,Z1770⟩,⟨(R u113 Z2603 113),Z6827,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4240 u120 120),Z7586,(R u78 Z290 78)⟩,⟨Z1125,(R Z5012 u96 96),Z1125,Z1125⟩,⟨Z1956,(R (R Z5712 u96 96) u112 112),Z1956,Z1956⟩,⟨Z2852,Z6973,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z449 65),(R Z4538 u120 120),(R Z7695 u28 28),(R u65 Z449 65)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),Z5260,(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2076,(R Z5825 u124 124),Z2076,Z2076⟩,⟨Z3395,Z7143,Z3395,Z3395⟩⟩,⟨⟨(R u78 Z702 78),Z4773,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1472,(R Z5392 u112 112),Z1472,Z1472⟩,⟨(R u45 Z2300 45),Z6570,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3653,(R (R Z7316 u16 16) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z165,(R Z4036 u120 120),Z7438,Z165⟩,⟨Z1034,Z4926,Z1034,Z1034⟩,⟨(R u107 Z1819 107),(R (R Z5555 u87 87) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,(R (R Z6885 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z333,Z4338,Z7612,Z333⟩,⟨Z1145,(R Z5033 u124 124),Z1145,Z1145⟩,⟨Z1985,(R Z5735 u124 124),Z1985,Z1985⟩,⟨(R u26 Z2961 26),Z7004,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4580 u96 96) u124 124),(R Z7748 u28 28),(R u43 Z516 43)⟩,⟨Z1306,(R Z5280 u112 112),Z1306,Z1306⟩,⟨Z2175,Z6054,Z2175,Z2175⟩,⟨Z3488,(R (R Z7183 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4801,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1518 u125 125),(R Z5444 u96 96),(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u45 Z2334 45),Z6724,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3715,(R (R Z7335 u16 16) u80 80),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R (R Z7340 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4807,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1530 26),(R Z5449 u112 112),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R Z2457 u16 16),Z6742,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z176,Z4062,(R Z7448 u28 28),Z176⟩,⟨Z1039,(R Z4932 u112 112),Z1039,Z1039⟩,⟨Z1849,(R (R Z5563 u87 87) u124 124),Z1849,Z1849⟩,⟨(R (R Z2676 u120 120) u124 124),Z6895,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z348,(R Z4358 u124 124),Z7620,Z348⟩,⟨Z1152,(R Z5044 u124 124),Z1152,Z1152⟩,⟨(R Z1994 u110 110),(R (R Z5744 u112 112) u124 124),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2999,Z7023,Z2999,Z2999⟩⟩,⟨⟨(R u43 Z531 43),(R Z4602 u112 112),(R Z7763 u28 28),(R u43 Z531 43)⟩,⟨(R u26 Z1316 26),(R Z5287 u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2195,Z6078,Z2195,Z2195⟩,⟨Z3496,(R Z7192 u28 28),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R (R (R Z7360 u16 16) u28 28) u80 80),(R u1 Z36 1)⟩,⟨Z932,Z4841,Z932,Z932⟩,⟨Z1589,Z5473,Z1589,Z1589⟩,⟨(R u113 Z2517 113),(R (R Z6777 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4104 u112 112),Z7481,(R u65 Z221 65)⟩,⟨(R Z1094 u87 87),Z4960,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1877,(R Z5664 u96 96),Z1877,Z1877⟩,⟨Z2737,(R (R Z6926 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4412 u87 87) u124 124),(R Z7650 u28 28),(R Z375 u16 16)⟩,⟨Z1173,(R Z5212 u96 96),Z1173,Z1173⟩,⟨Z2041,(R (R Z5771 u96 96) u124 124),Z2041,Z2041⟩,⟨(R u45 Z3125 45),(R (R Z7062 u16 16) u80 80),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4674 u112 112),Z7812,(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1385 u28 28),Z5321,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2226 107),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3546,(R Z7248 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R (R Z7388 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z993,(R (R Z4863 u96 96) u112 112),Z993,Z993⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5500 u112 112) u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2552 113),Z6811,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4218,Z7567,(R Z272 u14 14)⟩,⟨Z1110,(R Z4997 u112 112),Z1110,Z1110⟩,⟨(R u45 Z1905 45),(R Z5689 u120 120),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2809 u63 63),Z6950,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z402,(R Z4514 u96 96),Z7674,Z402⟩,⟨Z1217,Z5247,Z1217,Z1217⟩,⟨Z2060,(R Z5802 u112 112),Z2060,Z2060⟩,⟨Z3339,Z7119,Z3339,Z3339⟩⟩,⟨⟨(R u45 Z633 45),Z4740,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1412,Z5365,Z1412,Z1412⟩,⟨(R u43 Z2247 43),Z6458,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3616,(R (R Z7302 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,Z7421,(R u65 Z128 65)⟩,⟨Z1023,(R Z4885 u120 120),Z1023,Z1023⟩,⟨Z1778,(R (R Z5539 u87 87) u124 124),Z1778,Z1778⟩,⟨(R u113 Z2616 113),Z6849,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,(R Z4276 u96 96),(R Z7592 u28 28),Z300⟩,⟨Z1130,(R (R Z5017 u96 96) u120 120),Z1130,Z1130⟩,⟨Z1965,Z5719,Z1965,Z1965⟩,⟨(R Z2862 u64 64),(R Z6982 u28 28),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4556 u96 96),(R Z7734 u28 28),(R u26 Z473 26)⟩,⟨(R u26 Z1257 26),(R Z5265 u124 124),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z5839 u120 120),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z3433,Z7158,Z3433,Z3433⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z4779 u112 112),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1489,(R (R Z5409 u112 112) u124 124),Z1489,Z1489⟩,⟨(R u45 Z2307 45),Z6606,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3680,(R (R (R Z7322 u16 16) u28 28) u80 80),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R (R Z7345 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4814 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z5455,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u49 Z2505 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z180,Z4076,Z7456,Z180⟩,⟨Z1044,Z4940,Z1044,Z1044⟩,⟨Z1858,(R (R Z5574 u87 87) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2682 49),Z6905,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4380 u87 87),(R Z7633 u28 28),(R Z352 u87 87)⟩,⟨Z1156,Z5193,Z1156,Z1156⟩,⟨Z2017,(R Z5755 u96 96),Z2017,Z2017⟩,⟨(R u43 Z3015 43),Z7034,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4610 u124 124),Z7776,(R u107 Z548 107)⟩,⟨(R u26 Z1326 26),(R Z5294 u120 120),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2203 u110 110),Z6134,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3505,Z7215,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R (R Z7365 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z941,(R Z4846 u124 124),Z941,Z941⟩,⟨(R u127 Z1617 127),Z5481,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2521 113),(R Z6783 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4112 u124 124),Z7501,(R u65 Z231 65)⟩,⟨Z1098,(R Z4967 u87 87),Z1098,Z1098⟩,⟨Z1882,(R (R Z5668 u96 96) u120 120),Z1882,Z1882⟩,⟨Z2757,Z6932,Z2757,Z2757⟩⟩,⟨⟨Z380,Z4478,Z7655,Z380⟩,⟨Z1205,(R Z5217 u112 112),Z1205,Z1205⟩,⟨(R Z2047 u111 111),(R (R (R Z5779 u96 96) u112 112) u120 120),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u126 Z3202 126),Z7070,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z605,(R Z4682 u124 124),Z7827,Z605⟩,⟨Z1390,(R Z5328 u87 87),Z1390,Z1390⟩,⟨(R u107 Z2232 107),(R (R Z6278 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3570,(R Z7255 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R (R Z7393 u16 16) u80 80),Z88⟩,⟨Z1001,Z4869,Z1001,Z1001⟩,⟨Z1731,(R Z5523 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2556 113),Z6818,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z277,Z4230,Z7572,Z277⟩,⟨Z1114,Z5003,Z1114,Z1114⟩,⟨(R u109 Z1930 109),(R (R Z5698 u112 112) u120 120),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6961 u28 28),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z406,Z4524,Z7679,Z406⟩,⟨Z1221,Z5251,Z1221,Z1221⟩,⟨Z2064,(R (R Z5808 u112 112) u124 124),Z2064,Z2064⟩,⟨Z3359,(R Z7129 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4745,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),(R Z5373 u96 96),(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨(R u43 Z2251 43),Z6486,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3620,(R (R Z7307 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z146,Z4016,Z7427,Z146⟩,⟨Z1027,(R Z4891 u124 124),Z1027,Z1027⟩,⟨Z1782,(R (R Z5545 u87 87) u96 96),Z1782,Z1782⟩,⟨Z2633,Z6853,Z2633,Z2633⟩⟩,⟨⟨Z310,Z4322,Z7598,Z310⟩,⟨Z1134,Z5023,Z1134,Z1134⟩,⟨Z1969,Z5726,Z1969,Z1969⟩,⟨(R u113 Z2921 113),(R Z6994 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4566 u96 96),(R Z7738 u28 28),(R u78 Z492 78)⟩,⟨Z1292,(R Z5271 u96 96),Z1292,Z1292⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5853 u112 112) u120 120),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3439,(R (R Z7174 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨Z724,(R Z4785 u87 87),Z724,Z724⟩,⟨Z1500,(R Z5422 u87 87),Z1500,Z1500⟩,⟨(R u45 Z2312 45),Z6694,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3686,(R (R Z7326 u16 16) u80 80),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R (R Z7351 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z883,(R Z4818 u87 87),Z883,Z883⟩,⟨Z1574,(R Z5461 u124 124),Z1574,Z1574⟩,⟨(R u113 Z2509 113),(R (R Z6768 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z186,(R Z4084 u96 96),Z7469,Z186⟩,⟨Z1067,(R Z4947 u112 112),Z1067,Z1067⟩,⟨Z1863,(R Z5653 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z357,(R Z4392 u87 87),Z7640,Z357⟩,⟨Z1161,(R Z5198 u96 96),Z1161,Z1161⟩,⟨Z2022,(R Z5761 u96 96),Z2022,Z2022⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7053 u16 16) u80 80),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u107 Z557 107),Z4628,Z7783,(R u107 Z557 107)⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z5300 u124 124),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u43 Z2213 43),Z6174,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3524,Z7225,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R (R Z7371 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z983 u87 87),Z4853,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5485 u124 124),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2526 49),Z6789,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4198 u87 87),(R Z7522 u28 28),(R u65 Z239 65)⟩,⟨Z1102,(R Z4971 u87 87),Z1102,Z1102⟩,⟨Z1886,(R Z5675 u112 112),Z1886,Z1886⟩,⟨Z2770,(R Z6936 u28 28),Z2770,Z2770⟩⟩,⟨⟨Z386,Z4492,Z7662,Z386⟩,⟨Z1209,(R Z5224 u87 87),Z1209,Z1209⟩,⟨Z2051,Z5790,Z2051,Z2051⟩,⟨(R u128 (R u127 Z3246 127) 128),Z7077,(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4698 u112 112) u124 124),Z7837,(R Z612 u80 80)⟩,⟨Z1395,(R Z5332 u87 87),Z1395,Z1395⟩,⟨(R u107 Z2239 107),(R Z6310 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3578,(R (R Z7293 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3976,Z7411,(R u1 Z100 1)⟩,⟨(R Z1011 u28 28),(R Z4873 u124 124),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1755,(R (R Z5528 u87 87) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z6823,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4235 u112 112),(R Z7578 u28 28),(R u78 Z287 78)⟩,⟨Z1121,(R Z5007 u112 112),Z1121,Z1121⟩,⟨Z1943,(R Z5709 u96 96),Z1943,Z1943⟩,⟨Z2846,Z6969,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),(R Z4534 u112 112),(R Z7689 u28 28),(R u65 Z440 65)⟩,⟨Z1239,(R Z5255 u124 124),Z1239,Z1239⟩,⟨Z2068,(R Z5819 u120 120),Z2068,Z2068⟩,⟨Z3388,Z7139,Z3388,Z3388⟩⟩,⟨⟨(R u109 Z660 109),Z4768,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1467,(R (R Z5378 u96 96) u120 120),Z1467,Z1467⟩,⟨(R u107 Z2277 107),Z6518,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3639,(R (R Z7311 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z160,(R Z4030 u112 112),Z7431,Z160⟩,⟨Z1031,Z4922,Z1031,Z1031⟩,⟨Z1807,(R Z5551 u87 87),Z1807,Z1807⟩,⟨Z2646,Z6865,Z2646,Z2646⟩⟩,⟨⟨Z328,(R Z4330 u96 96),Z7602,Z328⟩,⟨Z1142,Z5030,Z1142,Z1142⟩,⟨Z1979,Z5732,Z1979,Z1979⟩,⟨Z2946,Z7001,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4574 u96 96) u120 120),(R Z7744 u28 28),(R u78 Z503 78)⟩,⟨(R Z1302 u90 90),Z5277,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5994,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3464,(R (R (R Z7178 u16 16) u28 28) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z749 u16 16),(R Z4794 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1515 u125 125),(R (R Z5427 u87 87) u120 120),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),Z6719,(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩,⟨Z3708,(R (R Z7332 u16 16) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3794,(R (R (R Z7356 u16 16) u28 28) u80 80),(R u65 Z30 65)⟩,⟨Z921,(R (R Z4823 u87 87) u124 124),Z921,Z921⟩,⟨Z1580,(R Z5467 u96 96),Z1580,Z1580⟩,⟨(R u113 Z2513 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,Z4096,Z7475,Z194⟩,⟨(R Z1089 u87 87),Z4955,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1870,(R Z5658 u112 112),Z1870,Z1870⟩,⟨(R u113 Z2720 113),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z365,(R (R Z4404 u87 87) u112 112),(R Z7646 u28 28),Z365⟩,⟨Z1168,(R Z5205 u124 124),Z1168,Z1168⟩,⟨Z2032,(R (R Z5765 u96 96) u124 124),Z2032,Z2032⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7057 u16 16) u80 80),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4638 u124 124),Z7791,(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1381 u28 28),(R Z5313 u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2222 43),Z6218,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3540,Z7234,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R (R Z7383 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z988 u87 87),(R Z4859 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5494 u112 112),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),Z6797,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z260,Z4210,(R Z7527 u28 28),Z260⟩,⟨Z1106,(R (R Z4976 u87 87) u124 124),Z1106,Z1106⟩,⟨Z1890,(R Z5682 u112 112),Z1890,Z1890⟩,⟨(R Z2783 u120 120),Z6942,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z395,(R Z4500 u120 120),Z7668,Z395⟩,⟨Z1213,(R Z5229 u87 87),Z1213,Z1213⟩,⟨Z2055,Z5796,Z2055,Z2055⟩,⟨Z3322,Z7098,Z3322,Z3322⟩⟩,⟨⟨(R Z616 u80 80),Z4734,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1408,(R Z5353 u96 96),Z1408,Z1408⟩,⟨(R u43 Z2243 43),Z6342,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3602,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3996 u87 87),Z7416,(R u65 Z118 65)⟩,⟨Z1019,(R Z4879 u120 120),Z1019,Z1019⟩,⟨Z1771,(R Z5535 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2604 113),(R Z6841 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4242 u124 124),(R Z7588 u28 28),(R u78 Z291 78)⟩,⟨Z1126,(R Z5013 u96 96),Z1126,Z1126⟩,⟨Z1959,(R (R Z5713 u96 96) u120 120),Z1959,Z1959⟩,⟨Z2853,Z6976,Z2853,Z2853⟩⟩,⟨⟨Z455,(R Z4540 u120 120),Z7697,Z455⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),Z5261,(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨Z2079,(R (R Z5828 u112 112) u120 120),Z2079,Z2079⟩,⟨Z3397,Z7146,Z3397,Z3397⟩⟩,⟨⟨(R u78 Z703 78),(R Z4774 u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1473,(R Z5393 u120 120),Z1473,Z1473⟩,⟨(R u45 Z2301 45),Z6574,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3654,(R (R Z7317 u16 16) u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z172,(R Z4038 u124 124),Z7440,Z172⟩,⟨Z1035,(R Z4927 u96 96),Z1035,Z1035⟩,⟨(R u107 Z1828 107),(R (R Z5556 u87 87) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2652,Z6886,Z2652,Z2652⟩⟩,⟨⟨Z335,Z4346,Z7613,Z335⟩,⟨Z1146,(R Z5037 u112 112),Z1146,Z1146⟩,⟨Z1988,(R Z5738 u112 112),Z1988,Z1988⟩,⟨(R u26 Z2962 26),Z7005,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u43 Z519 43),Z4592,(R Z7750 u28 28),(R u43 Z519 43)⟩,⟨(R u26 Z1312 26),(R Z5281 u120 120),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2176,Z6058,Z2176,Z2176⟩,⟨Z3489,(R (R Z7184 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4802,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1519,Z5445,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6732 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3716,(R (R Z7336 u16 16) u80 80),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R (R Z7341 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4808 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5450 u120 120),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6745,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z4064,(R Z7449 u28 28),Z177⟩,⟨Z1040,(R Z4933 u120 120),Z1040,Z1040⟩,⟨Z1850,(R (R Z5567 u87 87) u112 112),Z1850,Z1850⟩,⟨(R (R Z2679 u120 120) u124 124),Z6898,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4360 u124 124),Z7623,(R Z349 u87 87)⟩,⟨Z1153,(R (R Z5047 u112 112) u120 120),Z1153,Z1153⟩,⟨(R Z1995 u110 110),(R (R Z5747 u120 120) u124 124),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u43 Z3002 43),Z7025,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4604 u112 112),(R Z7764 u28 28),(R u107 Z542 107)⟩,⟨(R u26 Z1317 26),(R Z5288 u120 120),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2197,Z6086,Z2197,Z2197⟩,⟨Z3498,Z7193,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R (R Z7362 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z933 u90 90),Z4843,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1610,Z5474,Z1610,Z1610⟩,⟨(R u113 Z2518 113),Z6779,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4106 u120 120),Z7483,(R u65 Z225 65)⟩,⟨Z1095,(R Z4961 u112 112),Z1095,Z1095⟩,⟨Z1879,(R Z5665 u96 96),Z1879,Z1879⟩,⟨Z2746,(R (R Z6927 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨(R Z377 u16 16),Z4470,Z7652,(R Z377 u16 16)⟩,⟨Z1201,Z5213,Z1201,Z1201⟩,⟨(R Z2043 u111 111),(R (R Z5774 u96 96) u112 112),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u128 (R u126 Z3195 126) 128),(R (R Z7065 u16 16) u80 80),(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4676 u112 112),Z7818,(R (R Z591 u16 16) u28 28)⟩,⟨Z1387,(R Z5322 u112 112),Z1387,Z1387⟩,⟨(R u107 Z2228 107),(R (R Z6258 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3563,(R Z7249 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R (R Z7389 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z995,(R (R Z4864 u96 96) u120 120),Z995,Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5503 u120 120) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),Z6812,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z273 u14 14),Z4220,(R Z7568 u28 28),(R Z273 u14 14)⟩,⟨Z1111,(R Z4998 u120 120),Z1111,Z1111⟩,⟨(R u109 Z1918 109),(R Z5693 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2810,Z6955,Z2810,Z2810⟩⟩,⟨⟨(R Z403 u80 80),(R Z4516 u96 96),Z7675,(R Z403 u80 80)⟩,⟨Z1218,(R Z5248 u96 96),Z1218,Z1218⟩,⟨Z2061,(R Z5803 u120 120),Z2061,Z2061⟩,⟨Z3351,Z7122,Z3351,Z3351⟩⟩,⟨⟨(R u45 Z634 45),(R Z4741 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1447,Z5367,Z1447,Z1447⟩,⟨(R u43 Z2248 43),Z6462,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3617,(R (R Z7303 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4010 u96 96),Z7423,(R u65 Z130 65)⟩,⟨Z1024,(R Z4886 u124 124),Z1024,Z1024⟩,⟨Z1779,(R (R Z5542 u87 87) u96 96),Z1779,Z1779⟩,⟨(R u113 Z2617 113),Z6850,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z304,(R Z4298 u120 120),(R Z7593 u28 28),Z304⟩,⟨Z1131,(R (R Z5018 u96 96) u124 124),Z1131,Z1131⟩,⟨Z1966,(R Z5720 u112 112),Z1966,Z1966⟩,⟨(R Z2864 u64 64),Z6988,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4558 u96 96),(R Z7735 u28 28),(R u26 Z475 26)⟩,⟨(R u26 Z1258 26),(R Z5268 u96 96),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R (R Z2100 u112 112) u120 120),(R (R Z5843 u112 112) u120 120),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z3434,Z7161,Z3434,Z3434⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R Z4780 u120 120),(R (R (R u78 Z721 78) u80 80) u110 110),(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨Z1490,(R Z5419 u87 87),Z1490,Z1490⟩,⟨(R u45 Z2309 45),Z6630,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3682,(R (R Z7323 u16 16) u80 80),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R (R Z7347 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4815 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5458,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u113 Z2506 113),(R (R Z6765 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z182,Z4078,Z7457,Z182⟩,⟨Z1045,(R Z4942 u96 96),Z1045,Z1045⟩,⟨Z1859,(R (R (R Z5577 u87 87) u112 112) u120 120),Z1859,Z1859⟩,⟨(R u49 Z2687 49),(R Z6907 u28 28),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z353,(R (R Z4384 u87 87) u96 96),Z7634,Z353⟩,⟨Z1158,(R Z5194 u87 87),Z1158,Z1158⟩,⟨Z2018,(R (R Z5756 u96 96) u112 112),Z2018,Z2018⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7044,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4612 u124 124),Z7777,(R u107 Z551 107)⟩,⟨(R u26 Z1327 26),(R Z5295 u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2204 u110 110),Z6138,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3506,Z7216,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R (R Z7366 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z959,(R Z4849 u96 96),Z959,Z959⟩,⟨(R (R Z1619 u87 87) u96 96),Z5482,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u49 Z2523 49),Z6784,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4190,(R Z7502 u28 28),(R u65 Z232 65)⟩,⟨Z1099,(R Z4968 u87 87),Z1099,Z1099⟩,⟨Z1883,(R (R Z5669 u96 96) u124 124),Z1883,Z1883⟩,⟨(R Z2759 u62 62),Z6933,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z382,Z4482,Z7656,Z382⟩,⟨Z1206,(R Z5218 u120 120),Z1206,Z1206⟩,⟨(R Z2048 u111 111),(R (R (R Z5780 u96 96) u112 112) u124 124),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),Z7074,(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z606,(R Z4684 u124 124),Z7828,Z606⟩,⟨Z1391,(R Z5329 u87 87),Z1391,Z1391⟩,⟨(R u107 Z2233 107),(R (R Z6286 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3572,Z7257,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,Z7399,(R u1 Z89 1)⟩,⟨Z1002,Z4870,Z1002,Z1002⟩,⟨Z1742,(R Z5524 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2557 113),(R Z6819 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z281 78),Z4232,Z7573,(R u78 Z281 78)⟩,⟨Z1115,Z5004,Z1115,Z1115⟩,⟨(R u109 Z1931 109),(R (R Z5699 u112 112) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2841,Z6962,Z2841,Z2841⟩⟩,⟨⟨Z429,Z4528,Z7682,Z429⟩,⟨Z1222,Z5252,Z1222,Z1222⟩,⟨Z2065,(R (R Z5811 u120 120) u124 124),Z2065,Z2065⟩,⟨Z3373,(R Z7131 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4746 u112 112),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z5374 u96 96),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u43 Z2252 43),(R Z6494 u28 28),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3632,(R (R Z7308 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z152,Z4018,Z7428,Z152⟩,⟨Z1028,(R (R Z4894 u112 112) u120 120),Z1028,Z1028⟩,⟨Z1784,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1784,Z1784⟩,⟨Z2639,Z6858,Z2639,Z2639⟩⟩,⟨⟨Z317,Z4324,Z7599,Z317⟩,⟨Z1137,(R Z5024 u112 112),Z1137,Z1137⟩,⟨Z1973,(R Z5727 u112 112),Z1973,Z1973⟩,⟨(R u113 Z2928 113),(R Z6996 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4568 u96 96),(R Z7739 u28 28),(R u78 Z496 78)⟩,⟨Z1293,(R (R Z5272 u96 96) u112 112),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5854 u112 112) u124 124),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3460,(R (R Z7175 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z746 u16 16),Z4787,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1503,(R Z5423 u87 87),Z1503,Z1503⟩,⟨(R u109 Z2322 109),Z6713,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3688,(R (R Z7327 u16 16) u80 80),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R (R (R Z7353 u16 16) u28 28) u80 80),(R u65 Z27 65)⟩,⟨(R u26 Z894 26),(R Z4820 u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1575,(R Z5464 u96 96),Z1575,Z1575⟩,⟨(R u113 Z2510 113),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z187,Z4086,Z7470,Z187⟩,⟨Z1076,(R Z4948 u120 120),Z1076,Z1076⟩,⟨Z1864,Z5654,Z1864,Z1864⟩,⟨(R u113 Z2713 113),(R (R Z6918 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z359,(R Z4396 u87 87),Z7641,Z359⟩,⟨Z1164,Z5199,Z1164,Z1164⟩,⟨Z2025,(R Z5762 u96 96),Z2025,Z2025⟩,⟨(R u107 Z3045 107),(R (R Z7054 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4630 u112 112),Z7784,(R u107 Z558 107)⟩,⟨(R (R u26 Z1333 26) u28 28),(R (R Z5303 u112 112) u120 120),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u43 Z2214 43),Z6186,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3525,Z7227,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R (R Z7373 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z984 u87 87),(R Z4854 u112 112),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5488,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2527 49),Z6790,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,(R Z4200 u87 87),(R Z7523 u28 28),Z244⟩,⟨Z1103,(R Z4973 u87 87),Z1103,Z1103⟩,⟨Z1887,(R Z5676 u120 120),Z1887,Z1887⟩,⟨(R u126 Z2777 126),Z6937,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z389,(R Z4494 u112 112),Z7663,Z389⟩,⟨Z1210,(R (R Z5225 u87 87) u96 96),Z1210,Z1210⟩,⟨Z2052,(R Z5791 u112 112),Z2052,Z2052⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7079,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4700 u112 112) u124 124),Z7843,(R Z613 u80 80)⟩,⟨Z1397,(R (R Z5335 u87 87) u112 112),Z1397,Z1397⟩,⟨(R u107 Z2240 107),Z6314,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3589,(R (R Z7294 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,Z7412,(R u65 Z115 65)⟩,⟨Z1016,Z4876,Z1016,Z1016⟩,⟨Z1768,(R (R Z5532 u87 87) u96 96),Z1768,Z1768⟩,⟨(R u49 Z2588 49),Z6824,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4236 u112 112),Z7579,(R u78 Z288 78)⟩,⟨Z1122,(R Z5008 u120 120),Z1122,Z1122⟩,⟨Z1949,(R Z5710 u96 96),Z1949,Z1949⟩,⟨Z2847,Z6971,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z443 65),(R Z4535 u112 112),(R Z7691 u28 28),(R u65 Z443 65)⟩,⟨(R (R Z1248 u87 87) u96 96),(R Z5258 u96 96),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z2069,(R Z5823 u112 112),Z2069,Z2069⟩,⟨Z3392,Z7140,Z3392,Z3392⟩⟩,⟨⟨(R u109 Z663 109),Z4769,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1468,Z5384,Z1468,Z1468⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6554 u28 28),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3641,(R (R Z7314 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z161,(R Z4032 u112 112),Z7432,Z161⟩,⟨Z1032,(R Z4923 u87 87),Z1032,Z1032⟩,⟨(R u107 Z1815 107),(R Z5553 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2647,Z6870,Z2647,Z2647⟩⟩,⟨⟨Z330,(R Z4331 u96 96),Z7603,Z330⟩,⟨Z1143,(R Z5031 u112 112),Z1143,Z1143⟩,⟨Z1981,(R Z5733 u112 112),Z1981,Z1981⟩,⟨Z2949,Z7002,Z2949,Z2949⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4576 u96 96) u120 120),(R Z7745 u28 28),(R Z509 u90 90)⟩,⟨(R Z1304 u90 90),Z5278,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6038 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3465,(R (R Z7179 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z750,(R Z4795 u120 120),Z750,Z750⟩,⟨(R Z1516 u125 125),(R (R Z5428 u87 87) u124 124),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u45 Z2330 45),(R Z6721 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3712,(R (R (R Z7333 u16 16) u28 28) u80 80),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3799,(R (R (R Z7357 u16 16) u28 28) u80 80),(R u65 Z31 65)⟩,⟨Z922,Z4838,Z922,Z922⟩,⟨Z1583,(R (R Z5468 u96 96) u112 112),Z1583,Z1583⟩,⟨(R u113 Z2514 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4101 u112 112),Z7476,(R u1 Z195 1)⟩,⟨(R Z1090 u87 87),(R Z4956 u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1874,(R Z5659 u120 120),Z1874,Z1874⟩,⟨(R u113 Z2726 113),(R (R Z6923 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z366,(R (R Z4406 u87 87) u120 120),(R Z7647 u28 28),Z366⟩,⟨Z1169,(R Z5208 u87 87),Z1169,Z1169⟩,⟨Z2034,(R Z5768 u96 96),Z2034,Z2034⟩,⟨(R Z3076 u28 28),(R (R (R Z7058 u16 16) u28 28) u80 80),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z587 u16 16),Z4652,Z7805,(R Z587 u16 16)⟩,⟨(R Z1382 u28 28),Z5316,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2223 43),(R (R Z6234 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3542,Z7236,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R (R Z7384 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z989,(R Z4860 u96 96),Z989,Z989⟩,⟨Z1678,(R Z5495 u120 120),Z1678,Z1678⟩,⟨(R u113 Z2549 113),Z6801,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z263,Z4212,Z7532,Z263⟩,⟨Z1107,Z4991,Z1107,Z1107⟩,⟨(R u45 Z1892 45),(R Z5683 u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2787,Z6943,Z2787,Z2787⟩⟩,⟨⟨Z398,(R Z4502 u124 124),Z7669,Z398⟩,⟨Z1214,(R (R Z5230 u87 87) u112 112),Z1214,Z1214⟩,⟨Z2057,(R Z5797 u112 112),Z2057,Z2057⟩,⟨Z3325,Z7109,Z3325,Z3325⟩⟩,⟨⟨(R Z617 u80 80),Z4736,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1409,(R Z5358 u112 112),Z1409,Z1409⟩,⟨(R u43 Z2244 43),Z6366,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3613,(R (R Z7298 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4002,Z7417,(R u65 Z125 65)⟩,⟨Z1020,(R Z4880 u124 124),Z1020,Z1020⟩,⟨Z1772,(R Z5536 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2605 113),(R Z6842 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z292,(R Z4244 u124 124),(R Z7589 u28 28),Z292⟩,⟨Z1127,(R Z5014 u96 96),Z1127,Z1127⟩,⟨Z1961,(R (R Z5714 u96 96) u124 124),Z1961,Z1961⟩,⟨Z2856,Z6978,Z2856,Z2856⟩⟩,⟨⟨Z459,(R Z4542 u124 124),Z7699,Z459⟩,⟨(R (R Z1253 u96 96) u120 120),Z5262,(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2082,(R (R Z5829 u112 112) u124 124),Z2082,Z2082⟩,⟨Z3399,Z7152,Z3399,Z3399⟩⟩,⟨⟨(R u78 Z705 78),Z4775,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1477,(R Z5403 u112 112),Z1477,Z1477⟩,⟨(R u45 Z2303 45),Z6578,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3656,(R (R Z7318 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z173,(R Z4040 u124 124),(R Z7444 u28 28),Z173⟩,⟨Z1036,Z4928,Z1036,Z1036⟩,⟨(R u107 Z1830 107),(R Z5560 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2664,Z6887,Z2664,Z2664⟩⟩,⟨⟨Z341,Z4348,Z7614,Z341⟩,⟨Z1147,(R Z5038 u120 120),Z1147,Z1147⟩,⟨(R Z1990 u110 110),(R Z5739 u120 120),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u126 Z2978 126),Z7006,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z521 43),Z4594,(R Z7754 u28 28),(R u43 Z521 43)⟩,⟨(R u26 Z1313 26),(R Z5282 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2177,(R Z6062 u28 28),Z2177,Z2177⟩,⟨Z3491,(R (R Z7186 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4803 u96 96),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u26 Z1520 26),Z5446,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6733,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3721,(R (R Z7337 u16 16) u80 80),Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36061 ok36061)
